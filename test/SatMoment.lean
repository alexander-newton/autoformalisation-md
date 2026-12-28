/-
Moment persuasion in `ℝ²`: the hypotheses of `MechDesign/MomentSignals.lean` and
`MechDesign/MomentDuality.lean` are satisfiable, with states on the unit circle, and full disclosure strictly beats no disclosure.
-/
import MechDesign
open MeasureTheory Set MomentPersuasion
noncomputable section
abbrev P := EuclideanSpace ℝ (Fin 2)
-- the usual Borel σ-algebra (its Mathlib instance is not among the imports of MechDesign)
instance : MeasurableSpace P := borel P
instance : BorelSpace P := ⟨rfl⟩
def M : Setting P where
  Ω := Metric.sphere 0 1
  X := Metric.closedBall 0 1
  isCompact_Ω := isCompact_sphere _ _
  isCompact_X := isCompact_closedBall _ _
  convex_X := convex_closedBall _ _
  subset := Metric.sphere_subset_closedBall
def e : P := EuclideanSpace.single 0 1
lemma he : ‖e‖ = 1 := by simp [e]
def μ : Measure P := (2⁻¹ : ENNReal) • Measure.dirac e + (2⁻¹ : ENNReal) • Measure.dirac (-e)
def v : P → ℝ := fun x => ‖x‖ ^ 2

/-- Ω is not convex. -/
lemma not_convex : ¬ Convex ℝ M.Ω := fun h => by
  have h0 := h (x := e) (by simp [M, he]) (y := -e) (by simp [M, he])
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  simp [M] at h0
lemma hμ : IsBelief M.Ω μ where
  isProb := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  mem := by
    have hs : MeasurableSet {x : P | x ∈ M.Ω} := M.isCompact_Ω.measurableSet
    rw [μ, ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;> rw [ae_dirac_iff hs] <;> simp [M, he]
lemma hv : IsPayoff M.X v where
  measurable := by unfold v; fun_prop
  bdd := ⟨1, fun x hx => by
    have : ‖x‖ ≤ 1 := by simpa [M] using hx
    rw [v, abs_of_nonneg (by positivity)]; nlinarith [norm_nonneg x]⟩
lemma hlip : LipschitzOnWith 2 v M.X := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
  have hx : ‖x‖ ≤ 1 := by simpa [M] using hx
  have hy : ‖y‖ ≤ 1 := by simpa [M] using hy
  have h := abs_norm_sub_norm_le x y
  rw [dist_eq_norm x y, Real.dist_eq, v, v, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by push_cast; linarith) h (abs_nonneg _) (by norm_num)
lemma hprice : IsStatePrice M v v :=
  isStatePrice_of_convexOn (((convexOn_norm M.convex_X).pow (fun _ _ => norm_nonneg _) 2))
    hv.measurable hlip.continuousOn (hlip.mono M.subset) fun _ _ => le_rfl

lemma integ (f : P → ℝ) : ∫ x, f x ∂μ = (f e + f (-e)) / 2 := by
  have hi (a : P) : Integrable f ((2⁻¹ : ENNReal) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [μ, integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp; ring
lemma mean : ∫ x, x ∂μ = 0 := by
  have hi (a : P) : Integrable (fun x : P => x) ((2⁻¹ : ENNReal) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [μ, integral_add_measure (hi _) (hi _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
lemma full_one : (full hμ).value v = 1 := by
  rw [full_value, integ v]; simp [v, he]
lemma silent_zero : (silent hμ).value v = 0 := by
  rw [silent_value hμ hv.measurable, mean]; simp [v]

theorem slack : ∀ᵐ m ∂(full hμ).meanLaw, v m = ∫ θ, v θ ∂(full hμ).posterior m :=
  (Signal.value_eq_iff hv hprice).1 (by rw [full_value, full_prior])
theorem full_opt : (full hμ).IsOptimal v ∧
    ∀ q, IsStatePrice M v q → ∫ θ, v θ ∂μ ≤ ∫ θ, q θ ∂μ := by
  simpa only [full_prior] using Signal.optimal_of_slack hv hprice slack
theorem strict : (silent hμ).value v < (full hμ).value v ∧ (silent hμ).prior = (full hμ).prior :=
  ⟨by rw [silent_zero, full_one]; norm_num, by rw [silent_prior, full_prior]⟩


/-- Theorem 2 applies, and full disclosure attains the dual value. -/
theorem full_dual : (full hμ).value v = stateValue M v μ := by
  have hc : UpperSemicontinuousOn v M.X := hlip.continuousOn.upperSemicontinuousOn
  obtain ⟨S, hS, hopt, hval⟩ := exists_optimal_signal hμ hv hc
  exact le_antisymm (hval ▸ hopt _ ((full_prior hμ).trans hS.symm)) (hval ▸ full_opt.1 S (hS.trans (full_prior hμ).symm))
end
