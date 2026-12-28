/-
The hypotheses of Dworczak–Kolotilin's Theorems 3–6, Corollary 2 and Remark 1 in any dimension are
satisfiable: in `ℝ²`, two opposite states `Ω = {e, -e}` (so `Ω ≠ X`), `X` the unit ball, a fair coin
and `v = ‖·‖²`.
-/
import MechDesign
open MeasureTheory Set MomentPersuasion
noncomputable section
abbrev P := EuclideanSpace ℝ (Fin 2)
instance : MeasurableSpace P := borel P
instance : BorelSpace P := ⟨rfl⟩
def e : P := EuclideanSpace.single 0 1
lemma he : ‖e‖ = 1 := by simp [e]
def M : Setting P where
  Ω := {e, -e}
  X := Metric.closedBall 0 1
  isCompact_Ω := (Set.toFinite _).isCompact
  isCompact_X := isCompact_closedBall _ _
  convex_X := convex_closedBall _ _
  subset := by rintro x (rfl | rfl) <;> simp [he]
def μ : Measure P := (2⁻¹ : ENNReal) • Measure.dirac e + (2⁻¹ : ENNReal) • Measure.dirac (-e)
def v : P → ℝ := fun x => ‖x‖ ^ 2
def v' : P → StrongDual ℝ P := fun x => (2 : ℝ) • innerSL ℝ x
lemma hμ : IsBelief M.Ω μ where
  isProb := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  mem := by
    have hs : MeasurableSet {x : P | x ∈ M.Ω} := M.isCompact_Ω.measurableSet
    rw [μ, ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;> rw [ae_dirac_iff hs] <;> simp [M]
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
lemma hd (x) (_ : x ∈ M.X) : HasFDerivWithinAt v (v' x) M.X x := by
  have h : HasFDerivAt v (v' x) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have : (fun h : P => v (x + h) - v x - v' x h) = fun h => ‖h‖ ^ 2 := by
      ext h; simp only [v, v', norm_add_sq_real]; simp; ring
    rw [this]
    exact Asymptotics.isLittleO_norm_pow_id one_lt_two
  exact h.hasFDerivWithinAt
lemma hc : ContinuousOn v' M.X := by unfold v'; fun_prop
lemma hfull : M.Ω ⊆ μ.support := by
  have hpos : ∀ a : P, a = e ∨ a = -e → a ∈ μ.support := fun a ha => by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have haU := mem_of_mem_nhds hU
    refine pos_iff_ne_zero.2 fun h0 => ?_
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero,
      mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or] at h0
    rcases ha with rfl | rfl
    · exact absurd (h0.1) (by rw [Measure.dirac_apply_of_mem haU]; simp)
    · exact absurd (h0.2) (by rw [Measure.dirac_apply_of_mem haU]; simp)
  exact fun a ha => hpos a ha
lemma full_opt : (full hμ).IsOptimal v := fun S' h => by
  rw [full_value, ← full_prior hμ, ← h]; exact Signal.value_le hv hprice

/-- Theorem 6 -/
theorem condM_full : CondM M v v' (full hμ).meanSupport (full hμ) :=
  (optimal_iff_condM hv hd hc (by rw [full_prior]; exact hfull)).1 full_opt
/-- Corollary 2, then Theorem 5 with Borel slopes, and its converse. -/
theorem thm5 : ∃ (p pM : P → ℝ) (q : P → StrongDual ℝ P), IsStatePrice M v p ∧
    EqOn pM p μ.support ∧ LipschitzWith 2 pM ∧ Measurable q ∧
    (∀ᵐ z ∂(full hμ).π, pM z.1 = v z.2 + q z.2 (z.1 - z.2)) ∧ (full hμ).IsOptimal v := by
  obtain ⟨p, hp, hopt⟩ := exists_optimal_statePrice hμ hv hlip
  obtain ⟨pM, q, h1, h2, ⟨h3, h4, h5⟩, h6⟩ := momentPrice_spec_borel hμ hv hlip hp hopt
  have h7 := (h6 _ (full_prior hμ) full_opt).2
  exact ⟨p, pM, q, hp, h1, h2.2.1, h3, h7, optimal_of_lines hv (fun x _ => h4 x) h5 h7⟩
/-- Theorem 4 -/
theorem thm4 {η : Measure P} (hη : IsBelief M.Ω η) :
    concaveClosure M v η - concaveClosure M v μ ≤ 2 * krDist η μ :=
  concaveClosure_lip hμ hv hlip hη
/-- Theorem 3 -/
theorem thm3 : Superdifferentiable M v μ ∧ BoundedSteepness M v μ := by
  have h := dual_attainment_tfae hμ hv hlip.continuousOn.upperSemicontinuousOn
  have h1 := exists_optimal_statePrice hμ hv hlip
  exact ⟨(h.out 1 2).1 h1, (h.out 1 3).1 h1⟩
/-- Remark 1, with `Ω ≠ X`: the means of full disclosure lie in `S*`, and (M) holds with `S*`. -/
theorem rem1 : (full hμ).meanSupport ⊆ maxMoments v v' (full hμ) ∧
    CondM M v v' (maxMoments v v' (full hμ)) (full hμ) :=
  (optimal_iff_maxMoments hv hd hc (by rw [full_prior]; exact hfull) full_opt rfl).1 full_opt
/-- The "if" half of Theorem 6 recovers optimality from condition (M). -/
theorem converse : (full hμ).IsOptimal v :=
  optimal_of_condM hv hc Signal.meanSupport_subset Signal.meanSupport_nonempty condM_full
/-- Lemma 7 with Borel slopes, on the convex hull of the states. -/
theorem lem7 : ∃ q : P → StrongDual ℝ P, Measurable q ∧ (∀ x, ‖q x‖ ≤ 2) ∧ ∀ x ∈ M.X,
    ∀ y ∈ convexHull ℝ M.Ω, v x + q x (y - x) ≤ convexRoof M v y :=
  hprice.exists_measurable_lines_roof hlip
end
