/-
Full support is needed in the "only if" half of Theorem 6 in any dimension: `Ω = X` the unit ball of
`ℝ²`, prior `δ₀` and `v = ‖·‖²`. Full disclosure is optimal but violates condition (M).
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
  Ω := Metric.closedBall 0 1
  X := Metric.closedBall 0 1
  isCompact_Ω := isCompact_closedBall _ _
  isCompact_X := isCompact_closedBall _ _
  convex_X := convex_closedBall _ _
  subset := subset_rfl
def v : P → ℝ := fun x => ‖x‖ ^ 2
def v' : P → StrongDual ℝ P := fun x => (2 : ℝ) • innerSL ℝ x
lemma hbel {a : P} (ha : a ∈ M.Ω) : IsBelief M.Ω (Measure.dirac a) :=
  ⟨inferInstance, (ae_dirac_iff M.isCompact_Ω.measurableSet).2 ha⟩
lemma h0 : (0 : P) ∈ M.Ω := by simp [M]
lemma he' : e ∈ M.Ω := by simp [M, he]
/-- under `δ₀` every posterior mean is `0` -/
lemma meanLaw_eq (S : Signal M) (hS : S.prior = Measure.dirac 0) : ∀ᵐ m ∂S.meanLaw, m = 0 := by
  have h1 : ∀ᵐ z ∂S.π, z.1 = 0 := by
    have : ∀ᵐ x ∂S.prior, x = 0 := by
      rw [hS]; exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have h2 := (Signal.ae_iff_ae_posterior (Sg := S) (P := fun z => z.1 = 0)
    (measurable_fst (measurableSet_singleton 0))).1 h1
  filter_upwards [h2, S.ae_mean_posterior] with m h hm
  rw [← hm, integral_congr_ae h]; simp
lemma value_zero (S : Signal M) (hS : S.prior = Measure.dirac 0) : S.value v = 0 := by
  rw [Signal.value, integral_congr_ae (g := fun _ => (0 : ℝ))
    ((meanLaw_eq S hS).mono fun m h => by simp [h, v])]
  simp
/-- Every signal is optimal. -/
theorem all_optimal (S : Signal M) (hS : S.prior = Measure.dirac 0) : S.IsOptimal v :=
  fun S' h => by rw [value_zero S' (h.trans hS), value_zero S hS]
theorem counter : (full (hbel h0)).IsOptimal v ∧
    ¬ CondM M v v' (full (hbel h0)).meanSupport (full (hbel h0)) := by
  refine ⟨fun S' h => by rw [value_zero S' (h.trans (full_prior _)), value_zero _ (full_prior _)], fun hM => ?_⟩
  have h := hM.le _ (hbel he')
  have hs : (full (hbel h0)).meanSupport ⊆ {0} := Measure.support_subset_of_isClosed
    isClosed_singleton (meanLaw_eq _ (full_prior _))
  have : Nonempty (full (hbel h0)).meanSupport := Signal.meanSupport_nonempty.to_subtype
  have hp : ∀ x, tangentPrice v v' (full (hbel h0)).meanSupport x = 0 := fun x => by
    have : ∀ y : (full (hbel h0)).meanSupport, v y + v' y (x - y) = 0 := fun y => by
      have hy : (y : P) = 0 := hs y.2
      simp [hy, v, v']
    simp only [tangentPrice, lineSup, this, ciSup_const]
  simp [hp, v, he] at h
  linarith
end
