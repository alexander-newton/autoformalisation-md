/-
Theorem 2 and Corollary 1 fail without upper semicontinuity: a payoff with a positive duality
gap (`gap`), so that both conclusions are false.
-/
import MechDesign
open MeasureTheory Set MomentPersuasion Filter Topology
noncomputable section
/-- Ω = X = [0,1], prior δ₁, v = 1 off 1 and v 1 = 0: bounded, measurable, not usc. -/
def M : Setting ℝ := ⟨Icc 0 1, Icc 0 1, isCompact_Icc, isCompact_Icc, convex_Icc _ _, subset_rfl⟩
def v : ℝ → ℝ := ({1}ᶜ : Set ℝ).indicator fun _ => 1
def μ : Measure ℝ := Measure.dirac 1
lemma dirac_belief {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : IsBelief M.Ω (Measure.dirac x) :=
  ⟨inferInstance, (ae_dirac_iff (measurableSet_Icc)).2 hx⟩
lemma hμ : IsBelief M.Ω μ := dirac_belief (by simp)
lemma hv : IsPayoff M.X v :=
  ⟨measurable_const.indicator (measurableSet_singleton 1).compl, 1, fun x _ => by
    unfold v indicator; split_ifs <;> simp⟩
lemma one_le_price {p : ℝ → ℝ} (hp : IsStatePrice M v p) : 1 ≤ p 1 := by
  obtain ⟨K, hK⟩ := hp.lipschitz
  have hc : ContinuousWithinAt p (Ico 0 1) 1 :=
    (hK.continuousOn 1 (by simp [M])).mono Ico_subset_Icc_self
  have : (𝓝[Ico (0:ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (by norm_num)]; simp
  refine ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun x hx => ?_)
  have := hp.le _ (dirac_belief ⟨hx.1, hx.2.le⟩)
  simpa [v, hx.2.ne] using this
lemma price_one : IsStatePrice M v fun _ => 1 :=
  ⟨⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩, measurable_const, fun ν hν => by
    have := hν.isProb; simp only [integral_const, probReal_univ, one_smul]
    unfold v indicator; split_ifs <;> simp⟩
lemma value_zero (S : Signal M) (hS : S.prior = μ) : S.value v = 0 := by
  have hid : IsPayoff M.Ω fun θ : ℝ => θ := ⟨measurable_id, 1, fun x hx => by
    have hx : x ∈ Icc (0:ℝ) 1 := hx
    rw [abs_of_nonneg hx.1]; exact hx.2⟩
  have h1 := S.integral_prior hid
  rw [hS, integral_congr_ae S.ae_mean_posterior] at h1
  have hi : Integrable (fun m : ℝ => m) S.meanLaw := S.isBelief_meanLaw.integrable_id M.isCompact_X
  have h0 : ∫ m, (1 - m) ∂S.meanLaw = 0 := by
    rw [integral_sub (integrable_const _) hi, ← h1]; simp [μ]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (S.isBelief_meanLaw.mem.mono fun m hm =>
    sub_nonneg.2 (show m ∈ Icc (0:ℝ) 1 from hm).2) ((integrable_const _).sub hi)).1 h0
  rw [Signal.value, integral_congr_ae (g := fun _ => 0) (hae.mono fun m hm => ?_)]; · simp
  have : m = 1 := by simp at hm; linarith
  simp [v, this]
/-- Positive duality gap. -/
theorem gap : (∀ S : Signal M, S.prior = μ → S.value v = 0) ∧ 1 ≤ stateValue M v μ :=
  ⟨value_zero, have := nonempty_statePrice hμ hv
    le_ciInf fun p => by simpa [μ] using one_le_price p.2⟩
/-- Theorem 2 is false without usc. -/
theorem thm2_needs_usc : ¬ ∃ S : Signal M, S.prior = μ ∧
    (∀ S' : Signal M, S'.prior = μ → S'.value v ≤ S.value v) ∧ S.value v = stateValue M v μ := by
  rintro ⟨S, h, -, h'⟩; linarith [gap.1 S h, gap.2]
/-- Corollary 1 (⇒) is false without usc. -/
theorem cor1_needs_usc : ∃ (S : Signal M) (p : ℝ → ℝ), IsStatePrice M v p ∧
    ((∀ S' : Signal M, S'.prior = S.prior → S'.value v ≤ S.value v) ∧
      ∀ q, IsStatePrice M v q → ∫ θ, p θ ∂S.prior ≤ ∫ θ, q θ ∂S.prior) ∧
    ¬ ∀ᵐ m ∂S.meanLaw, v m = ∫ θ, p θ ∂S.posterior m := by
  refine ⟨silent hμ, _, price_one, ⟨fun S' h => ?_, fun q hq => ?_⟩, fun h => ?_⟩
  · rw [silent_prior] at h; rw [value_zero _ h, value_zero _ (silent_prior hμ)]
  · rw [silent_prior]; simpa [μ] using one_le_price hq
  · have := (Signal.value_eq_iff hv price_one).2 h
    rw [value_zero _ (silent_prior hμ)] at this; simp at this
end
