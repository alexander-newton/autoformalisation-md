/-
Without upper semicontinuity no optimal signal need exist, even when `Ω` is the support of the
prior: a fair coin on `{0, 1}` and a payoff that drops at `1`.
-/
import MechDesign
open MeasureTheory Set MomentPersuasion
noncomputable section
/-- Ω = {0,1} = supp of the fair-coin prior; v m = m² off 1, v 1 = 0. No optimal signal. -/
def M : Setting ℝ := ⟨{0,1}, Icc 0 1, (toFinite _).isCompact, isCompact_Icc, convex_Icc _ _, by
  rintro x (rfl | rfl) <;> simp⟩
def v : ℝ → ℝ := ({1}ᶜ : Set ℝ).indicator fun m => m ^ 2
lemma hv : IsPayoff M.X v :=
  ⟨(measurable_id.pow_const 2).indicator (measurableSet_singleton 1).compl, 1, fun x hx => by
    have hx : x ∈ Icc (0:ℝ) 1 := hx
    unfold v indicator; split_ifs
    · rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2]
    · simp⟩
/-- `a` on (1,m), `b` on (0,m), `c` on (0,0). -/
def J (a b c m : ℝ) : Measure (ℝ × ℝ) := ENNReal.ofReal a • Measure.dirac (1, m) +
  ENNReal.ofReal b • Measure.dirac (0, m) + ENNReal.ofReal c • Measure.dirac (0, 0)
lemma integ {a b c m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (f : ℝ × ℝ → ℝ) :
    ∫ z, f z ∂J a b c m = a * f (1, m) + b * f (0, m) + c * f (0, 0) := by
  have hi (t : ℝ) (z : ℝ × ℝ) : Integrable f (ENNReal.ofReal t • Measure.dirac z) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [J, integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp [integral_smul_measure, ha, hb, hc]
def S (m : ℝ) (h : m ∈ Ico (1/2 : ℝ) 1) : Signal M :=
  have hm : 0 < m := by linarith [h.1]
  have hb : 0 ≤ (1 - m) / (2 * m) := div_nonneg (by linarith [h.2]) (by linarith)
  have hc : 0 ≤ 1 - 1 / (2 * m) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith [h.1]
  { π := J (1/2) ((1 - m) / (2 * m)) (1 - 1 / (2 * m)) m
    isProb := ⟨by
      simp only [J, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) hb, ← ENNReal.ofReal_add (by positivity) hc,
        ENNReal.ofReal_eq_one]
      field_simp; ring⟩
    state_mem := by
      have hs : MeasurableSet {z : ℝ × ℝ | z.1 ∈ M.Ω} :=
        M.isCompact_Ω.measurableSet.preimage measurable_fst
      simp only [J, ae_add_measure_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> refine Measure.ae_smul_measure ?_ _ <;>
        rw [ae_dirac_iff hs] <;> simp [M]
    mean_mem := by
      have hs : MeasurableSet {z : ℝ × ℝ | z.2 ∈ M.X} :=
        M.isCompact_X.measurableSet.preimage measurable_snd
      simp only [J, ae_add_measure_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> refine Measure.ae_smul_measure ?_ _ <;>
        rw [ae_dirac_iff hs] <;> simp [M, hm.le, h.2.le]
    mean_eq := fun B hB => by
      rw [← integral_indicator (measurable_snd hB), integ (by norm_num) hb hc]
      by_cases h1 : m ∈ B <;> simp [indicator, h1]
      field_simp; ring }
def μ : Measure ℝ := (S (1/2) (by norm_num)).prior
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance
lemma prior_int (m : ℝ) (h) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ θ, f θ ∂(S m h).prior = (f 0 + f 1) / 2 := by
  have hm : 0 < m := by linarith [h.1]
  rw [Signal.prior, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  change ∫ z, f z.1 ∂J _ _ _ _ = _
  rw [integ (by norm_num) (div_nonneg (by linarith [h.2]) (by linarith))
    (by rw [sub_nonneg, div_le_one (by linarith)]; linarith [h.1])]
  simp only; field_simp; ring
lemma prior_eq (m : ℝ) (h) : (S m h).prior = μ :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
    rw [μ, prior_int _ _ _ f.continuous.measurable, prior_int _ _ _ f.continuous.measurable]
lemma value_S (m : ℝ) (h) : (S m h).value v = m / 2 := by
  have hm : 0 < m := by linarith [h.1]
  rw [Signal.value, Signal.meanLaw,
    integral_map measurable_snd.aemeasurable hv.measurable.aestronglyMeasurable]
  change ∫ z, v z.2 ∂J _ _ _ _ = _
  rw [integ (by norm_num) (div_nonneg (by linarith [h.2]) (by linarith))
    (by rw [sub_nonneg, div_le_one (by linarith)]; linarith [h.1])]
  simp [v, h.2.ne]; field_simp; ring
/-- Every signal is worth strictly less than 1/2. -/
lemma lt_half (T : Signal M) (hT : T.prior = μ) : T.value v < 1 / 2 := by
  have hid : IsPayoff M.Ω fun θ : ℝ => θ := ⟨measurable_id, 1, by
    rintro x (rfl | rfl) <;> simp⟩
  have h1 := T.integral_prior hid
  rw [hT, integral_congr_ae T.ae_mean_posterior, μ, prior_int _ _ (fun θ => θ) measurable_id] at h1
  have hi : Integrable (fun m : ℝ => m) T.meanLaw := T.isBelief_meanLaw.integrable_id M.isCompact_X
  have hvi := hv.integrable T.isBelief_meanLaw
  have hle : v ≤ᵐ[T.meanLaw] fun m => m := T.isBelief_meanLaw.mem.mono fun m hm => by
    have hm : m ∈ Icc (0:ℝ) 1 := hm
    unfold v indicator; split_ifs
    · nlinarith [hm.1, hm.2]
    · exact hm.1
  refine lt_of_le_of_ne ((integral_mono_ae hvi hi hle).trans (by linarith)) fun heq => ?_
  have h2 := (integral_eq_iff_of_ae_le hvi hi hle).1 (heq.trans (by linarith))
  have : ∫ m, m ∂T.meanLaw = 0 := by
    rw [integral_congr_ae (g := fun _ => (0:ℝ)) (h2.mono fun m hm => ?_)]; · simp
    by_cases h : m = 1
    · subst h; simp [v] at hm
    · simp [v, h] at hm
      by_contra h0
      exact h (mul_left_cancel₀ h0 (by linarith [hm, sq m]))
  linarith
theorem no_optimal : ¬ ∃ T : Signal M, T.prior = μ ∧
    ∀ T' : Signal M, T'.prior = μ → T'.value v ≤ T.value v := by
  rintro ⟨T, hT, hopt⟩
  have h1 := lt_half T hT
  have h0 := hopt _ (prior_eq (1/2) (by norm_num)); rw [value_S] at h0
  have hm : T.value v + 1/2 ∈ Ico (1/2:ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2 := hopt _ (prior_eq _ hm)
  have h3 := value_S _ hm
  linarith
end
