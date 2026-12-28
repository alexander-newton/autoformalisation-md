/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Measures tested by continuous functions

Facts shared by the persuasion duality files, each saying that continuous test functions suffice.

* `exists_measure_of_pos`: a positive functional on `C(X, ℝ)`, `X` compact, is a measure
  (Riesz–Markov–Kakutani).
* `le_integral_of_forall_continuous`: a lower bound on `∫ W` for every continuous `W ≥ v` holds for
  `∫ v`, if `v` is upper semicontinuous. The Lipschitz envelopes `lipEnv` decrease to `v`.
* `setIntegral_eq_zero_of_continuous`: if `∫ g(s) u = 0` for continuous `g`, then `u` integrates to
  zero over every event `s ∈ B`. Two weighted laws of `s` (`weightedLaw`) agree.
* `eqOn_support_of_ae_eq`, `mem_support_map`, `exists_mem_support_map`: supports, and supports of image
  measures.
-/

open MeasureTheory Set Filter Topology BoundedContinuousFunction CompactlySupported

namespace MeanPersuasion

/-! ### Positive functionals are measures -/

/-- **Riesz–Markov–Kakutani on a compact space**: a positive functional on `C(X, ℝ)` is
integration against a finite measure. -/
lemma exists_measure_of_pos {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (Λ : C(X, ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ h, 0 ≤ h → 0 ≤ Λ h) :
    ∃ π : Measure X, IsFiniteMeasure π ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂π = Λ f := by
  let Λc : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun g := Λ ⟨g, g.continuous⟩
      map_add' g g' := by rw [← map_add]; rfl
      map_smul' k g := by rw [RingHom.id_apply, ← map_smul]; rfl
      monotone' g g' hgg' := by
        have := hpos (⟨g', g'.continuous⟩ - ⟨g, g.continuous⟩)
          (ContinuousMap.le_def.2 fun x => by simpa using hgg' x)
        rw [map_sub] at this; linarith }
  exact ⟨RealRMK.rieszMeasure Λc, inferInstance, fun f =>
    RealRMK.integral_rieszMeasure Λc ⟨f, HasCompactSupport.of_compactSpace _⟩⟩

/-- A finite measure of total integral one is a probability measure. -/
lemma isProbabilityMeasure_of_integral_one {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsFiniteMeasure π] (h : ∫ _, (1 : ℝ) ∂π = 1) : IsProbabilityMeasure π := by
  rw [integral_const, smul_eq_mul, mul_one] at h
  exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top _ univ), ← measureReal_def, h,
    ENNReal.ofReal_one]⟩

/-! ### Upper semicontinuous functions and their Lipschitz envelopes -/

section envelope

variable {X : Type*} [MetricSpace X] {v : X → ℝ} {B : ℝ}

/-- The `n`-Lipschitz upper **envelope** `x ↦ sup_y (v y - n d(x, y))`. -/
noncomputable def lipEnv (v : X → ℝ) (n : ℕ) (x : X) : ℝ := ⨆ y, (v y - n * dist x y)

variable (hB : ∀ x, v x ≤ B) (n : ℕ)
include hB

lemma sub_dist_le (x y : X) : v y - n * dist x y ≤ B := by
  linarith [hB y, mul_nonneg n.cast_nonneg (dist_nonneg (x := x) (y := y)) (α := ℝ)]

lemma lipEnv_bdd (x : X) : BddAbove (range fun y => v y - n * dist x y) :=
  ⟨B, by rintro _ ⟨y, rfl⟩; exact sub_dist_le hB n x y⟩

lemma le_lipEnv (x : X) : v x ≤ lipEnv v n x := le_ciSup_of_le (lipEnv_bdd hB n x) x (by simp)

lemma lipEnv_le (x : X) : lipEnv v n x ≤ B :=
  have : Nonempty X := ⟨x⟩
  ciSup_le (sub_dist_le hB n x)

lemma continuous_lipEnv : Continuous (lipEnv v n) :=
  (LipschitzWith.of_le_add_mul' (n : ℝ) fun x x' => have : Nonempty X := ⟨x⟩
    ciSup_le fun y => by
      have h1 : _ ≤ lipEnv v n x' := le_ciSup (lipEnv_bdd hB n x') y
      have h2 := mul_le_mul_of_nonneg_left (dist_triangle_left x' y x)
        (Nat.cast_nonneg (α := ℝ) n)
      change _ ≤ lipEnv v n x' + _
      linarith).continuous

/-- **The envelopes decrease to an upper semicontinuous `v`**: near `x` semicontinuity bounds `v`,
and far from `x` the penalty wins. -/
lemma tendsto_lipEnv (hv : UpperSemicontinuous v) (x : X) :
    Tendsto (fun n => lipEnv v n x) atTop (𝓝 (v x)) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (le_lipEnv hB n x),
    fun a ha => ?_⟩
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 (hv x ((v x + a) / 2) (by linarith))
  filter_upwards [eventually_ge_atTop ⌈(B - v x) / δ⌉₊] with n hn
  have hnδ := (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
  have : Nonempty X := ⟨x⟩
  refine lt_of_le_of_lt (ciSup_le fun y => ?_) (show (v x + a) / 2 < a by linarith)
  rcases lt_or_ge (dist y x) δ with h | h
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dist_nonneg (x := x) (y := y))
    linarith [hnear h]
  · rw [dist_comm] at h
    linarith [hB y, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

end envelope

/-- **Upper semicontinuous functions are tested by continuous majorants**: on a compact metric
space, if `D ≤ ∫ W dν` for every continuous `W ≥ v`, then `D ≤ ∫ v dν`. Test the envelopes. -/
lemma le_integral_of_forall_continuous {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν] {v : X → ℝ}
    (hv : UpperSemicontinuous v) {B : ℝ} (hB : ∀ x, |v x| ≤ B) {D : ℝ}
    (h : ∀ W : C(X, ℝ), (∀ x, v x ≤ W x) → D ≤ ∫ x, W x ∂ν) : D ≤ ∫ x, v x ∂ν := by
  have hB' : ∀ x, v x ≤ B := fun x => (abs_le.1 (hB x)).2
  have hc := continuous_lipEnv hB'
  exact ge_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hc n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => abs_le.2
      ⟨(abs_le.1 (hB x)).1.trans (le_lipEnv hB' n x), lipEnv_le hB' n x⟩)
    (ae_of_all _ (tendsto_lipEnv hB' hv))) fun n => h ⟨_, hc n⟩ (le_lipEnv hB' n)

/-! ### Weighted laws -/

section weighted

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X] {π : Measure Z} {s : Z → X}
  {w : Z → ℝ}

/-- The law of `s` weighted by `w ≥ 0`. -/
noncomputable def weightedLaw (π : Measure Z) (s : Z → X) (w : Z → ℝ) : Measure X :=
  (π.withDensity fun z => ENNReal.ofReal (w z)).map s

lemma isFiniteMeasure_weightedLaw (hw : Integrable w π) : IsFiniteMeasure (weightedLaw π s w) :=
  have := isFiniteMeasure_withDensity_ofReal hw.2
  inferInstanceAs (IsFiniteMeasure (Measure.map _ _))

lemma integral_weightedLaw (hs : Measurable s) (hw : Measurable w) (h0 : 0 ≤ᵐ[π] w)
    {g : X → ℝ} (hg : Measurable g) :
    ∫ x, g x ∂weightedLaw π s w = ∫ z, w z * g (s z) ∂π := by
  rw [weightedLaw, integral_map hs.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (h0.mono fun z hz => by simp [ENNReal.toReal_ofReal hz])

lemma weightedLaw_apply (hs : Measurable s) (hw : Measurable w) (h0 : 0 ≤ᵐ[π] w) {B : Set X}
    (hB : MeasurableSet B) : (weightedLaw π s w B).toReal = ∫ z in s ⁻¹' B, w z ∂π := by
  rw [weightedLaw, Measure.map_apply hs hB, withDensity_apply _ (hs hB),
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h0) hw.aestronglyMeasurable]

/-- A function bounded by `C` becomes nonnegative after adding `C`. -/
lemma add_nonneg_of_abs_le {u : Z → ℝ} {C : ℝ} (hC : ∀ᵐ z ∂π, |u z| ≤ C) :
    0 ≤ᵐ[π] fun z => u z + C := hC.mono fun z hz => by
  simpa using by linarith [(abs_le.1 hz).1]

/-- **Equal continuous tests, equal weighted laws**: if a bounded `u` has `∫ g(s) u = 0` for every
bounded continuous `g`, then the laws of `s` weighted by `u + C` and by `C` agree. -/
lemma weightedLaw_add_eq [TopologicalSpace X] [HasOuterApproxClosed X] [BorelSpace X]
    [IsFiniteMeasure π] {u : Z → ℝ} (hu : Measurable u) {C : ℝ} (hC : ∀ᵐ z ∂π, |u z| ≤ C)
    (hs : Measurable s) (h : ∀ g : X →ᵇ ℝ, ∫ z, g (s z) * u z ∂π = 0) :
    weightedLaw π s (fun z => u z + C) = weightedLaw π s fun _ => C := by
  have hui : Integrable u π := (integrable_const C).mono' hu.aestronglyMeasurable hC
  have := isFiniteMeasure_weightedLaw (s := s) (hui.add (integrable_const C))
  have := isFiniteMeasure_weightedLaw (s := s) (integrable_const C : Integrable (fun _ => C) π)
  have hgi : ∀ (g : X →ᵇ ℝ) (w : Z → ℝ), Integrable w π → Integrable (fun z => w z * g (s z)) π :=
    fun g w hw => hw.mul_bdd (c := ‖g‖)
      (g.continuous.measurable.comp hs).aestronglyMeasurable
      (ae_of_all _ fun z => g.norm_coe_le_norm _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_weightedLaw hs (hu.add_const C) (add_nonneg_of_abs_le hC) g.continuous.measurable,
    integral_weightedLaw hs measurable_const (hC.mono fun z hz => (abs_nonneg _).trans hz)
      g.continuous.measurable]
  simp_rw [add_mul]
  rw [integral_add (hgi g _ hui) (hgi g _ (integrable_const C)), add_eq_right]
  simpa only [mul_comm] using h g

/-- **Continuous weights suffice**: if a bounded `u` has `∫ g(s) u = 0` for every bounded
continuous `g`, then `u` integrates to zero over every event `s ∈ B`. -/
lemma setIntegral_eq_zero_of_continuous [TopologicalSpace X] [HasOuterApproxClosed X]
    [BorelSpace X] [IsFiniteMeasure π] {u : Z → ℝ} (hu : Measurable u) {C : ℝ}
    (hC : ∀ᵐ z ∂π, |u z| ≤ C) (hs : Measurable s)
    (h : ∀ g : X →ᵇ ℝ, ∫ z, g (s z) * u z ∂π = 0) {B : Set X} (hB : MeasurableSet B) :
    ∫ z in s ⁻¹' B, u z ∂π = 0 := by
  have hui : Integrable u π := (integrable_const C).mono' hu.aestronglyMeasurable hC
  -- evaluate both weighted laws on `B`
  have hBeq := congrArg (fun m : Measure X => (m B).toReal) (weightedLaw_add_eq hu hC hs h)
  simp only [weightedLaw_apply hs (hu.add_const C) (add_nonneg_of_abs_le hC) hB,
    weightedLaw_apply hs measurable_const (hC.mono fun z hz => (abs_nonneg _).trans hz) hB] at hBeq
  rw [integral_add hui.integrableOn (integrable_const C)] at hBeq
  linarith

end weighted

/-! ### Supports -/

section support

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {f : X → Y}

/-- Continuous functions that agree almost everywhere agree on the support. -/
lemma eqOn_support_of_ae_eq {F G : X → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : F =ᵐ[μ] G) : EqOn F G μ.support := fun x hx => by
  by_contra hne
  exact ((Measure.mem_support_iff_forall x).1 hx _
    ((isOpen_ne_fun hF hG).mem_nhds hne)).ne' (ae_iff.1 h)

omit [BorelSpace Y] in
/-- A continuous map sends the support into the support of the image measure. -/
lemma mem_support_map (hf : Continuous f) (hfm : Measurable f) {x : X} (hx : x ∈ μ.support) :
    f x ∈ (μ.map f).support := by
  rw [Measure.mem_support_iff_forall] at *
  exact fun U hU => (hx _ (hf.continuousAt.preimage_mem_nhds hU)).trans_le
    (Measure.le_map_apply hfm.aemeasurable U)

/-- **Every point in the support of an image measure is the image of a point in the support**, if
the support is compact: its image is then closed, and has full measure. -/
lemma exists_mem_support_map [T2Space Y] [HereditarilyLindelofSpace X] (hf : Continuous f)
    (hfm : Measurable f) (hK : IsCompact μ.support) {y : Y} (hy : y ∈ (μ.map f).support) :
    ∃ x ∈ μ.support, f x = y := by
  have hcl := (hK.image hf).isClosed
  refine Measure.support_subset_of_isClosed hcl ?_ hy
  rw [mem_ae_iff, Measure.map_apply hfm hcl.isOpen_compl.measurableSet]
  exact measure_mono_null (fun x hx hxs => hx ⟨x, hxs, rfl⟩) Measure.measure_compl_support

end support

end MeanPersuasion
