/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import MechDesign.MomentSignals
import MechDesign.MeanDuality
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Dworczak–Kolotilin (2024), Theorem 2 and Corollary 1, in any dimension

For moment persuasion with a payoff `v` that is bounded and upper semicontinuous on `X`:

* **Theorem 2** (`exists_optimal_signal`): an optimal signal exists, and its value is the least
  cost of a state price (`stateValue`).
* **Corollary 1** (`complementary_slackness`): a signal and a state price are both optimal iff
  the price exactly covers `v` at almost every posterior.

**Proof.** Let `D` be the dual value. Bound a test function on `Ω × X` by
`F(θ, m) ≤ f(θ) + h(m)(θ - m) - t v(m)` with `t ≥ 0`, and let its *price* be the least
`∫ f dμ₀ - t D` over such bounds (`testPrice`). The price is sublinear, so by Hahn–Banach some
linear functional lies below it. Such a functional is positive, has marginal `μ₀`, kills
`h(m)(θ - m)`, and is worth at least `D` on every continuous majorant of `v`. By
Riesz–Markov–Kakutani it is a signal, and it is worth at least `D` on `v` itself.

The price is finite because of one fact (`exists_isStatePrice_le`): if
`v(m) ≤ f(θ) + h(m)(θ - m)` for all `θ, m`, then some state price lies below `f`, namely the
supremum of the lines `v(m) - h(m)(θ - m)`. DK instead apply Fenchel–Moreau to Lipschitz `V` and
approximate. This route also needs no separate use of Strassen's theorem.
-/

open MeasureTheory Set ProbabilityTheory Filter Topology BoundedContinuousFunction

/-! ### Two facts about measures -/

/-- **Upper semicontinuous functions are tested by continuous majorants**: on a compact metric
space, if `D ≤ ∫ W dν` for every continuous `W ≥ v`, then `D ≤ ∫ v dν`. Test the Lipschitz
envelopes `x ↦ sup_y (v y - n d(x, y))`, which decrease to `v`. -/
lemma le_integral_of_forall_continuous {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν] {v : X → ℝ}
    (hv : UpperSemicontinuous v) {B : ℝ} (hB : ∀ x, |v x| ≤ B) {D : ℝ}
    (h : ∀ W : C(X, ℝ), (∀ x, v x ≤ W x) → D ≤ ∫ x, W x ∂ν) : D ≤ ∫ x, v x ∂ν := by
  set W : ℕ → X → ℝ := fun n x => ⨆ y, (v y - n * dist x y)
  have hpen : ∀ (n : ℕ) (x y : X), 0 ≤ (n : ℝ) * dist x y := fun n x y =>
    mul_nonneg n.cast_nonneg dist_nonneg
  have hbdd : ∀ (n : ℕ) x, BddAbove (range fun y => v y - n * dist x y) := fun n x => ⟨B, by
    rintro _ ⟨y, rfl⟩
    nlinarith [(abs_le.1 (hB y)).2, hpen n x y]⟩
  have hge : ∀ n x, v x ≤ W n x := fun n x => le_ciSup_of_le (hbdd n x) x (by simp)
  have hle : ∀ n x, W n x ≤ B := fun n x => have : Nonempty X := ⟨x⟩
    ciSup_le fun y => by
      nlinarith [(abs_le.1 (hB y)).2, hpen n x y]
  have hWc : ∀ n, Continuous (W n) := fun n =>
    (LipschitzWith.of_le_add_mul' (n : ℝ) fun x x' => have : Nonempty X := ⟨x⟩
      ciSup_le fun y => by
        have h1 := le_ciSup (hbdd n x') y
        nlinarith [mul_le_mul_of_nonneg_left (dist_triangle_left x' y x)
          (Nat.cast_nonneg (α := ℝ) n)]
      ).continuous
  -- near `x` upper semicontinuity bounds `v`; far from `x` the penalty wins
  have hlim : ∀ x, Tendsto (fun n => W n x) atTop (𝓝 (v x)) := fun x => by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (hge n x), fun a ha => ?_⟩
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 (hv x ((v x + a) / 2) (by linarith))
    filter_upwards [eventually_ge_atTop ⌈(B - v x) / δ⌉₊] with n hn
    have hnδ := (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
    have : Nonempty X := ⟨x⟩
    refine lt_of_le_of_lt (ciSup_le fun y => ?_) (show (v x + a) / 2 < a by linarith)
    rcases lt_or_ge (dist y x) δ with h | h
    · nlinarith [hnear h, hpen n x y]
    · rw [dist_comm] at h
      nlinarith [(abs_le.1 (hB y)).2, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
  exact ge_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (hWc n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => abs_le.2 ⟨(abs_le.1 (hB x)).1.trans (hge n x), hle n x⟩)
    (ae_of_all _ hlim)) fun n => h ⟨W n, hWc n⟩ (hge n)

section weighted

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X] {π : Measure Z} {s : Z → X}
  {w : Z → ℝ}

/-- The law of `s` weighted by `w ≥ 0`. -/
noncomputable def weightedLaw (π : Measure Z) (s : Z → X) (w : Z → ℝ) : Measure X :=
  (π.withDensity fun z => ENNReal.ofReal (w z)).map s

lemma isFiniteMeasure_weightedLaw (hw : Integrable w π) : IsFiniteMeasure (weightedLaw π s w) :=
  have := isFiniteMeasure_withDensity_ofReal hw.2
  inferInstanceAs (IsFiniteMeasure (Measure.map _ _))

lemma integral_weightedLaw [TopologicalSpace X] [BorelSpace X] (hs : Measurable s)
    (hw : Measurable w) (h0 : 0 ≤ᵐ[π] w) (g : X →ᵇ ℝ) :
    ∫ x, g x ∂weightedLaw π s w = ∫ z, w z * g (s z) ∂π := by
  rw [weightedLaw, integral_map hs.aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (h0.mono fun z hz => by simp [ENNReal.toReal_ofReal hz])

lemma weightedLaw_apply (hs : Measurable s) (hw : Measurable w) (h0 : 0 ≤ᵐ[π] w) {B : Set X}
    (hB : MeasurableSet B) : (weightedLaw π s w B).toReal = ∫ z in s ⁻¹' B, w z ∂π := by
  rw [weightedLaw, Measure.map_apply hs hB, withDensity_apply _ (hs hB),
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h0) hw.aestronglyMeasurable]

/-- **Continuous weights suffice**: if a bounded `u` has `∫ g(s) u = 0` for every bounded
continuous `g`, then `u` integrates to zero over every event `s ∈ B`. The laws of `s` weighted by
`u + C` and by `C` agree on continuous functions, hence as measures. -/
lemma setIntegral_eq_zero_of_continuous [TopologicalSpace X] [HasOuterApproxClosed X]
    [BorelSpace X] [IsFiniteMeasure π] {u : Z → ℝ} (hu : Measurable u) {C : ℝ}
    (hC : ∀ᵐ z ∂π, |u z| ≤ C) (hs : Measurable s)
    (h : ∀ g : X →ᵇ ℝ, ∫ z, g (s z) * u z ∂π = 0) {B : Set X} (hB : MeasurableSet B) :
    ∫ z in s ⁻¹' B, u z ∂π = 0 := by
  have hui : Integrable u π := (integrable_const C).mono' hu.aestronglyMeasurable hC
  have hw0 : 0 ≤ᵐ[π] fun z => u z + C := hC.mono fun z hz => by
    simpa using by linarith [(abs_le.1 hz).1]
  have hC0 : 0 ≤ᵐ[π] fun _ => C := hC.mono fun z hz => (abs_nonneg _).trans hz
  have := isFiniteMeasure_weightedLaw (s := s) (hui.add (integrable_const C))
  have := isFiniteMeasure_weightedLaw (s := s) (integrable_const C : Integrable (fun _ => C) π)
  have hgi : ∀ (g : X →ᵇ ℝ) (w : Z → ℝ), Integrable w π → Integrable (fun z => w z * g (s z)) π :=
    fun g w hw => hw.mul_bdd (c := ‖g‖)
      (g.continuous.measurable.comp hs).aestronglyMeasurable
      (ae_of_all _ fun z => g.norm_coe_le_norm _)
  have heq : weightedLaw π s (fun z => u z + C) = weightedLaw π s fun _ => C :=
    ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => by
      rw [integral_weightedLaw hs (hu.add_const C) hw0,
        integral_weightedLaw hs measurable_const hC0]
      simp_rw [add_mul]
      rw [integral_add (hgi g _ hui) (hgi g _ (integrable_const C)), add_eq_right]
      simpa only [mul_comm] using h g
  -- evaluate both laws on `B`
  have hBeq := congrArg (fun m : Measure X => (m B).toReal) heq
  simp only [weightedLaw_apply hs (hu.add_const C) hw0 hB,
    weightedLaw_apply hs measurable_const hC0 hB] at hBeq
  rw [integral_add hui.integrableOn (integrable_const C)] at hBeq
  linarith

end weighted

namespace MomentPersuasion

set_option linter.unusedSectionVars false

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Setting E} {v : E → ℝ}

/-! ### Suprema of lines -/

/-- **The supremum of lines** through the points `(x, v x)`, `x ∈ X`, with slopes `q x`. -/
noncomputable def lineSup (M : Setting E) (v : E → ℝ) (q : M.X → StrongDual ℝ E) (y : E) : ℝ :=
  ⨆ x : M.X, (v x + q x (y - x))

section lineSup

variable {q : M.X → StrongDual ℝ E} {L : ℝ} (hv : IsPayoff M.X v) (hq : ∀ x, ‖q x‖ ≤ L)
include hq

omit hv in
lemma abs_line_le (x : M.X) (y : E) : |q x y| ≤ L * ‖y‖ :=
  (q x).le_of_opNorm_le (hq x) y

include hv

lemma lineSup_bdd (y : E) : BddAbove (range fun x : M.X => v x + q x (y - x)) := by
  obtain ⟨B, hB⟩ := hv.bdd
  obtain ⟨C, hC⟩ := M.isCompact_X.isBounded.exists_norm_le
  refine ⟨B + L * (‖y‖ + C), ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 := (le_abs_self _).trans (abs_line_le hq x (y - x))
  have h2 := mul_le_mul_of_nonneg_left ((norm_sub_le y x).trans
    (add_le_add_right (hC x x.2) ‖y‖)) ((norm_nonneg _).trans (hq x))
  simp only
  linarith [(le_abs_self _).trans (hB x x.2)]

lemma line_le_lineSup (x : M.X) (y : E) : v x + q x (y - x) ≤ lineSup M v q y :=
  le_ciSup (lineSup_bdd hv hq y) x

lemma le_lineSup {x : E} (hx : x ∈ M.X) : v x ≤ lineSup M v q x := by
  simpa using line_le_lineSup hv hq ⟨x, hx⟩ x

lemma lipschitzWith_lineSup (hne : M.X.Nonempty) :
    LipschitzWith (Real.toNNReal L) (lineSup M v q) :=
  have := hne.to_subtype
  LipschitzWith.of_le_add_mul' L fun y y' => ciSup_le fun x => by
    have h1 := line_le_lineSup hv hq x y'
    have h2 := (le_abs_self _).trans (abs_line_le hq x (y - y'))
    rw [← sub_add_sub_cancel y y' (x : E), map_add, dist_eq_norm]
    linarith

lemma convexOn_lineSup (hne : M.X.Nonempty) : ConvexOn ℝ univ (lineSup M v q) :=
  have := hne.to_subtype
  ⟨convex_univ, fun y _ y' _ a b ha hb hab => ciSup_le fun x => by
    have hy := line_le_lineSup hv hq x y
    have hy' := line_le_lineSup hv hq x y'
    have hx : a • y + b • y' - x = a • (y - x) + b • (y' - x) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [hx, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    calc v x + (a * q x (y - x) + b * q x (y' - x))
        = a * (v x + q x (y - x)) + b * (v x + q x (y' - x)) := by
          linear_combination -(v x) * hab
      _ ≤ _ := by gcongr⟩

variable [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]

/-- **A supremum of lines through `v` is a state price.** -/
lemma isStatePrice_lineSup (hne : M.X.Nonempty) : IsStatePrice M v (lineSup M v q) :=
  have hL := lipschitzWith_lineSup hv hq hne
  isStatePrice_of_convexOn ((convexOn_lineSup hv hq hne).subset (subset_univ _) M.convex_X)
    hL.continuous.measurable hL.continuous.continuousOn hL.lipschitzOnWith
    fun _ hx => le_lineSup hv hq hx

end lineSup

/-! ### The dual value -/

/-- The **dual value** of DK's (D): the least cost of a state price. -/
noncomputable def stateValue (M : Setting E) (v : E → ℝ) (μ : Measure E) : ℝ :=
  ⨅ p : {p // IsStatePrice M v p}, ∫ θ, p.1 θ ∂μ

variable [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {μ : Measure E}

lemma Setting.nonempty_X (hμ : IsBelief M.Ω μ) : M.X.Nonempty := ⟨_, M.mean_mem hμ⟩

lemma nonempty_statePrice (hμ : IsBelief M.Ω μ) (hv : IsPayoff M.X v) :
    Nonempty {p // IsStatePrice M v p} :=
  ⟨⟨_, isStatePrice_lineSup (q := 0) hv (L := 0) (by simp) (Setting.nonempty_X hμ)⟩⟩

/-- Every state price costs at least the dual value. -/
lemma stateValue_le (hμ : IsBelief M.Ω μ) (hv : IsPayoff M.X v) {p : E → ℝ}
    (hp : IsStatePrice M v p) : stateValue M v μ ≤ ∫ θ, p θ ∂μ :=
  ciInf_le ⟨(silent hμ).value v, by
    rintro _ ⟨q, rfl⟩
    exact (Signal.value_le hv q.2).trans_eq (by rw [silent_prior hμ])⟩
    (⟨p, hp⟩ : {p // IsStatePrice M v p})

/-- No signal is worth more than the dual value. -/
lemma Signal.value_le_stateValue (hv : IsPayoff M.X v) (S : Signal M) :
    S.value v ≤ stateValue M v S.prior :=
  have := nonempty_statePrice S.isBelief_prior hv
  le_ciInf fun p => Signal.value_le hv p.2

/-! ### The price of a test function -/

/-- The prior as a measure on the compact space `Ω`. -/
noncomputable def onStates (M : Setting E) (μ : Measure E) : Measure M.Ω := μ.comap (↑)

lemma integral_onStates (hμ : IsBelief M.Ω μ) (f : E → ℝ) :
    ∫ θ, f θ ∂onStates M μ = ∫ θ, f θ ∂μ := by
  rw [onStates, integral_subtype_comap M.isCompact_Ω.measurableSet,
    Measure.restrict_eq_self_of_ae_mem hμ.mem]

lemma isProbabilityMeasure_onStates (hμ : IsBelief M.Ω μ) :
    IsProbabilityMeasure (onStates M μ) := by
  have := hμ.isProb
  refine ⟨?_⟩
  rw [onStates, (MeasurableEmbedding.subtype_coe M.isCompact_Ω.measurableSet).comap_apply,
    image_univ, Subtype.range_coe]
  exact prob_compl_eq_zero_iff M.isCompact_Ω.measurableSet |>.1 hμ.mem

lemma integrable_onStates (hμ : IsBelief M.Ω μ) (f : C(M.Ω, ℝ)) :
    Integrable f (onStates M μ) := by
  have := isProbabilityMeasure_onStates hμ
  have := isCompact_iff_compactSpace.1 M.isCompact_Ω
  exact f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma map_onStates (hμ : IsBelief M.Ω μ) : (onStates M μ).map (↑) = μ := by
  rw [onStates, (MeasurableEmbedding.subtype_coe M.isCompact_Ω.measurableSet).map_comap,
    Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hμ.mem]

/-- **A state price below a multiplier**: if `v(m) ≤ f(θ) + h(m)(θ - m)` for all states and
moments, then some state price lies below `f`: the supremum of the lines `v(m) - h(m)(θ - m)`. -/
lemma exists_isStatePrice_le (hne : M.X.Nonempty) (hv : IsPayoff M.X v) {f : M.Ω → ℝ}
    (h : C(M.X, StrongDual ℝ E)) (hle : ∀ (θ : M.Ω) (m : M.X), v m ≤ f θ + h m (θ - m)) :
    ∃ p, IsStatePrice M v p ∧ ∀ θ : M.Ω, p θ ≤ f θ := by
  have := isCompact_iff_compactSpace.1 M.isCompact_X
  have := hne.to_subtype
  exact ⟨_, isStatePrice_lineSup (q := -h) hv
    (fun x => (norm_neg (h x)).trans_le (h.norm_coe_le_norm x)) hne,
    fun θ => ciSup_le fun m => by
      change v m + -(h m (θ - m)) ≤ f θ
      linarith [hle θ m]⟩

/-- **The scaled dual bound**: `t v(m) ≤ f(θ) + h(m)(θ - m)` with `t ≥ 0` gives `t D ≤ ∫ f dμ`. -/
lemma mul_stateValue_le (hμ : IsBelief M.Ω μ) (hv : IsPayoff M.X v) (f : C(M.Ω, ℝ))
    (h : C(M.X, StrongDual ℝ E)) {t : ℝ} (ht : 0 ≤ t)
    (hle : ∀ (θ : M.Ω) (m : M.X), t * v m ≤ f θ + h m (θ - m)) :
    t * stateValue M v μ ≤ ∫ θ, f θ ∂onStates M μ := by
  have := isProbabilityMeasure_onStates hμ
  have := isCompact_iff_compactSpace.1 M.isCompact_Ω
  rcases ht.eq_or_lt with rfl | ht
  · -- at `m = θ` the bound reads `0 ≤ f θ`
    rw [zero_mul]
    exact integral_nonneg fun θ => by simpa using hle θ ⟨θ, M.subset θ.2⟩
  · obtain ⟨p, hp, hpf⟩ := exists_isStatePrice_le (Setting.nonempty_X hμ) hv
      (f := fun θ => t⁻¹ * f θ) (t⁻¹ • h) fun θ m => by
        have := mul_le_mul_of_nonneg_left (hle θ m) (inv_nonneg.2 ht.le)
        rw [inv_mul_cancel_left₀ ht.ne', mul_add] at this
        simpa using this
    have h1 := stateValue_le hμ hv hp
    have h2 : ∫ θ, p θ ∂μ ≤ t⁻¹ * ∫ θ, f θ ∂onStates M μ := by
      rw [← integral_onStates hμ, ← integral_const_mul]
      obtain ⟨K, hK⟩ := hp.lipschitz
      exact integral_mono (integrable_onStates hμ ⟨_, hK.continuousOn.domRestrict⟩)
        ((integrable_onStates hμ f).const_mul _) hpf
    calc t * stateValue M v μ ≤ t * (t⁻¹ * ∫ θ, f θ ∂onStates M μ) := by gcongr; exact h1.trans h2
      _ = _ := mul_inv_cancel_left₀ ht.ne' _

/-- `F` is **bounded at cost `c`**: `F(θ, m) ≤ f(θ) + h(m)(θ - m) - t v(m)` for some `f`, `h` and
`t ≥ 0` with `c = ∫ f dμ - t D`. -/
def BoundedAt (M : Setting E) (v : E → ℝ) (μ : Measure E) (F : C(M.Ω × M.X, ℝ)) (c : ℝ) : Prop :=
  ∃ (f : C(M.Ω, ℝ)) (h : C(M.X, StrongDual ℝ E)) (t : ℝ), 0 ≤ t ∧
    (∀ (θ : M.Ω) (m : M.X), F (θ, m) ≤ f θ + h m (θ - m) - t * v m) ∧
      c = ∫ θ, f θ ∂onStates M μ - t * stateValue M v μ

/-- The **price of a test function**: the least cost at which it can be bounded. -/
noncomputable def testPrice (M : Setting E) (v : E → ℝ) (μ : Measure E) (F : C(M.Ω × M.X, ℝ)) :
    ℝ :=
  sInf {c | BoundedAt M v μ F c}

section testPrice

variable (hμ : IsBelief M.Ω μ) (hv : IsPayoff M.X v) {F G : C(M.Ω × M.X, ℝ)} {c c' : ℝ}
include hμ

lemma BoundedAt.add (hF : BoundedAt M v μ F c) (hG : BoundedAt M v μ G c') :
    BoundedAt M v μ (F + G) (c + c') := by
  obtain ⟨f, h, t, ht, hle, rfl⟩ := hF
  obtain ⟨f', h', t', ht', hle', rfl⟩ := hG
  have := isProbabilityMeasure_onStates hμ
  have := isCompact_iff_compactSpace.1 M.isCompact_Ω
  refine ⟨f + f', h + h', t + t', add_nonneg ht ht', fun θ m => ?_, ?_⟩
  · have := add_le_add (hle θ m) (hle' θ m)
    simp only [ContinuousMap.add_apply, _root_.add_apply]; linarith
  · simp only [ContinuousMap.add_apply]
    rw [integral_add (integrable_onStates hμ f) (integrable_onStates hμ f')]
    ring

omit hμ in
lemma BoundedAt.smul {k : ℝ} (hk : 0 ≤ k) (hF : BoundedAt M v μ F c) :
    BoundedAt M v μ (k • F) (k * c) := by
  obtain ⟨f, h, t, ht, hle, rfl⟩ := hF
  refine ⟨k • f, k • h, k * t, mul_nonneg hk ht, fun θ m => ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hle θ m) hk
    simp only [ContinuousMap.smul_apply, _root_.smul_apply, smul_eq_mul]
    linarith
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]; ring

include hv

/-- **Prices are bounded below**: `F` cannot be bounded more cheaply than `-‖F‖`. -/
lemma neg_norm_le [CompactSpace (M.Ω × M.X)] (hF : BoundedAt M v μ F c) : -‖F‖ ≤ c := by
  obtain ⟨f, h, t, ht, hle, rfl⟩ := hF
  have := isProbabilityMeasure_onStates hμ
  have := isCompact_iff_compactSpace.1 M.isCompact_Ω
  have := mul_stateValue_le hμ hv (f + ContinuousMap.const _ ‖F‖) h ht fun θ m => by
    have := (abs_le.1 (F.norm_coe_le_norm (θ, m))).1
    have := hle θ m
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]; linarith
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at this
  rw [integral_add (integrable_onStates hμ f) (integrable_const _)] at this
  simp at this; linarith

variable [CompactSpace (M.Ω × M.X)]

lemma testPrice_le (hF : BoundedAt M v μ F c) : testPrice M v μ F ≤ c :=
  csInf_le ⟨-‖F‖, fun _ hc => neg_norm_le hμ hv hc⟩ hF

omit hv in
/-- To bound a price from below, bound every cost. (Every `F` can be bounded, by `‖F‖`.) -/
lemma le_testPrice {a : ℝ} (h : ∀ c, BoundedAt M v μ F c → a ≤ c) : a ≤ testPrice M v μ F :=
  le_csInf ⟨_, ContinuousMap.const _ ‖F‖, 0, 0, le_rfl, fun θ m => by
    simpa using (abs_le.1 (F.norm_coe_le_norm (θ, m))).2, rfl⟩ h

lemma testPrice_add : testPrice M v μ (F + G) ≤ testPrice M v μ F + testPrice M v μ G := by
  rw [← sub_le_iff_le_add]
  refine le_testPrice hμ fun c hc => ?_
  rw [sub_le_comm]
  refine le_testPrice hμ fun c' hc' => ?_
  rw [sub_le_iff_le_add']
  exact testPrice_le hμ hv (hc.add hμ hc')

lemma testPrice_smul {k : ℝ} (hk : 0 < k) :
    testPrice M v μ (k • F) = k * testPrice M v μ F := by
  have hle : ∀ {k : ℝ}, 0 < k → ∀ F, testPrice M v μ (k • F) ≤ k * testPrice M v μ F :=
    fun {k} hk F => by
      rw [← div_le_iff₀' hk]
      exact le_testPrice hμ fun c hc => by
        rw [div_le_iff₀' hk]; exact testPrice_le hμ hv (hc.smul hk.le)
  refine le_antisymm (hle hk F) ?_
  have := hle (inv_pos.2 hk) (k • F)
  rwa [inv_smul_smul₀ hk.ne', inv_mul_eq_div, le_div_iff₀' hk] at this

/-- **The functional**: some linear functional prices every test function at most at the cost of
any bound on it. The price is sublinear, so this is Hahn–Banach. -/
theorem exists_functional : ∃ Λ : C(M.Ω × M.X, ℝ) →ₗ[ℝ] ℝ, ∀ F c, BoundedAt M v μ F c →
    Λ F ≤ c := by
  obtain ⟨Λ, -, hΛ⟩ := exists_extension_of_le_sublinear (E := C(M.Ω × M.X, ℝ)) ⟨⊥, 0⟩
    (testPrice M v μ) (fun k hk F => testPrice_smul hμ hv hk) (fun F G => testPrice_add hμ hv)
    (fun x => by
      have hx : (x : C(M.Ω × M.X, ℝ)) = 0 := (Submodule.mem_bot ℝ).1 x.2
      have : 0 ≤ testPrice M v μ 0 := le_testPrice hμ fun c hc => by
        simpa using neg_norm_le hμ hv hc
      simpa [hx] using this)
  exact ⟨Λ, fun F c hc => (hΛ F).trans (testPrice_le hμ hv hc)⟩

end testPrice

/-! ### The optimal signal -/

/-- **The law**: a measure on `Ω × X` with marginal `μ` in which the moment is the conditional
mean, worth at least the dual value on every continuous majorant of `v`. -/
theorem exists_law (hμ : IsBelief M.Ω μ) (hv : IsPayoff M.X v) :
    ∃ π : Measure (M.Ω × M.X), IsProbabilityMeasure π ∧
      (∀ f : C(M.Ω, ℝ), ∫ z, f z.1 ∂π = ∫ θ, f θ ∂onStates M μ) ∧
      (∀ h : C(M.X, StrongDual ℝ E), ∫ z, h z.2 (z.1 - z.2) ∂π = 0) ∧
      ∀ W : C(M.X, ℝ), (∀ m : M.X, v m ≤ W m) → stateValue M v μ ≤ ∫ z, W z.2 ∂π := by
  have := isCompact_iff_compactSpace.1 M.isCompact_Ω
  have := isCompact_iff_compactSpace.1 M.isCompact_X
  have := isProbabilityMeasure_onStates hμ
  obtain ⟨Λ, hΛ⟩ := exists_functional hμ hv
  have hneg : ∀ F c, BoundedAt M v μ (-F) (-c) → c ≤ Λ F := fun F c h => by
    have := hΛ _ _ h; rw [map_neg] at this; linarith
  -- `Λ` is positive, so it is a measure
  obtain ⟨π, _, hπ⟩ := MeanPersuasion.exists_measure_of_pos Λ fun F hF =>
    hneg F 0 ⟨0, 0, 0, le_rfl, fun θ m => by simpa using hF (θ, m), by simp⟩
  have hstate : ∀ f : C(M.Ω, ℝ), ∫ z, f z.1 ∂π = ∫ θ, f θ ∂onStates M μ := fun f => by
    refine (hπ (f.comp ⟨_, continuous_fst⟩)).trans (le_antisymm
      (hΛ _ _ ⟨f, 0, 0, le_rfl, fun θ m => by simp, by simp⟩)
      (hneg _ _ ⟨-f, 0, 0, le_rfl, fun θ m => by simp, by simp [integral_neg]⟩))
  refine ⟨π, MeanPersuasion.isProbabilityMeasure_of_integral_one ?_, hstate, fun h => ?_,
    fun W hW => ?_⟩
  · simpa using hstate 1
  · set F : C(M.Ω × M.X, ℝ) := ⟨fun z => h z.2 (z.1 - z.2), by fun_prop⟩
    exact (hπ F).trans (le_antisymm (hΛ _ _ ⟨0, h, 0, le_rfl, fun θ m => by simp [F], by simp⟩)
      (hneg _ _ ⟨0, -h, 0, le_rfl, fun θ m => by simp [F], by simp⟩))
  · exact (hneg _ _ ⟨0, 0, 1, zero_le_one, fun θ m => by simpa using hW m, by simp⟩).trans_eq
      (hπ (W.comp ⟨_, continuous_snd⟩)).symm

/-- **The martingale constraint passes from continuous to measurable tests**, one linear
functional at a time. -/
lemma setIntegral_sub_eq_zero {π : Measure (M.Ω × M.X)} [IsFiniteMeasure π]
    (h : ∀ h : C(M.X, StrongDual ℝ E), ∫ z, h z.2 (z.1 - z.2) ∂π = 0) {B : Set E}
    (hB : MeasurableSet B) : ∫ z in Prod.snd ⁻¹' (Subtype.val ⁻¹' B), ((z.1 : E) - z.2) ∂π = 0 := by
  have := isCompact_iff_compactSpace.1 M.isCompact_Ω
  have := isCompact_iff_compactSpace.1 M.isCompact_X
  have hcont : Continuous fun z : M.Ω × M.X => (z.1 : E) - z.2 := by fun_prop
  have hi : Integrable (fun z : M.Ω × M.X => (z.1 : E) - z.2) π :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ => ?_
  rw [← φ.integral_comp_comm hi.integrableOn]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (φ.continuous.comp hcont).continuousOn
  exact setIntegral_eq_zero_of_continuous (φ.continuous.comp hcont).measurable
    (ae_of_all _ fun z => hC z trivial) measurable_snd
    (fun g => h ⟨fun m => g m • φ, by fun_prop⟩) (measurable_subtype_coe hB)

/-- **The signal of a law** on `Ω × X` that satisfies the martingale constraint. -/
noncomputable def signalOf (π : Measure (M.Ω × M.X)) [IsProbabilityMeasure π]
    (h : ∀ h : C(M.X, StrongDual ℝ E), ∫ z, h z.2 (z.1 - z.2) ∂π = 0) : Signal M :=
  have hj : Measurable fun z : M.Ω × M.X => ((z.1 : E), (z.2 : E)) := by fun_prop
  { π := π.map fun z => (z.1, z.2)
    isProb := inferInstance
    state_mem := (ae_map_iff hj.aemeasurable (M.isCompact_Ω.measurableSet.preimage
      measurable_fst)).2 (ae_of_all _ fun z => z.1.2)
    mean_mem := (ae_map_iff hj.aemeasurable (M.isCompact_X.measurableSet.preimage
      measurable_snd)).2 (ae_of_all _ fun z => z.2.2)
    mean_eq := fun B hB => by
      rw [setIntegral_map (f := fun z : E × E => z.1 - z.2) (measurable_snd hB)
        (measurable_fst.sub measurable_snd).aestronglyMeasurable hj.aemeasurable]
      exact setIntegral_sub_eq_zero h hB }

section signalOf

variable {π : Measure (M.Ω × M.X)} [IsProbabilityMeasure π]
  (h : ∀ h : C(M.X, StrongDual ℝ E), ∫ z, h z.2 (z.1 - z.2) ∂π = 0)

lemma signalOf_prior : (signalOf π h).prior = (π.map Prod.fst).map (↑) := by
  rw [Measure.map_map measurable_subtype_coe measurable_fst]
  exact Measure.map_map measurable_fst (by fun_prop)

lemma signalOf_value (hv : Measurable v) : (signalOf π h).value v = ∫ m, v m ∂(π.map Prod.snd) := by
  have : (signalOf π h).meanLaw = (π.map Prod.snd).map (Subtype.val : M.X → E) := by
    rw [Measure.map_map measurable_subtype_coe measurable_snd]
    exact Measure.map_map measurable_snd (by fun_prop)
  rw [Signal.value, this, integral_map measurable_subtype_coe.aemeasurable hv.aestronglyMeasurable]

end signalOf

/-- **Theorem 2** of Dworczak–Kolotilin for moment persuasion in any dimension: for a payoff
bounded and upper semicontinuous on `X`, some signal is optimal, and its value is the least cost
of a state price. -/
theorem exists_optimal_signal (hμ : IsBelief M.Ω μ) (hv : IsPayoff M.X v)
    (hvu : UpperSemicontinuousOn v M.X) :
    ∃ S : Signal M, S.prior = μ ∧ (∀ S' : Signal M, S'.prior = μ → S'.value v ≤ S.value v) ∧
      S.value v = stateValue M v μ := by
  have := isCompact_iff_compactSpace.1 M.isCompact_X
  have := isProbabilityMeasure_onStates hμ
  obtain ⟨π, _, hstate, hmean, hval⟩ := exists_law hμ hv
  have hprior : (signalOf π hmean).prior = μ := by
    have h1 : π.map Prod.fst = onStates M μ := ext_of_forall_integral_eq_of_IsFiniteMeasure
      fun f => by
        rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
        exact hstate f
    rw [signalOf_prior, h1, map_onStates hμ]
  -- the signal is worth at least the dual value, by testing continuous majorants of `v`
  have hge : stateValue M v μ ≤ (signalOf π hmean).value v := by
    obtain ⟨B, hB⟩ := hv.bdd
    rw [signalOf_value hmean hv.measurable]
    refine le_integral_of_forall_continuous (v := fun m : M.X => v m)
      (upperSemicontinuousOn_iff_restrict.2 hvu) (fun m => hB m m.2) fun W hW => ?_
    rw [integral_map measurable_snd.aemeasurable W.continuous.aestronglyMeasurable]
    exact hval W hW
  have heq := le_antisymm (hprior ▸ Signal.value_le_stateValue hv _) hge
  exact ⟨_, hprior, fun S' hS' => heq ▸ hS' ▸ S'.value_le_stateValue hv, heq⟩

/-- **Corollary 1 (complementary slackness)** of Dworczak–Kolotilin for moment persuasion in any
dimension: a signal and a state price are both optimal iff the price exactly covers `v` at almost
every posterior. -/
theorem complementary_slackness (hv : IsPayoff M.X v) (hvu : UpperSemicontinuousOn v M.X)
    {S : Signal M} {p : E → ℝ} (hp : IsStatePrice M v p) :
    ((∀ S' : Signal M, S'.prior = S.prior → S'.value v ≤ S.value v) ∧
      ∀ q, IsStatePrice M v q → ∫ θ, p θ ∂S.prior ≤ ∫ θ, q θ ∂S.prior) ↔
    ∀ᵐ m ∂S.meanLaw, v m = ∫ θ, p θ ∂S.posterior m := by
  refine ⟨fun ⟨hS, hpopt⟩ => ?_, Signal.optimal_of_slack hv hp⟩
  -- both are optimal and there is no gap, so value equals cost
  obtain ⟨S₀, hS₀, -, hval⟩ := exists_optimal_signal S.isBelief_prior hv hvu
  have := nonempty_statePrice S.isBelief_prior hv
  have hcost : ∫ θ, p θ ∂S.prior ≤ stateValue M v S.prior := le_ciInf fun q => hpopt q.1 q.2
  exact (Signal.value_eq_iff hv hp).1
    (le_antisymm (Signal.value_le hv hp) (hcost.trans (hval ▸ hS S₀ hS₀)))

end MomentPersuasion
