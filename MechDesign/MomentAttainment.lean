/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import MechDesign.MomentDuality
import MechDesign.DualAttainment

/-!
# Dworczak–Kolotilin (2024), Theorem 3, in any dimension

For moment persuasion with a payoff bounded and upper semicontinuous on `X`, the following are
equivalent (`dual_attainment_tfae`):
* (i) the dual (D) has an optimal state price;
* (ii) the concave closure `V̂` (`concaveClosure`) is *superdifferentiable* at the prior;
* (iii) `V̂` has *bounded steepness* at the prior, `V̂(η) - V̂(μ₀) ≤ L ‖η - μ₀‖_KR`.

**Proof, following DK (Appendix A.5).** (i) ⇔ (ii) is their Lemma 6, by Theorem 2 at every prior.
(ii) ⇒ (iii) is immediate. (iii) ⇒ (ii) is Gale's theorem (`MeanPersuasion.gale`), applied to the
hypograph of `V̂`. DK work in `M(Ω)` with the Kantorovich–Rubinstein norm. We embed beliefs in the
bounded functions on the `1`-Lipschitz test functions vanishing at `0` (`embed`), and read the
price off the supporting hyperplane at point masses. No clamping is needed, because such a test
function is at most `‖ω‖` at `ω`.
-/

open MeasureTheory Set BoundedContinuousFunction

namespace MomentPersuasion

set_option linter.unusedSectionVars false

/-! ### Mixtures -/

section mixture

variable {α β G : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The **mixture** of two measures, with weights `a` and `1 - a`. -/
noncomputable def mixture (a : ℝ) (μ ν : Measure α) : Measure α :=
  ENNReal.ofReal a • μ + ENNReal.ofReal (1 - a) • ν

variable {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {μ ν : Measure α}

lemma map_mixture {f : α → β} (hf : Measurable f) :
    (mixture a μ ν).map f = mixture a (μ.map f) (ν.map f) := by
  rw [mixture, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, mixture]

lemma ae_mixture {p : α → Prop} (hμ : ∀ᵐ x ∂μ, p x) (hν : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ x ∂mixture a μ ν, p x :=
  ae_add_measure_iff.2 ⟨Measure.smul_absolutelyContinuous.ae_le hμ,
    Measure.smul_absolutelyContinuous.ae_le hν⟩

lemma restrict_mixture {s : Set α} : (mixture a μ ν).restrict s =
    mixture a (μ.restrict s) (ν.restrict s) := by
  rw [mixture, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul, mixture]

include ha

lemma isProbabilityMeasure_mixture [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (mixture a μ ν) := ⟨by
  simp only [mixture, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha.1 (by linarith [ha.2]), add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Expectations under a mixture are averages. -/
lemma integral_mixture {f : α → G} (hμ : Integrable f μ) (hν : Integrable f ν) :
    ∫ x, f x ∂mixture a μ ν = a • ∫ x, f x ∂μ + (1 - a) • ∫ x, f x ∂ν := by
  rw [mixture, integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    (hν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (by linarith [ha.2])]

lemma IsBelief.mixture {A : Set α} (hμ : IsBelief A μ) (hν : IsBelief A ν) :
    IsBelief A (mixture a μ ν) :=
  have := hμ.isProb
  have := hν.isProb
  ⟨isProbabilityMeasure_mixture ha, ae_mixture hμ.mem hν.mem⟩

end mixture

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {M : Setting E} {v : E → ℝ}

/-! ### Beliefs as points of a normed space -/

/-- A **test function** for the Kantorovich–Rubinstein distance: `1`-Lipschitz and `0` at `0`.
(Discrete topology.) -/
def TestFn (E : Type*) [NormedAddCommGroup E] : Type _ := {f : E → ℝ // LipschitzWith 1 f ∧ f 0 = 0}

instance : TopologicalSpace (TestFn E) := ⊥

instance : DiscreteTopology (TestFn E) := ⟨rfl⟩

instance : Nonempty (TestFn E) := ⟨⟨fun _ => 0, LipschitzWith.const' 0, rfl⟩⟩

lemma TestFn.abs_le (f : TestFn E) (x : E) : |f.1 x| ≤ ‖x‖ := by
  simpa [f.2.2, Real.dist_eq] using f.2.1.dist_le_mul x 0

/-- The **Kantorovich–Rubinstein distance** between two beliefs (DK, Section 2; for probability
measures the mass term vanishes; meaningful when both are beliefs on a compact set). -/
noncomputable def krDist (η μ : Measure E) : ℝ := ⨆ f : TestFn E, (∫ x, f.1 x ∂η - ∫ x, f.1 x ∂μ)

/-- The point mass at `ω`, as the bounded function `f ↦ f ω`. -/
noncomputable def delta (ω : E) : TestFn E →ᵇ ℝ :=
  mkOfDiscrete (fun f => f.1 ω) (2 * ‖ω‖) fun f g => by
    rw [Real.dist_eq]; linarith [abs_sub (f.1 ω) (g.1 ω), f.abs_le ω, g.abs_le ω]

@[simp] lemma delta_apply (ω : E) (f : TestFn E) : delta ω f = f.1 ω := rfl

lemma lipschitzWith_delta : LipschitzWith 1 (delta : E → TestFn E →ᵇ ℝ) :=
  LipschitzWith.of_dist_le_mul fun ω ω' => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    refine (norm_le dist_nonneg).2 fun f => ?_
    simpa [Real.dist_eq] using f.2.1.dist_le_mul ω ω'

/-- A continuous function is integrable against a belief. -/
lemma integrable_of_continuous {G : Type*} [NormedAddCommGroup G] {f : E → G} (hf : Continuous f)
    {η : Measure E} (hη : IsBelief M.Ω η) : Integrable f η :=
  have := hη.isProb
  let ⟨B, hB⟩ := M.isCompact_Ω.exists_bound_of_continuousOn hf.continuousOn
  (integrable_const B).mono' hf.aestronglyMeasurable (hη.mem.mono fun x hx => hB x hx)

/-- **The embedding** of a belief: `embed η = ∫ δ_ω dη(ω)`, i.e. `f ↦ ∫ f dη`. -/
noncomputable def embed (η : Measure E) : TestFn E →ᵇ ℝ := ∫ ω, delta ω ∂η

lemma embed_apply {η : Measure E} (hη : IsBelief M.Ω η) (f : TestFn E) :
    embed η f = ∫ x, f.1 x ∂η := by
  rw [embed, ← evalCLM_apply (𝕜 := ℝ), ← ContinuousLinearMap.integral_comp_comm _
    (integrable_of_continuous lipschitzWith_delta.continuous hη)]
  rfl

/-- A `K`-Lipschitz function, recentred at `0` and divided by `K > 0`, is a test function. -/
noncomputable def TestFn.ofLip {P : E → ℝ} {K : NNReal} (hP : LipschitzWith K P) (hK : 0 < K) :
    TestFn E :=
  ⟨fun x => (K : ℝ)⁻¹ * (P x - P 0), LipschitzWith.of_dist_le_mul fun x y => by
    have hK' : (0 : ℝ) < K := hK
    rw [Real.dist_eq, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.2 hK'),
      inv_mul_le_iff₀ hK', NNReal.coe_one, one_mul]
    exact hP.dist_le_mul x y, by simp⟩

section krDist

variable {η μ : Measure E} (hη : IsBelief M.Ω η) (hμ : IsBelief M.Ω μ)
include hη hμ

/-- A difference of expectations is bounded by the norm of the embedded difference. -/
lemma integral_sub_le_norm (f : TestFn E) :
    ∫ x, f.1 x ∂η - ∫ x, f.1 x ∂μ ≤ ‖embed η - embed μ‖ := by
  rw [← embed_apply hη, ← embed_apply hμ]
  exact (le_abs_self _).trans (by simpa using norm_coe_le_norm (embed η - embed μ) f)

lemma krDist_le : krDist η μ ≤ ‖embed η - embed μ‖ := ciSup_le (integral_sub_le_norm hη hμ)

lemma le_krDist (f : TestFn E) : ∫ x, f.1 x ∂η - ∫ x, f.1 x ∂μ ≤ krDist η μ :=
  le_ciSup ⟨_, by rintro _ ⟨g, rfl⟩; exact integral_sub_le_norm hη hμ g⟩ f

lemma krDist_nonneg : 0 ≤ krDist η μ := by
  simpa using le_krDist hη hμ ⟨fun _ => 0, LipschitzWith.const' 0, rfl⟩

/-- **A `K`-Lipschitz price moves by at most `K` times the distance**: recentred and divided by
`K`, it is a test function. -/
lemma integral_sub_le_mul_krDist {p : E → ℝ} {K : NNReal} (hK : LipschitzOnWith K p M.Ω) :
    ∫ x, p x ∂η - ∫ x, p x ∂μ ≤ K * krDist η μ := by
  have := hη.isProb
  have := hμ.isProb
  -- extend `p` off the states; expectations do not change
  obtain ⟨P, hP, hpP⟩ := hK.extend_real
  have hint : ∀ {ν : Measure E}, IsBelief M.Ω ν → ∫ x, p x ∂ν = ∫ x, P x ∂ν := fun hν =>
    integral_congr_ae (hν.mem.mono fun x hx => hpP hx)
  rw [hint hη, hint hμ]
  rcases eq_or_ne K 0 with rfl | hK0
  · -- a `0`-Lipschitz price is constant
    have hc : P = fun _ => P 0 := funext fun x => by simpa using hP.dist_le_mul x 0
    rw [hc]; simp
  have hKpos : (0 : ℝ) < K := by positivity
  let f := TestFn.ofLip hP hKpos
  have hf : ∀ {ν : Measure E}, IsBelief M.Ω ν →
      ∫ x, f.1 x ∂ν = (K : ℝ)⁻¹ * (∫ x, P x ∂ν - P 0) := fun hν => by
    have := hν.isProb
    simp only [f, TestFn.ofLip]
    rw [integral_const_mul, integral_sub (integrable_of_continuous hP.continuous hν)
      (integrable_const _)]
    simp
  have h := le_krDist hη hμ f
  rwa [hf hη, hf hμ, ← mul_sub, sub_sub_sub_cancel_right, inv_mul_le_iff₀ hKpos] at h

end krDist

/-! ### The concave closure -/

/-- **Mixing two signals**: with probability `a` run `S₁`, otherwise `S₂`. -/
noncomputable def Signal.mix (S₁ S₂ : Signal M) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : Signal M where
  π := mixture a S₁.π S₂.π
  isProb := isProbabilityMeasure_mixture ha
  state_mem := ae_mixture S₁.state_mem S₂.state_mem
  mean_mem := ae_mixture S₁.mean_mem S₂.mean_mem
  mean_eq B hB := by
    have hi : ∀ S : Signal M, Integrable (fun z : E × E => z.1 - z.2) S.π := fun S => by
      have := (integrable_map_measure (measurable_snd.sub measurable_fst).aestronglyMeasurable
        measurable_swap.aemeasurable).1 (S.disintegrate ▸ S.integrable_sub)
      exact this
    rw [restrict_mixture, integral_mixture ha (hi S₁).integrableOn (hi S₂).integrableOn,
      S₁.mean_eq B hB, S₂.mean_eq B hB, smul_zero, smul_zero, add_zero]

lemma Signal.mix_prior (S₁ S₂ : Signal M) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (S₁.mix S₂ ha).prior = mixture a S₁.prior S₂.prior := map_mixture measurable_fst

lemma Signal.mix_value (S₁ S₂ : Signal M) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hv : IsPayoff M.X v) :
    (S₁.mix S₂ ha).value v = a * S₁.value v + (1 - a) * S₂.value v := by
  rw [Signal.value, show (S₁.mix S₂ ha).meanLaw = mixture a S₁.meanLaw S₂.meanLaw from
    map_mixture measurable_snd]
  exact integral_mixture ha (hv.integrable S₁.isBelief_meanLaw)
    (hv.integrable S₂.isBelief_meanLaw)

/-- The **concave closure** `V̂(η)` of DK: the value of persuasion at the prior `η`.
(Meaningful when `η` is a belief on `Ω`.) -/
noncomputable def concaveClosure (M : Setting E) (v : E → ℝ) (η : Measure E) : ℝ :=
  ⨆ S : {S : Signal M // S.prior = η}, S.1.value v

section closure

variable {η : Measure E} (hη : IsBelief M.Ω η) (hv : IsPayoff M.X v)
  (hvu : UpperSemicontinuousOn v M.X)
include hη hv hvu

/-- The concave closure is attained, and equals the dual value (Theorem 2). -/
lemma concaveClosure_spec : ∃ S : Signal M, S.prior = η ∧ S.value v = concaveClosure M v η ∧
    (∀ S' : Signal M, S'.prior = η → S'.value v ≤ concaveClosure M v η) ∧
    concaveClosure M v η = stateValue M v η := by
  obtain ⟨S, hS, hopt, hval⟩ := exists_optimal_signal hη hv hvu
  have : Nonempty {S : Signal M // S.prior = η} := ⟨⟨S, hS⟩⟩
  have hc : concaveClosure M v η = S.value v :=
    le_antisymm (ciSup_le fun S' => hopt S'.1 (S'.2.trans hS.symm))
      (le_ciSup (f := fun S' : {S : Signal M // S.prior = η} => S'.1.value v)
        ⟨S.value v, by rintro _ ⟨S', rfl⟩; exact hopt S'.1 (S'.2.trans hS.symm)⟩
        ⟨S, hS⟩)
  exact ⟨S, hS, hc.symm, fun S' hS' => hc ▸ hopt S' (hS'.trans hS.symm), hc.trans hval⟩

lemma concaveClosure_eq : concaveClosure M v η = stateValue M v η := by
  obtain ⟨-, -, -, -, h⟩ := concaveClosure_spec hη hv hvu
  exact h

/-- No disclosure is worth `v` of the mean, so `v(E_η ω) ≤ V̂(η)`. -/
lemma le_concaveClosure : v (∫ x, x ∂η) ≤ concaveClosure M v η := by
  obtain ⟨-, -, -, hle, -⟩ := concaveClosure_spec hη hv hvu
  exact silent_value hη hv.measurable ▸ hle _ (silent_prior hη)

/-- **The concave closure is concave**: mix optimal signals. -/
lemma mul_add_mul_le {η' : Measure E} (hη' : IsBelief M.Ω η') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    a * concaveClosure M v η + (1 - a) * concaveClosure M v η' ≤
      concaveClosure M v (mixture a η η') := by
  obtain ⟨S, hS, hval, -⟩ := concaveClosure_spec hη hv hvu
  obtain ⟨S', hS', hval', -⟩ := concaveClosure_spec hη' hv hvu
  obtain ⟨-, -, -, hle, -⟩ := concaveClosure_spec (hη.mixture ha hη') hv hvu
  rw [← hval, ← hval', ← S.mix_value S' ha hv]
  exact hle _ (by rw [Signal.mix_prior, hS, hS'])

end closure

/-! ### Theorem 3 -/

/-- `V̂` is **superdifferentiable** at `μ` (DK, Section 3): a Lipschitz price `p` touches `V̂`
from above at `μ`, `V̂(μ) = ∫ p dμ` and `V̂(η) ≤ ∫ p dη` for every prior `η`. -/
def Superdifferentiable (M : Setting E) (v : E → ℝ) (μ : Measure E) : Prop :=
  ∃ p : E → ℝ, (∃ K, LipschitzOnWith K p M.Ω) ∧ Measurable p ∧
    concaveClosure M v μ = ∫ x, p x ∂μ ∧
      ∀ η, IsBelief M.Ω η → concaveClosure M v η ≤ ∫ x, p x ∂η

/-- `V̂` has **bounded steepness** at `μ` (DK, after Gale 1967): moving the prior raises the
value at most in proportion to the Kantorovich–Rubinstein distance. -/
def BoundedSteepness (M : Setting E) (v : E → ℝ) (μ : Measure E) : Prop :=
  ∃ L : ℝ, ∀ η, IsBelief M.Ω η → concaveClosure M v η - concaveClosure M v μ ≤ L * krDist η μ

/-- **The price read off a hyperplane** `H` through `(μ, c)`: the state `ω` costs the height of
the hyperplane at its point mass, `c + H(δ_ω - μ)`. -/
noncomputable def hyperplanePrice (c : ℝ) (H : (TestFn E →ᵇ ℝ) →L[ℝ] ℝ) (μ : Measure E) (ω : E) :
    ℝ :=
  c + H (delta ω - embed μ)

section hyperplanePrice

variable {c : ℝ} {H : (TestFn E →ᵇ ℝ) →L[ℝ] ℝ} {μ : Measure E}

lemma lipschitzWith_hyperplanePrice : LipschitzWith ‖H‖₊ (hyperplanePrice c H μ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [hyperplanePrice, hyperplanePrice, dist_add_left, map_sub, map_sub, dist_sub_right]
    simpa using (H.lipschitzWith.comp lipschitzWith_delta).dist_le_mul x y

/-- A linear map commutes with the integral: the price costs `c + H(η - μ)` under `η`. -/
lemma integral_hyperplanePrice {η : Measure E} (hη : IsBelief M.Ω η) :
    ∫ ω, hyperplanePrice c H μ ω ∂η = c + H (embed η - embed μ) := by
  have := hη.isProb
  have hd := integrable_of_continuous lipschitzWith_delta.continuous hη
  have hs : Integrable (fun ω => delta ω - embed μ) η := hd.sub (integrable_const _)
  have h2 : Integrable (fun ω => H (delta ω - embed μ)) η := H.integrable_comp hs
  simp only [hyperplanePrice]
  rw [integral_add (integrable_const _) h2, H.integral_comp_comm hs,
    integral_sub hd (integrable_const _)]
  simp [embed]

end hyperplanePrice

variable {μ : Measure E} (hμ : IsBelief M.Ω μ) (hv : IsPayoff M.X v)
  (hvu : UpperSemicontinuousOn v M.X)
include hμ hv hvu

/-- (i) ⇒ (ii), DK Lemma 6: an optimal state price is a supergradient. -/
lemma superdifferentiable_of_optimal {p : E → ℝ} (hp : IsStatePrice M v p)
    (hopt : ∫ x, p x ∂μ = stateValue M v μ) : Superdifferentiable M v μ :=
  ⟨p, hp.lipschitz, hp.measurable, (concaveClosure_eq hμ hv hvu).trans hopt.symm,
    fun _ hη => (concaveClosure_eq hη hv hvu).trans_le (stateValue_le hη hv hp)⟩

/-- (ii) ⇒ (i), DK Lemma 6: a supergradient is an optimal state price, since
`v(E_ν ω) ≤ V̂(ν) ≤ ∫ p dν`. -/
lemma optimal_of_superdifferentiable (h : Superdifferentiable M v μ) :
    ∃ p, IsStatePrice M v p ∧ ∫ x, p x ∂μ = stateValue M v μ := by
  obtain ⟨p, hK, hm, heq, hle⟩ := h
  exact ⟨p, ⟨hK, hm, fun ν hν => (le_concaveClosure hν hv hvu).trans (hle ν hν)⟩,
    heq.symm.trans (concaveClosure_eq hμ hv hvu)⟩

omit hv hvu in
/-- (ii) ⇒ (iii): a `K`-Lipschitz supergradient bounds the steepness by `K`. -/
lemma boundedSteepness_of_superdifferentiable (h : Superdifferentiable M v μ) :
    BoundedSteepness M v μ := by
  obtain ⟨p, ⟨K, hK⟩, -, heq, hle⟩ := h
  exact ⟨K, fun η hη => by linarith [hle η hη, integral_sub_le_mul_krDist hη hμ hK]⟩

/-- The **hypograph** of `V̂` in the embedded space: pairs `(embed η, t)` with `t ≤ V̂(η)`. -/
def hypograph (M : Setting E) (v : E → ℝ) : Set ((TestFn E →ᵇ ℝ) × ℝ) :=
  {a | ∃ η, IsBelief M.Ω η ∧ a.1 = embed η ∧ a.2 ≤ concaveClosure M v η}

omit hμ in
/-- The hypograph is convex, because `V̂` is concave. -/
lemma convex_hypograph : Convex ℝ (hypograph M v) := by
  rintro ⟨_, t⟩ ⟨η, hη, rfl, ht⟩ ⟨_, t'⟩ ⟨η', hη', rfl, ht'⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  refine ⟨_, hη.mixture ha1 hη', ?_, ?_⟩
  · exact (integral_mixture ha1 (integrable_of_continuous lipschitzWith_delta.continuous hη)
      (integrable_of_continuous lipschitzWith_delta.continuous hη')).symm
  · exact (add_le_add (mul_le_mul_of_nonneg_left ht ha) (mul_le_mul_of_nonneg_left ht' hb)).trans
      (mul_add_mul_le hη hv hvu hη' ha1)

/-- (iii) ⇒ (ii), **Gale's theorem**: bounded steepness gives a Lipschitz supergradient, read off
the supporting hyperplane at point masses, `p(ω) = V̂(μ) + H(δ_ω - μ)`. -/
lemma superdifferentiable_of_boundedSteepness (h : BoundedSteepness M v μ) :
    Superdifferentiable M v μ := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨H, hH, -⟩ := MeanPersuasion.gale (convex_hypograph hv hvu) (le_max_right L 0)
    (⟨μ, hμ, rfl, le_rfl⟩ : (embed μ, concaveClosure M v μ) ∈ hypograph M v) (by
      rintro ⟨_, t⟩ ⟨η, hη, rfl, ht⟩
      have h1 := mul_le_mul_of_nonneg_right (le_max_left L 0) (krDist_nonneg hη hμ)
      have h2 := mul_le_mul_of_nonneg_left (krDist_le hη hμ) (le_max_right L 0)
      simp only at ht ⊢; linarith [hL η hη])
  have hpl := lipschitzWith_hyperplanePrice (c := concaveClosure M v μ) (H := H) (μ := μ)
  refine ⟨_, ⟨_, hpl.lipschitzOnWith⟩, hpl.continuous.measurable,
    by simp [integral_hyperplanePrice hμ], fun η hη => ?_⟩
  rw [integral_hyperplanePrice hη]
  exact hH (embed η, concaveClosure M v η) ⟨η, hη, rfl, le_rfl⟩

/-- **Theorem 3 (dual attainment)** of Dworczak–Kolotilin for moment persuasion in any dimension:
the dual (D) has an optimal state price iff the concave closure is superdifferentiable at the
prior, iff it has bounded steepness there. -/
theorem dual_attainment_tfae :
    [∃ p, IsStatePrice M v p ∧ ∫ x, p x ∂μ = stateValue M v μ, Superdifferentiable M v μ,
      BoundedSteepness M v μ].TFAE := by
  tfae_have 1 → 2 := fun ⟨p, hp, hopt⟩ => superdifferentiable_of_optimal hμ hv hvu hp hopt
  tfae_have 2 → 1 := optimal_of_superdifferentiable hμ hv hvu
  tfae_have 2 → 3 := boundedSteepness_of_superdifferentiable hμ
  tfae_have 3 → 2 := superdifferentiable_of_boundedSteepness hμ hv hvu
  tfae_finish

end MomentPersuasion
