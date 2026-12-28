/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Dworczak–Kolotilin (2024): moment persuasion in any dimension

Moment persuasion (DK, Section 4.1) with a multidimensional state: states lie in a compact set
`Ω`, posterior means in a compact convex set `X ⊇ Ω`, and the sender's payoff is `v` of the
posterior mean. The ambient space `E` is any separable Banach space, so `ℝᴺ` is a special case.

* **Signals** (`Signal`) are DK's feasible joint laws `π ∈ Π(μ₀)` of the state `θ` and the moment
  `m`, with the martingale constraint `∫_{m ∈ B} (θ - m) dπ = 0` for every measurable `B`.
* **Posteriors** (`Signal.posterior`) are the conditional laws of `θ` given `m`. The one identity
  is that the posterior after `m` has mean `m` (`Signal.ae_mean_posterior`): its deviation from
  `m` integrates to zero over every set of means.
* **Theorem 1 (weak duality)** (`Signal.value_le`): each posterior is a belief with mean `m`, so
  a state price satisfies `v m ≤ ∫ p d(posterior)`; average over `m`.
* **Complementary slackness** (`Signal.value_eq_iff`): a signal's value equals the cost of a state
  price iff the price exactly covers `v` at almost every posterior.
* Every prior has a signal: full and no disclosure (`full`, `silent`).
* **Convex prices are state prices** (`isStatePrice_of_convexOn`), by Jensen's inequality.
-/

open MeasureTheory Set ProbabilityTheory

namespace MomentPersuasion

variable {E : Type*} [MeasurableSpace E]

/-- A **belief** on `A`: a probability measure concentrated on `A`. -/
structure IsBelief (A : Set E) (ν : Measure E) : Prop where
  isProb : IsProbabilityMeasure ν
  mem : ∀ᵐ x ∂ν, x ∈ A

/-- A **payoff** on `A`: measurable, and bounded on `A`. -/
structure IsPayoff (A : Set E) (f : E → ℝ) : Prop where
  measurable : Measurable f
  bdd : ∃ B, ∀ x ∈ A, |f x| ≤ B

lemma IsPayoff.mono {A A' : Set E} {f : E → ℝ} (hf : IsPayoff A f) (h : A' ⊆ A) :
    IsPayoff A' f :=
  ⟨hf.measurable, hf.bdd.imp fun _ hB x hx => hB x (h hx)⟩

/-- A payoff is integrable against a belief. -/
lemma IsPayoff.integrable {A : Set E} {f : E → ℝ} (hf : IsPayoff A f) {ν : Measure E}
    (hν : IsBelief A ν) : Integrable f ν :=
  have := hν.isProb
  let ⟨B, hB⟩ := hf.bdd
  (integrable_const B).mono' hf.measurable.aestronglyMeasurable (hν.mem.mono fun x hx => hB x hx)

variable [NormedAddCommGroup E]

/-- The identity is integrable against a belief on a compact set, so beliefs have means. -/
lemma IsBelief.integrable_id [BorelSpace E] [SecondCountableTopology E] {A : Set E}
    (hA : IsCompact A) {ν : Measure E} (hν : IsBelief A ν) : Integrable (fun x : E => x) ν :=
  have := hν.isProb
  let ⟨B, hB⟩ := hA.isBounded.exists_norm_le
  (integrable_const B).mono' measurable_id.aestronglyMeasurable (hν.mem.mono fun x hx => hB x hx)

variable [NormedSpace ℝ E]

/-- The **setting** of moment persuasion: a compact set `Ω` of states and a compact convex set
`X ⊇ Ω` of moments. (DK take `X` to be the convex hull of `Ω`.) -/
structure Setting (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Ω : Set E
  X : Set E
  isCompact_Ω : IsCompact Ω
  isCompact_X : IsCompact X
  convex_X : Convex ℝ X
  subset : Ω ⊆ X

/-- The point mass at a state is a belief. -/
lemma isBelief_dirac [BorelSpace E] {M : Setting E} {ω : E} (hω : ω ∈ M.Ω) :
    IsBelief M.Ω (Measure.dirac ω) :=
  ⟨inferInstance, (ae_dirac_iff M.isCompact_Ω.measurableSet).2 hω⟩

/-- The mean of a belief on `Ω` lies in `X`. -/
lemma Setting.mean_mem [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (M : Setting E) {ν : Measure E} (hν : IsBelief M.Ω ν) : ∫ x, x ∂ν ∈ M.X :=
  have := hν.isProb
  M.convex_X.integral_mem M.isCompact_X.isClosed (hν.mem.mono fun _ hx => M.subset hx)
    (hν.integrable_id M.isCompact_Ω)

/-! ### Signals and posteriors -/

/-- A **signal**, DK's `π ∈ Π(μ₀)`: a joint law of the state `θ ∈ Ω` and the moment `m ∈ X`, in
which `m` is the conditional mean of `θ`. (The prior is read off as `S.prior`, so `Π(μ₀)` is the
set of signals with `S.prior = μ₀`.) -/
structure Signal (M : Setting E) where
  π : Measure (E × E)
  [isProb : IsProbabilityMeasure π]
  state_mem : ∀ᵐ z ∂π, z.1 ∈ M.Ω
  mean_mem : ∀ᵐ z ∂π, z.2 ∈ M.X
  mean_eq : ∀ B, MeasurableSet B → ∫ z in Prod.snd ⁻¹' B, (z.1 - z.2) ∂π = 0

attribute [instance] Signal.isProb

namespace Signal

variable {M : Setting E} (S : Signal M)

/-- The prior: the law of the state. -/
noncomputable def prior : Measure E := S.π.map Prod.fst

/-- The law of the posterior mean, DK's `π_X`. -/
noncomputable def meanLaw : Measure E := S.π.map Prod.snd

/-- The sender's expected payoff, `v` of the posterior mean. -/
noncomputable def value (v : E → ℝ) : ℝ := ∫ m, v m ∂S.meanLaw

/-- A signal is **optimal** if no signal with the same prior is worth more. -/
def IsOptimal (v : E → ℝ) : Prop := ∀ S' : Signal M, S'.prior = S.prior → S'.value v ≤ S.value v

instance : IsProbabilityMeasure S.prior := by unfold prior; infer_instance

instance : IsProbabilityMeasure S.meanLaw := by unfold meanLaw; infer_instance

variable [BorelSpace E]

lemma isBelief_prior : IsBelief M.Ω S.prior :=
  ⟨inferInstance,
    (ae_map_iff measurable_fst.aemeasurable M.isCompact_Ω.measurableSet).2 S.state_mem⟩

lemma isBelief_meanLaw : IsBelief M.X S.meanLaw :=
  ⟨inferInstance,
    (ae_map_iff measurable_snd.aemeasurable M.isCompact_X.measurableSet).2 S.mean_mem⟩

variable [CompleteSpace E] [SecondCountableTopology E]

/-- **The posterior** after the moment `m`: the conditional law of the state given `m`. -/
noncomputable def posterior : Kernel E E := (S.π.map Prod.swap).condKernel

instance : IsMarkovKernel S.posterior := by unfold posterior; infer_instance

/-- Drawing `m` and then `θ` from the posterior recovers the joint law. -/
lemma disintegrate : S.meanLaw ⊗ₘ S.posterior = S.π.map Prod.swap := by
  rw [show S.meanLaw = (S.π.map Prod.swap).fst by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl]
  exact (S.π.map Prod.swap).disintegrate (S.π.map Prod.swap).condKernel

/-- What holds almost surely holds posterior by posterior. -/
lemma ae_ae_posterior {P : E × E → Prop} (h : ∀ᵐ z ∂S.π, P z) :
    ∀ᵐ m ∂S.meanLaw, ∀ᵐ θ ∂S.posterior m, P (θ, m) := by
  have h' : ∀ᵐ z ∂S.meanLaw ⊗ₘ S.posterior, P z.swap := by
    rw [S.disintegrate]
    exact MeasurableEquiv.prodComm.measurableEmbedding.ae_map_iff.2 h
  exact Measure.ae_ae_of_ae_compProd h'

/-- A measurable condition holds almost surely iff it holds posterior by posterior. -/
lemma ae_iff_ae_posterior {P : E × E → Prop} (hP : MeasurableSet {z | P z}) :
    (∀ᵐ z ∂S.π, P z) ↔ ∀ᵐ m ∂S.meanLaw, ∀ᵐ θ ∂S.posterior m, P (θ, m) := by
  have hP' : MeasurableSet {z : E × E | P z.swap} := measurable_swap hP
  have h := Measure.ae_compProd_iff (μ := S.meanLaw) (κ := S.posterior) hP'
  simp only [Prod.swap_prod_mk] at h
  rw [← h, S.disintegrate, ae_map_iff measurable_swap.aemeasurable hP']
  simp

/-- Posteriors are beliefs on `Ω`. -/
lemma ae_isBelief_posterior : ∀ᵐ m ∂S.meanLaw, IsBelief M.Ω (S.posterior m) := by
  have h : ∀ᵐ z ∂S.meanLaw ⊗ₘ S.posterior, z.2 ∈ M.Ω := by
    rw [S.disintegrate]
    exact (ae_map_iff measurable_swap.aemeasurable
      (M.isCompact_Ω.measurableSet.preimage measurable_snd)).2 S.state_mem
  exact (Measure.ae_ae_of_ae_compProd h).mono fun m hm => ⟨inferInstance, hm⟩

/-- The state minus the moment is integrable under the joint law. -/
lemma integrable_sub : Integrable (fun z : E × E => z.2 - z.1) (S.meanLaw ⊗ₘ S.posterior) := by
  obtain ⟨B, hB⟩ := M.isCompact_Ω.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := M.isCompact_X.isBounded.exists_norm_le
  have hm : Measurable fun z : E × E => z.2 - z.1 := measurable_snd.sub measurable_fst
  rw [S.disintegrate, integrable_map_measure hm.aestronglyMeasurable measurable_swap.aemeasurable]
  refine (integrable_const (B + C)).mono' (hm.comp measurable_swap).aestronglyMeasurable ?_
  filter_upwards [S.state_mem, S.mean_mem] with z h1 h2
  exact (norm_sub_le _ _).trans (add_le_add (hB _ h1) (hC _ h2))

/-- **The posterior after `m` has mean `m`**: the deviation of the posterior mean from `m`
integrates to zero over every set of moments, by the martingale constraint. -/
theorem ae_mean_posterior : ∀ᵐ m ∂S.meanLaw, ∫ θ, θ ∂S.posterior m = m := by
  have hzero : (fun m => ∫ θ, (θ - m) ∂S.posterior m) =ᵐ[S.meanLaw] 0 := by
    have hi := Integrable.integral_compProd (κ := Kernel.const Unit S.meanLaw)
      (η := Kernel.prodMkLeft Unit S.posterior) (a := ()) S.integrable_sub
    refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hi fun B hB _ => ?_
    have h := Measure.setIntegral_compProd hB MeasurableSet.univ
      (S.integrable_sub.integrableOn (s := B ×ˢ univ))
    simp only [Measure.restrict_univ] at h
    rw [← h, S.disintegrate, setIntegral_map (f := fun z : E × E => z.2 - z.1)
      (hB.prod MeasurableSet.univ) (measurable_snd.sub measurable_fst).aestronglyMeasurable
      measurable_swap.aemeasurable]
    rw [show Prod.swap ⁻¹' (B ×ˢ univ) = (Prod.snd ⁻¹' B : Set (E × E)) by ext z; simp]
    exact S.mean_eq B hB
  filter_upwards [hzero, S.ae_isBelief_posterior] with m hm hb
  rw [integral_sub (hb.integrable_id M.isCompact_Ω) (integrable_const m)] at hm
  simpa [sub_eq_zero] using hm

/-- **The prior is the average of the posteriors** (Bayes plausibility). -/
lemma integral_prior {f : E → ℝ} (hf : IsPayoff M.Ω f) :
    ∫ θ, f θ ∂S.prior = ∫ m, ∫ θ, f θ ∂S.posterior m ∂S.meanLaw := by
  have hprior : S.prior = (S.meanLaw ⊗ₘ S.posterior).map Prod.snd := by
    rw [S.disintegrate, Measure.map_map measurable_snd measurable_swap]; rfl
  have hi := hf.integrable S.isBelief_prior
  rw [hprior, integrable_map_measure hf.measurable.aestronglyMeasurable
    measurable_snd.aemeasurable] at hi
  rw [hprior, integral_map measurable_snd.aemeasurable hf.measurable.aestronglyMeasurable]
  exact Measure.integral_compProd hi

/-- Expected payoffs of the posterior are integrable over moments. -/
lemma integrable_posterior {f : E → ℝ} (hf : IsPayoff M.Ω f) :
    Integrable (fun m => ∫ θ, f θ ∂S.posterior m) S.meanLaw := by
  obtain ⟨B, hB⟩ := hf.bdd
  refine (integrable_const B).mono'
    hf.measurable.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    (S.ae_isBelief_posterior.mono fun m hm => ?_)
  have := hm.isProb
  simpa using norm_integral_le_of_norm_le_const (f := f) (hm.mem.mono fun θ hθ => hB θ hθ)

end Signal

/-! ### Full and no disclosure -/

section disclosure

variable [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {M : Setting E}
  {μ : Measure E}

/-- **Full disclosure** of a prior on `Ω`: the moment is the state. -/
noncomputable def full (hμ : IsBelief M.Ω μ) : Signal M :=
  have := hμ.isProb
  have hd : Measurable fun x : E => (x, x) := measurable_id.prodMk measurable_id
  { π := μ.map fun x => (x, x)
    isProb := inferInstance
    state_mem := (ae_map_iff hd.aemeasurable
      (M.isCompact_Ω.measurableSet.preimage measurable_fst)).2 hμ.mem
    mean_mem := (ae_map_iff hd.aemeasurable (M.isCompact_X.measurableSet.preimage
      measurable_snd)).2 (hμ.mem.mono fun _ hx => M.subset hx)
    mean_eq := fun B hB => by
      rw [setIntegral_map (f := fun z : E × E => z.1 - z.2) (measurable_snd hB)
        (measurable_fst.sub measurable_snd).aestronglyMeasurable hd.aemeasurable]
      simp }

/-- **No disclosure**: the moment is always the prior mean. -/
noncomputable def silent (hμ : IsBelief M.Ω μ) : Signal M :=
  have := hμ.isProb
  have hd : Measurable fun x : E => (x, ∫ y, y ∂μ) := measurable_id.prodMk measurable_const
  { π := μ.map fun x => (x, ∫ y, y ∂μ)
    isProb := inferInstance
    state_mem := (ae_map_iff hd.aemeasurable
      (M.isCompact_Ω.measurableSet.preimage measurable_fst)).2 hμ.mem
    mean_mem := (ae_map_iff hd.aemeasurable (M.isCompact_X.measurableSet.preimage
      measurable_snd)).2 (ae_of_all _ fun _ => M.mean_mem hμ)
    mean_eq := fun B hB => by
      rw [setIntegral_map (f := fun z : E × E => z.1 - z.2) (measurable_snd hB)
        (measurable_fst.sub measurable_snd).aestronglyMeasurable hd.aemeasurable]
      -- the moment is constant, so `B` catches every state or none
      by_cases h : ∫ y, y ∂μ ∈ B
      · simp [preimage_preimage, h, integral_sub (hμ.integrable_id M.isCompact_Ω)]
      · simp [preimage_preimage, h] }

omit [CompleteSpace E] in
lemma full_prior (hμ : IsBelief M.Ω μ) : (full hμ).prior = μ := by
  change (μ.map fun x => (x, x)).map Prod.fst = μ
  rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id

lemma silent_prior (hμ : IsBelief M.Ω μ) : (silent hμ).prior = μ := by
  change (μ.map fun x => (x, ∫ y, y ∂μ)).map Prod.fst = μ
  rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id

omit [CompleteSpace E] in
/-- Full disclosure is worth the expected payoff of the state. -/
lemma full_value (hμ : IsBelief M.Ω μ) (v : E → ℝ) : (full hμ).value v = ∫ x, v x ∂μ := by
  have : (full hμ).meanLaw = μ := by
    change (μ.map fun x => (x, x)).map Prod.snd = μ
    rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
  rw [Signal.value, this]

/-- No disclosure is worth the payoff of the prior mean. -/
lemma silent_value (hμ : IsBelief M.Ω μ) {v : E → ℝ} (hv : Measurable v) :
    (silent hμ).value v = v (∫ x, x ∂μ) := by
  have := hμ.isProb
  change ∫ m, v m ∂((μ.map fun x => (x, ∫ y, y ∂μ)).map Prod.snd) = _
  rw [Measure.map_map measurable_snd (by fun_prop),
    integral_map (by fun_prop) hv.aestronglyMeasurable]
  simp

end disclosure

/-! ### State prices and weak duality -/

section dual

variable (M : Setting E) (v p : E → ℝ)

/-- A **state price**, a feasible point of DK's dual (D): Lipschitz on `Ω`, and covering the payoff
of every belief `ν` on `Ω`, `v(E_ν ω) ≤ ∫ p dν`. (`p` is taken measurable on `E`, which is no
loss: a Lipschitz function on `Ω` extends to a Lipschitz function on `E`.) -/
structure IsStatePrice : Prop where
  lipschitz : ∃ K, LipschitzOnWith K p M.Ω
  measurable : Measurable p
  le : ∀ ν, IsBelief M.Ω ν → v (∫ x, x ∂ν) ≤ ∫ x, p x ∂ν

variable {M v p}

/-- A state price is bounded on the states. -/
lemma IsStatePrice.isPayoff (hp : IsStatePrice M v p) : IsPayoff M.Ω p :=
  let ⟨_, hK⟩ := hp.lipschitz
  ⟨hp.measurable, M.isCompact_Ω.exists_bound_of_continuousOn hK.continuousOn⟩

variable [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {S : Signal M}

/-- A state price covers `v` at almost every posterior. -/
lemma Signal.ae_le_posterior (hp : IsStatePrice M v p) :
    ∀ᵐ m ∂S.meanLaw, v m ≤ ∫ θ, p θ ∂S.posterior m := by
  filter_upwards [S.ae_isBelief_posterior, S.ae_mean_posterior] with m hm hmean
  simpa only [hmean] using hp.le _ hm

/-- **Theorem 1 (weak duality)** of Dworczak–Kolotilin, for multidimensional moments: no signal
is worth more than the cost of a state price. -/
theorem Signal.value_le (hv : IsPayoff M.X v) (hp : IsStatePrice M v p) :
    S.value v ≤ ∫ θ, p θ ∂S.prior := by
  rw [S.integral_prior hp.isPayoff]
  exact integral_mono_ae (hv.integrable S.isBelief_meanLaw) (S.integrable_posterior hp.isPayoff)
    (Signal.ae_le_posterior hp)

/-- **Complementary slackness** (the equality case of weak duality): a signal's value is the cost
of a state price iff the price exactly covers `v` at almost every posterior. -/
theorem Signal.value_eq_iff (hv : IsPayoff M.X v) (hp : IsStatePrice M v p) :
    S.value v = ∫ θ, p θ ∂S.prior ↔ ∀ᵐ m ∂S.meanLaw, v m = ∫ θ, p θ ∂S.posterior m := by
  rw [S.integral_prior hp.isPayoff]
  exact integral_eq_iff_of_ae_le (hv.integrable S.isBelief_meanLaw)
    (S.integrable_posterior hp.isPayoff) (Signal.ae_le_posterior hp)

/-- **Verification**: a signal and a state price that satisfy complementary slackness at almost
every posterior are both optimal, the "if" direction of DK's Corollary 1. -/
theorem Signal.optimal_of_slack (hv : IsPayoff M.X v) (hp : IsStatePrice M v p)
    (h : ∀ᵐ m ∂S.meanLaw, v m = ∫ θ, p θ ∂S.posterior m) :
    S.IsOptimal v ∧
      ∀ q, IsStatePrice M v q → ∫ θ, p θ ∂S.prior ≤ ∫ θ, q θ ∂S.prior := by
  have heq := (Signal.value_eq_iff hv hp).2 h
  exact ⟨fun S' hS' => heq ▸ hS' ▸ Signal.value_le hv hp, fun q hq => heq ▸ Signal.value_le hv hq⟩

/-- **A convex price for moments is a state price**: by Jensen, `∫ p dν ≥ p(E_ν ω) ≥ v(E_ν ω)`. -/
lemma isStatePrice_of_convexOn (hconv : ConvexOn ℝ M.X p) (hm : Measurable p)
    (hc : ContinuousOn p M.X) {K : NNReal} (hK : LipschitzOnWith K p M.Ω)
    (hle : ∀ x ∈ M.X, v x ≤ p x) : IsStatePrice M v p := by
  have hpay : IsPayoff M.X p := ⟨hm, M.isCompact_X.exists_bound_of_continuousOn hc⟩
  refine ⟨⟨K, hK⟩, hm, fun ν hν => (hle _ (M.mean_mem hν)).trans ?_⟩
  have := hν.isProb
  exact hconv.map_integral_le hc M.isCompact_X.isClosed
    (hν.mem.mono fun _ hx => M.subset hx) (hν.integrable_id M.isCompact_Ω)
    ((hpay.mono M.subset).integrable hν)

end dual

end MomentPersuasion
