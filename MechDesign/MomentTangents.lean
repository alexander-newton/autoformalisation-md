/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import MechDesign.MomentLines
import MechDesign.TangentPrices
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Dworczak–Kolotilin (2024), Theorem 6 and Remark 1, in any dimension

Let `v` be continuously differentiable on the convex set `X` of moments, with derivative `v'`. For
a set `S` of moments, `tangentPrice v v' S` is DK's `p_S` on the states: the upper envelope of the
tangents to `v` at the points of `S`. DK extend it to moments by its convex roof (`convexRoof`).
**Condition (M)** (`CondM`) for a signal has two parts:
* the roof of `p_S` is above `v`. That says exactly `v(E_ν ω) ≤ ∫ p_S dν` for every belief `ν`
  (`forall_belief_iff_le_convexRoof`), which is how we state it;
* `p_S(θ) = v m + v'(m)(θ - m)` at every pair `(θ, m)` in the support of the signal.

* **Theorem 6** (`optimal_iff_condM`): for a prior of full support on `Ω`, a signal is optimal iff
  (M) holds with `S` the support of its posterior means.
* **Remark 1** (`optimal_iff_maxMoments`): given one optimal signal `π*`, a signal is optimal iff
  its means lie in `S*`, where the roof of `p_{supp π*_X}` touches `v`, and (M) holds with `S*`.

The "if" halves hold for any prior. The "only if" halves need full support, as in DK, who take
`Ω = supp μ₀`. For `Ω = X` a ball, prior `δ₀` and `v = ‖·‖²`, every signal is optimal but (M) fails
(`test/CounterMoment.lean`).

**Proof, following DK (Appendix A.8).** *If*: `p_S` is a state price, exactly covering `v` at
almost every posterior, because tangents average to `v m`. *Only if*: let `p` be an optimal state
price. Every optimal signal pays its full cost, so almost every mean lies in the set where the roof
of `p` touches `v` (`touchSet`). That set is compact, because beliefs on `Ω` are weakly compact, so
it contains the support of the means. At a touching point the tangent to `v` lies below `p`
(`tangent_le`): move weight `t` from the belief to a state, and differentiate at `t = 0`. The
tangent averages to `v m`, as `p` does, so almost every state after `m` lies on it, and by
continuity so does every pair in the support. Full support pairs every state with a mean, so
`p_S = p` on `Ω`.
-/

open MeasureTheory Set ProbabilityTheory

namespace MomentPersuasion

set_option linter.unusedSectionVars false

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {M : Setting E} {v p : E → ℝ}
  {v' : E → StrongDual ℝ E}

/-! ### Tangent prices and condition (M) -/

/-- DK's `p_S` on the states: the upper envelope of the tangents to `v` at the points of `S`. -/
noncomputable def tangentPrice (v : E → ℝ) (v' : E → StrongDual ℝ E) (S : Set E) : E → ℝ :=
  lineSup S v fun x => v' x

/-- DK's **condition (M)** for a signal and a set `S` of moments: `p_S` covers `v` at every belief
(its convex roof is above `v`), and is tight on the tangent at every pair in the support. -/
structure CondM (M : Setting E) (v : E → ℝ) (v' : E → StrongDual ℝ E) (S : Set E)
    (Sg : Signal M) : Prop where
  le : ∀ ν, IsBelief M.Ω ν → v (∫ x, x ∂ν) ≤ ∫ x, tangentPrice v v' S x ∂ν
  tight : ∀ z ∈ Sg.π.support, tangentPrice v v' S z.1 = v z.2 + v' z.2 (z.1 - z.2)

/-! ### Supports -/

namespace Signal

variable {Sg : Signal M}

/-- The support of the posterior means, DK's `supp(π_X)`. -/
noncomputable def meanSupport (Sg : Signal M) : Set E := Sg.meanLaw.support

lemma meanSupport_subset : Sg.meanSupport ⊆ M.X :=
  Measure.support_subset_of_isClosed M.isCompact_X.isClosed Sg.isBelief_meanLaw.mem

lemma meanSupport_nonempty : Sg.meanSupport.Nonempty :=
  Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)

/-- A pair in the support of the signal has its mean in the support of the means. -/
lemma snd_mem_meanSupport {z : E × E} (hz : z ∈ Sg.π.support) : z.2 ∈ Sg.meanSupport :=
  MeanPersuasion.mem_support_map continuous_snd measurable_snd hz

/-- **Every state in the support of the prior is paired with some mean in the support of the
signal.** -/
lemma exists_mem_support {θ : E} (hθ : θ ∈ Sg.prior.support) : ∃ m, (θ, m) ∈ Sg.π.support := by
  obtain ⟨z, hz, rfl⟩ := MeanPersuasion.exists_mem_support_map continuous_fst measurable_fst
    ((M.isCompact_Ω.prod M.isCompact_X).of_isClosed_subset Measure.isClosed_support
      (Measure.support_subset_of_isClosed (M.isCompact_Ω.isClosed.prod M.isCompact_X.isClosed)
        (Sg.state_mem.and Sg.mean_mem))) hθ
  exact ⟨z.2, hz⟩

/-- A measurable condition holds almost surely iff it holds posterior by posterior. -/
lemma ae_iff_ae_posterior {P : E × E → Prop} (hP : MeasurableSet {z | P z}) :
    (∀ᵐ z ∂Sg.π, P z) ↔ ∀ᵐ m ∂Sg.meanLaw, ∀ᵐ θ ∂Sg.posterior m, P (θ, m) := by
  have hP' : MeasurableSet {z : E × E | P z.swap} := measurable_swap hP
  have h := Measure.ae_compProd_iff (μ := Sg.meanLaw) (κ := Sg.posterior) hP'
  simp only [Prod.swap_prod_mk] at h
  rw [← h, Sg.disintegrate,
    ae_map_iff measurable_swap.aemeasurable hP']
  simp

end Signal

/-! ### Theorem 6, "if" -/

/-- The tangents to `v`, for `v'` continuous on `X`, have bounded slopes. -/
lemma exists_slope_bound (hc : ContinuousOn v' M.X) : ∃ L : NNReal, ∀ x ∈ M.X, ‖v' x‖ ≤ L :=
  let ⟨C, hC⟩ := M.isCompact_X.exists_bound_of_continuousOn hc
  ⟨C.toNNReal, fun x hx => (hC x hx).trans (Real.le_coe_toNNReal C)⟩

/-- **On the states, `p_S` is its own convex roof**, so DK's extension of `p_S` from `Ω` to `X` is
the convex roof everywhere: `p_S` is convex (Jensen), and the point mass attains it. -/
lemma convexRoof_tangentPrice (hv : IsPayoff M.X v) (hc : ContinuousOn v' M.X) {S : Set E}
    (hS : S ⊆ M.X) (hne : S.Nonempty) {ω : E} (hω : ω ∈ M.Ω) :
    convexRoof M (tangentPrice v v' S) ω = tangentPrice v v' S ω := by
  obtain ⟨L, hL⟩ := exists_slope_bound hc
  have hq := fun x : S => hL x (hS x.2)
  have hlip := lipschitzWith_lineSup hS hv (q := fun x => v' x) hq hne
  have hsp : IsStatePrice M (tangentPrice v v' S) (tangentPrice v v' S) :=
    isStatePrice_of_convexOn
      ((convexOn_lineSup hS hv (q := fun x => v' x) hq hne).subset (subset_univ _) M.convex_X)
      hlip.continuous.measurable hlip.continuous.continuousOn hlip.lipschitzOnWith fun _ _ => le_rfl
  have hδ := isBelief_dirac hω
  have hle := convexRoof_le hsp.isPayoff hδ
  have hge := (forall_belief_iff_le_convexRoof hsp.isPayoff).1 hsp.le _ hδ
  simp only [integral_dirac] at hle hge
  exact le_antisymm hle hge

/-- **Theorem 6, "if"** (and Remark 1, "if"), for any prior: condition (M) with a nonempty
`S ⊆ X` makes the signal optimal, since `p_S` is a state price that exactly covers `v` at almost
every posterior. -/
theorem optimal_of_condM (hv : IsPayoff M.X v) (hc : ContinuousOn v' M.X) {S : Set E}
    (hS : S ⊆ M.X) (hne : S.Nonempty) {Sg : Signal M} (hM : CondM M v v' S Sg) :
    Sg.IsOptimal v := by
  obtain ⟨L, hL⟩ := exists_slope_bound hc
  have hlip := lipschitzWith_lineSup hS hv (q := fun x => v' x) (fun x => hL x (hS x.2)) hne
  have hsp : IsStatePrice M v (tangentPrice v v' S) :=
    ⟨⟨_, hlip.lipschitzOnWith⟩, hlip.continuous.measurable, hM.le⟩
  refine (Signal.optimal_of_slack hv hsp ?_).1
  -- on the support `p_S` is the tangent at the mean, which averages to `v m`
  have h := (Signal.ae_iff_ae_posterior (Sg := Sg) Measure.isClosed_support.measurableSet).1
    Measure.support_mem_ae
  filter_upwards [h, integral_line (v := v) Sg (q := fun x => v' x), Sg.isBelief_meanLaw.mem]
    with m hm hline hmX
  rw [integral_congr_ae (hm.mono fun θ hθ => hM.tight _ hθ), (hline hmX).2]

/-! ### Where the roof of a price touches `v` -/

/-- The **touching set** of a state price, DK's `Š`: the moments `x` at which some belief with
mean `x` costs exactly `v x`. Equivalently, `x` is the mean of a belief and the convex roof of `p`
equals `v` there (`mem_touchSet_iff`). -/
def touchSet (M : Setting E) (v p : E → ℝ) : Set E :=
  {x | ∃ ν, IsBelief M.Ω ν ∧ ∫ ω, ω ∂ν = x ∧ ∫ ω, p ω ∂ν = v x}

lemma touchSet_subset : touchSet M v p ⊆ M.X := by
  rintro _ ⟨ν, hν, rfl, -⟩; exact M.mean_mem hν

section compact

/-- A probability measure on the compact space `Ω`, as a belief on `E`. -/
lemma isBelief_map (κ : ProbabilityMeasure M.Ω) :
    IsBelief M.Ω ((κ : Measure M.Ω).map (↑)) :=
  ⟨inferInstance,
    (ae_map_iff measurable_subtype_coe.aemeasurable M.isCompact_Ω.measurableSet).2
      (ae_of_all _ fun x => x.2)⟩

lemma integral_map_val (κ : ProbabilityMeasure M.Ω) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : E → G) :
    ∫ ω, f ω ∂((κ : Measure M.Ω).map (↑)) = ∫ θ : M.Ω, f θ ∂(κ : Measure M.Ω) :=
  (MeasurableEmbedding.subtype_coe M.isCompact_Ω.measurableSet).integral_map f

/-- Every belief comes from a probability measure on `Ω`. -/
lemma exists_eq_map {ν : Measure E} (hν : IsBelief M.Ω ν) :
    ∃ κ : ProbabilityMeasure M.Ω, (κ : Measure M.Ω).map (↑) = ν :=
  ⟨⟨onStates M ν, isProbabilityMeasure_onStates hν⟩, map_onStates hν⟩

/-- Expectations of functions continuous on `Ω` are weakly continuous in the belief. -/
lemma continuous_integral {f : E → ℝ} (hf : ContinuousOn f M.Ω) :
    Continuous fun κ : ProbabilityMeasure M.Ω => ∫ θ : M.Ω, f θ ∂(κ : Measure M.Ω) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨_, hf.domRestrict⟩)

/-- A belief has mean `x` iff every linear functional averages to its value at `x`. -/
lemma mean_eq_iff (κ : ProbabilityMeasure M.Ω) (x : E) :
    ∫ ω, ω ∂((κ : Measure M.Ω).map (↑)) = x ↔
      ∀ φ : StrongDual ℝ E, ∫ θ : M.Ω, φ θ ∂(κ : Measure M.Ω) = φ x := by
  have hφ : ∀ φ : StrongDual ℝ E, ∫ θ : M.Ω, φ θ ∂(κ : Measure M.Ω) =
      φ (∫ ω, ω ∂((κ : Measure M.Ω).map (↑))) := fun φ => by
    rw [← φ.integral_comp_comm ((isBelief_map κ).integrable_id M.isCompact_Ω), integral_map_val]
  simp_rw [hφ]
  exact ⟨fun h φ => by rw [h], fun h =>
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 h⟩

/-- Having mean `x` is a closed condition on the pair (belief, `x`). -/
lemma isClosed_mean_eq : IsClosed {z : ProbabilityMeasure M.Ω × E |
    ∀ φ : StrongDual ℝ E, ∫ θ : M.Ω, φ θ ∂(z.1 : Measure M.Ω) = φ z.2} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun φ => isClosed_eq
    ((continuous_integral φ.continuous.continuousOn).comp continuous_fst) (by fun_prop)

/-- **The touching set is compact**: it is the image of a closed set of pairs (belief, mean), and
beliefs on `Ω` are weakly compact. -/
lemma isCompact_touchSet (hv : ContinuousOn v M.X) (hp : ContinuousOn p M.Ω) :
    IsCompact (touchSet M v p) := by
  set K : Set (ProbabilityMeasure M.Ω × M.X) :=
    {z | (∀ φ : StrongDual ℝ E, ∫ θ : M.Ω, φ θ ∂(z.1 : Measure M.Ω) = φ z.2) ∧
      ∫ θ : M.Ω, p θ ∂(z.1 : Measure M.Ω) = v z.2}
  have hK : IsClosed K :=
    (isClosed_mean_eq.preimage (continuous_fst.prodMk (continuous_subtype_val.comp
      continuous_snd))).inter (isClosed_eq ((continuous_integral hp).comp continuous_fst)
        (hv.domRestrict.comp continuous_snd))
  convert hK.isCompact.image (continuous_subtype_val.comp continuous_snd) using 1
  ext x
  constructor
  · rintro ⟨ν, hν, rfl, hpν⟩
    obtain ⟨κ, rfl⟩ := exists_eq_map hν
    rw [integral_map_val] at hpν
    exact ⟨(κ, ⟨_, M.mean_mem hν⟩), ⟨(mean_eq_iff κ _).1 rfl, hpν⟩, rfl⟩
  · rintro ⟨⟨κ, x⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨_, isBelief_map κ, (mean_eq_iff κ _).2 h1, (integral_map_val κ p).trans h2⟩

/-- **The convex roof is attained**: the beliefs with a given mean form a compact set. -/
lemma exists_eq_convexRoof (hpay : IsPayoff M.Ω p) (hp : ContinuousOn p M.Ω)
    {ν : Measure E} (hν : IsBelief M.Ω ν) :
    ∃ ν', IsBelief M.Ω ν' ∧ ∫ ω, ω ∂ν' = ∫ ω, ω ∂ν ∧
      ∫ ω, p ω ∂ν' = convexRoof M p (∫ ω, ω ∂ν) := by
  set x := ∫ ω, ω ∂ν
  obtain ⟨κ₀, hκ₀⟩ := exists_eq_map hν
  have hcl : IsClosed {κ : ProbabilityMeasure M.Ω |
      ∀ φ : StrongDual ℝ E, ∫ θ : M.Ω, φ θ ∂(κ : Measure M.Ω) = φ x} :=
    isClosed_mean_eq.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨κ, hκ, hmin⟩ := hcl.isCompact.exists_isMinOn
    ⟨κ₀, (mean_eq_iff κ₀ x).1 (by rw [hκ₀])⟩ (continuous_integral hp).continuousOn
  have hmean := (mean_eq_iff κ x).2 hκ
  refine ⟨_, isBelief_map κ, hmean, le_antisymm (le_convexRoof hν fun ν' hν' heq => ?_)
    (hmean ▸ convexRoof_le hpay (isBelief_map κ))⟩
  obtain ⟨κ', rfl⟩ := exists_eq_map hν'
  rw [integral_map_val, integral_map_val]
  exact hmin ((mean_eq_iff κ' x).1 heq)

/-- **A state price touches `v` where its convex roof equals `v`.** -/
lemma mem_touchSet_iff (hp : IsStatePrice M v p) {x : E} : x ∈ touchSet M v p ↔
    (∃ ν, IsBelief M.Ω ν ∧ ∫ ω, ω ∂ν = x) ∧ convexRoof M p x = v x := by
  obtain ⟨K, hK⟩ := hp.lipschitz
  constructor
  · rintro ⟨ν, hν, rfl, hpν⟩
    exact ⟨⟨ν, hν, rfl⟩, le_antisymm ((convexRoof_le hp.isPayoff hν).trans_eq hpν)
      ((forall_belief_iff_le_convexRoof hp.isPayoff).1 hp.le ν hν)⟩
  · rintro ⟨⟨ν, hν, rfl⟩, h⟩
    obtain ⟨ν', hν', heq, hle⟩ := exists_eq_convexRoof hp.isPayoff hK.continuousOn hν
    exact ⟨ν', hν', heq, hle.trans h⟩

end compact

/-- **A tangent at a touching point lies below the state price.** Let the belief `ν` with mean `x`
cost `v x`. Moving weight `t` from `ν` to the state `ω` gives a belief of mean `x + t (ω - x)` and
cost `v x + t (p ω - v x)`, which is above `v`, with equality at `t = 0`. -/
lemma tangent_le (hp : IsStatePrice M v p) {x : E} (hx : x ∈ touchSet M v p)
    (hd : HasFDerivWithinAt v (v' x) M.X x) {ω : E} (hω : ω ∈ M.Ω) :
    v x + v' x (ω - x) ≤ p ω := by
  have hxX := touchSet_subset hx
  obtain ⟨ν, hν, hmean, hcost⟩ := hx
  have hδ := isBelief_dirac hω
  set γ : ℝ → E := fun t => x + t • (ω - x)
  have hcover : ∀ t ∈ Icc (0 : ℝ) 1, v (γ t) ≤ (p ω - v x) * t + v x := fun t ht => by
    have h := hp.le _ (hδ.mixture ht hν)
    rw [integral_mixture ht (hδ.integrable_id M.isCompact_Ω) (hν.integrable_id M.isCompact_Ω),
      integral_mixture ht (hp.isPayoff.integrable hδ) (hp.isPayoff.integrable hν), hmean, hcost,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      show t • ω + (1 - t) • x = γ t by simp only [γ]; module] at h
    linarith
  have hγ : MapsTo γ (Icc 0 1) M.X := fun t ht => M.convex_X.add_smul_sub_mem hxX (M.subset hω) ht
  have hγd : HasDerivWithinAt γ (ω - x) (Icc 0 1) 0 := by
    have := ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).smul_const (ω - x)).const_add x
    rwa [one_smul] at this
  have hd' : HasFDerivWithinAt v (v' x) M.X (γ 0) := by simpa [γ] using hd
  have h := MeanPersuasion.tangent_le (v := v ∘ γ) (v' := fun _ => v' x (ω - x))
    (pM := fun t => (p ω - v x) * t + v x)
    (((LinearMap.mul ℝ ℝ (p ω - v x)).convexOn convex_univ).add_const _) hcover
    (x := 0) (by simp) (hd'.comp_hasDerivWithinAt 0 hγd hγ) (by simp [γ]) (y := 1) (by simp)
  simpa [γ] using h

/-! ### Theorem 6, "only if" -/

section touch

variable (hd : ∀ x ∈ M.X, HasFDerivWithinAt v (v' x) M.X x) (hp : IsStatePrice M v p)
  {Sg : Signal M} (hslack : ∀ᵐ m ∂Sg.meanLaw, v m = ∫ θ, p θ ∂Sg.posterior m)
include hd hp hslack

/-- **A signal that pays the full cost of `p` puts each mean in the touching set, and its states on
the tangent there**: the posterior is the belief that costs `v m`, and the tangent lies below `p`
with the same average. -/
lemma ae_touch : ∀ᵐ m ∂Sg.meanLaw, m ∈ touchSet M v p ∧
    ∀ᵐ θ ∂Sg.posterior m, p θ = v m + v' m (θ - m) := by
  filter_upwards [hslack, integral_line (v := v) Sg (q := fun x => v' x), Sg.isBelief_meanLaw.mem,
    Sg.ae_isBelief_posterior, Sg.ae_mean_posterior] with m hs hline hmX hb hmean
  have ht : m ∈ touchSet M v p := ⟨_, hb, hmean, hs.symm⟩
  obtain ⟨hi, hint⟩ := hline hmX
  exact ⟨ht, ((integral_eq_iff_of_ae_le hi (hp.isPayoff.integrable hb) (hb.mem.mono fun θ hθ =>
    tangent_le hp ht (hd m hmX) hθ)).1 (hint.trans hs)).mono fun θ h => h.symm⟩

lemma meanSupport_subset_touchSet : Sg.meanSupport ⊆ touchSet M v p := by
  obtain ⟨K, hK⟩ := hp.lipschitz
  exact Measure.support_subset_of_isClosed (isCompact_touchSet
    (fun x hx => (hd x hx).continuousWithinAt) hK.continuousOn).isClosed
      ((ae_touch hd hp hslack).mono fun _ h => h.1)

/-- States lie on the tangent at their mean, at every pair in the support of the signal. -/
lemma tangent_of_mem (hc : ContinuousOn v' M.X) {z : E × E} (hz : z ∈ Sg.π.support) :
    z.1 ∈ M.Ω ∧ p z.1 = v z.2 + v' z.2 (z.1 - z.2) := by
  obtain ⟨K, hK⟩ := hp.lipschitz
  have hvc : ContinuousOn v M.X := fun x hx => (hd x hx).continuousWithinAt
  have hsnd : MapsTo Prod.snd (M.Ω ×ˢ M.X) M.X := fun z hz => hz.2
  have hcont : ContinuousOn (fun z : E × E => p z.1 - (v z.2 + v' z.2 (z.1 - z.2)))
      (M.Ω ×ˢ M.X) :=
    (hK.continuousOn.comp continuousOn_fst fun z hz => hz.1).sub
      ((hvc.comp continuousOn_snd hsnd).add ((hc.comp continuousOn_snd hsnd).clm_apply
        (continuous_fst.sub continuous_snd).continuousOn))
  have hcl : IsClosed ((M.Ω ×ˢ M.X) ∩ (fun z : E × E =>
      p z.1 - (v z.2 + v' z.2 (z.1 - z.2))) ⁻¹' {0}) :=
    hcont.preimage_isClosed_of_isClosed (M.isCompact_Ω.isClosed.prod M.isCompact_X.isClosed)
      isClosed_singleton
  obtain ⟨hzm, hz0⟩ := Measure.support_subset_of_isClosed hcl
    ((Signal.ae_iff_ae_posterior hcl.measurableSet).2 (by
      filter_upwards [ae_touch hd hp hslack, Sg.isBelief_meanLaw.mem,
        Sg.ae_isBelief_posterior] with m hm hmX hb
      filter_upwards [hm.2, hb.mem] with θ hθ hθΩ
      exact ⟨⟨hθΩ, hmX⟩, by simp [hθ]⟩)) hz
  exact ⟨hzm.1, sub_eq_zero.1 hz0⟩

/-- **`p_S = p` on the states**, for a prior of full support, whenever `S` lies between the support
of the means and the touching set: tangents at touching points lie below `p`, and every state is
paired with a mean whose tangent reaches `p`. -/
lemma tangentPrice_eqOn (hc : ContinuousOn v' M.X) (hfull : M.Ω ⊆ Sg.prior.support) {S : Set E}
    (hS : Sg.meanSupport ⊆ S) (hT : S ⊆ touchSet M v p) :
    EqOn (tangentPrice v v' S) p M.Ω := fun ω hω => by
  obtain ⟨m, hm⟩ := Sg.exists_mem_support (hfull hω)
  have hmS := hS (Signal.snd_mem_meanSupport hm)
  have : Nonempty S := ⟨⟨m, hmS⟩⟩
  have hbelow : ∀ x : S, v x + v' x (ω - x) ≤ p ω := fun x =>
    tangent_le hp (hT x.2) (hd x (touchSet_subset (hT x.2))) hω
  refine le_antisymm (ciSup_le hbelow) ?_
  rw [(tangent_of_mem hd hp hslack hc hm).2]
  exact le_ciSup (f := fun x : S => v x + v' x (ω - x))
    ⟨p ω, by rintro _ ⟨x, rfl⟩; exact hbelow x⟩ ⟨m, hmS⟩

/-- `p_S = p` on the states gives condition (M). -/
lemma condM_of_eqOn (hc : ContinuousOn v' M.X) {S : Set E}
    (h : EqOn (tangentPrice v v' S) p M.Ω) : CondM M v v' S Sg :=
  ⟨fun ν hν => (hp.le ν hν).trans_eq (integral_congr_ae (hν.mem.mono fun x hx => (h hx).symm)),
    fun z hz => by
      obtain ⟨h1, h2⟩ := tangent_of_mem hd hp hslack hc hz
      rw [h h1, h2]⟩

end touch

/-- **A state price that every optimal signal pays in full**, for `v` continuously differentiable:
`v` is Lipschitz by the mean value inequality, so Corollary 2 applies. -/
lemma exists_tight_price {μ : Measure E} (hμ : IsBelief M.Ω μ) (hv : IsPayoff M.X v)
    (hd : ∀ x ∈ M.X, HasFDerivWithinAt v (v' x) M.X x) (hc : ContinuousOn v' M.X) :
    ∃ p, IsStatePrice M v p ∧ ∀ Sg : Signal M, Sg.prior = μ → Sg.IsOptimal v →
      ∀ᵐ m ∂Sg.meanLaw, v m = ∫ θ, p θ ∂Sg.posterior m := by
  obtain ⟨L, hL⟩ := exists_slope_bound hc
  have hLip : LipschitzOnWith L v M.X :=
    M.convex_X.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le hd hL
  obtain ⟨p, hp, hopt⟩ := exists_optimal_statePrice hμ hv hLip
  refine ⟨p, hp, ?_⟩
  rintro Sg rfl hSopt
  exact (complementary_slackness hv hLip.continuousOn.upperSemicontinuousOn hp).1
    ⟨hSopt, fun q hq => hopt ▸ stateValue_le hμ hv hq⟩

section main

variable (hv : IsPayoff M.X v) (hd : ∀ x ∈ M.X, HasFDerivWithinAt v (v' x) M.X x)
  (hc : ContinuousOn v' M.X)
include hv hd hc

/-- **Theorem 6** of Dworczak–Kolotilin, for moments in any dimension: for `v` continuously
differentiable on `X` and a prior of full support on `Ω`, a signal is optimal if and only if
condition (M) holds with `S` the support of its posterior means. -/
theorem optimal_iff_condM {Sg : Signal M} (hfull : M.Ω ⊆ Sg.prior.support) :
    Sg.IsOptimal v ↔ CondM M v v' Sg.meanSupport Sg := by
  refine ⟨fun hopt => ?_, optimal_of_condM hv hc Signal.meanSupport_subset
    Signal.meanSupport_nonempty⟩
  obtain ⟨p, hp, h⟩ := exists_tight_price Sg.isBelief_prior hv hd hc
  have hslack := h Sg rfl hopt
  exact condM_of_eqOn hd hp hslack hc (tangentPrice_eqOn hd hp hslack hc hfull subset_rfl
    (meanSupport_subset_touchSet hd hp hslack))

/-- DK's **maximal set of optimal moments**, `S* = {x | p_{supp π*_X}(x) = v x}`, built from one
optimal signal `π*`: the means of beliefs at which the convex roof of `p_{supp π*_X}` equals
`v`. (On `Ω` the roof is `p_{supp π*_X}` itself, `convexRoof_tangentPrice`.) -/
def maxMoments (v : E → ℝ) (v' : E → StrongDual ℝ E) (Sstar : Signal M) : Set E :=
  {x | (∃ ν, IsBelief M.Ω ν ∧ ∫ ω, ω ∂ν = x) ∧
    convexRoof M (tangentPrice v v' Sstar.meanSupport) x = v x}

/-- **Remark 1** of Dworczak–Kolotilin, for moments in any dimension: given one optimal signal
`π*`, a signal with the same prior is optimal if and only if its posterior means lie in `S*` and
condition (M) holds with `S = S*`. -/
theorem optimal_iff_maxMoments {Sstar Sg : Signal M} (hfull : M.Ω ⊆ Sstar.prior.support)
    (hstar : Sstar.IsOptimal v) (hprior : Sg.prior = Sstar.prior) :
    Sg.IsOptimal v ↔
      Sg.meanSupport ⊆ maxMoments v v' Sstar ∧ CondM M v v' (maxMoments v v' Sstar) Sg := by
  obtain ⟨p, hp, h⟩ := exists_tight_price Sstar.isBelief_prior hv hd hc
  have hslack := h Sstar rfl hstar
  have hE := tangentPrice_eqOn hd hp hslack hc hfull subset_rfl
    (meanSupport_subset_touchSet hd hp hslack)
  -- `S*` is the touching set of `p`
  have hmax : maxMoments v v' Sstar = touchSet M v p := ext fun x => by
    rw [mem_touchSet_iff hp, maxMoments, mem_ofPred_eq, convexRoof, convexRoof]
    exact and_congr_right fun _ => by
      rw [iInf_congr fun ν => integral_congr_ae (ν.2.1.mem.mono fun ω hω => hE hω)]
  rw [hmax]
  refine ⟨fun hopt => ?_, fun ⟨hsub, hM⟩ => optimal_of_condM hv hc touchSet_subset
    (Signal.meanSupport_nonempty.mono hsub) hM⟩
  have hslack' := h Sg hprior hopt
  have hsub := meanSupport_subset_touchSet hd hp hslack'
  exact ⟨hsub, condM_of_eqOn hd hp hslack' hc (tangentPrice_eqOn hd hp hslack' hc
    (hprior ▸ hfull) hsub subset_rfl)⟩

end main

end MomentPersuasion
