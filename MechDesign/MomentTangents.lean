/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import MechDesign.MomentLines
import MechDesign.TangentPrices

/-!
# Dworczak–Kolotilin (2024), Theorem 6 and Remark 1, in any dimension

Let `v` be continuously differentiable on the convex set `X` of moments, with derivative `v'`. For
a set `S` of moments, `tangentPrice v v' S` is DK's `p_S`, the upper envelope of the tangents to
`v` at the points of `S`. **Condition (M)** (`CondM`) for a signal has two parts:
* `p_S` is above `v`. DK extend `p_S` from `Ω` to `X` by its *convex roof* `x ↦ inf ∫ p_S dν` over
  beliefs `ν` with mean `x` (`convexRoof`), and ask that the roof be above `v`. That says exactly
  `v(E_ν ω) ≤ ∫ p_S dν` for every belief `ν` (`forall_belief_iff_le_convexRoof`), which is how
  we state it.
* `p_S(θ) = v m + v'(m)(θ - m)` at every pair `(θ, m)` in the support of the signal.

* **Theorem 6** (`optimal_iff_condM`): for a prior of full support on `Ω`, a signal is optimal iff
  (M) holds with `S` the support of its posterior means.
* **Remark 1** (`optimal_iff_maxMoments`), when `Ω = X`: given one optimal signal `π*`, a signal
  is optimal iff its means lie in `S* = {x | p_{supp π*_X}(x) = v x}` and (M) holds with `S*`.

**Proof, following DK (Appendix A.8).** *If*: `p_S` is a state price, exactly covering `v` at
almost every posterior, because tangents average to `v m`. *Only if*: every optimal signal pays in
full the price for moments `pM` of Theorem 5. So `pM` touches `v` at almost every mean `m`. The
tangent at `m` then lies below `pM` (`tangent_le`) and averages to `v m`, as `pM` does, so almost
every state after `m` lies on it. These are closed conditions, so they hold on the supports. Full
support pairs every state with a mean, so `p_S = pM` on `Ω`.
-/

open MeasureTheory Set ProbabilityTheory

namespace MomentPersuasion

set_option linter.unusedSectionVars false

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {M : Setting E} {v : E → ℝ}
  {v' : E → StrongDual ℝ E}

/-! ### Tangent prices and condition (M) -/

/-- DK's `p_S`: the upper envelope of the tangents to `v` at the points of `S`. -/
noncomputable def tangentPrice (v : E → ℝ) (v' : E → StrongDual ℝ E) (S : Set E) : E → ℝ :=
  lineSup S v fun x => v' x

/-- The **convex roof** of a price on the states (DK's extension to moments): the infimum of its
expected value over beliefs with a given mean. -/
noncomputable def convexRoof (M : Setting E) (p : E → ℝ) (x : E) : ℝ :=
  ⨅ ν : {ν : Measure E // IsBelief M.Ω ν ∧ ∫ ω, ω ∂ν = x}, ∫ ω, p ω ∂ν.1

/-- DK's **condition (M)** for a signal and a set `S` of moments. -/
structure CondM (M : Setting E) (v : E → ℝ) (v' : E → StrongDual ℝ E) (S : Set E)
    (Sg : Signal M) : Prop where
  le : ∀ ν, IsBelief M.Ω ν → v (∫ x, x ∂ν) ≤ ∫ x, tangentPrice v v' S x ∂ν
  tight : ∀ z ∈ Sg.π.support, tangentPrice v v' S z.1 = v z.2 + v' z.2 (z.1 - z.2)

/-- **`p` covers `v` at every belief iff its convex roof is above `v`** at every mean of a
belief. -/
lemma forall_belief_iff_le_convexRoof {p : E → ℝ} (hp : IsPayoff M.Ω p) :
    (∀ ν, IsBelief M.Ω ν → v (∫ x, x ∂ν) ≤ ∫ x, p x ∂ν) ↔
      ∀ ν, IsBelief M.Ω ν → v (∫ x, x ∂ν) ≤ convexRoof M p (∫ x, x ∂ν) := by
  obtain ⟨B, hB⟩ := hp.bdd
  refine ⟨fun h ν hν => ?_, fun h ν hν => (h ν hν).trans (ciInf_le
    (f := fun ν' : {ν' : Measure E // IsBelief M.Ω ν' ∧ ∫ ω, ω ∂ν' = ∫ ω, ω ∂ν} => ∫ ω, p ω ∂ν'.1)
    ⟨-B, ?_⟩ ⟨ν, hν, rfl⟩)⟩
  · have : Nonempty {ν' : Measure E // IsBelief M.Ω ν' ∧ ∫ ω, ω ∂ν' = ∫ ω, ω ∂ν} := ⟨⟨ν, hν, rfl⟩⟩
    exact le_ciInf fun ν' => (congrArg v ν'.2.2).symm.trans_le (h _ ν'.2.1)
  · rintro _ ⟨ν', rfl⟩
    have := ν'.2.1.isProb
    simpa using integral_mono_ae (integrable_const (-B)) (hp.integrable ν'.2.1)
      (ν'.2.1.mem.mono fun x hx => (abs_le.1 (hB x hx)).1)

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
lemma snd_mem_meanSupport {z : E × E} (hz : z ∈ Sg.π.support) : z.2 ∈ Sg.meanSupport := by
  rw [meanSupport, Measure.mem_support_iff_forall] at *
  exact fun U hU => (hz _ (continuous_snd.continuousAt.preimage_mem_nhds hU)).trans_le
    (Measure.le_map_apply measurable_snd.aemeasurable U)

/-- **Every state in the support of the prior is paired with some mean in the support of the
signal**: the support is compact, so its projection is closed, and it has full measure. -/
lemma exists_mem_support {θ : E} (hθ : θ ∈ Sg.prior.support) : ∃ m, (θ, m) ∈ Sg.π.support := by
  have hK : IsCompact (Prod.fst '' Sg.π.support) :=
    ((M.isCompact_Ω.prod M.isCompact_X).of_isClosed_subset Measure.isClosed_support
      (Measure.support_subset_of_isClosed (M.isCompact_Ω.isClosed.prod M.isCompact_X.isClosed)
        (Sg.state_mem.and Sg.mean_mem))).image continuous_fst
  have hae : Prod.fst '' Sg.π.support ∈ ae Sg.prior := by
    rw [prior, mem_ae_iff, Measure.map_apply measurable_fst hK.isClosed.isOpen_compl.measurableSet]
    exact measure_mono_null (fun z hz hzs => hz ⟨z, hzs, rfl⟩) Measure.measure_compl_support
  obtain ⟨z, hz, rfl⟩ := Measure.support_subset_of_isClosed hK.isClosed hae hθ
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

/-- **Theorem 6, "if"** (and Remark 1, "if"), for any prior: condition (M) with a nonempty
`S ⊆ X` makes the signal optimal, since `p_S` is a state price that exactly covers `v` at almost
every posterior. -/
theorem optimal_of_condM (hv : IsPayoff M.X v) (hc : ContinuousOn v' M.X) {S : Set E}
    (hS : S ⊆ M.X) (hne : S.Nonempty) {Sg : Signal M} (hM : CondM M v v' S Sg) :
    ∀ S' : Signal M, S'.prior = Sg.prior → S'.value v ≤ Sg.value v := by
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

/-! ### Theorem 6, "only if" -/

/-- **A tangent below a convex majorant**: if a convex `pM ≥ v` on `X` touches `v` at `x`, the
tangent to `v` at `x` stays below `pM` on `X`. Restrict to the segment from `x` to `y`. -/
lemma tangent_le {pM : E → ℝ} (hconv : ConvexOn ℝ univ pM) (hle : ∀ x ∈ M.X, v x ≤ pM x) {x : E}
    (hx : x ∈ M.X) (hd : HasFDerivWithinAt v (v' x) M.X x) (htouch : pM x = v x) {y : E}
    (hy : y ∈ M.X) : v x + v' x (y - x) ≤ pM y := by
  set γ : ℝ → E := fun t => x + t • (y - x)
  have hγ : MapsTo γ (Icc 0 1) M.X := fun t ht => M.convex_X.add_smul_sub_mem hx hy ht
  have hγd : HasDerivWithinAt γ (y - x) (Icc 0 1) 0 := by
    have := ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).smul_const (y - x)).const_add x
    rwa [one_smul] at this
  have hγ0 : γ 0 = x := by simp [γ]
  have hd' : HasFDerivWithinAt v (v' x) M.X (γ 0) := by rwa [hγ0]
  have h := MeanPersuasion.tangent_le (v := v ∘ γ) (v' := fun _ => v' x (y - x)) (pM := pM ∘ γ)
    (by simpa [γ, Function.comp_def, AffineMap.lineMap_apply, add_comm] using
      hconv.comp_affineMap (AffineMap.lineMap x y)) (fun t ht => hle _ (hγ ht))
    (x := 0) (by simp) (hd'.comp_hasDerivWithinAt 0 hγd hγ) (by simpa [hγ0]) (y := 1)
    (by simp)
  simpa [γ] using h

section touch

variable (hd : ∀ x ∈ M.X, HasFDerivWithinAt v (v' x) M.X x) (hc : ContinuousOn v' M.X)
  {pM : E → ℝ} (hconv : ConvexOn ℝ univ pM) (hpc : Continuous pM)
  (hle : ∀ x ∈ M.X, v x ≤ pM x) {Sg : Signal M}
  (hslack : ∀ᵐ m ∂Sg.meanLaw, v m = ∫ θ, pM θ ∂Sg.posterior m)
include hd hc hconv hpc hle hslack

/-- **A signal that pays the full cost of `pM` puts each mean where `pM` touches `v`, and its
states on the tangent there**: `v m ≤ pM m ≤ ∫ pM d(posterior) = v m` by Jensen, and the tangent
lies below `pM` with the same average. -/
lemma ae_touch : ∀ᵐ m ∂Sg.meanLaw, pM m = v m ∧
    ∀ᵐ θ ∂Sg.posterior m, pM θ = v m + v' m (θ - m) := by
  filter_upwards [hslack, integral_line (v := v) Sg (q := fun x => v' x), Sg.isBelief_meanLaw.mem,
    Sg.ae_isBelief_posterior, Sg.ae_mean_posterior] with m hs hline hmX hb hmean
  have := hb.isProb
  have hpi := integrable_of_continuous hpc hb
  have hJ := hconv.map_integral_le hpc.continuousOn isClosed_univ (ae_of_all _ fun _ => trivial)
    (hb.integrable_id M.isCompact_Ω) hpi
  simp only [hmean] at hJ
  have ht : pM m = v m := le_antisymm (hJ.trans_eq hs.symm) (hle m hmX)
  obtain ⟨hi, hint⟩ := hline hmX
  exact ⟨ht, ((integral_eq_iff_of_ae_le hi hpi (hb.mem.mono fun θ hθ => tangent_le hconv hle hmX
    (hd m hmX) ht (M.subset hθ))).1 (hint.trans hs)).mono fun θ h => h.symm⟩

/-- Touching holds on the support of the means, a closed set. -/
lemma touch_of_mem {m : E} (hm : m ∈ Sg.meanSupport) : pM m = v m := by
  have hvc : ContinuousOn v M.X := fun x hx => (hd x hx).continuousWithinAt
  have hcl : IsClosed (M.X ∩ (fun x => pM x - v x) ⁻¹' {0}) :=
    (hpc.continuousOn.sub hvc).preimage_isClosed_of_isClosed M.isCompact_X.isClosed
      isClosed_singleton
  have := (Measure.support_subset_of_isClosed hcl (by
    filter_upwards [ae_touch hd hc hconv hpc hle hslack, Sg.isBelief_meanLaw.mem] with x hx hX
    exact ⟨hX, by simp [hx.1]⟩) hm).2
  simpa [sub_eq_zero] using this

/-- States lie on the tangent at their mean, at every pair in the support of the signal. -/
lemma tangent_of_mem {z : E × E} (hz : z ∈ Sg.π.support) :
    z.1 ∈ M.Ω ∧ pM z.1 = v z.2 + v' z.2 (z.1 - z.2) := by
  have hvc : ContinuousOn v M.X := fun x hx => (hd x hx).continuousWithinAt
  have hsnd : MapsTo Prod.snd (M.Ω ×ˢ M.X) M.X := fun z hz => hz.2
  have hcont : ContinuousOn (fun z : E × E => pM z.1 - (v z.2 + v' z.2 (z.1 - z.2)))
      (M.Ω ×ˢ M.X) :=
    (hpc.comp continuous_fst).continuousOn.sub ((hvc.comp continuousOn_snd hsnd).add
      ((hc.comp continuousOn_snd hsnd).clm_apply (continuous_fst.sub continuous_snd).continuousOn))
  have hcl : IsClosed ((M.Ω ×ˢ M.X) ∩ (fun z : E × E =>
      pM z.1 - (v z.2 + v' z.2 (z.1 - z.2))) ⁻¹' {0}) :=
    hcont.preimage_isClosed_of_isClosed (M.isCompact_Ω.isClosed.prod M.isCompact_X.isClosed)
      isClosed_singleton
  obtain ⟨hzm, hz0⟩ := Measure.support_subset_of_isClosed hcl
    ((Signal.ae_iff_ae_posterior hcl.measurableSet).2 (by
      filter_upwards [ae_touch hd hc hconv hpc hle hslack, Sg.isBelief_meanLaw.mem,
        Sg.ae_isBelief_posterior] with m hm hmX hb
      filter_upwards [hm.2, hb.mem] with θ hθ hθΩ
      exact ⟨⟨hθΩ, hmX⟩, by simp [hθ]⟩)) hz
  exact ⟨hzm.1, sub_eq_zero.1 hz0⟩

/-- **`p_S = pM` on the states**, for a prior of full support, whenever `S` contains the support of
the means and `pM` touches `v` on `S`: tangents at touching points lie below `pM`, and every state
is paired with a mean whose tangent reaches `pM`. -/
lemma tangentPrice_eqOn (hfull : M.Ω ⊆ Sg.prior.support) {S : Set E} (hS : Sg.meanSupport ⊆ S)
    (hSX : S ⊆ M.X) (hT : ∀ x ∈ S, pM x = v x) : EqOn (tangentPrice v v' S) pM M.Ω :=
  fun ω hω => by
    obtain ⟨m, hm⟩ := Sg.exists_mem_support (hfull hω)
    have hmS := hS (Signal.snd_mem_meanSupport hm)
    have : Nonempty S := ⟨⟨m, hmS⟩⟩
    have hbelow : ∀ x : S, v x + v' x (ω - x) ≤ pM ω := fun x =>
      tangent_le hconv hle (hSX x.2) (hd x (hSX x.2)) (hT x x.2) (M.subset hω)
    refine le_antisymm (ciSup_le hbelow) ?_
    rw [(tangent_of_mem hd hc hconv hpc hle hslack hm).2]
    exact le_ciSup (f := fun x : S => v x + v' x (ω - x))
      ⟨pM ω, by rintro _ ⟨x, rfl⟩; exact hbelow x⟩ ⟨m, hmS⟩

/-- `p_S = pM` on the states gives condition (M). -/
lemma condM_of_eqOn (hsp : ∀ ν, IsBelief M.Ω ν → v (∫ x, x ∂ν) ≤ ∫ x, pM x ∂ν) {S : Set E}
    (h : EqOn (tangentPrice v v' S) pM M.Ω) : CondM M v v' S Sg :=
  ⟨fun ν hν => (hsp ν hν).trans_eq (integral_congr_ae (hν.mem.mono fun x hx => (h hx).symm)),
    fun z hz => by
      obtain ⟨h1, h2⟩ := tangent_of_mem hd hc hconv hpc hle hslack hz
      rw [h h1, h2]⟩

end touch

variable {μ : Measure E} (hμ : IsBelief M.Ω μ) (hv : IsPayoff M.X v)
  (hd : ∀ x ∈ M.X, HasFDerivWithinAt v (v' x) M.X x) (hc : ContinuousOn v' M.X)
include hμ hv hd hc

/-- **The price for moments of Theorem 5** for a continuously differentiable `v`: a convex state
price above `v` on `X` that exactly covers every optimal signal. -/
lemma exists_tight_price : ∃ pM : E → ℝ, ConvexOn ℝ univ pM ∧ Continuous pM ∧
    (∀ x ∈ M.X, v x ≤ pM x) ∧ IsStatePrice M v pM ∧ ∀ Sg : Signal M, Sg.prior = μ →
      (∀ S' : Signal M, S'.prior = μ → S'.value v ≤ Sg.value v) →
        ∀ᵐ m ∂Sg.meanLaw, v m = ∫ θ, pM θ ∂Sg.posterior m := by
  -- the mean value inequality makes `v` Lipschitz
  obtain ⟨L, hL⟩ := exists_slope_bound hc
  have hLip : LipschitzOnWith L v M.X :=
    M.convex_X.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le hd hL
  obtain ⟨p, hp, hopt⟩ := exists_optimal_statePrice hμ hv hLip
  obtain ⟨pM, _, -, ⟨hconv, hlip, hle⟩, -, h⟩ := momentPrice_spec hμ hv hLip hp hopt
  have hsp := isStatePrice_of_convexOn (hconv.subset (subset_univ _) M.convex_X)
    hlip.continuous.measurable hlip.continuous.continuousOn hlip.lipschitzOnWith hle
  exact ⟨pM, hconv, hlip.continuous, hle, hsp, fun Sg hS hSopt =>
    (Signal.value_eq_iff hv hsp).1 (hS ▸ (h Sg hS hSopt).1)⟩

/-- **Theorem 6** of Dworczak–Kolotilin, for moments in any dimension: for `v` continuously
differentiable on `X` and a prior of full support on `Ω`, a signal is optimal if and only if
condition (M) holds with `S` the support of its posterior means. -/
theorem optimal_iff_condM (hfull : M.Ω ⊆ μ.support) {Sg : Signal M} (hS : Sg.prior = μ) :
    (∀ S' : Signal M, S'.prior = μ → S'.value v ≤ Sg.value v) ↔
      CondM M v v' Sg.meanSupport Sg := by
  refine ⟨fun hopt => ?_, fun hM S' hS' => optimal_of_condM hv hc Signal.meanSupport_subset
    Signal.meanSupport_nonempty hM S' (hS'.trans hS.symm)⟩
  obtain ⟨pM, hconv, hpc, hle, hsp, h⟩ := exists_tight_price hμ hv hd hc
  have hslack := h Sg hS hopt
  exact condM_of_eqOn hd hc hconv hpc hle hslack hsp.le (tangentPrice_eqOn hd hc hconv hpc hle
    hslack (hS ▸ hfull) subset_rfl Signal.meanSupport_subset fun _ hx =>
      touch_of_mem hd hc hconv hpc hle hslack hx)

/-- DK's **maximal set of optimal moments**, `S* = {x ∈ X | p_{supp π*_X}(x) = v x}`, built from
one optimal signal `π*`. -/
def maxMoments (v : E → ℝ) (v' : E → StrongDual ℝ E) (Sstar : Signal M) : Set E :=
  {x | x ∈ M.X ∧ tangentPrice v v' Sstar.meanSupport x = v x}

/-- **Remark 1** of Dworczak–Kolotilin, when every moment is a state (`Ω = X`): given one optimal
signal `π*`, a signal is optimal if and only if its posterior means lie in `S*` and condition (M)
holds with `S = S*`. -/
theorem optimal_iff_maxMoments (hΩX : M.Ω = M.X) (hfull : M.Ω ⊆ μ.support) {Sstar : Signal M}
    (hSstar : Sstar.prior = μ)
    (hstar : ∀ S' : Signal M, S'.prior = μ → S'.value v ≤ Sstar.value v) {Sg : Signal M}
    (hS : Sg.prior = μ) :
    (∀ S' : Signal M, S'.prior = μ → S'.value v ≤ Sg.value v) ↔
      Sg.meanSupport ⊆ maxMoments v v' Sstar ∧ CondM M v v' (maxMoments v v' Sstar) Sg := by
  obtain ⟨pM, hconv, hpc, hle, hsp, h⟩ := exists_tight_price hμ hv hd hc
  -- `S*` is the set where `pM` touches `v`
  have hslack := h Sstar hSstar hstar
  have hE := tangentPrice_eqOn hd hc hconv hpc hle hslack (hSstar ▸ hfull) subset_rfl
    Signal.meanSupport_subset fun _ hx => touch_of_mem hd hc hconv hpc hle hslack hx
  have hmem : ∀ x, x ∈ maxMoments v v' Sstar ↔ x ∈ M.X ∧ pM x = v x := fun x =>
    and_congr_right fun hx => by rw [hE (hΩX ▸ hx)]
  refine ⟨fun hopt => ?_, fun ⟨hsub, hM⟩ S' hS' => optimal_of_condM hv hc (fun x hx => hx.1)
    (Signal.meanSupport_nonempty.mono hsub) hM S' (hS'.trans hS.symm)⟩
  have hslack' := h Sg hS hopt
  have hsub : Sg.meanSupport ⊆ maxMoments v v' Sstar := fun x hx => (hmem x).2
    ⟨Signal.meanSupport_subset hx, touch_of_mem hd hc hconv hpc hle hslack' hx⟩
  exact ⟨hsub, condM_of_eqOn hd hc hconv hpc hle hslack' hsp.le (tangentPrice_eqOn hd hc hconv hpc
    hle hslack' (hS ▸ hfull) hsub (fun x hx => hx.1) fun x hx => ((hmem x).1 hx).2)⟩

end MomentPersuasion
