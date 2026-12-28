/-
Copyright (c) 2026. Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Measurable choice of slopes

Dworczak–Kolotilin (2024, Lemma 7) choose a supporting slope measurably by projecting `0` onto a
convex set of slopes and quoting the measurable maximum theorem. We prove what is needed.

* **Unique minimisers are measurable** (`measurable_of_unique_min`). Let `F x` be the sections of a
  closed set in `X × K`, with `K` compact, and let `q x` be the only minimiser of a continuous `φ`
  on `F x`. Then `q` is Borel. For closed `C`, "some `k ∈ F x ∩ C` has `φ k ≤ a`" is a closed
  condition on `x`, a projection along `K` (`isClosed_reach`), and `q x ∈ C` iff this holds for
  every rational `a ≥ φ (q x)`.
* **A measurable selection of functionals** (`exists_measurable_functional`). A family of convex,
  nonempty sets of functionals in a ball of the dual of a separable space, with weak-* closed graph,
  has a selection `q` with `x ↦ q x y` measurable for every `y`. Minimise `φ r = ∑ (r uₙ)²` for a
  sequence `uₙ` that separates functionals (`energy`): it is weak-* continuous on the ball, and by
  the parallelogram identity two minimisers have the same values at every `uₙ`.
* In finite dimensions such a `q` is Borel (`measurable_of_forall_apply`).
-/

open MeasureTheory Set Topology

namespace MeanPersuasion

/-! ### Unique minimisers are measurable -/

section argmin

variable {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K]
  {F : Set (X × K)} {φ : K → ℝ}

/-- The points `x` at which some `k ∈ F x ∩ C` has `φ k ≤ a`. -/
def reach (F : Set (X × K)) (φ : K → ℝ) (C : Set K) (a : ℝ) : Set X :=
  {x | ∃ k ∈ C, (x, k) ∈ F ∧ φ k ≤ a}

/-- Reaching a level is a closed condition: a projection along the compact space `K`. -/
lemma isClosed_reach (hF : IsClosed F) (hφ : Continuous φ) {C : Set K} (hC : IsClosed C) (a : ℝ) :
    IsClosed (reach F φ C a) := by
  convert isClosedMap_fst_of_compactSpace _ ((hF.inter (hC.preimage continuous_snd)).inter
    (isClosed_le (hφ.comp continuous_snd) (continuous_const (y := a)))) using 1
  ext x
  constructor
  · rintro ⟨k, hk, hF, ha⟩; exact ⟨(x, k), ⟨⟨hF, hk⟩, ha⟩, rfl⟩
  · rintro ⟨⟨x, k⟩, ⟨⟨hF, hk⟩, ha⟩, rfl⟩; exact ⟨k, hk, hF, ha⟩

/-- If `C` reaches every rational level above `c` at `x`, it reaches `c` itself: take a cheapest
point of the compact set `F x ∩ C`. -/
lemma mem_reach_of_forall_rat (hF : IsClosed F) (hφ : Continuous φ) {C : Set K} (hC : IsClosed C)
    {x : X} {c : ℝ} (h : ∀ a : ℚ, c ≤ a → x ∈ reach F φ C a) : x ∈ reach F φ C c := by
  have hcomp : IsCompact {k | k ∈ C ∧ (x, k) ∈ F} :=
    (hC.inter (hF.preimage (Continuous.prodMk_right x))).isCompact
  obtain ⟨a, ha⟩ := exists_rat_gt c
  obtain ⟨k₀, hk₀C, hk₀, -⟩ := h a ha.le
  obtain ⟨k, ⟨hkC, hk⟩, hkmin⟩ := hcomp.exists_isMinOn ⟨k₀, hk₀C, hk₀⟩ hφ.continuousOn
  refine ⟨k, hkC, hk, le_of_forall_gt_imp_ge_of_dense fun b hb => ?_⟩
  obtain ⟨a, ha, hab⟩ := exists_rat_btwn hb
  obtain ⟨k', hk'C, hk', hle⟩ := h a ha.le
  exact ((hkmin ⟨hk'C, hk'⟩).trans hle).trans hab.le

/-- **The unique minimiser of a continuous function on the sections of a closed set is Borel.** -/
theorem measurable_of_unique_min [MeasurableSpace X] [BorelSpace X] [MeasurableSpace K]
    [BorelSpace K] (hF : IsClosed F) (hφ : Continuous φ) {q : X → K} (hq : ∀ x, (x, q x) ∈ F)
    (hmin : ∀ x k, (x, k) ∈ F → φ k ≤ φ (q x) → k = q x) : Measurable q := by
  refine measurable_of_isClosed fun C hC => ?_
  -- `q x ∈ C` iff `C` reaches every rational level that `K` reaches
  have hset : q ⁻¹' C = ⋂ a : ℚ, ((reach F φ univ a)ᶜ ∪ reach F φ C a) := by
    ext x
    simp only [mem_preimage, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · refine fun hx a => or_iff_not_imp_left.2 fun h => ?_
      obtain ⟨k, -, hk, ha⟩ := not_not.1 h
      refine ⟨q x, hx, hq x, ?_⟩
      by_contra hlt
      exact hlt ((hmin x k hk (ha.trans (not_le.1 hlt).le)) ▸ ha)
    · intro h
      obtain ⟨k, hkC, hk, hle⟩ := mem_reach_of_forall_rat hF hφ hC fun a ha =>
        (h a).resolve_left fun hn => hn ⟨q x, trivial, hq x, ha⟩
      exact hmin x k hk hle ▸ hkC
  rw [hset]
  exact .iInter fun a => (isClosed_reach hF hφ isClosed_univ _).measurableSet.compl.union
    (isClosed_reach hF hφ hC _).measurableSet

end argmin

/-! ### An energy that singles out one functional -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **separating sequence** with `‖uₙ‖ ≤ 2⁻ⁿ`: only the zero functional vanishes on it. -/
lemma exists_separating [SecondCountableTopology E] : ∃ u : ℕ → E, (∀ n, ‖u n‖ ≤ (1 / 2) ^ n) ∧
    ∀ r : StrongDual ℝ E, (∀ n, r (u n) = 0) → r = 0 := by
  set d := TopologicalSpace.denseSeq E
  have hpos : ∀ n, 0 < (1 + ‖d n‖)⁻¹ * (1 / 2 : ℝ) ^ n := fun n => by positivity
  refine ⟨fun n => ((1 + ‖d n‖)⁻¹ * (1 / 2) ^ n) • d n, fun n => ?_, fun r hr => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (hpos n).le, mul_right_comm]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  · refine ContinuousLinearMap.ext_on (TopologicalSpace.denseRange_denseSeq E |>.mono ?_ : Dense
      (Submodule.span ℝ (range d) : Set E)) ?_
    · exact Submodule.subset_span
    · rintro _ ⟨n, rfl⟩
      have := hr n
      rw [map_smul, smul_eq_mul] at this
      simpa using (mul_eq_zero.1 this).resolve_left (hpos n).ne'

/-- The **energy** `∑ (r uₙ)²` of a functional along a sequence. -/
noncomputable def energy (u : ℕ → E) (r : StrongDual ℝ E) : ℝ := ∑' n, r (u n) ^ 2

section energy

variable {u : ℕ → E} (hu : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n)
include hu

lemma sq_apply_le {L : ℝ} {r : StrongDual ℝ E} (hr : ‖r‖ ≤ L) (n : ℕ) :
    r (u n) ^ 2 ≤ L ^ 2 * (1 / 4) ^ n := by
  have hL : 0 ≤ L := (norm_nonneg r).trans hr
  have h : |r (u n)| ≤ L * (1 / 2) ^ n := (r.le_of_opNorm_le hr _).trans (by gcongr; exact hu n)
  calc r (u n) ^ 2 = |r (u n)| ^ 2 := (sq_abs _).symm
    _ ≤ (L * (1 / 2) ^ n) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num

lemma summable_energy (r : StrongDual ℝ E) : Summable fun n => r (u n) ^ 2 :=
  .of_nonneg_of_le (fun _ => sq_nonneg _) (sq_apply_le hu le_rfl)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- **Two functionals of equal energy, no greater than that of their midpoint, are equal**: by the
parallelogram identity their difference has zero energy. -/
lemma eq_of_energy_le (hsep : ∀ r : StrongDual ℝ E, (∀ n, r (u n) = 0) → r = 0)
    {r s : StrongDual ℝ E} (h : energy u r = energy u s)
    (hmid : energy u r ≤ energy u ((1 / 2 : ℝ) • r + (1 / 2 : ℝ) • s)) : r = s := by
  have hpar : energy u ((1 / 2 : ℝ) • r + (1 / 2 : ℝ) • s) + 1 / 4 * energy u (r - s) =
      1 / 2 * energy u r + 1 / 2 * energy u s := by
    simp only [energy, ← tsum_mul_left]
    rw [← (summable_energy hu _).tsum_add ((summable_energy hu _).mul_left _),
      ← ((summable_energy hu r).mul_left _).tsum_add ((summable_energy hu s).mul_left _)]
    refine tsum_congr fun n => ?_
    simp; ring
  have hz : energy u (r - s) ≤ 0 := by linarith
  refine sub_eq_zero.1 (hsep _ fun n => ?_)
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
    (((summable_energy hu _).le_tsum n fun _ _ => sq_nonneg _).trans hz) (sq_nonneg _))

end energy

/-! ### Measurable selection of functionals -/

/-- The ball of radius `L` in the dual, with the weak-* topology. -/
abbrev DualBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℝ) : Type _ :=
  (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) L : Set (WeakDual ℝ E))

/-- The functional of a point of the ball. -/
noncomputable def DualBall.fn {L : ℝ} (k : DualBall E L) : StrongDual ℝ E :=
  WeakDual.toStrongDual k.1

lemma DualBall.exists_fn_eq {L : ℝ} {r : StrongDual ℝ E} (hr : ‖r‖ ≤ L) :
    ∃ k : DualBall E L, k.fn = r :=
  ⟨⟨StrongDual.toWeakDual r, mem_closedBall_zero_iff.2 hr⟩, rfl⟩

section DualBall

variable {L : ℝ}

instance : CompactSpace (DualBall E L) :=
  isCompact_iff_compactSpace.1 (WeakDual.isCompact_closedBall 0 L)

lemma DualBall.norm_le (k : DualBall E L) : ‖k.fn‖ ≤ L :=
  mem_closedBall_zero_iff.1 k.2

/-- Evaluation at a point is weak-* continuous. -/
lemma DualBall.continuous_apply (y : E) : Continuous fun k : DualBall E L => k.fn y :=
  (WeakDual.eval_continuous y).comp continuous_subtype_val

lemma continuous_energy {u : ℕ → E} (hu : ∀ n, ‖u n‖ ≤ (1 / 2) ^ n) :
    Continuous fun k : DualBall E L => energy u k.fn :=
  continuous_tsum (fun n => (DualBall.continuous_apply (u n)).pow 2)
    ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (L ^ 2)) fun n k => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_apply_le hu k.norm_le n

/-- **Measurable selection of functionals.** Let `F x` be nonempty convex sets of functionals,
within the ball of radius `L` in the dual of a separable space, whose graph is weak-* closed. Then
some selection `q x ∈ F x` has `x ↦ q x y` measurable for every `y`. -/
theorem exists_measurable_functional [SecondCountableTopology E] {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (F : X → Set (StrongDual ℝ E)) (hconv : ∀ x, Convex ℝ (F x))
    (hne : ∀ x, ∃ r ∈ F x, ‖r‖ ≤ L) (hcl : IsClosed {z : X × DualBall E L | z.2.fn ∈ F z.1}) :
    ∃ q : X → StrongDual ℝ E, (∀ x, q x ∈ F x ∧ ‖q x‖ ≤ L) ∧ ∀ y, Measurable fun x => q x y := by
  obtain ⟨u, hu, hsep⟩ := exists_separating (E := E)
  -- choose the functional of least energy in `F x`
  have hex : ∀ x, ∃ k : DualBall E L, k.fn ∈ F x ∧
      ∀ k' : DualBall E L, k'.fn ∈ F x → energy u k.fn ≤ energy u k'.fn := fun x => by
    obtain ⟨r, hr, hrL⟩ := hne x
    obtain ⟨k₀, rfl⟩ := DualBall.exists_fn_eq hrL
    obtain ⟨k, hk, hmin⟩ := (hcl.preimage (Continuous.prodMk_right x)).isCompact.exists_isMinOn
      ⟨k₀, hr⟩ (continuous_energy hu).continuousOn
    exact ⟨k, hk, fun k' hk' => hmin hk'⟩
  choose q hq hmin using hex
  refine ⟨fun x => (q x).fn, fun x => ⟨hq x, (q x).norm_le⟩, fun y => ?_⟩
  let : MeasurableSpace (DualBall E L) := borel _
  have : BorelSpace (DualBall E L) := ⟨rfl⟩
  refine (DualBall.continuous_apply y).measurable.comp
    (measurable_of_unique_min hcl (continuous_energy hu) hq fun x k hk hle => ?_)
  -- the midpoint of two minimisers is in `F x`, so they coincide
  have hhalf : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hball := (convex_closedBall (0 : StrongDual ℝ E) L) (mem_closedBall_zero_iff.2 k.norm_le)
    (mem_closedBall_zero_iff.2 (q x).norm_le) hhalf.1 hhalf.1 hhalf.2
  obtain ⟨k', hk'⟩ := DualBall.exists_fn_eq (mem_closedBall_zero_iff.1 hball)
  have hmid : k'.fn ∈ F x := hk' ▸ hconv x hk (hq x) hhalf.1 hhalf.1 hhalf.2
  have heq := le_antisymm hle (hmin x k hk)
  have := eq_of_energy_le hu hsep heq (hk' ▸ heq.trans_le (hmin x k' hmid))
  exact Subtype.ext (WeakDual.toStrongDual.injective this)

end DualBall

/-- **In finite dimensions a functional-valued map is Borel once its values at each point are**. -/
lemma measurable_of_forall_apply [FiniteDimensional ℝ E] {X : Type*} [MeasurableSpace X]
    {q : X → StrongDual ℝ E} (h : ∀ y, Measurable fun x => q x y) : Measurable q := by
  set b := Module.finBasis ℝ E
  have hq : q = fun x => ∑ i, q x (b i) • (b.coord i).toContinuousLinearMap := by
    ext x y
    conv_lhs => rw [← b.sum_repr y, map_sum]
    simp [mul_comm]
  rw [hq]
  exact Finset.measurable_sum _ fun i _ => (h (b i)).smul_const _

end MeanPersuasion
