# MechDesign — a small, machine-checked mechanism-design library in Lean 4

A compact Lean 4 / Mathlib formalisation of core results in mechanism and information
design. Every theorem listed below is fully proved: there is no `sorry`, and `#print axioms`
shows only Lean's standard `propext`, `Classical.choice` and `Quot.sound`. The statements have
been red-teamed against their natural-language descriptions. Where a formal statement is a
special case of the paper's result, or carries an extra hypothesis, this README says so under
**Scope**.

| Benchmark | File | Main statements |
|---|---|---|
| **Myerson (1981)**: Myerson's lemma, revenue equivalence | `Myerson.lean` | `Myerson.Mech.IC_iff`, `Mech.IC.envelope`, `Mech.revenue_equivalence` |
| Revenue = virtual surplus; posted price optimal under regularity | `Myerson.lean` | `Myerson.revenue_eq_virtualSurplus`, `revenue_le`, `postedPrice_optimal` |
| **Riley–Zeckhauser (1983)**: posted prices optimal for any continuous density | `Ironing.lean` | `Ironing.exists_postedPrice_optimal`, `revenue_postedPrice` |
| **Myerson (1981)**: optimal auction, n bidders, **any continuous positive prior** (ironing) | `Hull.lean`, `Ironing.lean`, `Auction.lean` | `Auction.exists_optimal_auction`, `ironed_optimal`, `myerson_optimal` |
| Existence of ironings (convex hull in quantile coordinates) | `Hull.lean` | `Ironing.exists_ironed` |
| Uniqueness of the ironing a.e. | `Ironing.lean` | `Ironing.Ironed.ae_eq` |
| **Bulow–Roberts (1989)**: the hull is the concave hull of the revenue curve | `RevenueCurve.lean` | `Ironing.hull_eq_concaveHull`, `fslope_hull_eq_slope` |
| **Doval–Skreta (2022)**: the revelation step behind canonical mechanisms | `DovalSkreta.lean` | `Play.canonical_IC`, `canonical_outcome_eq`, `canonical_posterior`, `canonical_bayesPlausible`, `toCanonical_IC`, `toCanonical_exit` |
| **Doval–Skreta (2022)**: canonical mechanisms are without loss under limited commitment, T periods | `LimitedCommitment.lean` | `DovalSkreta.canonical_isEquilibrium`, `canonical_truthful`, `AnyPlay.canonical_spec`, `AnyPlay.le_of_canonical_le`, `outside_le_agentValue` |
| Lagrangian strong duality over a compact convex set | `Duality.lean` | `Duality.strong_duality` |
| **Persuasion LP duality with state prices** (after Kolotilin 2018; Dworczak–Kolotilin) | `Persuasion.lean` | `Persuasion.value_eq_iInf_DK`, `value_eq_iInf`, `dk_weak`, `price_isDKPrice` |
| **Kolotilin (2018); Dworczak–Martini (2019)**: strong persuasion duality, continuum of states (posterior-mean case of Dworczak–Kolotilin 2024) | `MeanDuality.lean` | `MeanPersuasion.strong_duality`, `PosteriorMeans.value_le`, `Signal.value_le_priceValue`, `priceValue_of_convexOn` |
| **Strassen (1965) on [0, 1]**: every distribution of posterior means comes from a signal; an optimal signal exists | `Strassen.lean` | `MeanPersuasion.PosteriorMeans.exists_signal`, `exists_optimal_signal` |
| **The best price exists** for Lipschitz V (dual attainment; the one-dimensional case of Dworczak–Kolotilin 2024, Corollary 2 and Theorem 5) | `PriceAttainment.lean` | `MeanPersuasion.exists_optimal_price` |
| **Dworczak–Kolotilin (2024)** in any dimension: Theorem 1 (moment persuasion), complementary slackness, verification | `MomentSignals.lean` | `MomentPersuasion.Signal.value_le`, `Signal.ae_mean_posterior`, `Signal.value_eq_iff`, `Signal.optimal_of_slack` |
| **Dworczak–Kolotilin (2024)** in any dimension: Theorem 2 (no gap, an optimal signal exists) and Corollary 1, moment persuasion | `MomentDuality.lean` | `MomentPersuasion.exists_optimal_signal`, `complementary_slackness`, `exists_isStatePrice_le` |
| **Dworczak–Kolotilin (2024)** in any dimension: Theorem 3 (dual attainment iff bounded steepness) | `MomentAttainment.lean` | `MomentPersuasion.dual_attainment_tfae` |
| **Dworczak–Kolotilin (2024)** in any dimension: Lemma 7, Theorems 4–5, Corollary 2 (prices for moments, with measurable slopes) | `MomentLines.lean`, `MeasurableSlopes.lean` | `MomentPersuasion.momentPrice_spec`, `momentPrice_spec_borel`, `IsStatePrice.exists_line`, `IsStatePrice.exists_measurable_lines_roof`, `MeanPersuasion.exists_measurable_functional`, `concaveClosure_lip`, `exists_optimal_statePrice`, `optimal_of_momentPrice`, `optimal_of_lines` |
| **Dworczak–Kolotilin (2024)** in any dimension: Theorem 6, Remark 1 (prices from tangents) | `MomentTangents.lean` | `MomentPersuasion.optimal_iff_condM`, `optimal_iff_maxMoments`, `optimal_of_condM` |
| **Dworczak–Kolotilin**, continuum of states: weak duality and the verification theorem (sufficiency of complementary slackness) | `MeanPersuasion.lean` | `MeanPersuasion.Signal.value_le`, `Signal.optimal_of_slack`, `full_optimal`, `silent_optimal` |
| **Dworczak–Kolotilin (2024)**, Theorems 1–2 and Corollary 1, with state prices | `StatePrices.lean` | `MeanPersuasion.Signal.value_le_statePrice`, `exists_optimal_signal_stateValue`, `complementary_slackness` |
| **Dworczak–Kolotilin (2024)**, Theorem 3: dual attainment iff bounded steepness | `DualAttainment.lean` | `MeanPersuasion.dual_attainment_tfae`, `gale` |
| **Dworczak–Kolotilin (2024)**, Theorems 4–5, Lemma 7 and Corollary 2: prices for moments | `MomentPrices.lean` | `MeanPersuasion.momentPrice_spec`, `optimal_of_momentPrice`, `optimal_of_momentSlope`, `concaveClosure_lip`, `exists_optimal_statePrice`, `IsStatePrice.exists_line` |
| **Dworczak–Kolotilin (2024)**, Theorem 6 and Remark 1: prices from tangent lines | `TangentPrices.lean` | `MeanPersuasion.optimal_iff_condM`, `optimal_iff_maxMoments`, `optimal_of_condM` |

## What is formalised

### Myerson: one buyer
A single buyer has a value θ ∈ [a, b] and quasilinear utility θq − t.
* **Myerson's lemma.** A direct mechanism (q, t) is incentive compatible iff q is nondecreasing
  and U(θ) = U(a) + ∫ₐ^θ q.
* **Revenue equivalence.** This follows as a corollary.
* **Revenue = virtual surplus.** For a continuous f with ∫ₐᵇ f = 1 and CDF F, revenue equals
  ∫ q·J − U(a), where J(θ) = θf(θ) − (1 − F(θ)) = φ(θ)f(θ).
* **Myerson's bound.** Every IC, IR mechanism with allocation probabilities in [0, 1] earns at
  most ∫ max(J, 0). If J single-crosses zero at p, the posted price p attains that bound.

### Ironing
* **The key identity.** A nondecreasing allocation Q : [a, b] → [0, 1] is an *average of
  threshold rules*: ∫ₐᵇ Q g = ∫₀¹ (∫ from p(s) to b of g) ds (`integral_mul_eq_threshold`).
* **One buyer, any continuous density (Riley–Zeckhauser).** Each tail ∫ₚᵇ J is the revenue
  p(1 − F(p)) of the posted price p (`revenue_postedPrice`). So some posted price beats every
  IC, IR mechanism (`exists_postedPrice_optimal`), with no regularity assumption.
* **n bidders (Myerson §6).** A score φ̄ *irons* the virtual value when:
  * φ̄ is monotone;
  * the gap D(p) = ∫ₐᵖ (J − φ̄ f) is ≥ 0 and vanishes at b;
  * φ̄ is flat wherever D > 0 (`Ironed`).

  For any monotone allocation Q with values in [0, 1], the gap term ∫ Q (J − φ̄ f) is ≤ 0
  (`gapTerm_nonpos`). It is
  exactly 0 when the allocation depends on the type only through φ̄ (`gapTerm_eq_zero`):
  a threshold never lies inside an ironing interval.
* **The ironed auction is optimal** (`ironed_optimal`). The highest nonnegative ironed virtual
  value wins, at the threshold price. The regular case is a corollary (`myerson_optimal`),
  since a monotone virtual value irons itself with zero gap (`ironed_virtualValue`).
* **Every density admits an ironing** (`exists_ironed`). Measure types by their quantile F
  and call a function *F-convex* if it is convex in that coordinate.
  * The ironed revenue curve Ĝ is the largest F-convex function below G(p) = ∫ₐᵖ J, and φ̄
    is its right F-slope on [a, b) (`ironedValue_ironed`).
  * φ̄ is monotone and bounded (three-chord lemma), and Ĝ(p) = ∫ₐᵖ φ̄ f by a weighted
    version of the `Supports` lemma (`FSupports.sub_eq`).
  * Where Ĝ < G, a short chord still lies below G, so maximality forces Ĝ to be that chord,
    and φ̄ is flat there (`HullSetting.flat`).
* **The ironing is unique a.e.** (`Ironed.ae_eq`). Two ironings φ, ψ of the same continuous
  positive density agree a.e. on [a, b]. The gap integrands differ by (φ − ψ) f, so
  ∫ (φ − ψ)² f is a sum of four gap terms: two vanish by complementary slackness, two are ≤ 0
  by the ironing bound (a bounded monotone score is a rescaled allocation).
* **It is the textbook ironing** (`hull_eq_concaveHull`). Selling with probability q takes the
  price P(q) = F⁻¹(1 − q) and earns R(q) = q P(q). Since G(p) = a − R(1 − F(p)), the type-space
  hull is Ĝ(p) = a − R̄(1 − F(p)), where R̄ is the least concave majorant of R on [0, 1]. Every
  chord slope of Ĝ in quantile coordinates is a chord slope of R̄ (`fslope_hull_eq_slope`). In
  this chord sense, the ironed virtual value is marginal ironed revenue.
* **Myerson's optimal auction exists for every continuous positive prior**
  (`exists_optimal_auction`): no regularity assumption and no assumed ironing.

### Myerson's auction: the n-bidder machinery
* **Interim rules.** Bidder i's *interim* rule averages its allocation and payment over the
  other bidders' types, so each interim rule is a one-buyer mechanism.
* **Resampling** (`map_update`). Redrawing one bidder's type leaves the product law unchanged.
* **Revenue against any score** (`revenue_eq_score`).
  E[revenue] = E[Σᵢ qᵢ hᵢ(θᵢ)] + Σᵢ ∫ₐᵇ Qᵢ(Jᵢ − hᵢ fᵢ) − Σᵢ Uᵢ(a).
* **DSIC ⇒ BIC** (`bic_of_dsic`). A highest-score auction with monotone scores is
  dominant-strategy IC slice by slice; averaging gives Bayesian incentive compatibility
  (`highestScore_properties`).

### Doval–Skreta
We formalise the **one-shot revelation step** behind Doval–Skreta's canonical mechanisms, with
finite types, messages and allocations.
* **The setting.** Take any mechanism and any best-responding agent strategy. Relabel each
  public outcome by (the principal's posterior, the allocation).
* **The resulting canonical mechanism:**
  * is incentive compatible (`canonical_IC`);
  * gives every type the same distribution of (allocation, posterior), so every player's
    payoff is unchanged (`canonical_outcome_eq`);
  * is self-consistent: announcing β induces posterior β (`canonical_posterior`);
  * is Bayes plausible (`canonical_bayesPlausible`).
* **Posteriors are beliefs** (`post_isDist`). On path the posterior is given by Bayes' rule.
  After an outcome of probability zero, where Bayes' rule is silent, the principal keeps her
  prior (`post_offPath`).
* **The canonical play** (`toCanonical m₀`) keeps an exit option. The agent reports a type or
  exits; exiting relabels the original exit message `m₀`. Truth-telling beats both misreports
  and exit (`toCanonical_IC`); if `m₀` surely yields the outside allocation, so does exit
  (`toCanonical_exit`); and announcing β induces posterior β (`toCanonical_post`). Off path
  this holds because both are the prior.

### Limited commitment over T periods
A principal who cannot commit offers a mechanism in each of T periods to an agent with a
persistent private type. Each mechanism has an exit message giving the outside allocation x₀.
* **Equilibrium** (`IsEquilibrium`). A *belief-based* assessment picks, for each period t and
  belief β, a play of some finite mechanism. At every t < T and belief β:
  * the play starts from β, is valid and offers exit;
  * the agent best-responds to flow utility plus continuation values W (t+1);
  * the values V t β, W t θ β are those the play generates;
  * **sequential rationality:** no valid play of any finite mechanism offering exit, with a
    best-responding agent, gives the principal more than V t β.
* **Canonical mechanisms are without loss** (`canonical_isEquilibrium`). Replacing every play
  by its canonical play gives an equilibrium with the same values, in which every type reports
  truthfully (`canonical_truthful`) and announced beliefs are the principal's posteriors.
* **Canonical deviations suffice** (`AnyPlay.canonical_spec`). Every admissible deviation is
  matched by its canonical version, which is admissible too and gives both players the same
  values. So sequential rationality need only be checked against canonical mechanisms
  (`AnyPlay.le_of_canonical_le`).
* **Exit protects the agent** (`outside_le_agentValue`). With k periods to go, each type gets
  at least k times its outside flow payoff, plus a lower bound on its terminal values.

### Persuasion as a linear program
With finitely many states and actions, Bayesian persuasion is a linear program over obedient
recommendation schemes. Its Lagrangian dual, with obedience multipliers y ≥ 0, prices each
state at p_y(θ) = max_a [v(a,θ) + Σ_{a'} y(a,a')(w(a,θ) − w(a',θ))].
* **Duality.** We prove weak duality, existence of an optimal scheme, and no duality gap:
  value = inf_{y≥0} Σ μ(θ) p_y(θ) (`value_eq_iInf`).
* **The persuasion duality, finite case** (`value_eq_iInf_DK`). A Dworczak–Kolotilin price p
  satisfies Σ ν(θ) p(θ) ≥ Σ ν(θ) v(a,θ) for every belief ν and every receiver-optimal action
  a at ν. The value of persuasion equals the least expected cost of such a price.
  * Every DK price bounds the value (`dk_weak`).
  * The state prices p_y are DK prices (`price_isDKPrice`), and they close the gap.
* **Engine.** Strong duality comes from `Duality.strong_duality`, a Hahn–Banach separation
  for linear programs over compact convex sets.

### Persuasion with a continuum of states
The state θ lies in [0, 1] with an arbitrary prior μ. The sender's payoff V(m) depends on the
receiver's posterior mean m (Kolotilin 2018; Dworczak–Kolotilin 2024). V need only be
measurable and bounded on [0, 1] (`IsPayoff`), so step payoffs such as 1{m ≥ t} are covered.
* **Signals** (`Signal`). A signal is the joint law of (θ, m). Bayes' rule is the condition that
  m is the conditional mean of θ given m: E[θ g(m)] = E[m g(m)] for bounded measurable g.
* **Prices** (`IsPrice`). A price is a convex function p with p ≥ V on [0, 1].
* **Weak duality** (`value_le`). Every signal earns at most the expected price ∫ p dμ. The one
  identity is that the posterior mean is unbiased, E[g(m)(θ − m)] = 0 (`integral_mul_sub`).
  Integrating a supporting line of p at m gives E p(m) ≤ E p(θ) (`integral_mean_le`).
* **Verification theorem** (`optimal_of_slack`), the sufficiency of complementary slackness.
  Suppose p = V at every induced posterior
  mean, and p is affine on the states pooled into each mean. Then the signal is optimal among
  all signals with the same prior, and the price is optimal among all prices.
* **Corollaries.** Full disclosure is optimal for convex V (`full_optimal`); no disclosure is
  optimal for concave V (`silent_optimal`), priced by a supporting line at the prior mean.

### Strong duality with a continuum of states
Following Kolotilin (2018), the sender chooses a *distribution of posterior means* ν: a law on
[0, 1] that is a mean-preserving contraction of the prior, ∫ q dν ≤ ∫ q dμ for every convex q
(`PosteriorMeans`). Every signal induces one (`Signal.posteriorMeans`).
* **Strong duality** (`strong_duality`). For bounded upper semicontinuous V, an optimal ν
  exists, and its value equals the least expected cost of a price (`priceValue`).
* **The proof is one separation.** In C([0, 1]) × ℝ, the pairs (g, t) with g < p − V and
  ∫ p dμ < t for some convex p form an open convex set missing (0, priceValue). Pushing the set
  up in t and down in g makes the separating functional positive (`Separates`). Constant and
  scaled prices then show it is normalised and below μ on convex functions. By
  Riesz–Markov–Kakutani it is a probability measure ν: a distribution of posterior means worth
  at least the dual value on every continuous W > V. The Lipschitz envelopes
  sup_y (V(y) − n|x − y|) + 1/(n+1) decrease to V, so by dominated convergence ν is worth at
  least the dual value on V itself (`le_integral_of_forall_lt`). Weak duality closes the gap.
* **Signals** (`Signal.value_le_priceValue`). No signal is worth more than the dual value.
* **Sanity check** (`priceValue_of_convexOn`). For convex V the dual value is ∫ V dμ.

### Strassen's theorem: optimal signals
* **Every distribution of posterior means comes from a signal** (`PosteriorMeans.exists_signal`).
  If ν is a mean-preserving contraction of μ, there is a joint law of (θ, m) with marginals μ
  and ν in which m is the conditional mean of θ.
* **An optimal signal exists** (`exists_optimal_signal`), for bounded upper semicontinuous V,
  and its value is the dual value.
* **The proof.** A coupling is a positive functional on C([0, 1]²) that gives each test function
  f(θ) + g(m) + h(m)(θ − m) the value ∫ f dμ + ∫ g dν. That value is well defined and positive
  by the *dual inequality* (`testVal_nonneg`): if the test function is nonnegative, its
  `envelope` c(θ) = sup_m (−g(m) − h(m)(θ − m)) is convex, below f and above −g, so
  ∫ f dμ ≥ ∫ c dμ ≥ ∫ c dν ≥ −∫ g dν. M. Riesz's extension theorem extends it positively,
  Riesz–Markov–Kakutani makes it a measure, and the mean condition passes from continuous to
  measurable test functions by comparing two weighted laws of m (`mean_eq_of_continuous`).

### The best price exists for Lipschitz payoffs
* **Dual attainment** (`exists_optimal_price`). If V is L-Lipschitz on [0, 1], some price costs
  exactly the dual value. This is the one-dimensional case of Dworczak–Kolotilin (2024),
  Corollary 2 and Theorem 5 (i). They show that for upper semicontinuous V dual attainment
  can fail, and characterise it (Theorem 3): it holds if and only if the concave closure has
  bounded steepness at the prior.
* **The proof.** Replace a price p by `lipPrice`: the supremum over y ∈ [0, 1] of the lines
  through (y, V(y)) whose slope is the slope of p at y, clamped to [−L, L]. On the side where
  clamping matters, the line falls at rate L, so it stays below V and hence below p; elsewhere
  convexity of p keeps it below p. So `lipPrice` is again a price, no costlier, L-Lipschitz and
  bounded. By Arzelà–Ascoli (`isCompact_candidates`) a minimising sequence of these converges
  uniformly on [0, 1]. The limit keeps a line of slope in [−L, L] through every point of V
  below it (`Supported`), so the supremum of all such lines below it (`lowerHull`) is a price,
  and it costs at most the dual value.

### Dworczak–Kolotilin (2024), result by result
The one-dimensional moment case: states and posterior means lie in Ω = X = [0, 1], the prior
μ₀ is arbitrary, and the payoff v depends on the posterior mean. A **state price** p
(`IsStatePrice`) is Lipschitz on [0, 1] with v(E_ν ω) ≤ ∫ p dν for every belief ν on [0, 1],
which is DK's dual (D); `stateValue` is its infimum. A signal's posteriors are the
disintegration of its joint law (`Signal.posterior`). The concave closure V̂(η) is the value of
persuasion at prior η (`concaveClosure`). The Kantorovich–Rubinstein distance is the supremum
over 1-Lipschitz test functions vanishing at 0 (`krDist`).

| DK result | Lean | Proof |
|---|---|---|
| Theorem 1 (weak duality) | `Signal.value_le_statePrice` | DK's: integrate the constraint over the posteriors. |
| Theorem 2 (no duality gap, primal attainment), for upper semicontinuous v | `exists_optimal_signal_stateValue` | Different. DK apply Fenchel–Moreau in M(Ω) for Lipschitz v (using Theorem 4), approximate upper semicontinuous v by Lipschitz ones, and get primal attainment by compactness. Here: Hahn–Banach and Riesz–Markov–Kakutani over distributions of posterior means (`strong_duality`), Strassen's theorem for the signal, and convex prices are state prices (`IsPrice.isStatePrice`). |
| Corollary 1 (complementary slackness, iff) | `complementary_slackness` | DK's, in the almost-everywhere form their proof passes through. |
| Lemma 6, Theorem 3 (dual attainment ⇔ superdifferentiable ⇔ bounded steepness) | `dual_attainment_tfae`, `gale` | DK's (Lemma 6 and Gale's theorem). DK separate in M(Ω) with the KR norm. Here beliefs are embedded in the bounded functions on 1-Lipschitz test functions (`embed`), and the price is the supporting hyperplane at point masses (`hyperplanePrice`). |
| Theorem 4 (Lipschitz preservation) | `concaveClosure_lip`, `boundedSteepness_of_lip` | Different. DK perturb posteriors. Here it follows from Theorem 5: the price for moments is an L-Lipschitz supergradient at every prior. |
| Corollary 2 (strong duality for Lipschitz v) | `exists_optimal_statePrice` (dual attainment), `exists_optimal_signal_of_lip` (primal attainment, no gap) | Different. DK use Theorems 3 and 4. Here: the best convex price exists (`exists_optimal_price`, by Arzelà–Ascoli), and the two dual values agree. |
| Lemma 7 (supporting lines with slope in [−L, L]) | `IsStatePrice.exists_line`, `IsStatePrice.exists_slope` | Different, one-dimensional. DK separate from the epigraph of the convex roof and select by the measurable maximum theorem. Here two-point beliefs show every left secant lies below every right secant (`IsStatePrice.le_chord`); the slope is the steepest left secant, and a measurable choice is the clamped right derivative of the hull of these lines. |
| Theorem 5 (prices for moments, (i) and (ii), and both converses) | `momentPrice_spec`, `optimal_of_momentPrice`, `optimal_of_momentSlope` | DK's: p̄ is the supremum of the lines of Lemma 7 (`lineSup`), below p, hence equal to it where the prior lives. |
| Theorem 6 (optimal ⇔ condition (M) with S = supp π_X) | `optimal_iff_condM`, `optimal_of_condM` | DK's, using the price for moments of Theorem 5 in place of the convex roof (equal on Ω = X). The tangent step is Fermat's rule along a segment (`tangent_le`). |
| Remark 1 (the maximal set S* of optimal moments) | `optimal_iff_maxMoments` | DK's. |

**In any dimension** (`MomentDuality.lean`), Theorem 2 has a different proof from
DK's, and a shorter one than the one-dimensional proof above. Price each test function F on Ω × X
at the infimum of ∫ f dμ₀ − t D over bounds F(θ, m) ≤ f(θ) + h(m)(θ − m) − t v(m) with t ≥ 0, where D is the dual
value. The price is finite because every multiplier f bounds a state price (`exists_isStatePrice_le`),
and it is sublinear, so Hahn–Banach puts a linear functional below it. The functional is positive,
hence a measure (Riesz–Markov–Kakutani). It has marginal μ₀, satisfies the martingale constraint,
and is worth at least D on every continuous majorant of v, so on v itself by upper
semicontinuity. Strassen's theorem is not needed.

The other results in any dimension, where the proofs differ from the table above:
* **Lemma 7** (`IsStatePrice.exists_line`, and `exists_measurable_lines_roof` as DK state it). Gale's
  theorem, applied to the cone of finite measures
  ρ on Ω seen through (∫ (ω − x) dρ, −∫ (p − v(x)) dρ).
* **Theorem 4** (`concaveClosure_lip`). The supremum of the lines of Lemma 7 is an L-Lipschitz state
  price below any given one. So V̂(η) ≤ ∫ p dμ₀ + L d_KR(η, μ₀) for every state price p; take the
  infimum over p.
* **Corollary 2** (`exists_optimal_statePrice`). Theorems 3 and 4, as in DK.
* **Measurable slopes** (`MeasurableSlopes.lean`, `IsStatePrice.exists_measurable_lines`). DK project 0
  onto the convex set of slopes at x and quote the measurable maximum theorem, which Mathlib lacks.
  Here the slope minimises the energy Σ (r uₙ)², which is weak-* continuous on the ball of the dual
  and has a unique minimiser on a convex set. A unique minimiser over the sections of a closed set
  is Borel (`measurable_of_unique_min`): "a closed set C of slopes reaches energy a" is a closed
  condition on x, and q(x) ∈ C iff this holds for every rational a above the minimum.
* **Theorem 5** (`momentPrice_spec`, `optimal_of_momentPrice`, `optimal_of_lines`). As in DK.
* **Theorem 6 and Remark 1** (`optimal_iff_condM`, `optimal_iff_maxMoments`). As in DK, for any
  compact Ω: means of optimal signals lie where the convex roof of an optimal state price touches
  v (`touchSet`), a compact set because beliefs on Ω are weakly compact. The condition that the
  roof of p_S is above v is stated as v(E_ν ω) ≤ ∫ p_S dν for every belief ν; the two are
  equivalent (`forall_belief_iff_le_convexRoof`). On Ω, p_S is its own roof
  (`convexRoof_tangentPrice`), so S* is DK's set.

Not formalised: the general state spaces of Sections 2–3 (beyond the posterior-mean payoff),
Lemma 1 (not needed: here V(ν) = v(E_ν ω) directly), and the
structural results of Sections 4.4–5 (Theorems 7–8, Propositions 1–2).

## Scope (read before citing)
* **Myerson, one buyer.** Allocations must lie in [0, 1]. The density is assumed continuous;
  nonnegativity is not needed by the proofs.
* **Common support.** In the n-bidder results all bidders share the support [a, b]; Myerson
  allows asymmetric supports [aᵢ, bᵢ]. Each density must be continuous on ℝ (any continuous
  density on [a, b] extends) and positive on [a, b].
* **Bounded measurable competitors.** Competing auctions are assumed to have bounded,
  measurable allocations and payments (`Mechanism.BddMeasurable`). Integrable but unbounded
  ex-post payments are excluded.
* **Clamped virtual values.** Virtual values are evaluated at the type clamped into [a, b].
  Types lie in [a, b] almost surely, so this is harmless.
* **The ironing is built in type space.** `exists_ironed` builds the hull directly in type
  space, with convexity measured by the quantile F. Its equivalence with the concave hull of
  the revenue curve is proved for the hull itself and its chord slopes (`hull_eq_concaveHull`,
  `fslope_hull_eq_slope`); the ironed value as a one-sided derivative of R̄ is not stated
  separately. Uniqueness (`Ironed.ae_eq`) is a.e. on [a, b] and needs a positive density.
  `Ironed` asks for a bounded measurable φ̄, not a continuous one: the proofs never use
  continuity.
* **Densities must be positive on the closed interval.** A density vanishing at an endpoint
  (e.g. Beta(2,2)) is excluded: there the virtual value is unbounded, and `Ironed` asks for a
  bounded φ̄.
* **Doval–Skreta, one shot** (`DovalSkreta.lean`). The continuation is assumed to depend on
  the outcome only through (allocation, posterior). This relabelling step also holds under full
  commitment.
* **Doval–Skreta, T periods** (`LimitedCommitment.lean`). This is a revelation principle for
  *belief-based (Markov)* assessments, not DS's general perfect Bayesian equilibria. In DS,
  play may depend on the whole history, and different outcomes with the same posterior may
  select different continuation equilibria; here continuation depends on the belief only.
  * The theorem transforms a given equilibrium. Existence of an equilibrium is not proved.
  * Exit gives the outside allocation in the current period only; the game continues.
  * Mechanisms are finite, the horizon is finite (with arbitrary terminal values V T, W T),
    and there is no discounting (fold it into the flow payoffs).
  * Off-path beliefs are fixed to the prior rather than chosen freely, as PBE would allow.
  * The principal uses pure strategies: one mechanism per period and belief, with no mixing.
  * The principal's deviations hold the continuation values fixed (a one-shot deviation at the
    belief level). Each deviation is judged under *every* best response of the agent, i.e. at
    the principal-preferred one. Equilibria sustained by the agent breaking ties against a
    deviating principal are excluded.
  * The canonical output space is a finite set of (belief, allocation) pairs that depends on
    the original play, not DS's fixed space Δ(Θ). Exit is a message of the mechanism rather
    than a separate participation decision.
* **Persuasion, finite case** (`Persuasion.lean`). Finite states and actions. The dual infimum
  is shown to equal the value but is not shown to be attained.
* **Persuasion, continuum of states** (`MeanPersuasion.lean`, `MeanDuality.lean`,
  `Strassen.lean`, `PriceAttainment.lean`).
  * Strong duality is stated over distributions of posterior means, as in Kolotilin (2018)
    and Dworczak–Martini (2019); Strassen's theorem on [0, 1] (`Strassen.lean`) turns the
    optimal one into an optimal signal. Strassen is proved only for laws on [0, 1].
  * **Payoffs.** Strong duality and the optimal signal need V upper semicontinuous on ℝ (any
    V upper semicontinuous on [0, 1] extends, e.g. by composing with the projection onto
    [0, 1]) and `IsPayoff V`: measurable (already implied by upper semicontinuity) and bounded
    on [0, 1]. An upper semicontinuous V on [0, 1] is bounded above, so the only extra
    assumption is a lower bound. Dworczak–Kolotilin (2024) also assume V bounded; only their
    primal-attainment Lemma 2 allows V = −∞.
  * **Dual attainment** is proved only for Lipschitz V (`exists_optimal_price`), as in
    Dworczak–Kolotilin (2024, Corollary 2); for general upper semicontinuous V it can fail
    (their Theorem 3, formalised as `dual_attainment_tfae`, characterises when it holds). With prices convex on all of ℝ it can fail
    even for continuous V: with
    the uniform prior (or any prior of full support on [0, 1]) and V(m) = −√m, any price
    attaining the value would equal V on (0, 1] and so need infinite slope at 0.
  * In `PosteriorMeans.exists_signal` the instance `IsProbabilityMeasure μ` is redundant: a
    distribution of posterior means for μ already forces μ to be a probability measure.
  * The sender's payoff depends on the posterior mean only (the "linear" case).
  * Prices must be convex on all of ℝ, not just on [0, 1]. This excludes convex functions on
    [0, 1] with infinite slope at an endpoint. DK allow any p with ∫ p dν ≥ V(ν) for every
    posterior ν; for posterior-mean payoffs the convex envelope of such a p is again a price,
    so convexity loses nothing beyond the endpoint-slope caveat. "The price is optimal among
    all prices" in `optimal_of_slack` compares p with convex prices only.
  * The corollaries need V convex (`full_optimal`) or concave (`silent_optimal`) on all of ℝ.
    So V(m) = √m, concave on [0, 1] with infinite slope at 0, is not covered by
    `silent_optimal`.
  * Signals are given by their joint law of (state, posterior mean). Every experiment induces
    one, and conversely every joint law with the mean condition is induced by the experiment
    that announces m. The requirement that m lie in [0, 1] is part of the definition, although
    it follows from the mean condition (checked in the red-team audit, not in the library).
* **Dworczak–Kolotilin (2024)** (`StatePrices.lean`, `DualAttainment.lean`,
  `MomentPrices.lean`, `TangentPrices.lean`).
  * Only the moment case V(ν) = v(E_ν ω). The other bullets concern the one-dimensional files, Ω = X = [0, 1].
  * **Any dimension** (`Moment*.lean` in namespace `MomentPersuasion`: `MomentSignals`,
    `MomentDuality`, `MomentAttainment`, `MomentLines`, `MomentTangents`; also `MeasurableSlopes`). A compact Ω inside a
    compact convex X in a separable Banach space, with DK's martingale constraint. Theorems 1–6,
    Corollaries 1–2, Lemma 7 and Remark 1 are proved for payoffs of the posterior mean.
    * The primal is DK's (P_M), over joint laws of (θ, m), not over distributions of posteriors.
      Corollary 1 is almost everywhere in the posterior mean.
    * Payoffs must be measurable on the whole space and bounded on X. Theorems 2–3 and the "only
      if" half of Corollary 1 need them upper semicontinuous on X; `test/NonUsc.lean` and
      `test/NoOptimum.lean` give counterexamples to Theorem 2 and Corollary 1 otherwise.
    * In Theorem 5 (ii) and Lemma 7, "q is measurable" means that x ↦ q(x)·y is measurable for every y
      (weak-* measurability, natural for functionals on a Banach space). In finite dimensions this
      makes q Borel (`momentPrice_spec_borel`, `exists_measurable_lines_roof`), as DK state. Slopes are linear
      functionals rather than vectors of ℝᴺ, and are bounded by L on the whole space.
    * Theorem 5 gives p̄ = p on supp μ₀, and the "only if" halves of Theorem 6 and Remark 1
      assume Ω ⊆ supp μ₀. DK take Ω = supp μ₀ throughout Section 4.
      `test/CounterMoment.lean` shows that Theorem 6 fails without this.
    * In Theorem 6, "continuously differentiable on X" is `HasFDerivWithinAt` within X at every
      point of X, with a derivative norm-continuous on X. X may be larger than conv Ω. For Lipschitz
      or differentiable v, the boundedness part of `IsPayoff` is redundant.
    * Theorem 4 is one-sided, for all beliefs η, μ₀ on Ω; swapping them gives the other side.
    * The convex roof and S* are considered at means of beliefs on Ω. Every point of conv Ω is one
      (`exists_belief`). In finite dimensions there are no others, so this is DK's X, but that half
      is not proved here.
  * DK's convention is Ω = supp μ₀. Here the state space is [0, 1] and the prior may lack full
    support; state prices are constrained on all beliefs on [0, 1]. Accordingly Theorem 5 says
    p̄ = p on supp μ₀ (DK: on Ω), and the "only if" directions of Theorem 6 and Remark 1 assume
    `Icc 0 1 ⊆ μ.support`. Without full support they fail: for μ₀ = δ_{1/2} and v(x) = x², the
    only feasible signal is optimal but violates (M).
  * Corollary 1 is stated almost everywhere in the posterior mean, not at every posterior in the
    support. Posteriors are conditional on the posterior mean (a garbling of DK's distribution
    τ of posteriors), and are defined only almost everywhere.
  * Condition (M) always uses X = [0, 1] and the tangent formula on all of X. For a prior
    without full support this is stronger than DK's (M), which asks p_S ≥ v only on
    conv(supp μ₀) and uses the convex roof off supp μ₀. So there `optimal_of_condM` is a weaker
    sufficient condition than DK's.
  * State prices and prices for moments are functions on ℝ; only their values on [0, 1]
    matter. Prices for moments are convex on all of ℝ. Payoffs must be measurable on ℝ and
    bounded on [0, 1] (`IsPayoff`). "Lipschitz on [0, 1]" is the hypothesis
    `∀ x y ∈ [0, 1], v y ≤ v x + L |x − y|`.
  * Theorems 2–3 need v upper semicontinuous on ℝ; for Lipschitz v this is arranged internally
    (`extendI`). In Theorem 6, "continuously differentiable on X" is `HasDerivWithinAt v (v' x)
    [0, 1] x` for x ∈ [0, 1] with v' continuous on [0, 1] (one-sided at the endpoints, as in DK's
    footnote 21). In Theorem 5 (ii) and `optimal_of_momentSlope`, |q| ≤ L is required on all
    of ℝ (DK: on X); clamping q makes this harmless.
  * The Lipschitz and C¹ results also take `IsPayoff v`. Boundedness on [0, 1] already follows,
    and measurability on ℝ is irrelevant (only v on [0, 1] matters, `isStatePrice_congr`), so
    this hypothesis is not minimal.
  * Theorem 4 is stated one-sidedly, V̂(η) − V̂(μ₀) ≤ L · d_KR(η, μ₀), for all priors η, μ₀
    on [0, 1]; swapping them gives the other side.

## Related work
A comparison with other Lean 4 economics libraries, from their public GitHub pages (read December
2026; nothing was built or audited, and most of their files were not opened).
* **[LeanMicroeconomics](https://github.com/LeanEconomics/LeanMicroeconomics)** formalises whole
  textbooks (Krishna, Börgers, Mas-Colell–Whinston–Green, Kreps and others), so it is far broader
  than this library. Its optimal auction (`proposition_5_3`, after Krishna) covers asymmetric
  bidders with their own, possibly unbounded, supports, and extends to every equilibrium of every
  mechanism; here bidders share the support [a, b] and competitors are bounded, direct and
  Bayesian incentive compatible. It assumes regular distributions; here ironing covers irregular
  ones.
* **[matheconlib](https://github.com/matheconlib/matheconlib)** proves revenue equivalence for
  symmetric independent private values, with revenue the expected second-highest type; here
  revenue equivalence is the one-buyer envelope version. Its posted-price theorem compares posted
  prices with each other; Riley–Zeckhauser here compares them with every IC, IR mechanism.
* **[EconCSLib](https://github.com/gametheoryinlean/EconCSLib)** proves Myerson's lemma in dominant
  strategies and VCG, and has a regular optimal single-item auction file.
* **[AppliedModelingLib](https://github.com/nikhgarg/AppliedModelingLib)** formalises economics and
  computation papers one by one (generalised second-price auctions, digital goods, matching).

In the pages read, we found no ironing, no Bayesian persuasion or information design, and no
Doval–Skreta. That is absence of evidence from listings and READMEs, not a claim of priority.

## Style
The proofs aim to read like a Halmos textbook: name the one concept a proof keeps circling,
prove a few short facts about it, and let each theorem be a short corollary. See `CLAUDE.md`.
* **Myerson.** IC says exactly that `q` *supports* `U`: every chord slope lies between `q`'s
  values at the chord's endpoints.
* **Ironing.** A monotone allocation is an average of thresholds. With that, Riley–Zeckhauser
  and the ironing bound are each one line, and complementary slackness says a threshold never
  lies inside an ironing interval.
* **Doval–Skreta.** The canonical mechanism is the image of a play under "relabel each outcome
  by its posterior" (`pushforward`). IC then follows from two facts about averages, and the
  T-period theorem is the one-shot step applied period by period.
* **Duality.** One Hahn–Banach separation. The separating functional's signs come from pushing
  the image of the feasible set downward.

## Building
```
lake exe cache get   # optional: prebuilt Mathlib
lake build
```
Toolchain: Lean `v4.35.0`, Mathlib `v4.35.0`.

`test/Sat.lean` checks that the hypotheses of the Dworczak–Kolotilin theorems are satisfiable
(uniform prior, v(x) = x²), and `test/Counter.lean` checks the full-support counterexample for
Theorem 6. In ℝ², `test/SatMoment.lean` does this for
Theorems 1–2 and Corollary 1 (states on the unit circle, v(x) = ‖x‖²; full disclosure strictly
beats silence), `test/SatMomentPrices.lean` for Theorems 3–6, Corollary 2 and Remark 1, and
`test/CounterMoment.lean` checks the full-support counterexample. `test/NonUsc.lean` and
`test/NoOptimum.lean` show what fails without upper semicontinuity. Run each with `lake env lean test/Sat.lean`.

## Roadmap
* Doval–Skreta beyond Markov assessments (history-dependent PBE), and the Coasian dynamics.
* Attainment of the dual beyond Lipschitz V (it can fail for some non-Lipschitz V with prices
  convex on ℝ), e.g. with prices convex on [0, 1] only.
* Dworczak–Kolotilin: payoffs of the whole posterior, and the structural results of their
  Sections 4.4–5.
