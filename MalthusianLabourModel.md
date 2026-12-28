# Constructive Malthusian labour-capacity model

**Agda module:** \`MalthusianLabourMonolith.agda\`  
**Extraction:** Agda2HS, using the same baseline imports and file-local options as \`CanonicalLearnerMonolith.agda\`  
**Runtime numerics:** arbitrary-precision \`Integer\` and exact dyadic rationals  
**Infinite time:** a sized coinductive stream using \`Haskell.Prim.Thunk\`

## Real numbers and exact dyadic arithmetic

A dyadic rational is stored as

\[
q=\frac{m}{2^k},
\]

where \(m:\mathbb Z\) and \(k:\mathbb N\). Its representation is not normalized. \`DyadicRationalEquivalent\` compares two representations by cross-multiplying their powers-of-two denominators.

The module defines exact addition, subtraction, negation, multiplication, halving, integer embedding, comparison, and positive-part operations. The arithmetic uses Agda2HS \`Integer\`; it does not convert through \`Double\` or machine-width integers.

A runtime \`DyadicReal\` stores an integer part and an infinite stream of binary fractional digits. Each tail is a \`Haskell.Prim.Thunk\`. For a request at precision \(n\), the observer computes an integer numerator \(N_n\), returning the enclosing interval

\[
\left[\frac{N_n}{2^n},\frac{N_n+1}{2^n}\right].
\]

Its width is exactly \(2^{-n}\). Prefix numerators satisfy

\[
N_{n+1}=2N_n+b_n,\qquad b_n\in\{0,1\}.
\]

\`binaryNumeratorStep\` and \`dyadicNumeratorRefines\` prove that recurrence. \`intervalUpperIsSuccessor\`, \`approximationHasRequestedPrecision\`, and \`binaryDigitIsBounded\` establish the interval's one-unit numerator width, requested exponent, and binary digit bound.

### Dedekind real identity

The proof layer represents a real by inhabited, rounded, separated, located lower and upper cuts over dyadic rationals. The cut predicates are proof-only. A separate \`DyadicCutEquivalent\` relation states pointwise equivalence of both predicates.

- \`lowerCutExtensionality\` and \`upperCutExtensionality\` turn pointwise equivalence into equality of the cut predicates.
- \`cutEquivalentRefl\`, \`cutEquivalentSym\`, and \`cutEquivalentTrans\` establish that cut equivalence is an equivalence relation.
- \`DedekindReal\` is the erased set quotient of cuts by that relation.
- \`realFromCutRespectsEquivalence\` proves that equivalent cuts have equal quotient representatives.

The runtime observer and proof-level real are joined by \`CertifiedDyadicReal\`. Its runtime field is the \`DyadicReal\` search. Its cut and \`DyadicSearchRealizes\` certificate are erased. The certificate says that strict interval bounds imply cut membership and that every strict cut membership is eventually confirmed by a sufficiently precise interval.

This is the important interface: consumers request finite precision from the runtime observer; extensional identity lives in the erased cut quotient. A bare binary stream is not accepted as a certified real.

### Erased extensionality and truncation

The file enables \`--erased-funext\`, \`--erased-propext\`, and \`--erased-quotients\`, importing the three corresponding \`Agda.Builtin.Erased\` modules under qualified aliases. These provide erased function extensionality, propositional extensionality, and set quotients.

Propositional truncation is defined by the indiscrete set quotient

\[
\|A\|=A/(\lambda x\,y.\top).
\]

The quotient constructor computes as the identity. Its relation proof and set-truncation equations are erased. \`Trunc-rec\` eliminates into proposition-valued targets, and \`Trunc-is-proposition\` proves that any two truncated representatives are equal by quotient elimination.

This quotient-based construction is the direct fit for Agda 2.9's erased quotient interface. It does not need Escardo's impredicative encoding or global rewriting rules.

The file retains \`--type-in-type\` from \`CanonicalLearnerMonolith\`. The cut predicates live in \`Set₁\`, while the surrounding cut record is kept at the module's \`Type\) level. This is universe resizing by the type-in-type option. **That option is logically inconsistent:** Agda disables universe consistency checking under it. Erasure removes the proof fields from generated Haskell, but it does not make the Agda theory consistent. The truncation definition itself does not depend on \`--type-in-type\`; \`--rewriting\` is not enabled.

### What the real evaluator still needs

\`MalthusianRealParameters\` contains certified dyadic values for total factor productivity, land quality, subsistence income, fertility preference, and child-rearing time cost, together with a rationally encoded Cobb–Douglas elasticity.

\`MalthusianRealFrame\` contains certified dyadic values for output per worker, real wage, observed subsistence need, and children per adult. \`MalthusianModel.realFrame\` is the evaluator boundary. A caller supplies this computation and its erased realization certificate. The present module does not implement arbitrary irrational exponentiation or prove a generic Cobb–Douglas evaluator.

The accounting layer uses the lower endpoint of the certified output-per-worker interval at the chosen precision. Multiplication by workforce size therefore gives a conservative dyadic output value. A square-root evaluator can be added using integer interval search and a root-enclosure proof; general rational powers need their own certified algorithms.

## Labour capacity and economic state

\`LabourAccount\` keeps workforce count separate from time and effective labour. It stores workforce, hours per worker, skill factor, labour demand, and labour used. Hours, skill, demand, and use are exact dyadic rationals.

Effective labour capacity is

\[
C_t=W_t H_t S_t.
\]

The account carries erased proofs that hours, skill, demand, and use are non-negative and that

\[
U_t\leq C_t,\qquad U_t\leq D_t.
\]

\`labourCapacity\`, \`labourSurplus\`, and \`labourShortage\` compute capacity, unused capacity, and unfilled demand. Labour surplus and labour shortage are distinct quantities.

The \`Economy\` stores population, labour account, food stock, per-person subsistence requirement, elite positions, incumbent elites, elite aspirants, and public debt. Food, subsistence, and debt are dyadic rationals; demographic and elite counts are natural numbers.

The structural-pressure record keeps four components separate: unused labour capacity, unfilled labour demand, subsistence gap, and elite overhang. This is an accounting summary, not a calibrated probability of unrest.

## Precision-indexed transitions and accounting

\`PeriodFlow state frame precision\` is indexed by the exact opening state, certified real frame, and accounting precision. It supplies births, deaths, workforce entries and exits, next labour account, food consumption and closing food stock, elite admissions and exits, public revenue and spending, and closing public debt.

The transition carries erased certificates for the following constraints.

**Population and workforce.** Deaths cannot exceed population after births. The next workforce satisfies

\[
W_{t+1}+X^W_t=W_t+E^W_t
\]

and is bounded by next population. \`workersBoundedAfterStep\` and \`workersBoundedAtPositiveTime\` establish the population bound for one step and every finite horizon.

**Food.** The opening food stock plus output equals consumption plus closing stock:

\[
Q_t+Y_t=C^F_t+Q_{t+1}.
\]

The flow supplies non-negativity proofs for consumption and closing food stock, along with a \`DyadicRationalEquivalent\` witness for this identity.

**Public finance.** Public revenue and spending are non-negative, and the closing debt is certified equal to

\[
B_{t+1}=B_t+G_t-T_t.
\]

**Elite turnover.** Elite exits cannot exceed the incumbent aspirants plus new admissions.

The current transition uses these witnesses directly. It does not silently clamp an overdrawn natural-number or food account and then claim conservation. The standalone \`FoodLedger\`, \`PopulationLedger\`, and \`FiscalLedger\` records remain available as simpler independent accounting certificates; their theorem functions project their stored witnesses.

## Malthusian dynamics and household response

The continuous production specification follows the Cobb–Douglas form used by Ashraf and Galor:

\[
Y_t=(A_tX)^\alpha L_t^{1-\alpha},
\qquad
y_t=\left(\frac{A_tX}{L_t}\right)^\alpha,
\qquad 0<\alpha<1.
\]

Their two-period household allocates income between consumption and child quantity:

\[
c_t=(1-\gamma)y_t,
\qquad
n_t=\frac{\gamma y_t}{\rho},
\qquad
L_{t+1}=n_tL_t.
\]

Substitution gives

\[
L_{t+1}
=\frac{\gamma}{\rho}(A_tX)^\alpha L_t^{1-\alpha}.
\]

For fixed productivity and land, the positive steady-state workforce and income per worker are

\[
\bar L=\left(\frac{\gamma}{\rho}\right)^{1/\alpha}A_tX,
\qquad
\bar y=\frac{\rho}{\gamma}.
\]

The result is the standard Malthusian mechanism: higher productivity raises steady-state population, while steady-state income per worker returns to subsistence. The current Agda source does not yet prove this steady-state formula or convergence. It provides the certified real frame and a transition callback in which these household and demographic equations can be implemented.

The parameter and frame records include fertility preference, child-rearing time cost, and children per adult. The period-flow callback can therefore account for parental time as a reduction in labour available for production. The evaluator and demographic policy remain supplied functions; the source does not claim to have implemented them.

## Coinductive time and partial event search

\`MalthusianStream\` stores the current economy, current real frame, and a delayed tail. \`malthusianTrajectory\` computes the first frame immediately and evaluates each later frame only when the tail is forced. This represents an on-demand infinite trajectory; it does not prove convergence or stationarity.

\`Haskell.Extra.Delay\` has a separate role. \`firstLabourShortage\` searches for the first period with positive unfilled labour demand. It returns \`now\` when a shortage is found and \`later\` when another transition must be observed. The search can continue forever if no shortage occurs. \`firstLabourShortageWithWitness\` extracts its index only when supplied an erased \`HasResult\` witness. \`EventuallyLabourShortage\` packages such evidence in propositional truncation, and \`EventuallyLabourShortageIsProposition\` proves proof irrelevance.

The distinction is precise:

- \`Thunk\` represents a productive tail of an infinite trajectory.
- \`Delay\` represents a computation that may return after an unknown finite number of steps, or may never return.
- \`HasResult\` witnesses actual termination of a delayed search.

Streamly's fused \`Stream\` is a state machine with \`Yield\`, \`Skip\`, and \`Stop\` steps, designed for fused pipelines. \`StreamK\` is continuation-passing and is closer in control shape to a deferred producer tail. Neither is the sized coinductive value expected by the Agda2HS base library. \`Thunk\` and \`Delay\` therefore serve distinct purposes here.

The source retains \`--sized-types\` and \`Haskell.Prim.Thunk\`, matching \`CanonicalLearnerMonolith\`. Switching to \`--guardedness\` would change the recursion discipline and leave the pinned Agda2HS sized-\`Thunk\` interface.

## Reference developments

### TypeTopology and Martin Escardo

The TypeTopology DyadicRationals and DyadicReals files define dyadic rationals and Dedekind reals through lower and upper cuts. Both files are marked incomplete; the real development takes function extensionality, propositional extensionality, and propositional truncations as inputs. This module follows the cut representation, using Agda 2.9 erased extensionality and quotient facilities.

- [TypeTopology DyadicRationals](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/AndrewSneap/DyadicRationals.lagda)
- [TypeTopology DyadicReals](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/AndrewSneap/DyadicReals.lagda)
- [Escardo's impredicative proposition encoding](https://martinescardo.github.io/impredicativity/prop.html)
- [Escardo's rewriting-based alternative](https://martinescardo.github.io/impredicativity-via-rewriting/prop.html)

The impredicative and rewriting-based proposition encodings are useful alternatives, but this module uses the builtin erased quotient instead.

### Econlib MarkovStationary and accounting

Econlib's \`MarkovStationary.lean\` constructs a two-state i.i.d.-uniform Markov exchange economy. Its uniform stationary functional supports proofs of aggregate accounting, household optimality, market clearing, and a stationary Walrasian equilibrium.

The surrounding Econlib files separate finite-support shock kernels, stationary aggregation, Markov transitions, and aggregate resource identities. This module borrows that separation between transition, accounting, and stationary theory. It does not yet implement a finite-support Markov kernel, stationary distribution, stationary functional, or market-clearing theorem.

- [MarkovStationary.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/EconlibExamples/Equilibrium/MarkovStationary.lean)
- [Finite-support and stationary kernels](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Endogenous.lean)
- [Aggregate accounting](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Equilibrium/AggregateAccounting.lean)
- [Finite Markov chains](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Basic.lean)

### Streamly

- [Fused Stream state machine](https://github.com/composewell/streamly/blob/452182ac7339c441015d2c42ae1731a81f139c79/core/src/Streamly/Internal/Data/Stream/Type.hs)
- [CPS StreamK](https://github.com/composewell/streamly/blob/452182ac7339c441015d2c42ae1731a81f139c79/core/src/Streamly/Internal/Data/StreamK/Type.hs)
- [Stream fusion design](https://github.com/composewell/streamly/blob/452182ac7339c441015d2c42ae1731a81f139c79/docs/User/Explanatory/streams.md)

### Economic sources

Ashraf and Galor's paper is the source for the household and steady-state equations above. Turchin's structural-demographic framework motivates tracking population pressure, labour-market slack, subsistence stress, and elite overhang as distinct variables. The code records those inputs but does not claim a calibrated instability forecast.

- Ashraf and Galor, [“Dynamics and Stagnation in the Malthusian Epoch”](https://economics.brown.edu/sites/default/files/papers/2008-14_paper.pdf), Brown Economics Working Paper 2008-14; later published in *American Economic Review* 101(5), 2011.
- Turchin, [“Modeling Social Pressures Toward Political Instability”](https://doi.org/10.21237/C7CLIO4221333), *Cliodynamics* 4 (2013).
- Georgescu, [“The structural-demographic theory revisited”](https://doi.org/10.1371/journal.pone.0287912), *PLOS ONE* (2023).
- Sharp and Weisdorf, [“A Malthusian Model for all Seasons”](https://ideas.repec.org/p/kud/kuiedp/0707.html) (2007).

## Theorems and invariants present

| Declaration | Claim |
|---|---|
| \`binaryNumeratorStep\` | One more binary digit updates the prefix numerator by \(N_{n+1}=2N_n+b_n\). |
| \`dyadicNumeratorRefines\` | The prefix recurrence holds for every \`DyadicReal\`. |
| \`intervalUpperIsSuccessor\` | The interval upper numerator is one above its lower numerator. |
| \`approximationHasRequestedPrecision\` | The interval carries the requested precision exponent. |
| \`Trunc-is-proposition\` | The erased set quotient has proof-irrelevant inhabitants. |
| \`cutEquivalentRefl\`, \`cutEquivalentSym\`, \`cutEquivalentTrans\` | Extensional cut equivalence is reflexive, symmetric, and transitive. |
| \`lowerCutExtensionality\`, \`upperCutExtensionality\` | Pointwise equivalence gives equality of lower and upper predicates. |
| \`realFromCutRespectsEquivalence\` | Equivalent cuts have equal quotient representatives. |
| \`labourUseIsBounded\` | Used labour does not exceed dyadic labour capacity. |
| \`workersBoundedAfterStep\` | The next workforce does not exceed next population. |
| \`workersBoundedAtPositiveTime\` | The workforce bound holds at every positive finite horizon. |
| \`EventuallyLabourShortageIsProposition\` | Eventual labour shortage is proof-irrelevant. |
| \`malthusianStreamHead\` | The first observed economy is the initial economy. |
| \`foodLedgerConserves\`, \`populationLedgerConserves\`, \`fiscalLedgerConserves\` | Independent ledger records satisfy their stored conservation witnesses. |

The \`PeriodFlow\` record also carries the erased workforce, food, and fiscal certificates used by \`advanceEconomy\`. The module does not yet prove a generic Cobb–Douglas evaluator, Malthusian steady-state convergence, stationary-distribution existence or uniqueness, market clearing, or political-instability predictions.

## Remaining work

1. Prove algebraic laws for \`DyadicRationalEquivalent\`, including compatibility with addition, subtraction, and multiplication.
2. Implement certified integer interval evaluators for square roots and selected rational powers.
3. Prove the Cobb–Douglas output and real-wage enclosures from those evaluator certificates.
4. Connect the household fertility and child-time equations to a concrete \`periodFlow\` policy.
5. Add finite-support shocks and a dyadic stationary-functional interface before claiming stationary equilibrium.
6. Prove the Brown steady-state characterization under explicit positive parameter assumptions. Prove convergence separately with a constructive modulus.
