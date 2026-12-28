# Constructive Malthusian labour-capacity model

**Agda module:** \`MalthusianLabourMonolith.agda\`  
**Extraction:** Agda2HS, using the same baseline imports and options as \`CanonicalLearnerMonolith.agda\`  
**Runtime numerics:** arbitrary-precision Agda2HS \`Integer\` and exact dyadic rationals  
**Time:** natural-number periods, observed through a lazy coinductive stream

## Real-number representation

### Dyadic arithmetic

A dyadic rational is stored as

\[
q=\frac{m}{2^k},
\]

where \(m:\mathbb Z\) is represented by Agda2HS \`Integer\` and \(k:\mathbb N\). The representation is not normalized. \`DyadicRationalEquivalent\` compares two representations by cross-multiplying their powers-of-two denominators.

The module implements exact addition, subtraction, negation, multiplication, halving, integer embedding, and comparison. It does not use floating-point arithmetic.

A runtime \`DyadicReal\` stores an integer part and an infinite binary digit stream. The tail is a \`Haskell.Prim.Thunk\`. For a request at precision \(n\), the observer computes a numerator \(N_n\) and returns

\[
\left[\frac{N_n}{2^n},\frac{N_n+1}{2^n}\right].
\]

The interval width is \(2^{-n}\). The recurrence is

\[
N_{n+1}=2N_n+b_n,\qquad b_n\in\{0,1\}.
\]

\`binaryNumeratorStep\` and \`dyadicNumeratorRefines\` prove this recurrence. \`intervalUpperIsSuccessor\` and \`approximationHasRequestedPrecision\` certify the interval's numerator width and exponent.

### Dedekind cuts and extensional identity

The proof layer gives a Dedekind-cut representation over the dyadic rationals. Each cut has lower and upper predicates, with proof fields for:

- inhabitedness and roundedness of both cuts;
- separation and locatedness;
- invariance under equivalent numerator/denominator representations.

\`DyadicCutEquivalent\` expresses pointwise equivalence of lower and upper membership. \`lowerCutExtensionality\` and \`upperCutExtensionality\` turn those equivalences into equality of predicates using erased function extensionality and propositional extensionality. \`DedekindReal\` is the set quotient of cuts by this relation.

A \`CertifiedDyadicReal\` pairs the runtime observer with a cut and an erased \`DyadicSearchRealizes\` certificate. The certificate states both directions: strict bounds from a finite dyadic interval belong to the corresponding cut, and any strict cut membership is eventually witnessed by a sufficiently precise interval. Agda2HS retains the observer and erases the cut and certificate.

This is the boundary between exact computation and mathematical identity. Runtime code asks for finite precision. Proofs identify observers that denote the same Dedekind real.

### Truncation, quotients, and universe levels

\`Trunc A\` is the indiscrete set quotient

\[
\|A\|=A/(\lambda x\,y.\top).
\]

The quotient constructor computes as the identity. Its relation proof and set-truncation rule are erased. \`Trunc-rec\` uses the builtin quotient recursor, with the target required to be a proposition. \`Trunc-is-proposition\` proves that any two quotient elements are equal by eliminating both representatives and using the quotient's set witness.

This is the better fit for the pinned Agda 2.9 backend than adding a second impredicative encoding. It gives the propositional truncation interface expected by the Dedekind-cut definitions while keeping the quotient equations in the erased proof layer.

The module enables \`--erased-funext\`, \`--erased-propext\`, and \`--erased-quotients\`, and imports the corresponding \`Agda.Builtin.Erased\` interfaces under qualified names. Function extensionality turns pointwise equality into equality of cut predicates; propositional extensionality turns logical equivalence of proposition-valued memberships into equality; the quotient identifies extensionally equivalent cuts.

The file retains \`--type-in-type\` from the learner's options for the universe-resizing boundary around the cut predicates. **This option is logically inconsistent:** Agda disables universe consistency checking under it. The truncation implementation itself does not need \`--type-in-type\` or \`--rewriting\`; \`--rewriting\` is not enabled. Erasure removes these proof arguments from generated Haskell, but it does not make the Agda theory consistent.

### Real evaluator boundary

\`MalthusianRealParameters\` stores certified dyadic reals for total factor productivity, land quality, and subsistence income, plus a rationally encoded Cobb–Douglas elasticity. \`MalthusianRealFrame\` stores certified dyadic values for output per worker, real wage, and observed subsistence need.

\`MalthusianModel.realFrame\` supplies the numerical evaluator. Its result is then passed into \`periodFlow\`, so demographic and labour-supply rules can depend on the real wage and output per worker.

The module does not yet implement arbitrary irrational exponentiation or prove an evaluator for the continuous Cobb–Douglas function. A caller must supply both the dyadic observer and its erased realization certificate. For example, a square-root evaluator can be built with integer interval search and a proof that its intervals enclose the root. General rational powers need their own root-enclosure algorithm.

## Labour and resource accounting

A \`LabourAccount\` distinguishes workforce size, hours per worker, skill factor, labour demand, and labour used. Effective capacity is

\[
C_t=W_tH_tK_t.
\]

\`makeLabourAccount\` caps used labour at \(\min(C_t,D_t)\). The model separately measures

\[
\text{labour surplus}=C_t-U_t,
\]

\[
\text{labour shortage}=D_t-U_t,
\]

\[
\text{land displacement}=U_t-\min(X_t,U_t).
\]

Labour surplus is unused workforce capacity. Labour shortage is demand that exceeds available capacity. Land displacement is labour that could be supplied and demanded but cannot be used because of the land-slot cap.

The executable production fixture is

\[
Y_t=A_t\min(X_t,U_t).
\]

It captures fixed productive land slots. It is a discrete accounting rule, not an implementation of the differentiable Cobb–Douglas production function.

The economic state records population, workforce, land slots, food stocks, food productivity, per-person subsistence need, elite positions, incumbent elites, elite aspirants, and signed public debt. A \`PeriodFlow\` supplies births, deaths, workforce entries and exits, next-period labour demand, food consumption, elite admissions and exits, revenue, and spending.

The transition computes population, workforce, food-stock, elite-aspirant, and debt updates. Natural-number subtraction saturates at zero. Therefore a \`PeriodFlow\` that withdraws more people or food than the current stock is silently clamped by the runtime transition. The module does not claim conservation for arbitrary flows.

\`FoodLedger\`, \`PopulationLedger\`, and \`FiscalLedger\` each carry an erased conservation witness. Their theorem functions project those witnesses; they do not derive them from every \`advanceEconomy\` call.

The current structural-pressure index sums labour surplus, land displacement, food shortfall, and elite overproduction. It is an accounting indicator, not a calibrated probability of political instability.

## Malthusian dynamics

The continuous reference law is

\[
Y_t=(A_tX)^\alpha L_t^{1-\alpha},
\qquad
y_t=\left(\frac{A_tX}{L_t}\right)^\alpha,
\qquad 0<\alpha<1.
\]

In the two-period household model in Ashraf and Galor, parents allocate income between consumption and child quantity:

\[
c_t=(1-\gamma)y_t,
\qquad
n_t=\frac{\gamma y_t}{\rho},
\qquad
L_{t+1}=n_tL_t.
\]

Substitution gives

\[
L_{t+1}=\frac{\gamma}{\rho}(AX)^\alpha L_t^{1-\alpha}.
\]

For fixed productivity and land, the positive steady-state workforce and income per worker are

\[
\bar L=\left(\frac{\gamma}{\rho}\right)^{1/\alpha}AX,
\qquad
\bar y=\frac{\rho}{\gamma}.
\]

Thus higher productivity raises steady-state population while steady-state income per worker remains at subsistence in this model. These are the paper's analytical results. The Agda module provides the state and evaluator interfaces; it does not yet prove the steady-state formula or convergence.

The labour-capacity fields also permit a parental-time extension. Child-rearing time can reduce hours available for paid work. The transition callback receives the real frame, so this response can be calibrated without changing the state-stream representation.

## Infinite trajectories and partial search

\`MalthusianStream\` stores the current economy, current real frame, and a delayed tail. \`malthusianTrajectory\` evaluates the next frame only when the consumer forces that tail. This is productive on-demand observation. It does not prove convergence or stationarity.

\`firstLabourShortage\` uses \`Haskell.Extra.Delay\` to search for the first period with positive labour shortage. The search returns \`now\` when it finds one and \`later\` otherwise. It may delay forever if no shortage occurs. \`firstLabourShortageWithWitness\` extracts the result only when given \`HasResult\` evidence. This is the use case for \`Delay\`: an event search with unknown or possibly infinite termination.

The distinction from \`Haskell.Prim.Thunk\` is direct:

- \`Thunk\` represents the next observation of a productive infinite stream.
- \`Delay\` represents a computation that may eventually return a value, or may never return.

Streamly's fused \`Stream\` is a state machine with \`Yield\`, \`Skip\`, and \`Stop\` steps, designed for fused pipelines. \`StreamK\` is continuation-passing and is closer in control structure to a deferred tail. Neither is the sized coinductive interface used by the Agda2HS base library. For this model, \`Thunk\` is the stream representation and \`Delay\` is the partial search representation.

The source keeps \`--sized-types\` and \`Haskell.Prim.Thunk\`, matching \`CanonicalLearnerMonolith\`. Replacing this with \`--guardedness\` would change the Agda recursion discipline and would not match the pinned Agda2HS base interface.

## Relation to the reference developments

### TypeTopology and Martin Escardo

Andrew Sneap's TypeTopology files define dyadic rationals and Dedekind reals using lower and upper cuts. The dyadic-rational file is marked incomplete, and the dyadic-real file is also explicitly incomplete; it takes \`PropExt\`, propositional truncations, and \`FunExt\` as module parameters. This module uses the same cut structure, but uses the current Agda 2.9 erased-extensionality interfaces and a proof-erased quotient.

The impredicative truncation encoding follows Escardo's proposition-as-a-type construction. The original resizing work has both a \`--type-in-type\` version and a \`--rewriting\` version. This module uses \`--type-in-type\`, which was already in the learner's file options, and does not add rewrite rules.

References:
- [TypeTopology DyadicRationals](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/AndrewSneap/DyadicRationals.lagda)
- [TypeTopology DyadicReals](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/AndrewSneap/DyadicReals.lagda)
- [Escardo's impredicative proposition encoding](https://martinescardo.github.io/impredicativity/prop.html)
- [Escardo's rewriting-based alternative](https://martinescardo.github.io/impredicativity-via-rewriting/prop.html)

### Econlib MarkovStationary and accounting

Econlib's \`MarkovStationary.lean\` builds a two-state i.i.d.-uniform Markov exchange economy. Its stationary functional averages the two states, then proves aggregate accounting, household optimality, market clearing, and a stationary Walrasian equilibrium.

The surrounding files separate finite-support shock kernels, stationary aggregation, Markov transitions, and aggregate resource identities. This module follows that separation in its economy transition, real-frame callback, and accounting ledgers. It does not import Lean, Mathlib, or Econlib's measure-theoretic stationary existence machinery.

References:
- [MarkovStationary.lean](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/EconlibExamples/Equilibrium/MarkovStationary.lean)
- [Finite-support and stationary kernels](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Endogenous.lean)
- [Aggregate accounting](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Equilibrium/AggregateAccounting.lean)
- [Finite Markov chains](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Basic.lean)

### Streamly

- [Fused Stream state machine](https://github.com/composewell/streamly/blob/452182ac7339c441015d2c42ae1731a81f139c79/core/src/Streamly/Internal/Data/Stream/Type.hs)
- [CPS StreamK](https://github.com/composewell/streamly/blob/452182ac7339c441015d2c42ae1731a81f139c79/core/src/Streamly/Internal/Data/StreamK/Type.hs)
- [Stream fusion design](https://github.com/composewell/streamly/blob/452182ac7339c441015d2c42ae1731a81f139c79/docs/User/Explanatory/streams.md)

### Brown paper and structural-demographic extensions

Ashraf and Galor's model uses fixed land, diminishing returns to labour, and endogenous fertility. Its steady-state result is the analytical target stated above. Turchin's structural-demographic framework adds labour-market pressure, subsistence stress, elite overproduction, and state capacity. The current structural-pressure index records some of those components separately; it does not yet implement Turchin's full model.

References:
- Ashraf and Galor, [“Dynamics and Stagnation in the Malthusian Epoch”](https://economics.brown.edu/sites/default/files/papers/2008-14_paper.pdf), Brown Economics Working Paper 2008-14; later published in *American Economic Review* 101(5), 2011.
- Turchin, [“Modeling Social Pressures Toward Political Instability”](https://doi.org/10.21237/C7CLIO4221333), *Cliodynamics* 4 (2013).
- Georgescu, [“The structural-demographic theory revisited”](https://doi.org/10.1371/journal.pone.0287912), *PLOS ONE* (2023).
- Sharp and Weisdorf, [“A Malthusian Model for all Seasons”](https://ideas.repec.org/p/kud/kuiedp/0707.html) (2007).

## Theorems and invariants present

| Declaration | Claim |
|---|---|
| \`binaryNumeratorStep\` | Adding one digit updates the prefix numerator by \(N_{n+1}=2N_n+b_n\). |
| \`dyadicNumeratorRefines\` | The prefix refinement equation holds for every \`DyadicReal\`. |
| \`intervalUpperIsSuccessor\` | The interval's upper numerator is one above its lower numerator. |
| \`approximationHasRequestedPrecision\` | The returned interval records the requested exponent. |
| \`Trunc-is-proposition\` | The impredicative truncation type is proof-irrelevant. |
| \`lowerCutExtensionality\`, \`upperCutExtensionality\` | Pointwise equivalence gives equality of the cut predicates. |
| \`cutEquivalentRefl\`, \`cutEquivalentSym\`, \`cutEquivalentTrans\` | Cut equivalence is reflexive, symmetric, and transitive. |
| \`realFromCutRespectsEquivalence\` | Equivalent cuts map to equal quotient reals. |
| \`labourUseIsBounded\` | Used labour does not exceed effective labour capacity. |
| \`productiveLabourIsLandBounded\` | Productive labour does not exceed land slots. |
| \`workersBoundedAfterStep\`, \`workersBoundedAtPositiveTime\` | Workforce size remains bounded by population after every positive finite step. |
| \`foodLedgerConserves\`, \`populationLedgerConserves\`, \`fiscalLedgerConserves\` | Supplied ledgers satisfy their stored conservation witnesses. |

The module does not yet prove the Cobb–Douglas evaluator, Malthusian steady-state convergence, existence or uniqueness of a stationary distribution, market clearing, or political-instability predictions.

## Remaining proof and implementation work

1. Prove exact arithmetic laws for \`DyadicRationalEquivalent\`, including compatibility with addition and multiplication.
2. Supply certified integer interval-search evaluators for square roots and selected rational powers.
3. Prove the continuous Cobb–Douglas output and wage enclosures from those evaluator certificates.
4. Derive admissible population, food, and fiscal ledgers from \`PeriodFlow\`, instead of accepting independent ledger witnesses.
5. Add a finite-support shock kernel and a dyadic stationary-functional interface before claiming stationary equilibrium.
6. Prove the Brown steady-state characterization under explicit positive parameter assumptions. Prove convergence separately with a constructive modulus.
