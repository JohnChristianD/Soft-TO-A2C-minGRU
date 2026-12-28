# Constructive Malthusian labour-capacity model

**Agda module:** MalthusianLabourMonolith.agda  
**Extraction:** Agda2HS, with CanonicalLearnerMonolith's baseline imports and options  
**Runtime numerics:** arbitrary-precision Agda2HS Integer and exact dyadic rationals  
**Time:** natural-number periods, observed through Thunk; event search uses Delay

## 1. Design boundary

This development separates four layers:

1. A runtime computable-real observer, represented as an on-demand binary digit stream.
2. An erased Dedekind-cut account of the mathematical real denoted by that observer.
3. Exact dyadic-rational arithmetic for finite-precision economic accounts.
4. A Malthusian state transition whose real production and wage frame is explicitly supplied by an evaluator.

The first three layers have concrete Agda definitions and proof interfaces. The continuous Cobb–Douglas evaluator is still an interface: no claim is made that arbitrary irrational powers have already been implemented or verified.

## 2. Runtime exact reals and erased Dedekind cuts

### Dyadic observers

A finite dyadic rational is stored as

\[
q=\frac{m}{2^k},
\]

where \(m:\mathbb Z\) is an arbitrary-precision Agda2HS Integer and \(k:\mathbb N\). The representation is not normalized. DyadicRationalEquivalent compares representations by cross-multiplying their powers-of-two denominators.

Exact addition, subtraction, negation, multiplication, halving, integer embedding, and comparison are defined on these representations. No floating-point operation or bounded machine integer is involved.

DyadicReal stores an integer part and an infinite stream of binary digits:

    record DyadicReal : Type where
      constructor dyadicReal
      field
        integerPart      : Integer
        fractionalDigits : BinaryDigits ∞

The stream tail is Haskell.Prim.Thunk. At precision n, the observer computes numerator Nₙ and returns

\[
\left[\frac{N_n}{2^n},\frac{N_n+1}{2^n}\right].
\]

The interval width is \(2^{-n}\), and the prefix recurrence is

\[
N_{n+1}=2N_n+b_n,\qquad b_n\in\{0,1\}.
\]

binaryNumeratorStep and dyadicNumeratorRefines prove the recurrence. intervalUpperIsSuccessor and approximationHasRequestedPrecision certify the interval's numerator width and exponent.

This is a computable Cauchy-style representation: each finite observation is an exact dyadic interval. It is not a claim that every abstract Bishop real has a computable binary expansion.

### Dedekind cuts

DyadicCut represents a real by lower and upper predicates over dyadic rationals. Its erased fields carry:

- inhabitedness and roundedness of both cuts;
- separation and locatedness;
- invariance under equivalent numerator/denominator representations.

DyadicCutEquivalent expresses pointwise equivalence of lower and upper membership. lowerCutExtensionality and upperCutExtensionality use erased function extensionality and propositional extensionality to turn pointwise equivalence into equality of predicates.

DedekindReal is the set quotient of cuts by DyadicCutEquivalent. realFromCutRespectsEquivalence proves that equivalent cuts map to the same quotient real.

CertifiedDyadicReal pairs the runtime DyadicReal observer with an erased cut and an erased DyadicSearchRealizes certificate. The certificate connects finite interval observations to lower and upper cut membership in both directions. Agda2HS retains the runtime observer and erases the cut and realization proofs.

This is the central separation: runtime code requests finite precision; erased proofs identify observers denoting the same mathematical real.

### Quotient-based propositional truncation

Trunc A is the indiscrete set quotient

\[
\|A\| = A / (\lambda x\,y.\top).
\]

The quotient constructor computes as the identity. The relation proof, quotient equations, and set-truncation evidence are erased. Trunc-rec uses the builtin quotient recursor and permits elimination only into a proposition. Trunc-is-proposition proves that any two elements of the quotient are equal using the quotient's set witness.

This replaces the previous impredicative resized-proposition encoding. It is the direct Agda 2.9 quotient construction and does not need rewriting rules or an impredicative resizing postulate.

The file enables --erased-funext, --erased-propext, and --erased-quotients, importing the corresponding Agda.Builtin.Erased modules under qualified names. Quotient support itself includes erased function extensionality; the explicit funext and propext flags document the proof principles used by the cut-extensionality lemmas.

The file still retains --type-in-type because the Agda OPTIONS are kept aligned with CanonicalLearnerMonolith. It is not the implementation of Trunc, and it is not required by the quotient construction above. It remains an inconsistent universe assumption for the overall Agda file, so erasing its proofs does not make the entire theory consistent. --rewriting is not enabled, and no global REWRITE rules are declared.

## 3. The continuous Malthusian evaluator boundary

MalthusianRealParameters stores certified dyadic reals for total factor productivity, land quality, subsistence income, fertility preference, and child-rearing time cost, together with a rationally encoded Cobb–Douglas elasticity.

MalthusianRealFrame stores certified dyadic values for output per worker, real wage, observed subsistence need, and children per adult.

The continuous reference production law is

\[
Y_t=(A_tX)^\alpha L_t^{1-\alpha},
\qquad
y_t=\left(\frac{A_tX}{L_t}\right)^\alpha,
\qquad 0<\alpha<1.
\]

MalthusianModel.realFrame is the numerical evaluator boundary. It receives the model parameters and current economy and supplies certified real outputs. The real frame is then passed into periodFlow, so demographic and labour-supply rules can depend on wages, output per worker, subsistence need, and fertility.

outputPerWorkerLower takes the lower endpoint of a requested dyadic interval. foodOutput multiplies its non-negative part by the integer workforce count. This is a conservative exact dyadic output estimate at the model's declared accountingPrecision.

The module does not yet implement arbitrary irrational exponentiation, nor prove an evaluator for the continuous Cobb–Douglas function. A caller must supply the dyadic observer and its erased realization certificate. A square-root evaluator can be built with integer interval search and a proof that its intervals enclose the root. General rational powers need their own certified root-enclosure algorithms.

## 4. Labour-capacity accounting over exact dyadics

LabourAccount keeps workforce size as a Nat count and stores hours per worker, skill factor, labour demand, and labour used as exact DyadicRational values.

Effective capacity is

\[
C_t=W_tH_tS_t.
\]

The erased record fields require non-negative hours, skill, demand, and utilisation, and certify

\[
U_t\le C_t,\qquad U_t\le D_t.
\]

The model reports two distinct labour-market quantities:

\[
\text{unused capacity}=\max(0,C_t-U_t),
\]

\[
\text{unfilled demand}=\max(0,D_t-U_t).
\]

They are separate from each other and from population counts. This avoids adding quantities with incompatible units.

The former hard land-slot min-production fixture is removed from the continuous model. Land quality and productivity enter through the certified Cobb–Douglas real frame instead.

## 5. Indexed period flows and conservation

Economy stores natural-number population and elite counts, together with dyadic food stocks, subsistence requirements, and signed public debt.

PeriodFlow is indexed by the current Economy, its MalthusianRealFrame, and the chosen precision. It supplies the next labour account, food stock, elite aspirant count flows, and public debt. Erased fields certify:

- deaths do not exceed population after births;
- workforce entries/exits balance exactly;
- next workforce does not exceed next population;
- food consumption and closing food stock are non-negative;
- opening food plus conservative output equals closing food plus consumption, up to DyadicRationalEquivalent;
- elite exits do not exceed available aspirants plus admissions;
- public revenue and spending are non-negative;
- next public debt equals opening debt plus spending minus revenue, up to DyadicRationalEquivalent.

advanceEconomy consumes this indexed flow. It does not accept an arbitrary unvalidated PeriodFlow, and rational food/fiscal updates do not use saturating Nat subtraction.

The separate FoodLedger, PopulationLedger, and FiscalLedger remain useful standalone witnesses for hand-built accounting records. Their theorem functions project those stored witnesses; they do not prove that every possible external flow is admissible.

StructuralPressure is a product with separate components for unused labour capacity, unfilled labour demand, subsistence gap, and elite overhang. It is deliberately not a single sum of incommensurable quantities and is not a calibrated probability of political instability.

## 6. Brown's household choice and Malthusian steady state

In Ashraf and Galor's two-period household model, parents allocate income between consumption and child quantity:

\[
c_t=(1-\gamma)y_t,
\qquad
n_t=\frac{\gamma y_t}{\rho},
\qquad
L_{t+1}=n_tL_t.
\]

Substituting the production function gives

\[
L_{t+1}=\frac{\gamma}{\rho}(AX)^\alpha L_t^{1-\alpha}.
\]

For fixed productivity and land, the positive steady-state workforce and income per worker are

\[
\bar L=\left(\frac{\gamma}{\rho}\right)^{1/\alpha}AX,
\qquad
\bar y=\frac{\rho}{\gamma}.
\]

Thus, within this model, higher productivity raises steady-state population while steady-state income per worker remains at the subsistence level. These are the paper's analytical results; the present Agda module provides the state/evaluator interfaces but does not yet prove the steady-state formula or convergence.

The fertility-preference and child-rearing-time parameters permit a parental-time extension. Child-rearing can reduce hours available for paid production; the real frame supplies children per adult, and the transition callback can translate that quantity into the next labour account.

## 7. Productive streams and partial event search

MalthusianStream stores the current economy, current real frame, and a delayed tail. malthusianTrajectory evaluates the next state only when the tail is forced. This is productive on-demand observation. It does not prove convergence, stationarity, or eventual crisis.

firstLabourShortage uses Haskell.Extra.Delay to search for the first period with positive labour shortage. The search returns now when it finds one and later otherwise. It may delay forever if no shortage occurs.

firstLabourShortageWithWitness extracts the period only when given HasResult evidence. EventuallyLabourShortage is the propositional truncation of an eventual-result witness; it asserts mere eventuality without exposing a particular period. This illustrates why Delay and Trunc play distinct roles:

- Thunk represents the productive next observation of an infinite stream.
- Delay represents a computation that may eventually return, or may never return.
- Trunc records a propositionally truncated existence claim.
- HasResult supplies the actual witness needed to extract a concrete result.

Streamly's fused Stream is a state machine with Yield, Skip, and Stop steps, designed for fused pipelines. StreamK is continuation-passing and closer in control structure to a deferred tail. Neither is the sized coinductive interface used by the Agda2HS base library. For this model, Thunk is the trajectory representation and Delay is the partial search representation.

The source keeps --sized-types and Haskell.Prim.Thunk, matching CanonicalLearnerMonolith. Replacing this with --guardedness changes the Agda corecursion discipline and is not a drop-in replacement for the pinned Agda2HS Thunk interface.

## 8. Relation to the reference developments

### TypeTopology and Martin Escardo

Andrew Sneap's TypeTopology files develop dyadic rationals and Dedekind reals using lower and upper cuts. The inspected dyadic-rational and dyadic-real thesis files are explicitly incomplete; the latter takes PropExt, propositional truncations, and FunExt as module parameters. This module follows the cut-based representation idea but uses Agda 2.9 erased extensionality and quotient primitives directly. It does not import the incomplete TypeTopology files.

References:
- [TypeTopology DyadicRationals](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/AndrewSneap/DyadicRationals.lagda)
- [TypeTopology DyadicReals](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/AndrewSneap/DyadicReals.lagda)
- [TypeTopology signed-digit exact search](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/Chapter6/SignedDigitSearch.lagda)
- [Escardo's impredicative proposition encoding](https://martinescardo.github.io/impredicativity/prop.html)
- [Escardo's rewriting-based alternative](https://martinescardo.github.io/impredicativity-via-rewriting/prop.html)

### Econlib MarkovStationary and accounting

Econlib's MarkovStationary.lean builds a two-state i.i.d.-uniform Markov exchange economy. Its stationary functional averages the two states, then proves aggregate accounting, household optimality, market clearing, and a stationary Walrasian equilibrium.

The surrounding files separate finite-support shock kernels, stationary aggregation, Markov transitions, and aggregate resource identities. This module follows that separation in its indexed transition and accounting witnesses. It does not import Lean, Mathlib, or Econlib's measure-theoretic stationary-existence machinery.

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

Ashraf and Galor's model uses fixed land, diminishing returns to labour, and endogenous fertility. Its steady-state result is the analytical target stated above. Turchin's structural-demographic framework adds labour-market pressure, subsistence stress, elite overproduction, and state capacity. The current structural-pressure record stores distinct components; it does not implement Turchin's full model.

References:
- Ashraf and Galor, [“Dynamics and Stagnation in the Malthusian Epoch”](https://economics.brown.edu/sites/default/files/papers/2008-14_paper.pdf), Brown Economics Working Paper 2008-14; later published in American Economic Review 101(5), 2011.
- Turchin, [“Modeling Social Pressures Toward Political Instability”](https://doi.org/10.21237/C7CLIO4221333), Cliodynamics 4 (2013).
- Georgescu, [“The structural-demographic theory revisited”](https://doi.org/10.1371/journal.pone.0287912), PLOS ONE (2023).
- Sharp and Weisdorf, [“A Malthusian Model for all Seasons”](https://ideas.repec.org/p/kud/kuiedp/0707.html) (2007).

## 9. Theorems and invariants present

| Declaration | Claim |
|---|---|
| binaryNumeratorStep | Adding one digit updates the prefix numerator by \(N_{n+1}=2N_n+b_n\). |
| dyadicNumeratorRefines | The prefix refinement equation holds for every DyadicReal. |
| intervalUpperIsSuccessor | The interval's upper numerator is one above the lower numerator. |
| approximationHasRequestedPrecision | The returned interval records the requested exponent. |
| Trunc-is-proposition | The quotient truncation is proposition-valued. |
| cutEquivalentRefl, cutEquivalentSym, cutEquivalentTrans | Cut equivalence is reflexive, symmetric, and transitive. |
| lowerCutExtensionality, upperCutExtensionality | Pointwise equivalence gives equality of the cut predicates. |
| realFromCutRespectsEquivalence | Equivalent cuts map to equal quotient reals. |
| labourUseIsBounded | Used labour does not exceed dyadic effective capacity. |
| workersBoundedAfterStep | The next workforce does not exceed the next population. |
| workersBoundedAtPositiveTime | The workforce/population bound holds at each positive finite horizon. |
| foodConservation, fiscalConservation, workforceConservation | Every accepted PeriodFlow carries erased exact balance certificates. |
| firstLabourShortageWithWitness | A concrete shortage period is extracted only from a HasResult witness. |

No Malthusian steady-state convergence, stationary-distribution existence, market clearing, or political-instability prediction theorem is claimed.

## 10. Remaining proof and implementation work

1. Prove exact arithmetic laws for DyadicRationalEquivalent, including compatibility with addition and multiplication.
2. Supply certified integer interval-search evaluators for square roots and selected rational powers.
3. Prove the continuous Cobb–Douglas output, wage, need, and fertility enclosures from those evaluator certificates.
4. Derive PeriodFlow's population, workforce, food, elite, and fiscal witnesses from a concrete demographic policy rather than accepting them as inputs.
5. Add a finite-support shock kernel and a dyadic stationary-functional interface before claiming stationary equilibrium.
6. Prove the Brown steady-state characterization under explicit positive parameter assumptions. Prove convergence separately with a constructive modulus.
