# Constructive Malthusian labour-capacity model

**Status:** Initial formal model and Agda2HS extraction boundary  
**Module:** MalthusianLabourMonolith.agda  
**Logic:** Intensional Agda with K and erased proof arguments  
**Arithmetic:** Arbitrary-precision Agda2HS Integer for exact dyadic numerators; Nat for counts and exponents  
**Time:** Natural-number periods, with an on-demand coinductive observation stream

## Purpose and boundary

This module gives a constructive representation of computable real approximations, exact dyadic-rational arithmetic, a labour-capacity account, a discrete Malthusian state transition, and an on-demand infinite trajectory.

It deliberately keeps three claims separate:

1. The dyadic representation and the accounting lemmas are Agda definitions and proofs.
2. The continuous Malthusian production law is a specification carried by the real-parameter and real-frame interfaces.
3. Historical fit, equilibrium, stationarity, and convergence are research hypotheses. The present module does not prove them.

The source uses the same Agda options and baseline imports as CanonicalLearnerMonolith.agda. It additionally imports Haskell.Extra.Delay because the first-shortage search uses a computation that may run forever unless an eventual-result witness is supplied.

No Cubical mode, function extensionality, propositional extensionality, quotient soundness, Markov's Principle, or Brouwer compactness is assumed. --sized-types and Haskell.Prim.Thunk govern productive observation.

## 1. On-demand dyadic real representation

### 1.1 Infinite binary expansion

DyadicReal stores an arbitrary-precision integer part and a coinductive stream of binary fractional digits:

    record DyadicReal : Type where
      constructor dyadicReal
      field
        integerPart      : Integer
        fractionalDigits : BinaryDigits ∞

Each stream tail is a Haskell.Prim.Thunk. No eager infinite list is constructed. A consumer requests only the prefix it needs.

For a real represented by integer part k and digits b₀,b₁,…, the first n digits define an integer numerator

\[
N_n = 2^n k + \sum_{j<n} b_j 2^{n-1-j}.
\]

The represented value lies in the dyadic interval

\[
\left[\frac{N_n}{2^n},\frac{N_n+1}{2^n}\right].
\]

The interval width is \(2^{-n}\). Thus the representation provides an explicit precision schedule. The observer computes more digits only when greater precision is requested.

The executable function binaryNumeratorFrom calculates the prefix by recurrence. The proof binaryNumeratorStep establishes

\[
N_{n+1}=2N_n+b_n.
\]

dyadicNumeratorRefines lifts this step to a DyadicReal. intervalUpperIsSuccessor, approximationHasRequestedPrecision, and binaryDigitIsBounded establish the local interval representation and digit bound.

This is a computable binary-expansion real. It is not a representation of every abstract Bishop real without an additional computability or choice assumption. In particular, the development does not identify functions extensionally or quotient binary streams by equality of their limits.

### 1.2 Exact dyadic rationals

A finite dyadic rational is stored as

\[
q=\frac{m}{2^k},
\]

with arbitrary-precision integer numerator m and natural exponent k. The module defines exact addition, subtraction, negation, multiplication, halving, integer embedding, and scale alignment.

Representations are not normalized. For example, 1/2 and 2/4 can have distinct records. DyadicRationalEquivalent expresses equality by cross-multiplying their powers-of-two denominators. This avoids quotient types and keeps representation equality intensional.

These operations remain exact. They do not use Double, machine-width integer arithmetic, a foreign numerical library, or floating-point rounding.

### 1.3 What is not implemented

The continuous production specification is the Ashraf–Galor Cobb–Douglas law:

\[
Y_t=(AX)^\alpha L_t^{1-\alpha},
\qquad
y_t=\left(\frac{AX}{L_t}\right)^\alpha,
\qquad 0<\alpha<1.
\]

MalthusianRealParameters stores dyadic real parameters and a rationally encoded elasticity. MalthusianRealFrame stores dyadic enclosures for output per worker, real wage, and observed subsistence need.

MalthusianModel.realFrame is an explicit evaluator boundary. A caller supplies the procedure that computes those enclosures. The module does not yet implement arbitrary irrational exponentiation, a square-root/root-search evaluator for all allowed elasticities, or a proof that a supplied evaluator encloses the Cobb–Douglas value. The executable food-production function below is a separate discrete land-capped model.

An exact representation of real values does not by itself provide exact algorithms for every real operation. In particular, deciding whether a real is exactly equal to an integer can require unbounded observation. A later evaluator needs a precision/refinement contract and explicit separation evidence for any decision that depends on a strict comparison.

## 2. Labour as a productive flow

The labour account keeps people, available worker-time, and effective labour services separate.

LabourAccount stores:
- workforce size;
- available hours per worker in one period;
- a non-negative skill/health factor;
- labour demand;
- labour actually used.

Available effective labour capacity is

\[
C_t=W_t H_t K_t.
\]

The constructor makeLabourAccount sets actual labour use to the lesser of capacity and demand. Therefore labourUseIsBounded proves

\[
U_t\le C_t.
\]

The model also separates two sources of unused labour:

\[
\text{labour surplus}=C_t-U_t,
\]

\[
\text{land-displaced labour}
=U_t-\min(X_t,U_t).
\]

The first is unused workforce capacity relative to demand. The second is labour that could be supplied and demanded but is displaced by the fixed land-slot limit. They are not conflated in structuralPressure.

The discrete production fixture is

\[
Y_t=A_t\min(X_t,U_t),
\]

where Xₜ is the finite land-slot capacity and Aₜ is integer output per productive labour unit. productiveLabourIsLandBounded proves that productive labour never exceeds the land-slot bound.

This production fixture has a hard capacity threshold. It is intentionally simpler than the continuous Cobb–Douglas function. It is suitable for checking exact accounting and land saturation, not for claiming the same differentiable marginal-product curve as the Brown model.

## 3. Economy state and transitions

Economy stores population, workforce and labour capacity, land slots, food stocks and productivity, subsistence food per person, incumbent elite positions, elite aspirants, and signed public debt.

The period transition receives a PeriodFlow containing births, deaths, workforce entries and exits, next-period labour demand, food consumption, elite admissions and exits, public revenue, and public spending.

The transition updates:

\[
P_{t+1}=P_t+B_t-D_t,
\]

\[
W_{t+1}=\min(P_{t+1},W_t+I^W_t-O^W_t),
\]

\[
Q_{t+1}=Q_t+Y_t-C^F_t,
\]

\[
Debt_{t+1}=Debt_t+G_t-T_t.
\]

The population, workforce, and food-stock equations use natural-number subtraction, which saturates at zero. Inputs must therefore be calibrated so that the subtracted flow does not exceed the available stock if exact conservation is intended. The current transition does not carry an admissibility proof for every supplied PeriodFlow. The standalone FoodLedger, PopulationLedger, and FiscalLedger records carry explicit conservation witnesses, but those witnesses are supplied by the caller and are not automatically derived from advanceEconomy.

This is an explicit limitation of the first transition kernel. A follow-up refinement can make the admissibility witness part of the erased transition argument and derive each ledger from the validated flow. It must not claim conservation for arbitrary inputs while retaining saturating subtraction.

The current subsistence requirement is

\[
R_t=P_t c_{\min},
\]

and the resource shortfall is

\[
S_t=\max(0,R_t-(Q_t+Y_t)).
\]

In the implementation, natural subtraction expresses the non-negative shortfall.

Elite overproduction is represented by

\[
O^E_t=\max(0,E_t+A^E_t-J_t),
\]

where Eₜ is the number of incumbent elites, Aᴱₜ is the number of aspirants, and Jₜ is the number of elite positions.

The integer structural-pressure index currently adds labour surplus, land-displaced labour, subsistence shortfall, and elite overproduction. It is a bookkeeping indicator, not an empirically calibrated political-instability probability.

## 4. Real-valued demographic response

The continuous real frame and the demographic transition are connected explicitly in MalthusianModel:

- realFrame receives real parameters and the current economy, and returns dyadic enclosures for output per worker, wages, and observed subsistence need.
- periodFlow receives the current economy and its real frame, and returns demographic, labour, food, elite, and fiscal flows.

This leaves the response function visible and replaceable. A Malthusian calibration can make births respond positively to income, make demographic exits depend on subsistence shortfall, and account for child-rearing time as a reduction in available parental labour. The present source provides the inputs and transition location for those laws; it does not hard-code the Ashraf–Galor household optimization into periodFlow.

The Brown paper's two-period household derives

\[
c_t=(1-\gamma)y_t,
\qquad
n_t=\frac{\gamma y_t}{\rho},
\qquad
L_{t+1}=n_t L_t.
\]

Substituting the production function gives

\[
L_{t+1}
=\frac{\gamma}{\rho}(AX)^\alpha L_t^{1-\alpha}.
\]

For fixed technology and land, its positive steady-state workforce is

\[
\bar L=
\left(\frac{\gamma}{\rho}\right)^{1/\alpha}AX,
\]

and steady-state income per worker is

\[
\bar y=\frac{\rho}{\gamma}.
\]

Technology therefore raises long-run population under this model while leaving the steady-state income per worker unchanged. These are the paper's analytical results. The present Agda module does not yet prove these equations or their convergence theorem. They are the intended specification for a later constructive real evaluator and demographic response.

The paper also discusses parental time costs. Its footnote 6 says the qualitative result remains under a parental-time child-rearing cost when a subsistence-consumption constraint is present. That gives a direct motivation for representing labour capacity as WₜHₜKₜ: child-rearing time can reduce the time available for paid production.

## 5. Coinductive time and eventual-event search

EconomyStream and MalthusianStream are coinductive records whose tails use Haskell.Prim.Thunk. Each next state or real frame is evaluated on demand.

The stream establishes the availability of observations at every finite index. It does not prove convergence, stationarity, or eventual crisis.

firstLabourShortage uses Haskell.Extra.Delay for an unbounded search. A search may continue forever. firstLabourShortageWithWitness calls runDelay only when given an erased HasResult witness. The delay monad itself does not prove that a shortage eventually occurs.

This is a useful division:
- Thunk represents a productive stream tail.
- Delay represents a computation whose result may arrive after an unknown finite number of steps.
- HasResult supplies evidence that the delayed search actually terminates.

The pinned Agda2HS backend compiles Thunk through its sized coinductive representation and special-cases Delay to its result type. The runtime representation of Delay is therefore transparent. The witness is erased.

## 6. Streamly comparison

Streamly's fused Stream is a state machine: a step function consumes explicit state and yields Yield, Skip, or Stop. That representation is built for fused high-throughput pipelines.

Streamly's StreamK is continuation-passing. Each continuation represents the remaining producer. It is closer in control structure to deferred tails than fused Stream, though it is not an Agda-sized coinductive value and has no HasResult termination witness.

The Malthusian trajectory needs a lazy, on-demand sequence of states, so Haskell.Prim.Thunk is the appropriate representation. It does not need Streamly's fused producer state machine.

## 7. Why sized Thunk, not --guardedness

The module retains the exact --sized-types option used by CanonicalLearnerMonolith. The pinned Agda2HS base library defines Haskell.Prim.Thunk as a sized coinductive record and compiles it unboxed.

Agda's --guardedness option is an alternative guarded corecursion checker, but it is mutually exclusive with --sized-types. More importantly, the pinned Agda2HS repository contains negative backend tests for --guardedness coinductive records. It is not a known safer drop-in replacement for the supported Thunk interface.

References:
- [Pinned Haskell.Prim.Thunk](https://github.com/agda/agda2hs/blob/3d1e377a6926bb37f2d776b55a8823b21b33d222/lib/base/Haskell/Prim/Thunk.agda)
- [Pinned Haskell.Extra.Delay](https://github.com/agda/agda2hs/blob/3d1e377a6926bb37f2d776b55a8823b21b33d222/lib/base/Haskell/Extra/Delay.agda)
- [Agda2HS coinduction example](https://github.com/agda/agda2hs/blob/3d1e377a6926bb37f2d776b55a8823b21b33d222/docs/source/features.md)
- [Streamly fused stream state machine](https://github.com/composewell/streamly/blob/452182ac7339c441015d2c42ae1731a81f139c79/core/src/Streamly/Internal/Data/Stream/Type.hs)
- [Streamly CPS stream](https://github.com/composewell/streamly/blob/452182ac7339c441015d2c42ae1731a81f139c79/core/src/Streamly/Internal/Data/StreamK/Type.hs)
- [Streamly stream-fusion design](https://github.com/composewell/streamly/blob/452182ac7339c441015d2c42ae1731a81f139c79/docs/User/Explanatory/streams.md)

## 8. Econlib reference and the stationarity boundary

The Lean files are used as modelling references only. They are not imported, translated, or assumed.

Econlib's MarkovStationary.lean constructs a two-state Bool economy with an i.i.d.-uniform finite-support shock kernel. It uses the uniform stationary functional

\[
\pi(f)=\frac{f(\mathrm{false})}{2}
       +\frac{f(\mathrm{true})}{2}
\]

and proves aggregate accounting, consumer optimality, market clearing, and a stationary Walrasian equilibrium for a one-good example.

The surrounding Econlib modules separate:
- finite-state Markov chains and their one-step distribution update;
- finite-support endogenous shock kernels and their Koopman expectation operator;
- stationary aggregation;
- aggregate wealth, consumption, capital, and market-clearing identities.

The Malthusian Agda module borrows the separation between a transition kernel, a stationary aggregate, and accounting identities. It does not yet implement a finite-support probability kernel, stationary functional, invariant distribution, or stationary-equilibrium theorem. Econlib's measure-valued existence results use Mathlib's measure/topology machinery and noncomputable constructions; those assumptions are not imported into this intensional Agda model.

References:
- [Econlib MarkovStationary example](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/EconlibExamples/Equilibrium/MarkovStationary.lean)
- [Econlib finite-support and stationary kernels](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Endogenous.lean)
- [Econlib aggregate accounting](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Equilibrium/AggregateAccounting.lean)
- [Econlib finite Markov chains](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib/Probability/Markov/Basic.lean)

## 9. TypeTopology reference

The TypeTopology dyadic-real and exact-real-search developments provide useful ideas about dyadic approximation and refinement. The inspected thesis files are incomplete and use function extensionality, propositional extensionality, or propositional truncation in their surrounding development. This module does not import those files or their assumptions. It adopts the concrete refinement idea only.

- [TypeTopology DyadicReals](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/AndrewSneap/DyadicReals.lagda)
- [TypeTopology Boehm verification](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/Chapter5/BoehmVerification.lagda)
- [TypeTopology signed-digit search](https://github.com/martinescardo/TypeTopology/blob/fbf6f6b6896d3f5385835efd40a7764965b1dd40/source/TWA/Thesis/Chapter6/SignedDigitSearch.lagda)

## 10. Theorems currently present

The source proves the following statements:

| Declaration | Result |
|---|---|
| binaryNumeratorStep | One more binary digit refines the prefix numerator by \(N_{n+1}=2N_n+b_n\). |
| dyadicNumeratorRefines | The refinement equation holds for each DyadicReal. |
| intervalUpperIsSuccessor | The upper numerator is exactly one unit above the lower numerator. |
| approximationHasRequestedPrecision | The interval carries the requested precision exponent. |
| binaryDigitIsBounded | Each digit is either zero or one. |
| labourUseIsBounded | Used labour does not exceed effective labour capacity. |
| productiveLabourIsLandBounded | Productive labour does not exceed land slots. |
| workersBoundedAfterStep | The updated workforce does not exceed updated population. |
| workersBoundedAtPositiveTime | The same workforce bound holds after each positive finite horizon. |
| economyStreamHead | The first observation of the coinductive economy stream is its initial state. |
| foodLedgerConserves | A supplied food ledger satisfies its witnessed conservation identity. |
| populationLedgerConserves | A supplied population ledger satisfies its witnessed conservation identity. |
| fiscalLedgerConserves | A supplied fiscal ledger satisfies its witnessed balance identity. |

The ledger lemmas project witnesses stored in their records. They do not derive those witnesses from arbitrary transitions. The module does not yet prove convergence to a Malthusian steady state, existence or uniqueness of a stationary distribution, market clearing, or Turchin's elite-overproduction predictions.

## 11. Economic interpretation and evidence

Ashraf and Galor's paper tests the Malthusian prediction that better technology and land productivity raised population density more strongly than income per capita over 1–1500 CE. Its model has fixed land, diminishing labour productivity, endogenous fertility, and a two-period household. The formalisation uses these as the continuous specification and research target. Its integer land-slot model is a deliberately separate discrete accounting fixture.

Peter Turchin's structural-demographic framework adds interacting pressures involving the general population, elites, and the state, including labour oversupply, real wages, and elite overproduction. A later structural-demographic extension could use the existing labour-surplus, land-displacement, subsistence-shortfall, and elite-position fields as separate inputs to a calibrated stress model.

The empirical claims remain contestable. Georgescu's 2023 test reports that several structural-demographic predictions were not supported by the US data examined. Sharp and Weisdorf's seasonal Malthusian model also warns that annual labour totals can hide low-season surplus and high-season bottlenecks.

Sources:
- Ashraf and Galor, [“Dynamics and Stagnation in the Malthusian Epoch”](https://economics.brown.edu/sites/default/files/papers/2008-14_paper.pdf), Brown Economics Working Paper 2008-14 (July 2010 draft; published in American Economic Review 101(5), 2011).
- Turchin (2013), [“Modeling Social Pressures Toward Political Instability”](https://doi.org/10.21237/C7CLIO4221333), Cliodynamics 4:241–280.
- Georgescu (2023), [“The structural-demographic theory revisited: An empirical test for industrialized societies”](https://doi.org/10.1371/journal.pone.0287912), PLOS ONE.
- Sharp and Weisdorf (2007), [“A Malthusian Model for all Seasons: A Theoretical Approach to Labour Input and Labour Surplus in Traditional Agriculture”](https://ideas.repec.org/p/kud/kuiedp/0707.html).

## 12. Next proof obligations

1. Prove nestedness of consecutive dyadic intervals as a cross-multiplied integer inequality.
2. Prove arithmetic laws for DyadicRationalEquivalent, including addition and multiplication compatibility.
3. Implement a constructive evaluator for selected rational elasticity cases, beginning with square roots and explicit root-enclosure certificates.
4. Connect the evaluator's enclosures to the Cobb–Douglas output and real-wage equations.
5. Make PeriodFlow admissibility an erased transition argument so natural subtraction cannot silently mask invalid demographic or resource flows.
6. Derive food, population, and fiscal ledgers from validated transitions rather than accepting independent ledger witnesses.
7. Add finite-support shock kernels and a dyadic stationary-functional interface before claiming stationary equilibrium.
8. Prove the Brown model's steady-state characterisation under explicit positive parameter hypotheses. Prove convergence separately, using a constructive modulus or monotone-sequence argument with a stated rational bound.

No convergence, compactness, or eventual-event theorem is claimed until its constructive hypotheses and witnesses are present.
