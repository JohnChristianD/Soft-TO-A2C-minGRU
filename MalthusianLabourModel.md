# Malthusian labour accounting over Dedekind dyadic reals

**Agda module:** `MalthusianLabourMonolith.agda`  
**Compiler:** Agda 2.9.0 with Agda2HS 1.5 at revision `3d1e377a6926bb37f2d776b55a8823b21b33d222`  
**Runtime arithmetic:** exact `Integer` dyadics  
**Infinite time:** sized `Haskell.Prim.Thunk`; partial event search uses `Haskell.Extra.Delay`

## Real representation

The source follows Andrew Sneap's `TWA.Thesis.AndrewSneap.DyadicReals` interface and its dependency `DyadicRationals`.

A dyadic rational is represented by an integer numerator and a natural denominator exponent,
`m / 2^k`. The erased `lowestTerms` field enforces TypeTopology's canonical condition: either `k = 0`, or `k > 0` and `m` is odd. `normaliseDyadic` reduces even numerators while the exponent is positive. Arithmetic uses `Integer` and `Nat` operations from `Haskell.Prelude`; runtime powers and finite horizons use a single `Integer`-counted spine folded with Prelude `foldl`, since the pinned Agda2HS `replicateNat` has no executable Haskell translation. Proof-only finite replication remains erased.

A real `ℝ-d` is a pair of powersets of dyadic rationals, with six cut laws:

1. inhabited lower cut;
2. inhabited upper cut;
3. rounded lower cut;
4. rounded upper cut;
5. disjointness;
6. locatedness.

The port keeps the upstream module's explicit propositional-truncation parameter and proposition-valued powerset encoding. Dyadics use `Haskell.Extra.Refinement.∃` for relevant numerator/exponent data with erased lowest-terms evidence. The real carrier is `Haskell.Extra.Erase` over Agda's universe-polymorphic dependent pair of lower/upper cuts and cut-law evidence. The pinned `Haskell.Extra.Sigma` is monomorphic at `Set`, too small for this `Set₁` powerset family; the builtin Sigma is used only inside erased proof data and does not reach generated Haskell. `_ℝ-d≤_` is lower-cut inclusion. Equality from mutual lower- and upper-cut inclusion uses erased function extensionality and erased propositional extensionality.

`DyadicCutApproximation` is the runtime bridge. For an erased real cut it stores lower and upper dyadic endpoint functions, each indexed by requested precision. Its erased certificates establish lower- and upper-cut membership and an interval-width bound of at most `2⁻ⁿ`. No binary digit stream or bespoke search algorithm is introduced.

**There is no quotient in the upstream `DyadicReals` definition.** It defines `ℝ-d` as a dependent pair of cuts and cut-law evidence. Agda 2.9.0's quotient module is named `Agda.Builtin.Erased.Quotient`, not `Agda.Builtin.Quotient`. It is not needed for this port: adding a quotient would change the upstream representation and add respectfulness and quotient-elimination obligations without replacing the function-extensionality argument for powerset equality.

## Precisely exposed incompleteness

The upstream file labels itself incomplete and leaves exactly three cut-closure constructions open. This module exposes those same obligations as erased arguments:

- `ℝd-`: prove that the negated lower and upper cuts satisfy all six cut laws.
- `_ℝd+_`: prove that the sum cuts satisfy all six cut laws.
- `ℤ[1/2]-to-ℝ-d`: prove that the lower and upper cuts induced by a dyadic rational satisfy all six cut laws.

These are explicit proof inputs, not postulates and not fabricated proofs. The shared definitions and order interface are present. No quotient-respectfulness layer or runtime real observer is added.

## Use in the Malthusian model

`MalthusianRealParameters` stores productivity, land quality, subsistence income, fertility preference, child-rearing time cost, and a rational Cobb–Douglas elasticity. Each real parameter is an erased Dedekind cut paired with a runtime `DyadicCutApproximation`; the Haskell evaluator therefore receives actual dyadic endpoint functions instead of erased real data alone.

`MalthusianRealFrame` has the same shape for output per worker, real wage, observed subsistence need, and children per adult. The output lower endpoint used in food accounting depends on the requested precision. Its soundness and width certificates erase from Haskell, while the endpoint functions remain executable.

The model supplies `realFrame` (mapping runtime parameter approximations and an economy state to an approximation frame) and `periodFlow` as explicit functions. The frame provides enclosures at any requested precision; `accountingPrecision` selects the bound used for the discrete food ledger. The module checks labour capacity, labour use, workforce bounds, food/population/fiscal ledgers, finite-time iteration, a delayed first-shortage search, and a productive infinite trajectory. It does not currently implement a certified evaluator for arbitrary Cobb–Douglas irrational powers, prove the Malthusian steady-state formula, or prove convergence to that steady state. Those claims require an evaluator and economic assumptions that are not present in the current interface.

## Agda2HS import and option audit

The audit uses the pinned Agda2HS base library revision above.

The only `Haskell.Prim` modules outside the current `Haskell.Prelude` import closure are `Alternative`, `MonadPlus`, and `Strict`. None declares an `OPTIONS` pragma. `Haskell.Prim.String` is already reached transitively through Prelude imports and also declares no options.

Within the imported `Haskell.Prim` modules, the numeric modules `Floating`, `Fractional`, `Int`, `Integral`, `Num`, `Real`, `RealFloat`, and `RealFrac` use `--no-auto-inline`; this option is not infective. `Haskell.Prim.Thunk` uses `--sized-types`; that is not infective either. The Agda 2.9 infective-option list includes `--erasure`, `--erased-funext`, `--erased-propext`, and `--erased-quotients`. Their presence in a source file's own `OPTIONS` pragma is therefore a deliberate local choice. See the [Agda 2.9 option documentation](https://agda.readthedocs.io/en/v2.9.0/language/pragmas.html#options).

Current file-local options, mirrored from `CanonicalLearnerMonolith.agda`:

```agda
--erasure
--no-projection-like
--prop
--sized-types
--no-fast-reduce
--no-positivity-check
--erased-propext
--erased-funext
```

The module does not import Reflection, does not use a set quotient, and does not disable termination checking. Both Agda2HS modules publicly import `Agda.Builtin.Erased.Funext`; only Malthusian cut equality calls it. `--no-positivity-check` only disables positivity checking; it is not `--no-termination-check`.

## References

- [TypeTopology: DyadicRationals](https://github.com/martinescardo/TypeTopology/blob/master/source/TWA/Thesis/AndrewSneap/DyadicRationals.lagda)
- [TypeTopology: DyadicReals](https://github.com/martinescardo/TypeTopology/blob/master/source/TWA/Thesis/AndrewSneap/DyadicReals.lagda)

## CI

The pull-request workflow extracts the Agda2HS module, checks the generated Haskell with GHC `-O0`, and checks `TheoremsMonolith.agda`. The latest run is a validation attempt, not a green result. Generated Haskell and build products remain in the workflow's temporary directory.
