# Agda2HS toolchain (GHCup)

The project uses GHCup for the Haskell compiler and Cabal environment. Nix is not required.

## Compatibility lock

As of 2026-12-29, Agda 2.10.0 is the latest stable Agda release, but the upstream Agda2HS `v1.5` tag declares `Agda >= 2.9.0 && < 2.10`. The current Agda2HS development tree also retains that upper bound. Agda2HS 1.5 is available as an upstream Git tag; it is not yet published in the normal Hackage package index, so the installer builds that exact tag from source instead of asking Cabal for `agda2hs-1.5`. The newest mutually compatible tagged pair is therefore:

- GHC: 9.14.1 (latest stable GHC listed by GHCup's support metadata at this revision)
- Agda: 2.9.0
- Agda2HS: 1.5 (upstream tag `v1.5`, commit `c6e41fd08121bb38239fa9c61ccfbd7c7b8f17d3`)
- Cabal: latest GHCup-supported stable release

Do not force Agda 2.10.0 past Agda2HS's package bound. Upgrade Agda and Agda2HS together once upstream publishes a backend release that declares and tests Agda 2.10 compatibility.

GHC 9.14.1 provides `base-4.22`, which satisfies Agda2HS 1.5's `base < 4.23` bound.

## Install on a developer machine

Install GHCup using its official instructions for your operating system:

- <https://www.haskell.org/ghcup/install/>

Then run:

```sh
bash scripts/bootstrap-agda2hs-ghcup.sh
```

The script installs GHC 9.14.1 and the latest Cabal release, then builds Agda 2.9.0 and Agda2HS 1.5 from the pinned upstream tag. It registers the bundled `agda2hs-base` library with Agda and runs `agda --setup`.

## CI

`.github/workflows/agda2hs.yml` uses the official `haskell/ghcup-setup` action. It installs the same GHC and Cabal toolchain and builds the compatible Agda/Agda2HS package pair. It derives the bundled `agda2hs-base` source root with `agda2hs locate` and passes it explicitly to each backend call, because library registration alone did not make `Haskell.Prelude` resolvable in the isolated temporary build directory.

CI restores and saves Cabal's XDG store (`~/.local/state/cabal/store`), package index cache, and installed command links under a versioned key. It then:

1. runs the Agda2HS backend on `CanonicalLearnerMonolith.agda`;
2. runs the backend on `MalthusianLabourMonolith.agda`;
3. typechecks both generated Haskell modules with GHC `-O0`;
4. checks `TheoremsMonolith.agda` with Agda.

Generated project Haskell and GHC object/interface files stay in a temporary directory. The Malthusian module uses public Agda2HS library imports for its Haskell-facing API, with `hiding` clauses where needed and no `using` import lists. It also retains `Agda.Builtin.Erased.Funext` and `Agda.Builtin.Erased.Propext` as proof-only imports under `--erased-funext` and `--erased-propext`: the Dedekind-cut equality proof uses function extensionality to identify lower and upper cuts extensionally, while proposition extensionality identifies proposition-valued membership evidence. These erased principles are part of the constructive extensional real interface; replacing them with setoid equality would weaken the equality contract.
