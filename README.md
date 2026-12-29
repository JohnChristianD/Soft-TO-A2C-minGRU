# Dimension-configurable PufferLib MinGRU Barto Incremental Actor-Critic

100 Agda2HS implementation of a dimension-configurable, discrete-action Barto actor–critic.
`NetworkShape` records observation width D, hidden width H, recurrent layer count L, and action count A.
For Puffer MinimalNet observation width D=66, the runtime uses its shared 16-entity `6→16 → ReLU → 16→H → feature-wise max`
encoder, followed by L stacked PufferLib 5.0 MinGRU/highway layers. Other observation widths retain
the generic bias-free `D→H` encoder. The shared recurrent trunk feeds an `H→2A` decoder:
the first A outputs are actor preferences and the next A outputs are critic action values.

100 The actor is a sampled sparsemax policy, π(a|s)=sparsemax(z(s)/τ)ₐ, with τ=10. It uses the Barto
likelihood-ratio score ∇ log π(a|s), differentiated on sparsemax's active support. It has no
straight-through action relaxation or Fenchel–Young actor loss. The critic predicts action values
Q(s,a) and evaluates the Tsallis-2 regularized state value `Vα(s)=max_p {⟨p,Q(s,·)⟩ + α(1−Σ_a p(a)²)}`, with α=0.05 and `p*=sparsemax(Q/(2α))`.
Actor and critic use separate accumulating eligibility traces; their TD error is `δ=r+γVα(s')−Vα(s)`.
Parameters are updated by plain SGD ascent with decoupled weight decay; there are no true-online
corrections, momentum terms, or Lion state. No convergence theorem is claimed for this recurrent
bootstrapped actor–critic adaptation.

## Numeric representation

100 The Agda module imports the Prelude with `open import Haskell.Prelude public hiding (Double)`. Learner scalar state and numeric kernels
use Q28.36 `Int` with `Integer` intermediates.

100 `Haskell.Prim.Thunk` is the runtime delayed-tail representation used by the sized binary-digit and economy
streams; it is not itself a bisimulation proof. Both computational Agda modules enable `--erased-quotients`
and import `Agda.Builtin.Erased.Quotient`; the Malthusian module uses it to define `DedekindReal` as the extensional
quotient of `DyadicCut`. The quotient operator `_/_` is hidden from unqualified scope (and
referenced by its qualified name in that definition), so it does not collide with Agda2HS `Haskell.Prim.Fractional._/_`
used for numeric division. Neither module directly imports `Agda.Builtin.Erased.Funext` or explicitly calls
`funext`; Agda 2.9 makes erased function extensionality available implicitly because `--erased-quotients`
implies it.

100 The learner stores scalar state in Agda2HS `Haskell.Prelude.Int`, which extracts as native signed machine
`Int`. Fractional learner values use this native `Int` as a Q28.36 carrier: Q28.36 is an
application-level scale over `Int`, not a separate Agda2HS type or native fractional primitive.
Model parameters, observations, activations, probabilities, traces, cotangents, gradients, episode
perturbations and hyperparameters use that representation. Philox keys/seeds also use native
`Int`, but remain raw key words rather than fixed-point values.

100 `Haskell.Prelude.Int`: native signed machine `Int`; Q28.36 learner values and raw signed Philox key
- words.
100 `Haskell.Prelude.Nat`: nonnegative episode/step/noise coordinates, sample and action indices, list lengths,
- and recurrent frame/layer/weight indices.
100 `Haskell.Prelude.Integer`: arbitrary-precision intermediates for fixed-point multiplication, division, endpoint
- checks, decoupled L₂ fusion, and optimizer block sums.
100 `Haskell.Prelude.Bool`: flags and masks.

100 For Q28.36, the scale is S = 2³⁶, so the represented real value is `raw / S`. The signed 64-bit
range is [−2²⁷, 2²⁷−2⁻³⁶], with resolution 2⁻³⁶. Fixed multiplication and division use `Integer`
intermediates and truncate the quotient toward zero; narrowing uses Agda2HS's native `Haskell.Prelude.fromInteger`,
which wraps modulo 2⁶⁴ into signed `Int`. Addition and subtraction use native `Int`
arithmetic and have the same wraparound behavior. Fixed division requires a nonzero denominator.
Square roots use the pure Agda `integerSquareRootSearch` binary search over widened `Integer` radicands:
`fixedSqrt(x)=isqrt(xRaw*S)` and `fixedSqrtRatio(a,b)=isqrt(floor(aRaw*S²/bRaw))`. Nonpositive inputs map to zero, and ratio radicands clamp at the largest
representable squared result before narrowing. The 130-step search returns the floor root over the
full radicand interval admitted by these kernels. No external package or floating-point conversion
is used.

100 `fixedLog` uses the local pure-Agda `integerLog2` quotient ladder to normalize each positive raw
input into Q28.36 `m∈[1,2)`. The mantissa logarithm uses `z=(m−1)/m∈[0,1/2]` and `log(m)=−log(1−z)=Σ_{k≥1} z^k/k`. Its 48-term
rational sum is accumulated with widened `Integer` products and a 64-bit guard scale. The tail is
bounded by `1/(49·2^48)`, below one Q28.36 raw unit; per-term downward rounding contributes less than
`48/2^64` raw units. The Q128 `ln(2)` guard value is computed from the lower sum of the same
300-term series at 2^256 scale. The quotient is an Agda2HS `Integer` operation and is intentionally
not claimed to reduce definitionally inside Agda; this lower approximation is used as a fixed-point
guard value. `fixedLog1pInteger` computes `log(1+x)` by adding the Q28.36 scale to the raw input and
passing the positive result through the same `fixedLogPositive` kernel used by `fixedLog`; inputs at or
below −1 return the existing minimum-integer sentinel.

100 The exponential uses `exp(x)=2^(x/ln 2)`. It splits `x/ln 2` into an integer part and 80 fractional
binary digits. The fractional factor is built by repeated exact floor square roots of 2 at Q128
guard precision, then multiplying the roots selected by those binary digits. No Hackage package,
foreign transcendental function, floating-point path, or Padé approximation occurs in these scalar
kernels.

100 `integerLog2` is a direct alias of the bounded 130-step `integerLog2Kernel`. `fixedLogPositive` uses that integer
logarithm to normalize positive raw inputs, and `fixedLog1pInteger` shares the same positive-log kernel after
adding the Q28.36 scale. The previous standalone atanh helper and its reflexive source-expansion
certificate were removed because they had no callers; no exact fixed-point identity between the
rounded log1p and atanh expressions is claimed. The `ln(2)` guard is the lower Q128 integer
approximation derived from the 300-term series, not a separately certified two-endpoint interval.

100 All numeric kernels are defined in the Agda module with `Integer`, `Int`, `Nat`, and
Agda2HS Prelude integer operations. Integer logarithm, floor square root, fixed-point
multiply/divide, the ln(2) enclosure, and the exp2 root ladder have no foreign numeric bindings and
no added package imports or Nix dependencies. The Q128 ln(2) guard is a lower integer approximation
from the finite series; the square-root search has a finite interval invariant. Q28.36 remains the
runtime representation throughout the actor–critic and optimizer paths.

100 The `Hyper` record centralizes discount, actor and critic trace decays, actor sparsemax
temperature, learning rate, and decoupled weight decay. Defaults are `gamma=0.995`, `lambda_actor=lambda_critic=0.9`, actor
temperature `tau=10`, Tsallis-2 critic coefficient `alpha=0.05`, learning rate `0.001`, and
decoupled weight decay `0.0005`. Parameter exploration uses fixed `σ=0.0020` (Q28.36 `1/500`),
not a trainable or configurable hyperparameter. The optimizer has no beta or momentum
hyperparameters.

100 The Agda source provides a dependency-free finite-bit API over Agda2HS `Word` and
`Int`: AND, OR, XOR, complement, logical and arithmetic shifts, rotations, bit
construction/testing/mutation, population count, leading/trailing zero counts, finite width, and
signedness. The shared Agda bit kernel is indexed by closed `BitOperation` and `BitWidth` datatypes. A
typechecker-time Agda reflection macro specializes the Word64 AND/OR/XOR wrappers and Philox32 XOR
wrapper to that kernel; this removes the open-ended Nat opcode and width parameters from those call
sites. This is reflected term specialization, not an Agda global rewrite pragma and not native GHC
bit-op lowering. No foreign bitwise package is used. Stock Agda2HS does not yet guarantee lowering
these folds to single native bit instructions, so native-primop performance requires compiler
support.

100 Philox uses four 32-bit counter lanes. The four `Nat` coordinates are reduced modulo 2³²;
callers must keep coordinates within that range when unique counter addressing is required. Reuse or
wraparound repeats a counter lane and can repeat samples. Each of the two signed `Int` key
arguments is reduced to one 32-bit key word, so the effective Philox key contains 64 bits. Uniform
and centered lane values are converted to Q28.36 by multiplying their 32-bit-grid raw coordinates by
16; antithetic complements use matching 16-raw-unit and 32-raw-unit offsets. Independent
standard-normal parameter perturbations are generated with the bounded Marsaglia polar sampler.
Zero-based episodes `2k` and `2k+1` address the same Philox normal vector `εₖ` and
apply `+0.0020 εₖ` and `−0.0020 εₖ`, respectively. The first frame caches the resulting vector for every
step and reverse pass in that episode. Perturbations apply to retained encoder, recurrent-trunk and
actor parameters. The complete critic decoder slice is exact zero; when `A=14`, this includes
critic head `W_dec[14]`. Sparse-pruned parameters remain unperturbed. The serial `B=1` learner
uses its ordinary actor–critic TD/SGD updates and does not apply OpenES centered-rank gradients or
any outer population update. Philox also remains active for categorical policy sampling.

100 The disconnected s-m-n/code-machine development, its local postulate (`smnOnCodes`), and
manifest/certificate metadata that existed solely to describe it have been removed. They had no
dependency path into either the neural learner or the reflected Agda2HS closure audit. The affine
logic prototype has also been reduced to the data the audit actually consumes: one `Occur` marker
per reflected binder (`□` unused, `■` used). The occurrence scan itself still checks
the affine bound for every audited clause; `BendCertificate` stores only the resulting erased per-clause
usage profiles. The unused formula grammar, context calculus, connective rules, and synthetic
tensor-proof builder are gone. The ignored, erased `CanonicalLearnerSemantics` wrapper argument has also been removed
from the connected learner functions. There is no independent affine proof library or local s-m-n
assumption.

100 The reflected audit remains the sole metatheory boundary: it checks the selected runtime and
cotangent roots, follows their transitive dependencies, and validates the Agda2HS data, primitive,
instance, universe, and copy-adapter allowlists. Agda's primitive universe-level machinery remains
visible to this compile-time audit, but it is not a learner runtime dependency. No explicit
primitive-module import or alias is needed. The reflection audit quotes the built-in universe names
fully qualified, including `Agda.Primitive.Level`; these are compile-time `Name` constants, not learner
runtime values. An unqualified `quote Level` is out of scope unless the module is opened, so the audit
keeps the name qualified. Imported Agda2HS backend dictionaries remain explicit allowlisted
interfaces rather than local learner axioms.

100 The reflected audit is compile-time only: `TC`, `Term`, `Name`, and the other
`Agda.Builtin.Reflection` values occur only in macro/audit declarations without `COMPILE AGDA2HS` pragmas. They are
evaluated by Agda and are not extracted as Haskell runtime values. `Agda.Builtin.Reflection` is publicly opened
with Prelude-colliding names hidden from unqualified scope and retained through the complete
qualified alias `Refl`. Neither Agda source directly imports `Agda.Builtin.String` or `Agda.Builtin.Sigma`; the
theorem monolith uses a local product record, and reflected learner telescopes use `Refl.Telescope`,
supplied by the Reflection API. Only the audited function-clause lookup uses `withReconstructed True (getDefinition fn)`, because
hidden pattern arguments must be visible to the occurrence scan. Datatype/record headers and
constructor types use plain `getDefinition`/`getType` calls; `withReconstructed` does not apply to
`getType`. The audit validates datatype declarations as they are reached from the selected runtime
and cotangent roots, avoiding a second whitelist-wide validation pass.

100 The reflected small/big classifier is one recursive occurrence scan over Agda's reflected
`Term` syntax. `Set` sorts at every level are the same frontier: `Int → Bool` is small, while
`Bool → Set`, `(A : Set) → Bool`, and dependent codomains mentioning such an `A` are big. The scan
tracks de Bruijn indices for binders whose domains contain a `Set` occurrence; there is no
Set₀/Set₁ split. `Prop` and `PropLit` remain in the erased proof layer. Zero-quantity and
irrelevant binders remain free in the usage pass even though a Type occurrence still makes their
*type expression* big. Every reached runtime datatype and record must also be named in the closed
`reusableDataTypes` manifest; each reached constructor must belong to a whitelisted owner or to the explicit
erased-constraint whitelist. Type-free syntax alone does not admit an unlisted runtime datatype. The
reflected type-expression classifier also checks every named `def` head recursively, including
heads nested under erased type arguments: reusable type expressions must use the closed Data or
trusted runtime/universe registries. Relevant constructor references are separately checked against
their whitelisted datatype owner during closure traversal. Whitelisted runtime data/record
declarations are validated for positivity and their runtime fields are checked by the same
occurrence criterion. Two conservative cases remain: reflected `pat-lam` nodes inside type
expressions are classified big rather than recursively scanned, and the binder domain of a reflected
`Term.lam` is unavailable. For the latter, ordinary reflected lambdas are classified Big because
their binder domains are unavailable. The sole exception is the exact pinned `Haskell.Prim.Thunk.Thunk` family
argument: its library signature fixes the omitted domain as erased `Size`, so the checker
inspects that family body under a Small binder. Regression examples require Big for general
unknown-domain lambdas. During computational-body usage checking, nested unannotated `Term.lam`
binders remain at-most-once. The checker still does not infer all domain kinds or captured-closure
effects from syntax alone, so it is conservative rather than an exact hereditary classifier for
every reflected term form.

100 The certificate invokes this audit on the learner's declared runtime and reverse-mode roots.
Large universe-valued and Π-over-universe values remain affine. The scalar adapters `dupBool`,
`dupNat`, `dupInt` and `dupInteger` remain accepted only at the audited `split2` boundary.

## PufferLib MinGRU/highway architecture

100 For D=66, the nonlinear entity stem follows PufferLib 5.0 `minimal_net.h` and its included CUDA
encoder:

100 Materialize 16 entities. Each entity is the two shared self-features followed by its own four
1. point-features, giving 16 vectors of width 6.
100 Apply one shared, bias-free 6→16 linear map to every entity.
100 Apply elementwise ReLU.
100 Apply one shared, bias-free 16→H linear map to every entity.
100 Apply feature-wise max pooling over the 16 entities. The max operation retains the first entity
5. on ties, as in Puffer's strict-greater argmax update.
100 Feed the pooled H-vector into L stacked PufferLib MinGRU/highway layers.

100 The encoder has 96 weights in its first matrix and 16H in its second. Both matrices are
separately represented in initialization, masking, fan-in scaling, parameter noise, and the direct
encoder reverse pass. For D other than 66, this learner keeps its dimension-generic, bias-free D→H
encoder; that fallback is an extension of this learner, not the fixed-layout Puffer MinimalNet stem.

100 This is not a checkpoint-compatible port of `minimal_net.h`. Puffer's CPU reference pads each weight
block to an 8-element boundary and packs the encoder blocks, a `(9 + 5 + 1)H` decoder, then the
recurrent blocks. This learner stores unpadded blocks and uses a `2A×H` decoder. Puffer's last
decoder output is a value head; its first 14 outputs feed two MultiDiscrete heads of sizes 9 and 5.
Here the first A outputs parameterize a sparsemax actor at temperature tau=10, and the next A
outputs estimate critic action values for a Tsallis-2 regularized soft value, so the output
semantics and training objective differ from Puffer's layout.

100 For layer input x and previous carry h, Puffer's MinGRU projection yields candidate, update
gate, and highway gate vectors (u,v,q), each in R^H:

    candidate = where(u < 0, sigmoid(u), u + 0.5)
    z = sigmoid(v)
    h' = h + z * (candidate - h)
    s = sigmoid(q)
    y = s * h' + (1 - s) * x

100 The layer stores h' as its next carry and emits y. These are PufferLib's elementwise cell
equations. PufferCandidate uses the sigmoid branch below zero and `x + 0.5` at and above zero; its
chosen boundary slope is 1 at zero. ReLU has zero derivative at zero. Max-pool routes its cotangent
only through the winning entity, retaining the first entity on ties. The entity stem's linear maps
are bias-free, as in Puffer's `Linear` layer. This learner uses its own H→2A
actor-preference/critic-action-value decoder rather than Puffer MinimalNet's multidiscrete policy
decoder, and does not port Puffer's PPO training algorithm or Gaussian action head.

100 `NetworkShape` makes D, H, L, and A explicit. Use `defaultNetworkShape D L A` for the default H=64 profile; explicit
`MkNetworkShape` values remain configurable. `stepModelRaw` accepts `List Int` Q28.36 observations and returns
`ModelStepObservationSizeMismatch expected actual` when a nonterminal observation has the wrong length. Structured observations still need
an environment-specific feature encoder that produces D numeric features.

## Barto incremental actor–critic with Tsallis-2 soft value

100 The first A decoder outputs (z_\theta(s)\in\mathbb R^A) are actor preferences. They define the
sparsemax policy
\[
\pi_\theta(\cdot\mid s)
 = \operatorname{sparsemax}(z_\theta(s)/\tau),
\qquad \tau=10.
\]
100 The environment receives a discrete action sampled from this policy. The actor update uses the
likelihood-ratio score \(\nabla_\theta\log\pi_\theta(A_t\mid S_t)\); it does not differentiate through the sampled action.

100 For active support \(\mathcal S=\{j:\pi_j>0\}\), the piecewise score derivative is
\[
\frac{\partial\log\pi(a\mid s)}{\partial z_j}
=
\begin{cases}
\displaystyle\frac{\mathbf 1[j=a]-1/|\mathcal S|}
 {\tau\pi(a\mid s)}, & j\in\mathcal S,\\[4pt]
0, & j\notin\mathcal S.
\end{cases}
\]
100 The implementation uses this log-policy derivative, including the selected action probability
and active-support size. At support-boundary kinks, it uses the active set given by strictly
positive fixed-point probabilities.

100 The next A decoder outputs are critic action values \(Q_\phi(s,a)\). With \(\alpha=0.05\), define the
Tsallis-2 regularized state value
\[
V_\alpha(s)=\max_{p\in\Delta_A}
  \left\{\sum_a p_a Q_\phi(s,a)
  +\alpha\left(1-\sum_a p_a^2\right)\right\}.
\]
100 The maximizer is \(p^*=\operatorname{sparsemax}(Q_\phi(s,\cdot)/(2\alpha))\), and the envelope theorem gives \(\nabla_QV_\alpha=p^*\). The critic cotangent is
therefore zero on the actor head and \(p^*\) on the critic action-value head. The two sparsemax
operations have distinct roles: the actor's temperature is 10; the critic's scale is fixed by
\(2\alpha=0.1\).

100 The on-policy TD error is
\[
\delta_t=r_{t+1}+\gamma V_\alpha(S_{t+1})-V_\alpha(S_t),
\]
100 with terminal bootstrap \(V_\alpha(S_{t+1})=0\). Rewards enter unchanged; there is no Kelly reward transform,
q-Munchausen shaping term, or \(R>-1\) reward-domain precondition in the actor–critic transition.

100 The independent accumulating eligibility traces are
\[
e^\theta_t=\gamma\lambda_\theta e^\theta_{t-1}
  +\nabla_\theta\log\pi_\theta(A_t\mid S_t),
\qquad
e^\phi_t=\gamma\lambda_\phi e^\phi_{t-1}
  +\nabla_\phi V_\alpha(S_t).
\]
100 The parameter ascent increment is
\[
\Delta\theta_t=\eta\,\delta_t e^\theta_t,\qquad
\Delta\phi_t=\eta\,\delta_t e^\phi_t.
\]
100 There are no Dutch-trace correction factors and no current-minus-old prediction corrections.
This is the Barto incremental actor–critic update with a sparsemax likelihood-ratio actor and a
Tsallis-2 regularized critic.

100 References:
100 A. G. Barto, R. S. Sutton, and C. W. Anderson, “Neuronlike Adaptive Elements That Can Solve
- Difficult Learning Control Problems,” *IEEE Transactions on Systems, Man, and Cybernetics* 13(5),
- 834–846 (1983), DOI: https://doi.org/10.1109/TSMC.1983.6313077.
100 R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, 2nd ed., Chapters 9 and
- 13.

## Retained Kelly helpers

100 The standalone `kellyGrossWealth`, `kellyReturnAdmissible`, and `kellyLogGrowth` helpers remain available as numeric
utilities. The learner's actor-critic transition does not call them: rewards flow directly into the
additive TD error as Q28.36 `Int` values. No standalone atanh helper is retained; the
actor-critic update remains independent of these Kelly utilities.

## Episode-coherent antithetic parameter perturbations

100 Each network weight has one trainable base parameter \(\theta_i\). For one episode pair, Philox
and the Marsaglia polar sampler produce a single independent standard-normal vector \(\epsilon_k\), and
the effective parameter is

\[
\tilde\theta_i^{(2k)}=\theta_i+0.0020\,\epsilon_{k,i},
\qquad
\tilde\theta_i^{(2k+1)}=\theta_i-0.0020\,\epsilon_{k,i}.
\]

100 The pair index is \(k=\lfloor \text{episode}/2\rfloor\); even episodes take the positive perturbation and odd episodes take
its exact additive inverse. The perturbation does not depend on the step index. Its vector is
materialized on the first frame and carried unchanged by every later frame in the episode, so the
encoder, recurrent transitions, actor scores, and reverse-time cotangents all see the same parameter
displacement.

100 The perturbation mask covers retained encoder weights, all minGRU candidate/update/highway
weights, and actor decoder rows. The critic decoder slice is exactly noise-free. Since the decoder
is laid out as \([A\text{ actor rows}, A\text{ critic rows}]\), critic row \(W_{dec}[14]\) is untouched for the 14-action configuration; the
remaining critic rows are also kept at zero perturbation. Sparse initialization is authoritative: a
pruned connection cannot be reactivated by exploration noise. No bias parameters or bias-noise terms
exist in this network layout.

100 The Q28.36 scale is the fixed rational \(1/500\), representing \(σ=0.0020\). Gaussian coordinates
are independent rather than factorized across input/output dimensions. The bounded Marsaglia-polar
rejection sampler retains its 64-candidate limit and deterministic zero fallback; finite-grid Philox
values make the resulting normal samples finite-precision approximations.

100 This is OpenES-style episode-coherent antithetic *parameter exploration*, not the outer OpenES
optimizer. The serial \(B=1\) learner does not construct a population, evaluate centered ranks,
or apply an ES gradient. The existing actor–critic TD gradients continue to update the base
parameters by SGD. The perturbation is a transient offset, not a second trainable parameter,
optimizer state, or learned scale.

## SGD with decoupled weight decay

100 Let (d_t=\delta_t(e^\theta_t+e^\phi_t)) be the ascent direction. The optimizer is plain SGD with
decoupled weight decay:

    theta_(t+1) = (1 - learningRate * weightDecay) * theta_t
100 learningRate * d_t

100 The unchanged defaults are learningRate=0.001 and weightDecay=0.0005. There is no momentum, beta
parameter, adaptive preconditioner, sign projection, or optimizer RNG. The retention factor is
independent of the gradient; both products remain widened in `Integer` until the final Q28.36
quotient. Retention applies once to each base weight; transient episode perturbations are not
optimizer state. `modelSelectedWeights` returns the unperturbed base weights.

100 The optimizer is deterministic for a fixed gradient and state. The complete learner is
stochastic because categorical action sampling and episode-paired parameter perturbations use Philox
streams. No centered-rank ES update is used. No convergence guarantee is claimed for this recurrent
bootstrapped actor–critic.
## MinGRU reverse scan

100 The forward pass caches each frame's layer input, previous recurrent carry, and three affine
projections (candidate, update gate, highway gate). The backward pass walks frames in reverse order
and walks stacked layers from top to bottom, carrying the recurrent cotangent to the preceding
frame. Each unit applies PufferLib's direct reverse-scan equations:

100 (d_h = d_{h,\mathrm{future}} + d_y s)
100 (d_u = d_h z\,\phi'(u))
100 (d_v = d_h(\tilde h-h_{\mathrm{prev}})z(1-z))
100 (d_q = d_y(h_{\mathrm{next}}-x)s(1-s))
100 (d_{h,\mathrm{prev}} = d_h(1-z))
100 (d_x = d_y(1-s))

100 Here (z=\sigma(v)), (s=\sigma(q)), and (\tilde h) is PufferCandidate. Its derivative uses the
sigmoid branch for (u<0), and the unit-slope linear branch for (u\geq0). ReLU uses zero derivative
at zero. Effective weights are \(\tilde w=\theta+\Delta\theta\); reverse-mode differentiation accumulates \(d\tilde w\) into
the single base parameter \(\theta\). The episode perturbation is held fixed and has identity
derivative with respect to \(\theta\); there is no gradient for a learned noise scale.

100 For D=66, the encoder caches each entity's input, first-layer ReLU output, second-layer output,
and feature-wise max-pool winner. Backpropagation routes each pooled feature's gradient only through
its winning entity, then reverses the 16→H and 6→16 matrices. Strict-greater selection keeps the
first entity on ties, matching PufferLib.

100 This is the same explicit reverse-time recurrence and encoder gradient routing as PufferLib's
MinGRU cell, represented here with pure Agda list recursions and Q28.36 arithmetic. It is not a
claim that the extracted Haskell has Puffer's CUDA execution layout or throughput: the cache vectors
are immutable lists, and no mutable device-style scan buffer is introduced.

## λQ simulator: host evidence is not an Agda proof

100 A host-side λQ/MicroHS simulator is an evidence producer: it can evaluate selected terms, emit
normalization and resource traces, and report bounded bottom-search outcomes. Those outputs are
operational observations. They do not certify the derivational validity of an object-language
proposition, and the simulator is not a theorem prover for the Agda development.

100 For the specific s-m-n uniformity equation `eval (spec f a) b ≡ eval f (a,b)`, a host harness may compare both
evaluations over a finite machine-word `Int` domain (or a clearly stated finite test subset).
Such a check decides the tested finite instance at the host level; it is not an Agda theorem about
arbitrary programs or functions. If the carrier is the finite machine-word `Int` with its
discrete topology, every total function on that carrier is continuous, so a non-continuity witness
cannot exist in that model.

100 In particular, no host result establishes `Dec(¬Cont f)` inside Agda or proves consistency of
`Type : Type` with hereditary Type-free contraction. The disconnected s-m-n/code-machine development
and its local `smnOnCodes` postulate have been removed from the Agda source. Host results remain
external test evidence; they are not inserted into `BendCertificate` as object-level proofs.
## Build and verification

100 `.github/workflows/agda2hs.yml` uses the pinned Nix development shell and builds in a temporary directory. On a pull
request it runs Agda2HS on `MalthusianLabourMonolith.agda`, typechecks the generated Haskell with GHC `-O0`, and
checks `TheoremsMonolith.agda`. On a push to `main`, it runs Agda2HS on `CanonicalLearnerMonolith.agda` (including the actual
`deriveBend` macro) and, when present, the Malthusian module; it then typechecks the generated Haskell
and checks `TheoremsMonolith.agda`. Generated Haskell and GHC object/interface files stay in the temporary
directory and are not committed. A pull-request green validates Malthusian extraction,
generated-Haskell typechecking, and the theorem-module check; only the `main` push run validates
the learner's reflected affine audit. Numeric and optimizer runtime regressions remain separate. The
source has no checked-in generated Haskell files or added runtime dependencies. `TheoremsMonolith` remains
limited to rational relativity, momentum exchange, Wildberger geometry, finite cochains/Hodge
structure, Maxwell dynamics, and finite stochastic electrodynamics.

100 The pinned compiler wrapper uses -O2 -fasm and conditionally -mavx2 on x86-64. GHC's default
lazy record-field semantics are preserved; no global strict-data extension is enabled. FMA remains
disabled. -mavx2 is an ISA feature selection, not a cross-CPU floating-point determinism guarantee.
The native GHC backend remains the default; LLVM is not enabled without benchmarks.

100 The affine guarantee comes from the Agda reflection audit of the live runtime closure and its
use counts; GHC field strictness is independent of that static proof. Each Agda record keeps its
explicit local eta policy, so the module-wide `--no-eta-equality` default is unnecessary. Extracted record
fields retain Haskell's default lazy evaluation. The episode-perturbation generator uses the
ordinary lazy Haskell list spine: each Philox block is exposed in order, and the next block's
calculation remains suspended until a consumer demands the list tail. The generated vector is then
retained in the episode's frame history. Finite iteration fuel uses an erased-indexed inductive
`NatRangeStream` with a native `Haskell.Prim.Thunk` tail; no `List Nat` token allocation is required.

