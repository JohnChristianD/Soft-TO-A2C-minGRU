{-# OPTIONS --erasure --no-projection-like --prop --sized-types --no-fast-reduce --injective-type-constructors --cumulativity --rewriting --local-confluence-check --erased-propext #-}

-- Single-file development: the schools of constructive mathematics and the Econlib
-- ports, assembled so that every principle *assumed* here is mutually consistent.
--
-- One file, intensional MLTT + K, with erasure, sized types, rewriting and the
-- confluence check enabled.  There is no cubical notion, no function extensionality
-- record, no Haskell.Law.Extensionality and no Σ-form Brouwer continuity.  Church's
-- thesis is not assumed either: every statement about it has the form "CT implies ...".
--
-- Imports: every import is open and public, with no `using` clause.  Apart from the
-- Agda2HS library there is exactly one import, the postulate that comes with the flag
-- --erased-propext (Agda.Builtin.Erased.Propext); the only other extra is the flag
-- --import-sorts, which brings the sort names and nothing else.  The machine types
-- Double, Int and Word are hidden.
module SingleMalthusianLabourMonolith where

open import Haskell.Prelude public hiding (Double; Int; Word)
open import Haskell.Prim public
open import Haskell.Law.Equality public
open import Haskell.Law.Bool public
open import Haskell.Law.Eq public
open import Haskell.Law.List public
open import Haskell.Law.Nat public
open import Haskell.Law.Num.Nat public
open import Haskell.Law.Maybe public
open import Haskell.Prim.Eq public
open import Haskell.Extra.Delay public
open import Haskell.Prim.Thunk public
open import Agda.Builtin.Erased.Propext public

------------------------------------------------------------------------
-- 0. Vocabulary the Agda2HS library does not provide

¬_ : Type → Type
¬ P = P → ⊥

¬¬_ : Type → Type
¬¬ P = ¬ (¬ P)

-- Σ with a non-erased family.  The library's Σ and ∃ take the family as
-- `@0 a → Type`, so an index such as the fuel of a computation cannot be used.
record Σₙ (A : Type) (B : A → Type) : Type where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σₙ public
{-# COMPILE AGDA2HS Σₙ tuple #-}

-- Boolean case analysis with the equation handed to each branch.  The library's
-- `if b then _ else _` hands each branch an erased instance instead; this is the
-- proof-relevant eliminator, used only inside proofs.
caseBool : {@0 A : Type} (b : Bool) → (b ≡ True → A) → (b ≡ False → A) → A
caseBool True  x y = x refl
caseBool False x y = y refl

caseNat : {@0 C : Type} (n : Nat) → (n ≡ zero → C) → ((m : Nat) → n ≡ suc m → C) → C
caseNat zero    z s = z refl
caseNat (suc m) z s = s m refl

caseEither : {@0 A B C : Type} (e : Either A B) → (A → C) → (B → C) → C
caseEither (Left a)  x y = x a
caseEither (Right b) x y = y b

notTrue : {b : Bool} → not b ≡ True → b ≡ False
notTrue {False} p = refl
notTrue {True}  p = magic (exFalso p refl)

notFalse : {b : Bool} → not b ≡ False → b ≡ True
notFalse {True}  p = refl
notFalse {False} p = magic (exFalso (sym p) refl)

-- Short Boolean lemmas used below.
orFalse : {p q : Bool} → (p || q) ≡ True → p ≡ False → q ≡ True
orFalse {True}  {q} h f = magic (exFalso (sym f) refl)
orFalse {False} {q} h f = h

allFalse : (p q : Bool) → (p || q) ≡ False → (p ≡ False) × (q ≡ False)
allFalse True  q h = magic (exFalso (sym h) refl)
allFalse False q h = refl , h

andFalse : {p q : Bool} → (p && q) ≡ False → p ≡ True → q ≡ False
andFalse {True}  {q} h f = h
andFalse {False} {q} h f = magic (exFalso f refl)

andTrue : (p : Bool) → (p && True) ≡ p
andTrue True  = refl
andTrue False = refl

-- Natural-number discreteness.
isZeroN : Nat → Type
isZeroN zero    = ⊤
isZeroN (suc _) = ⊥

zero≠suc : {n : Nat} → zero ≡ suc n → ⊥
zero≠suc p = subst isZeroN p tt

true≠false : True ≡ False → ⊥
true≠false p = subst (λ { True → ⊤ ; False → ⊥ }) p tt

-- Agreement of two sequences on the first n positions.
Agree : {X : Type} → (Nat → X) → (Nat → X) → Nat → Type
Agree α β zero    = ⊤
Agree α β (suc n) = (α zero ≡ β zero) × Agree (α ∘ suc) (β ∘ suc) n

-- Natural numbers: strict order derived from the library's `_≤_`.  Lemmas that
-- pattern-match on the library's `_≤_` must not be marked @0: Agda 2.9.0's cubical
-- coverage checker cannot generate the missing clauses for an indexed family
-- defined in a non-cubical module (internal error in Coverage.Cubical).
infix 4 _<ᴺ_

_<ᴺ_ : Nat → Nat → Type
u <ᴺ n = suc u ≤ n

≤-lift : {a b : Nat} → a ≤ b → a ≤ suc b
≤-lift p = ≤-trans p (x≤x+1 _)

<ᴺ-≤ : {a b : Nat} → a <ᴺ b → a ≤ b
<ᴺ-≤ p = ≤-trans (x≤x+1 _) p

≤-+l : (k : Nat) {u n : Nat} → u ≤ n → (k + u) ≤ (k + n)
≤-+l zero    p = p
≤-+l (suc k) p = s≤s (≤-+l k p)

≤-+r : (k : Nat) {u n : Nat} → u ≤ n → (u + k) ≤ (n + k)
≤-+r k {u} {n} p =
  subst (λ x → x ≤ (n + k)) (addNat-comm k u)
    (subst (λ y → (k + u) ≤ y) (sym (addNat-comm n k)) (≤-+l k p))

≤-addʳ : (k u : Nat) → u ≤ (u + k)
≤-addʳ zero    u = subst (λ x → u ≤ x) (sym (addNat-idʳ u)) (≤-refl u)
≤-addʳ (suc k) u = subst (λ x → u ≤ x) (sym (addNat-suc u k)) (≤-lift (≤-addʳ k u))

<≤-+ : {a b c d : Nat} → a <ᴺ b → c ≤ d → (a + c) <ᴺ (b + d)
<≤-+ {a} {b = suc b} {c} {d} (s≤s p) q = s≤s (≤-trans (≤-+l a q) (≤-+r d p))

-- Transport along two equalities (the Agda2HS library only provides `subst`).
@0 subst₂ : {A B : Type} (P : A → B → Type) {x x' : A} {y y' : B} →
  @0 x ≡ x' → @0 y ≡ y' → P x y → P x' y'
subst₂ P refl refl p = p

-- Logical equivalence (the library has none).
infix 2 _↔_
_↔_ : Type → Type → Type
A ↔ B = (A → B) × (B → A)

------------------------------------------------------------------------
-- 1. A concrete machine, and its s-m-n theorem proved by induction

-- Programs are inductively defined.  The machine has a main stack and an
-- auxiliary stack, and both hold programs, so programs are also the inputs: a
-- program can be run on itself, which is what the diagonal arguments need.
--
--   SKIP             no operation; `marker` (below) is the stack marker
--   PUSH x           push x on the main stack
--   POP   POPB       drop the top of the main / auxiliary stack
--   MOVE  UNMOVE     move the top of the main stack to the auxiliary one / back
--   SEQ p q          p then q
--   WHILEA body      while the main stack is nonempty, run body
--   WHILEB body      while the auxiliary stack is nonempty, run body
--
-- The two stacks make this a two-stack machine (stack heights act as counters and
-- WHILEA / WHILEB are their zero tests).  Turing completeness is not used by any
-- theorem below and is not proved here.
mutual
  data Prim : Type where
    SKIP                : Prim
    PUSH                : Prog → Prim
    POP POPB MOVE UNMOVE : Prim

  data Prog : Type where
    PRIM   : Prim → Prog
    SEQ    : Prog → Prog → Prog
    WHILEA : Prog → Prog
    WHILEB : Prog → Prog

State : Type
State = List Prog × List Prog

marker : Prog
marker = PRIM SKIP

[]≢marker∷ : {xs : List Prog} → [] ≡ marker ∷ xs → ⊥
[]≢marker∷ ()

exec : Prim → State → State
exec SKIP       (a , b)        = (a , b)
exec (PUSH x)   (a , b)        = (x ∷ a , b)
exec POP        ([] , b)       = ([] , b)
exec POP        (x ∷ a , b)    = (a , b)
exec POPB       (a , [])       = (a , [])
exec POPB       (a , y ∷ b)    = (a , b)
exec MOVE       ([] , b)       = ([] , b)
exec MOVE       (x ∷ a , b)    = (a , x ∷ b)
exec UNMOVE     (a , [])       = (a , [])
exec UNMOVE     (a , y ∷ b)    = (y ∷ a , b)

thenMaybe : {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
thenMaybe Nothing  f = Nothing
thenMaybe (Just x) f = f x

-- Step-indexed interpreter: `eval p s n` runs p on the state s with fuel n.
eval : Prog → State → Nat → Maybe State
eval p                 s          zero    = Nothing
eval (PRIM i)          s          (suc n) = Just (exec i s)
eval (SEQ p q)         s          (suc n) = thenMaybe (eval p s n) (λ s' → eval q s' n)
eval (WHILEA body)     ([] , b)   (suc n) = Just ([] , b)
eval (WHILEA body)     (x ∷ a , b) (suc n) =
  thenMaybe (eval body (x ∷ a , b) n) (λ s' → eval (WHILEA body) s' n)
eval (WHILEB body)     (a , [])   (suc n) = Just (a , [])
eval (WHILEB body)     (a , y ∷ b) (suc n) =
  thenMaybe (eval body (a , y ∷ b) n) (λ s' → eval (WHILEB body) s' n)

-- Forster's stationarity: once a run has produced a value, more fuel yields the
-- same value.  (Determinism of the interpreter.)
bind-just : {A B : Type} {m : Maybe A} {f : A → Maybe B} {v : B} →
  thenMaybe m f ≡ Just v → Σₙ A (λ x → (m ≡ Just x) × (f x ≡ Just v))
bind-just {m = Nothing}  ()
bind-just {m = Just x} h = x , (refl , h)

stationary : (n : Nat) (p : Prog) (s : State) (m : Nat) (v : State) →
  n ≤ m → eval p s n ≡ Just v → eval p s m ≡ Just v
stationary zero    p             s          m       v     le    ()
stationary (suc n) p             s          zero    v     ()
stationary (suc n) (PRIM i)      s          (suc m) v     le h =
  cong Just (Just-injective h)
stationary (suc n) (SEQ p q)     s          (suc m) v     (s≤s le) h with bind-just h
... | (s' , (h₁ , h₂)) =
  trans (cong (λ k → thenMaybe k (λ s'' → eval q s'' m)) (stationary n p s m s' le h₁))
        (stationary n q s' m v le h₂)
stationary (suc n) (WHILEA body) ([] , b)   (suc m) v     le h =
  cong Just (Just-injective h)
stationary (suc n) (WHILEA body) (x ∷ a , b) (suc m) v (s≤s le) h with bind-just h
... | (s' , (h₁ , h₂)) =
  trans (cong (λ k → thenMaybe k (λ s'' → eval (WHILEA body) s'' m))
              (stationary n body (x ∷ a , b) m s' le h₁))
        (stationary n (WHILEA body) s' m v le h₂)
stationary (suc n) (WHILEB body) (a , [])   (suc m) v     le h =
  cong Just (Just-injective h)
stationary (suc n) (WHILEB body) (a , y ∷ b) (suc m) v (s≤s le) h with bind-just h
... | (s' , (h₁ , h₂)) =
  trans (cong (λ k → thenMaybe k (λ s'' → eval (WHILEB body) s'' m))
              (stationary n body (a , y ∷ b) m s' le h₁))
        (stationary n (WHILEB body) s' m v le h₂)

-- Halting with some value.
Halts : Prog → State → Type
Halts c s = Σₙ Nat (λ n → Σₙ State (λ v → eval c s n ≡ Just v))

-- The s-m-n theorem, in the form Forster states it (LFCS 2022,
-- "Parametric Church's thesis", for an abstract interpreter φ):
--   SMNφ = Σ σ. ∀ c x y v. (∃n. φ n (σ c x) y = Some v) ↔ (∃n. φ n c ⟨x,y⟩ = Some v)
-- Here it is a theorem about a concrete inductively defined machine, not an axiom
-- about an abstract one: σ is a one-instruction program, pairing is the stack
-- x ∷ y, and the two runs are in lockstep (smn-law holds by computation).
s-m-n : Prog → Prog → Prog
s-m-n c x = SEQ (PRIM (PUSH x)) c

smn-law : ∀ c x a b n → eval (s-m-n c x) (a , b) (suc (suc n)) ≡ eval c (x ∷ a , b) (suc n)
smn-law c x a b n = refl

smnTheorem : Σₙ (Prog → Prog → Prog) (λ σ → ∀ c x a b →
  Halts (σ c x) (a , b) ↔ Halts c (x ∷ a , b))
smnTheorem = s-m-n , law
  where
  law : ∀ c x a b → Halts (s-m-n c x) (a , b) ↔ Halts c (x ∷ a , b)
  law c x a b = forward , backward
    where
    -- eval (s-m-n c x) (a , b) 0 = Nothing and eval … 1 = thenMaybe Nothing _ = Nothing
    forward : Halts (s-m-n c x) (a , b) → Halts c (x ∷ a , b)
    forward (zero         , (v , ()))
    forward (suc zero     , (v , ()))
    forward (suc (suc n)  , (v , h)) = suc n , (v , trans (sym (smn-law c x a b n)) h)
    backward : Halts c (x ∷ a , b) → Halts (s-m-n c x) (a , b)
    backward (zero , (v , ()))
    backward (suc n , (v , h)) = suc (suc n) , (v , trans (smn-law c x a b n) h)
------------------------------------------------------------------------
-- 1b. The same machine on the Agda2HS library's coinductive delay monad

-- Haskell.Extra.Delay defines a sized coinductive Delay: a run is a state now, or
-- `later` together with a Haskell.Prim.Thunk (a coinductive record with one field
-- `force`).  The interpreter below is productive: every loop iteration passes through
-- one `later`, which is exactly what the size index guarantees.  This is the machine
-- as an object of MLTT + K with erasure and sized types; nothing outside the Agda2HS
-- library is involved.
mutual
  evalD : (p : Prog) (s : State) → {@0 i : Size} → Delay State i
  evalD (PRIM i)      s           = now (exec i s)
  evalD (SEQ p q)     s           = bindDelay (evalD p s) (λ s' → evalD q s')
  evalD (WHILEA body) s           = loopA body s
  evalD (WHILEB body) s           = loopB body s

  loopA : (body : Prog) (s : State) → {@0 i : Size} → Delay State i
  loopA body ([] , b)    = now ([] , b)
  loopA body (x ∷ a , b) =
    later (λ where .force → bindDelay (evalD body (x ∷ a , b)) (λ s' → loopA body s'))

  loopB : (body : Prog) (s : State) → {@0 i : Size} → Delay State i
  loopB body (a , [])    = now (a , [])
  loopB body (a , y ∷ b) =
    later (λ where .force → bindDelay (evalD body (a , y ∷ b)) (λ s' → loopB body s'))


-- The s-m-n theorem on the coinductive machine: the two runs are not merely
-- equivalent, they are the same computation (smn-lawD holds by computation).
smn-lawD : ∀ c u a b {@0 i : Size} → evalD (s-m-n c u) (a , b) ≡ evalD c (u ∷ a , b)
smn-lawD c u a b = refl

-- Halting: the computation has a result.  The library's HasResult is an indexed
-- family, and its `runDelay` turns a computation with a result into the result.
HaltsD : Prog → State → Type
HaltsD c s = Σₙ State (λ v → HasResult v (evalD c s {i = ∞}))

smnTheoremD : Σₙ (Prog → Prog → Prog) (λ σ → ∀ c x a b → HaltsD (σ c x) (a , b) ↔ HaltsD c (x ∷ a , b))
smnTheoremD = s-m-n , λ c u a b →
  (λ h → subst (λ d → Σₙ State (λ v → HasResult v d)) (smn-lawD c u a b {i = ∞}) h) ,
  (λ h → subst (λ d → Σₙ State (λ v → HasResult v d)) (sym (smn-lawD c u a b {i = ∞})) h)


-- Observing a coinductive computation with a finite amount of patience.  The library's
-- own `tryDelay` is erased (it must not reach Haskell); this relevant version is what
-- lets the diagonal arguments of section 2 see the coinductive machine step by step.
peek : {A : Type} → Nat → Delay A ∞ → Maybe A
peek _       (now x)   = Just x
peek zero    (later t) = Nothing
peek (suc n) (later t) = peek n (t .force)

-- The two machines do not agree step by step, and no lemma claims they do: one
-- `later` is one loop iteration, while the step-indexed machine charges fuel for
-- every instruction, and binding a delayed computation shifts the continuation's
-- budget (peek (suc n) (bindDelay (later t) f) observes t and f with patience n).
-- The diagonal arguments of section 2 use the step-indexed machine, whose s-m-n
-- theorem is smnTheorem; the coinductive one carries the definitional smn-lawD.

------------------------------------------------------------------------
-- 2. Church's thesis for this machine, and what follows from it

-- A program c computes f on stacks if for every input s it halts, with some
-- auxiliary stack, with the main stack f s.
Computes : Prog → (List Prog → List Prog) → Type
Computes c f = ∀ s → Σₙ Nat (λ n → Σₙ (List Prog) (λ b → eval c (s , []) n ≡ Just (f s , b)))

-- Church's thesis, Σ-form (Yamada's formula (2), Forster's CTΣ): every function
-- on stacks has a program computing it.
CT : Type
CT = (f : List Prog → List Prog) → Σₙ Prog (λ c → Computes c f)

code : CT → (List Prog → List Prog) → Prog
code ct f = fst (ct f)

codeComputes : (ct : CT) (f : List Prog → List Prog) → Computes (code ct f) f
codeComputes ct f = snd (ct f)

-- Two halting runs of one program on one input have the same output stack.
outputAgrees : (c : Prog) (s : List Prog) (r₁ r₂ b₁ b₂ : List Prog) (n₁ n₂ : Nat) →
  eval c (s , []) n₁ ≡ Just (r₁ , b₁) → eval c (s , []) n₂ ≡ Just (r₂ , b₂) → r₁ ≡ r₂
outputAgrees c s r₁ r₂ b₁ b₂ n₁ n₂ h₁ h₂ =
  sym (cong (λ { (r , b) → r }) (Just-injective
    (trans (sym (stationary n₂ c (s , []) (n₁ + n₂) _ (subst (λ x → n₂ ≤ x) (addNat-comm n₂ n₁) (≤-addʳ n₁ n₂)) h₂))
           (stationary n₁ c (s , []) (n₁ + n₂) _ (≤-addʳ n₂ n₁) h₁))))

-- A decider, and a weak decider (which may answer "yes" only up to double negation).
Decides : (X : Type) → (X → Type) → Type
Decides X P =
  Σₙ (X → Bool) (λ d → (∀ x → d x ≡ True → P x) × (∀ x → d x ≡ False → ¬ P x))

WeaklyDecides : (X : Type) → (X → Type) → Type
WeaklyDecides X P =
  Σₙ (X → Bool) (λ d → (∀ x → d x ≡ True → ¬¬ P x) × (∀ x → d x ≡ False → ¬ P x))

-- The diagonal problem: c run on itself halts with the single marker on the stack.
K0 : Prog → Type
K0 c = Σₙ Nat (λ n → Σₙ (List Prog) (λ b → eval c (c ∷ [] , []) n ≡ Just (marker ∷ [] , b)))

isMark : Prog → Bool
isMark (PRIM SKIP)      = True
isMark (PRIM (PUSH x))  = False
isMark (PRIM POP)       = False
isMark (PRIM POPB)      = False
isMark (PRIM MOVE)      = False
isMark (PRIM UNMOVE)    = False
isMark (SEQ x y)        = False
isMark (WHILEA x)       = False
isMark (WHILEB x)       = False

skipOut : Maybe State → Bool
skipOut (Just (x ∷ [] , _)) = isMark x
skipOut _                   = False

skipOut-true : {m : Maybe State} → skipOut m ≡ True → Σₙ (List Prog) (λ b → m ≡ Just (marker ∷ [] , b))
skipOut-true {Just (PRIM SKIP ∷ [] , b)}       h = b , refl
skipOut-true {Just (PRIM (PUSH x) ∷ [] , b)}   ()
skipOut-true {Just (PRIM POP ∷ [] , b)}        ()
skipOut-true {Just (PRIM POPB ∷ [] , b)}       ()
skipOut-true {Just (PRIM MOVE ∷ [] , b)}       ()
skipOut-true {Just (PRIM UNMOVE ∷ [] , b)}     ()
skipOut-true {Just (SEQ x y ∷ [] , b)}         ()
skipOut-true {Just (WHILEA x ∷ [] , b)}        ()
skipOut-true {Just (WHILEB x ∷ [] , b)}        ()
skipOut-true {Just ([] , b)}                   ()
skipOut-true {Just (x ∷ y ∷ xs , b)}           ()
skipOut-true {Nothing}                         ()

isK0step : Prog → Nat → Bool
isK0step c n = skipOut (eval c (c ∷ [] , []) n)

K0-from-step : (c : Prog) (n : Nat) → isK0step c n ≡ True → K0 c
K0-from-step c n h with skipOut-true {m = eval c (c ∷ [] , []) n} h
... | (b , hb) = n , (b , hb)

K0-to-step : (c : Prog) (n : Nat) (β : List Prog) →
  eval c (c ∷ [] , []) n ≡ Just (marker ∷ [] , β) → isK0step c n ≡ True
K0-to-step c n β h = cong skipOut h

-- Bounded search.
Ex : (Nat → Bool) → Type
Ex p = Σₙ Nat (λ n → p n ≡ True)

sat : (Nat → Bool) → Nat → Bool
sat p zero    = False
sat p (suc k) = p k || sat p k

sat-true : (p : Nat → Bool) (k : Nat) → p k ≡ True → sat p (suc k) ≡ True
sat-true p k h = ||-leftTrue (p k) (sat p k) h

sat-false : (p : Nat → Bool) (k : Nat) → (∀ n → p n ≡ False) → sat p k ≡ False
sat-false p zero    h = refl
sat-false p (suc k) h =
  trans (cong (λ b → b || sat p k) (h k)) (sat-false p k h)

sat-ex : (p : Nat → Bool) (k : Nat) → sat p k ≡ True → Ex p
sat-ex p zero    h = magic (exFalso h refl)
sat-ex p (suc k) h = caseBool (p k) (λ t → k , t) (λ f → sat-ex p k (orFalse h f))

length-replicate : (n : Nat) (x : Prog) → lengthNat (replicateNat n x) ≡ n
length-replicate zero    x = refl
length-replicate (suc n) x = cong suc (length-replicate n x)

-- Church's thesis refutes even a weak decider of the diagonal problem: the
-- undecidability of the halting problem, in the form available here.
ct¬weak-K0 : CT → ¬ WeaklyDecides Prog K0
ct¬weak-K0 ct (d , (yes , no)) = caseBool (d c₀) trueCase falseCase
  where
  g : List Prog → List Prog
  g (c ∷ s) = if d c then [] else marker ∷ []
  g []      = []

  c₀ : Prog
  c₀ = code ct g

  run₀ : Σₙ Nat (λ n → Σₙ (List Prog) (λ b → eval c₀ (c₀ ∷ [] , []) n ≡ Just (g (c₀ ∷ []) , b)))
  run₀ = codeComputes ct g (c₀ ∷ [])

  -- with the decider saying "yes", the diagonal program outputs the empty stack
  emptyRun : d c₀ ≡ True → Σₙ Nat (λ n → Σₙ (List Prog) (λ b → eval c₀ (c₀ ∷ [] , []) n ≡ Just ([] , b)))
  emptyRun t with run₀
  ... | (n₀ , (b₀ , h₀)) =
    n₀ , (b₀ , subst (λ r → eval c₀ (c₀ ∷ [] , []) n₀ ≡ Just (r , b₀))
                     (ifTrueEqThen (d c₀) {[]} {marker ∷ []} t) h₀)

  markerRun : d c₀ ≡ False → Σₙ Nat (λ n → Σₙ (List Prog) (λ b → eval c₀ (c₀ ∷ [] , []) n ≡ Just (marker ∷ [] , b)))
  markerRun f with run₀
  ... | (n₀ , (b₀ , h₀)) =
    n₀ , (b₀ , subst (λ r → eval c₀ (c₀ ∷ [] , []) n₀ ≡ Just (r , b₀))
                     (ifFalseEqElse (d c₀) {[]} {marker ∷ []} f) h₀)

  notK0 : d c₀ ≡ True → ¬ K0 c₀
  notK0 t (n₁ , (b₁ , h₁)) with emptyRun t
  ... | (n₀ , (b₀ , h₀)) = []≢marker∷ (outputAgrees c₀ (c₀ ∷ []) [] (marker ∷ []) b₀ b₁ n₀ n₁ h₀ h₁)

  trueCase : d c₀ ≡ True → ⊥
  trueCase t = yes c₀ t (notK0 t)

  falseCase : d c₀ ≡ False → ⊥
  falseCase f with markerRun f
  ... | (n₀ , (b₀ , h₀)) = no c₀ f (n₀ , (b₀ , h₀))

ct¬dec-K0 : CT → ¬ Decides Prog K0
ct¬dec-K0 ct (d , (yes , no)) =
  ct¬weak-K0 ct (d , ((λ x h → λ k → k (yes x h)) , no))

-- The second undecidable problem: "f is constantly the empty stack".
P0 : (List Prog → List Prog) → Type
P0 f = ∀ s → f s ≡ []

-- g' c is a function that is constantly [] when c is not in K0, and outputs the
-- marker on a long enough input when c is in K0.
g' : Prog → List Prog → List Prog
g' c s = if sat (isK0step c) (lengthNat s) then marker ∷ [] else []

g'-zero : (c : Prog) → ¬ K0 c → ∀ s → g' c s ≡ []
g'-zero c nk s =
  ifFalseEqElse (sat (isK0step c) (lengthNat s)) {marker ∷ []} {[]}
    (sat-false (isK0step c) (lengthNat s)
      (λ n → caseBool (isK0step c n)
               (λ t → magic (nk (K0-from-step c n t)))
               (λ f → f)))

g'-marker : (c : Prog) → (w : K0 c) → g' c (replicateNat (suc (fst w)) marker) ≡ marker ∷ []
g'-marker c (n , (b , h)) =
  ifTrueEqThen (sat (isK0step c) (lengthNat (replicateNat (suc n) marker))) {marker ∷ []} {[]}
    (trans (cong (λ k → sat (isK0step c) k) (length-replicate (suc n) marker))
           (sat-true (isK0step c) n (K0-to-step c n b h)))

ct¬dec-P0 : CT → ¬ Decides (List Prog → List Prog) P0
ct¬dec-P0 ct (e , (yes , no)) = caseBool (e (g' c₀)) trueCase falseCase
  where
  g : List Prog → List Prog
  g (c ∷ s) = if e (g' c) then marker ∷ [] else []
  g []      = []

  c₀ : Prog
  c₀ = code ct g

  run₀ : Σₙ Nat (λ n → Σₙ (List Prog) (λ b → eval c₀ (c₀ ∷ [] , []) n ≡ Just (g (c₀ ∷ []) , b)))
  run₀ = codeComputes ct g (c₀ ∷ [])

  markerRun : e (g' c₀) ≡ True → Σₙ Nat (λ n → Σₙ (List Prog) (λ b → eval c₀ (c₀ ∷ [] , []) n ≡ Just (marker ∷ [] , b)))
  markerRun t with run₀
  ... | (n₀ , (b₀ , h₀)) =
    n₀ , (b₀ , subst (λ r → eval c₀ (c₀ ∷ [] , []) n₀ ≡ Just (r , b₀))
                     (ifTrueEqThen (e (g' c₀)) {marker ∷ []} {[]} t) h₀)

  emptyRun : e (g' c₀) ≡ False → Σₙ Nat (λ n → Σₙ (List Prog) (λ b → eval c₀ (c₀ ∷ [] , []) n ≡ Just ([] , b)))
  emptyRun f with run₀
  ... | (n₀ , (b₀ , h₀)) =
    n₀ , (b₀ , subst (λ r → eval c₀ (c₀ ∷ [] , []) n₀ ≡ Just (r , b₀))
                     (ifFalseEqElse (e (g' c₀)) {marker ∷ []} {[]} f) h₀)

  trueCase : e (g' c₀) ≡ True → ⊥
  trueCase t with markerRun t | yes (g' c₀) t
  ... | (n₀ , (b₀ , h₀)) | allEmpty =
    []≢marker∷ (trans (sym (allEmpty (replicateNat (suc n₀) marker))) (g'-marker c₀ (n₀ , (b₀ , h₀))))

  falseCase : e (g' c₀) ≡ False → ⊥
  falseCase f = no (g' c₀) f (g'-zero c₀ notK0)
    where
    notK0 : ¬ K0 c₀
    notK0 (n₁ , (b₁ , h₁)) with emptyRun f
    ... | (n₀ , (b₀ , h₀)) = []≢marker∷ (outputAgrees c₀ (c₀ ∷ []) [] (marker ∷ []) b₀ b₁ n₀ n₁ h₀ h₁)

-- Equality of programs is decidable.
mutual
  eqProg : Prog → Prog → Bool
  eqProg (PRIM i)   (PRIM j)   = eqPrim i j
  eqProg (SEQ a b)  (SEQ c d)  = eqProg a c && eqProg b d
  eqProg (WHILEA a) (WHILEA c) = eqProg a c
  eqProg (WHILEB a) (WHILEB c) = eqProg a c
  eqProg _          _          = False

  eqPrim : Prim → Prim → Bool
  eqPrim SKIP       SKIP       = True
  eqPrim (PUSH x)   (PUSH y)   = eqProg x y
  eqPrim POP        POP        = True
  eqPrim POPB       POPB       = True
  eqPrim MOVE       MOVE       = True
  eqPrim UNMOVE     UNMOVE     = True
  eqPrim _          _          = False

  eqProg-refl : (p : Prog) → eqProg p p ≡ True
  eqProg-refl (PRIM i)   = eqPrim-refl i
  eqProg-refl (SEQ a b)  = cong₂ _&&_ (eqProg-refl a) (eqProg-refl b)
  eqProg-refl (WHILEA a) = eqProg-refl a
  eqProg-refl (WHILEB a) = eqProg-refl a

  eqPrim-refl : (i : Prim) → eqPrim i i ≡ True
  eqPrim-refl SKIP     = refl
  eqPrim-refl (PUSH x) = eqProg-refl x
  eqPrim-refl POP      = refl
  eqPrim-refl POPB     = refl
  eqPrim-refl MOVE     = refl
  eqPrim-refl UNMOVE   = refl

  eqProg-true : (p q : Prog) → eqProg p q ≡ True → p ≡ q
  eqProg-true (PRIM i)   (PRIM j)   h = cong PRIM (eqPrim-true i j h)
  eqProg-true (SEQ a b)  (SEQ c d)  h =
    cong₂ SEQ (eqProg-true a c (&&-leftTrue (eqProg a c) (eqProg b d) h))
              (eqProg-true b d (&&-rightTrue (eqProg a c) (eqProg b d) h))
  eqProg-true (WHILEA a) (WHILEA c) h = cong WHILEA (eqProg-true a c h)
  eqProg-true (WHILEB a) (WHILEB c) h = cong WHILEB (eqProg-true a c h)
  eqProg-true (PRIM i)   (SEQ c d)   h = magic (exFalso h refl)
  eqProg-true (PRIM i)   (WHILEA c)  h = magic (exFalso h refl)
  eqProg-true (PRIM i)   (WHILEB c)  h = magic (exFalso h refl)
  eqProg-true (SEQ a b)  (PRIM j)    h = magic (exFalso h refl)
  eqProg-true (SEQ a b)  (WHILEA c)  h = magic (exFalso h refl)
  eqProg-true (SEQ a b)  (WHILEB c)  h = magic (exFalso h refl)
  eqProg-true (WHILEA a) (PRIM j)    h = magic (exFalso h refl)
  eqProg-true (WHILEA a) (SEQ c d)   h = magic (exFalso h refl)
  eqProg-true (WHILEA a) (WHILEB c)  h = magic (exFalso h refl)
  eqProg-true (WHILEB a) (PRIM j)    h = magic (exFalso h refl)
  eqProg-true (WHILEB a) (SEQ c d)   h = magic (exFalso h refl)
  eqProg-true (WHILEB a) (WHILEA c)  h = magic (exFalso h refl)

  eqPrim-true : (i j : Prim) → eqPrim i j ≡ True → i ≡ j
  eqPrim-true SKIP       SKIP       h = refl
  eqPrim-true (PUSH x)   (PUSH y)   h = cong PUSH (eqProg-true x y h)
  eqPrim-true POP        POP        h = refl
  eqPrim-true POPB       POPB       h = refl
  eqPrim-true MOVE       MOVE       h = refl
  eqPrim-true UNMOVE     UNMOVE     h = refl
  eqPrim-true (PUSH x)   SKIP       h = magic (exFalso h refl)
  eqPrim-true (PUSH x)   POP        h = magic (exFalso h refl)
  eqPrim-true (PUSH x)   POPB       h = magic (exFalso h refl)
  eqPrim-true (PUSH x)   MOVE       h = magic (exFalso h refl)
  eqPrim-true (PUSH x)   UNMOVE     h = magic (exFalso h refl)
  eqPrim-true SKIP       (PUSH y)   h = magic (exFalso h refl)
  eqPrim-true POP        (PUSH y)   h = magic (exFalso h refl)
  eqPrim-true POPB       (PUSH y)   h = magic (exFalso h refl)
  eqPrim-true MOVE       (PUSH y)   h = magic (exFalso h refl)
  eqPrim-true UNMOVE     (PUSH y)   h = magic (exFalso h refl)
  eqPrim-true SKIP       POP        h = magic (exFalso h refl)
  eqPrim-true SKIP       POPB       h = magic (exFalso h refl)
  eqPrim-true SKIP       MOVE       h = magic (exFalso h refl)
  eqPrim-true SKIP       UNMOVE     h = magic (exFalso h refl)
  eqPrim-true POP        SKIP       h = magic (exFalso h refl)
  eqPrim-true POP        POPB       h = magic (exFalso h refl)
  eqPrim-true POP        MOVE       h = magic (exFalso h refl)
  eqPrim-true POP        UNMOVE     h = magic (exFalso h refl)
  eqPrim-true POPB       SKIP       h = magic (exFalso h refl)
  eqPrim-true POPB       POP        h = magic (exFalso h refl)
  eqPrim-true POPB       MOVE       h = magic (exFalso h refl)
  eqPrim-true POPB       UNMOVE     h = magic (exFalso h refl)
  eqPrim-true MOVE       SKIP       h = magic (exFalso h refl)
  eqPrim-true MOVE       POP        h = magic (exFalso h refl)
  eqPrim-true MOVE       POPB       h = magic (exFalso h refl)
  eqPrim-true MOVE       UNMOVE     h = magic (exFalso h refl)
  eqPrim-true UNMOVE     SKIP       h = magic (exFalso h refl)
  eqPrim-true UNMOVE     POP        h = magic (exFalso h refl)
  eqPrim-true UNMOVE     POPB       h = magic (exFalso h refl)
  eqPrim-true UNMOVE     MOVE       h = magic (exFalso h refl)

-- Forster's Lemma 29 (CSL 2021), CTΣ → Fext → ⊥.  Function extensionality is not
-- assumed anywhere in this file; what the proof uses is spelled out as the
-- hypothesis CodeExt: the code of a function depends only on its values.  Any
-- function extensionality (for the inductive equality) gives CodeExt by
-- congruence, so this is the exact point of contact between CT and funext.
CodeExt : CT → Type
CodeExt ct = (f g : List Prog → List Prog) → (∀ s → f s ≡ g s) → code ct f ≡ code ct g

codeExt-from-funext : (fe : {X Y : Type} → {f g : X → Y} → (∀ x → f x ≡ g x) → f ≡ g) →
  (ct : CT) → CodeExt ct
codeExt-from-funext fe ct f g h = cong (code ct) (fe h)

lemma29 : (ct : CT) → CodeExt ct → ⊥
lemma29 ct cext = ct¬dec-P0 ct (F , (sound , refutes))
  where
  zeroFun : List Prog → List Prog
  zeroFun s = []

  F : (List Prog → List Prog) → Bool
  F f = if eqProg (code ct f) (code ct zeroFun) then True else False

  -- from F f ≡ True: the codes are equal, so f computes what zeroFun computes
  sound : (f : List Prog → List Prog) → F f ≡ True → P0 f
  sound f h s with codeComputes ct f s | codeComputes ct zeroFun s
  ... | (nf , (bf , hf)) | (nz , (bz , hz)) =
    outputAgrees (code ct zeroFun) s (f s) [] bf bz nf nz
      (subst (λ c → eval c (s , []) nf ≡ Just (f s , bf))
        (eqProg-true (code ct f) (code ct zeroFun) eq) hf) hz
    where
    eq : eqProg (code ct f) (code ct zeroFun) ≡ True
    eq = caseBool (eqProg (code ct f) (code ct zeroFun)) (λ t → t)
           (λ fls → magic (exFalso (trans (sym (ifFalseEqElse (eqProg (code ct f) (code ct zeroFun)) {True} {False} fls)) h) refl))

  -- from P0 f: f has the values of zeroFun, so the codes are equal and F f ≡ True
  refutes : (f : List Prog → List Prog) → F f ≡ False → ¬ P0 f
  refutes f h p = true≠false (trans (sym (ifTrueEqThen (eqProg (code ct f) (code ct zeroFun)) {True} {False} eq)) h)
    where
    eq : eqProg (code ct f) (code ct zeroFun) ≡ True
    eq = subst (λ c → eqProg c (code ct zeroFun) ≡ True) (sym (cext f zeroFun p))
           (eqProg-refl (code ct zeroFun))

-- Parametric Church's thesis (Forster 2022, Theorem 8 (2): CT → SMN → SCT): every
-- computable binary function has a coding function for its partial applications.
ParametricCT : Type
ParametricCT =
  (f : Prog → List Prog → List Prog) →
  Σₙ (Prog → Prog) (λ γ → ∀ x s → Σₙ Nat (λ n → Σₙ (List Prog) (λ b →
    eval (γ x) (s , []) n ≡ Just (f x s , b))))

ct→parametric : CT → ParametricCT
ct→parametric ct f = γ , law
  where
  uncurried : List Prog → List Prog
  uncurried (x ∷ s) = f x s
  uncurried []      = f marker []

  γ : Prog → Prog
  γ x = s-m-n (fst (ct uncurried)) x

  law : ∀ x s → Σₙ Nat (λ n → Σₙ (List Prog) (λ b → eval (γ x) (s , []) n ≡ Just (f x s , b)))
  law x s with snd (ct uncurried) (x ∷ s)
  ... | (n , (b , h)) =
    suc (suc n) , (b , trans (smn-law (fst (ct uncurried)) x s [] n)
                        (stationary n (fst (ct uncurried)) (x ∷ s , []) (suc n) _ (≤-lift (≤-refl n)) h))

------------------------------------------------------------------------
-- 3. Omniscience principles, Markov's principle, and CT

WLPO : Type
WLPO = (α : Nat → Bool) → Either (¬¬ Ex α) (¬ Ex α)

LPO : Type
LPO = (α : Nat → Bool) → Either (Ex α) (¬ Ex α)

MP : Type
MP = (P : Nat → Bool) → ¬¬ (Ex P) → Ex P

-- CT refutes WLPO (hence LPO): WLPO would weakly decide the diagonal problem.
ct¬WLPO : CT → ¬ WLPO
ct¬WLPO ct wlpo = ct¬weak-K0 ct (decK , (yes , no))
  where
  decK : Prog → Bool
  decK c = either (λ _ → True) (λ _ → False) (wlpo (isK0step c))

  yes : ∀ c → decK c ≡ True → ¬¬ K0 c
  yes c h with wlpo (isK0step c)
  ... | Left hnn = λ nk → hnn (λ { (n , t) → nk (K0-from-step c n t) })
  ... | Right _  = magic (exFalso h refl)

  no : ∀ c → decK c ≡ False → ¬ K0 c
  no c h with wlpo (isK0step c)
  ... | Left _    = magic (exFalso (sym h) refl)
  ... | Right hno = λ { (n , (b , hb)) → hno (n , K0-to-step c n b hb) }

lpo→wlpo : LPO → WLPO
lpo→wlpo lpo α = caseEither (lpo α) (λ e → Left (λ k → k e)) (λ ne → Right ne)

ct¬LPO : CT → ¬ LPO
ct¬LPO ct lpo = ct¬WLPO ct (lpo→wlpo lpo)

lpo→mp : LPO → MP
lpo→mp lpo P h = caseEither (lpo P) (λ e → e) (λ ne → magic (h ne))

-- Escardó (TypeTopology, Taboos/MarkovsPrinciple): MP and WLPO together give LPO.
mpWlpoLpo : MP → WLPO → LPO
mpWlpoLpo mp wlpo α with wlpo α
... | Left h  = Left (mp (λ n → α n) h)
... | Right h = Right h

-- CT does not refute MP: Markov's principle only turns a doubly negated
-- computation into a computation, and K0 is stable under it.
haltsStable : MP → (c : Prog) → ¬¬ K0 c → K0 c
haltsStable mp c h with mp (isK0step c) (λ k → h (λ { (n , (b , hb)) → k (n , K0-to-step c n b hb) }))
... | (n , t) = K0-from-step c n t

------------------------------------------------------------------------
-- 4. Truncated Brouwer continuity, and dependent choice

-- Uniform continuity of all functions ₂ℕ → ℕ, in the double-negation form only.
-- (The Σ-form is the principle Escardó–Xu 2015 refute; it is not repeated here.)
Cantor : Type
Cantor = Nat → Bool

IsModulus : (Cantor → Nat) → Nat → Type
IsModulus f n = (α β : Cantor) → Agree α β n → f α ≡ f β

¬¬UC : Type
¬¬UC = (f : Cantor → Nat) → ¬¬ (Σₙ Nat (λ n → IsModulus f n))

-- Agreement on more positions implies agreement on fewer.
agreeMono : {@0 X : Type} {α β : Nat → X} (n : Nat) → Agree α β (suc n) → Agree α β n
agreeMono zero    (h , k) = tt
agreeMono (suc n) (h , k) = h , agreeMono n k

-- Hence a modulus is also a modulus for every larger length.
weakenModulus : (f : Cantor → Nat) (n : Nat) → IsModulus f n → IsModulus f (suc n)
weakenModulus f n a α β ag = a α β (agreeMono n ag)

-- Pointwise continuity on Baire space, likewise only in the double-negation form.
Baire : Type
Baire = Nat → Nat

¬¬Continuity : (Baire → Nat) → Type
¬¬Continuity bigF = (α : Baire) →
  ¬¬ (Σₙ Nat (λ n → (β : Baire) → Agree α β n → bigF α ≡ bigF β))

-- TypeTopology, InfinitePigeon/Choice.lagda: "Dependently typed, dependent choice".
-- It is a theorem of plain type theory (induction on ℕ), not an axiom: DDC holds in
-- every school considered here.
DDC : {@0 X : Nat → Type}
     {@0 P : (n : Nat) → X n → X (suc n) → Type} →
     (x₀ : X zero) → (∀ n (x : X n) → Σₙ (X (suc n)) (λ y → P n x y)) →
     Σₙ ((n : Nat) → X n) (λ α → (α zero ≡ x₀) × ((n : Nat) → P n (α n) (α (suc n))))
DDC {X} {P} x₀ g = α , (refl , step)
  where
  α : (n : Nat) → X n
  α zero    = x₀
  α (suc n) = fst (g n (α n))

  step : (n : Nat) → P n (α n) (α (suc n))
  step n = snd (g n (α n))

-- The non-dependent version (dependent choice with a constant family).
DC : {@0 X : Type} {@0 R : Nat → X → X → Type} →
     (x₀ : X) → (∀ n (x : X) → Σₙ X (λ y → R n x y)) →
     Σₙ (Nat → X) (λ α → (α zero ≡ x₀) × ((n : Nat) → R n (α n) (α (suc n))))
DC x₀ g = DDC x₀ g

-- The computational content (the chosen sequence).
dcSeq : {x : Type} → (x₀ : x) → (Nat → x → x) → Nat → x
dcSeq x₀ g zero    = x₀
dcSeq x₀ g (suc n) = g n (dcSeq x₀ g n)

-- A decider may also answer with a sum instead of a Boolean; CT refutes that too.
ct¬decEither-K0 : CT → ¬ ((c : Prog) → Either (K0 c) (¬ K0 c))
ct¬decEither-K0 ct e = ct¬dec-K0 ct (dec , (sound , refutes))
  where
  dec : Prog → Bool
  dec c = either (λ _ → True) (λ _ → False) (e c)

  sound : ∀ c → dec c ≡ True → K0 c
  sound c h with e c
  ... | Left  k  = k
  ... | Right _  = magic (exFalso h refl)

  refutes : ∀ c → dec c ≡ False → ¬ K0 c
  refutes c h with e c
  ... | Left _   = magic (exFalso (sym h) refl)
  ... | Right nk = nk

-- 4b. The dual of ct¬WLPO: WLPO and non-continuous maps on ℕν

-- TypeTopology (DecidabilityOfNonContinuity): a map ℕν → ℕ is continuous when it is
-- eventually constant with value f ν; WLPO holds iff a non-continuous map exists, and
-- ¬WLPO iff every map is ¬¬-continuous.  The direction "WLPO gives a non-continuous
-- map" is proved here intensionally (no funext, no quotient): the map reads WLPO off
-- the zeros of its argument.  Hence CT + s-m-n, which refutes WLPO (ct¬WLPO), places
-- every ℕν → ℕ map on the ¬¬-continuous side of that equivalence.

record ℕν : Type where
  field
    at : Nat → Bool
open ℕν public

ι : Nat → ℕν
ι n .at k = if ltNat k n then False else True

ν : ℕν
ν .at _ = True

isModulusν : (ℕν → Nat) → Nat → Type
isModulusν f m = (n : Nat) → m ≤ n → f (ι n) ≡ f ν

Continuousν : (ℕν → Nat) → Type
Continuousν f = Σₙ Nat (λ m → isModulusν f m)

wlpo→noncontinuous : WLPO → Σₙ (ℕν → Nat) (λ f → ¬ Continuousν f)
wlpo→noncontinuous wlpo = nmap , notCont
  where
  zeros : ℕν → Nat → Bool
  zeros u k = not (at u k)

  nmap : ℕν → Nat
  nmap u = either (λ _ → zero) (λ _ → suc zero) (wlpo (zeros u))

  fι : (n : Nat) → nmap (ι (suc n)) ≡ zero
  fι n with wlpo (zeros (ι (suc n)))
  ... | Left _    = refl
  ... | Right hne = magic (hne (zero , refl))

  fν : nmap ν ≡ suc zero
  fν with wlpo (zeros ν)
  ... | Left hnn  = magic (hnn (λ { (k , hk) → true≠false (sym hk) }))
  ... | Right _   = refl

  notCont : ¬ Continuousν nmap
  notCont (m , ism) =
    zero≠suc (trans (sym (fι m)) (trans (ism (suc m) (≤-lift (≤-refl m))) fν))

-- Therefore: if every map is ¬¬-continuous, WLPO fails.
all¬¬Cont→¬wlpo : ((f : ℕν → Nat) → ¬¬ Continuousν f) → ¬ WLPO
all¬¬Cont→¬wlpo all wlpo with wlpo→noncontinuous wlpo
... | (f , nc) = all f nc

-- The TypeTopology reason, made explicit as a hypothesis.  Escardó's
-- DecidabilityOfNonContinuity (TypeTopology, --without-K, parameterized by
-- funext) proves "MP turns ¬¬-continuity into continuity"
-- (MP-gives-that-not-not-continuous-functions-are-continuous) using the
-- constructive compactness of ℕ∞: there, the modulus predicate is DECIDABLE
-- in m (their Theorem-8·2', the 2013 searchable-sets result), which is what
-- lets MP exit the double negation.  In this school funext is refuted outright
-- (lemma29 + CT below), so that engine cannot be imported; the theorem below
-- keeps the decidability as an explicit hypothesis, which makes precise
-- exactly what the engine supplies, and holds with K, without funext.
modulusDecidable→mp→cont : (f : ℕν → Nat) (decB : Nat → Bool) →
  ((m : Nat) → decB m ≡ True → isModulusν f m) →
  ((m : Nat) → decB m ≡ False → ¬ isModulusν f m) →
  MP → ¬¬ Continuousν f → Continuousν f
modulusDecidable→mp→cont f decB sound complete mp h =
  toModulus (mp decB (toEx h))
  where
  toEx : ¬¬ Continuousν f → ¬¬ Ex decB
  toEx nnc nne = nnc (λ { (m , ism) → caseBool (decB m)
    (λ t → nne (m , t))
    (λ fb → magic (complete m fb ism)) })

  toModulus : Ex decB → Continuousν f
  toModulus (m , t) = m , sound m t

------------------------------------------------------------------------
-- 4c. What excluded middle adds, and what it breaks

-- Unrestricted excluded middle as a hypothesis.  It is consistent with MLTT + K
-- (the set model), and it is refuted by Church's thesis and by truncated continuity.
Classical : Type₁
Classical = (P : Type) → Either P (¬ P)

lemStable : Classical → (P : Type) → ¬¬ P → P
lemStable lem P h = caseEither (lem P) (λ p → p) (λ np → magic (h np))

lem→wlpo : Classical → WLPO
lem→wlpo lem α = caseEither (lem (Ex α)) (λ e → Left (λ k → k e)) (λ ne → Right ne)

lem→lpo : Classical → LPO
lem→lpo lem α = caseEither (lem (Ex α)) (λ e → Left e) (λ ne → Right ne)

lem→mp : Classical → MP
lem→mp lem P = lemStable lem (Ex P)

-- Church's thesis refutes excluded middle (through LPO).
ct¬classical : CT → Classical → ⊥
ct¬classical ct lem = ct¬LPO ct (lem→lpo lem)

-- Excluded middle exits every truncation.  Exiting the truncation of Brouwer's
-- pointwise continuity principle is refutable (Escardó–Xu 2015; the argument is
-- reproduced in plain type theory at the end of this section), so excluded middle and
-- truncated continuity are incompatible: the truncated-continuity school is a
-- genuinely non-classical school, and so is CT (which refutes excluded middle).
module EscardoXu-Refutation where

  zeroω : Baire
  zeroω _ = zero

  zerosThen : Nat → Nat → Baire
  zerosThen zero    k _       = k
  zerosThen (suc n) k zero    = zero
  zerosThen (suc n) k (suc i) = zerosThen n k i

  seqAt : (n : Nat) (k : Nat) → zerosThen n k n ≡ k
  seqAt zero    k = refl
  seqAt (suc n) k = seqAt n k

  agreeSeq : (n : Nat) (k : Nat) → Agree zeroω (zerosThen n k) n
  agreeSeq zero    k = tt
  agreeSeq (suc n) k = refl , agreeSeq n k

  ΣContinuity : Type
  ΣContinuity = (bigF : Baire → Nat) → (α : Baire) →
    Σₙ Nat (λ n → (β : Baire) → Agree α β n → bigF α ≡ bigF β)

  modulus : ΣContinuity → (Baire → Nat) → Nat
  modulus C bigF = fst (C bigF zeroω)

  modProp : (C : ΣContinuity) (bigF : Baire → Nat) (β : Baire) →
    Agree zeroω β (modulus C bigF) → bigF zeroω ≡ bigF β
  modProp C bigF β = snd (C bigF zeroω) β

  inconsistent : ΣContinuity → ⊥
  inconsistent C = cases (modulus C bigF) refl
    where
    m₀ : Nat
    m₀ = modulus C (λ _ → zero)

    bigF : Baire → Nat
    bigF β = modulus C (λ α → β (α m₀))

    fZero : bigF zeroω ≡ m₀
    fZero = refl

    eq1 : (β : Baire) → Agree zeroω β (modulus C bigF) → m₀ ≡ bigF β
    eq1 β a = trans (sym fZero) (modProp C bigF β a)

    g : Baire → Nat
    g α = α m₀

    caseZero : modulus C bigF ≡ zero → ⊥
    caseZero p = zero≠suc final
      where
      q : m₀ ≡ modulus C g
      q = eq1 (λ i → i) (subst (λ r → Agree zeroω (λ i → i) r) (sym p) tt)
      ag : Agree zeroω (zerosThen m₀ (suc zero)) (modulus C g)
      ag = subst (λ r → Agree zeroω (zerosThen m₀ (suc zero)) r) q (agreeSeq m₀ (suc zero))
      final : zero ≡ suc zero
      final = trans (modProp C g (zerosThen m₀ (suc zero)) ag) (seqAt m₀ (suc zero))

    caseSuc : (k : Nat) → modulus C bigF ≡ suc k → ⊥
    caseSuc k p = zero≠suc final
      where
      β : Baire
      β = zerosThen (suc k) (suc zero)

      h : Baire → Nat
      h α = β (α m₀)

      agβ : Agree zeroω β (modulus C bigF)
      agβ = subst (λ r → Agree zeroω β r) (sym p) (agreeSeq (suc k) (suc zero))

      q : m₀ ≡ modulus C h
      q = eq1 β agβ

      agα : Agree zeroω (zerosThen m₀ (suc k)) (modulus C h)
      agα = subst (λ r → Agree zeroω (zerosThen m₀ (suc k)) r) q (agreeSeq m₀ (suc k))

      step : β zero ≡ β (suc k)
      step = trans (modProp C h (zerosThen m₀ (suc k)) agα) (cong β (seqAt m₀ (suc k)))

      βzero : β zero ≡ zero
      βzero = refl

      final : zero ≡ suc zero
      final = trans (trans (sym βzero) step) (seqAt k (suc zero))

    cases : (r : Nat) → modulus C bigF ≡ r → ⊥
    cases zero    p = caseZero p
    cases (suc k) p = caseSuc k p
lem¬¬¬Continuity : Classical → ¬ ((bigF : Baire → Nat) → ¬¬Continuity bigF)
lem¬¬¬Continuity lem all =
  EscardoXu-Refutation.inconsistent (λ bigF α → lemStable lem _ (all bigF α))

------------------------------------------------------------------------
-- 5. Constructive real numbers as intensional names, without function extensionality

-- A real number is a *name*: at every level n a closed interval
-- [lo n / 2ⁿ, hi n / 2ⁿ] with integer endpoints, required to be nonempty, nested and
-- of width at most 2⁻ⁿ.  The "stream" of intervals is an ordinary function Nat → _;
-- no coinductive type, no `∞`, no builtin and no function extensionality is used.
-- Nothing below needs two such functions to be *equal*: all statements about names
-- are pointwise.

pow2N : Nat → Nat
pow2N zero    = 1
pow2N (suc n) = 2 * pow2N n

pow2 : Nat → Integer
pow2 n = pos (pow2N n)

pow2-suc : (n : Nat) → pow2 (suc n) ≡ pos 2 * pow2 n
pow2-suc n = refl

-- Decidable order on integers (the library provides ltInteger and eqInteger only).
ile : Integer → Integer → Bool
ile x y = ltInteger x y || eqInteger x y

ltNat-suc : (n : Nat) → ltNat n (suc n) ≡ True
ltNat-suc zero    = refl
ltNat-suc (suc n) = ltNat-suc n

eqNat-refl : (n : Nat) → eqNat n n ≡ True
eqNat-refl zero    = refl
eqNat-refl (suc n) = eqNat-refl n

ile-refl : (x : Integer) → ile x x ≡ True
ile-refl (pos n)    = ||-rightTrue (ltNat n n) (eqNat n n) (eqNat-refl n)
ile-refl (negsuc n) = ||-rightTrue (ltNat n n) (eqNat n n) (eqNat-refl n)

ile-suc : (n : Nat) → ile (pos n) (pos (suc n)) ≡ True
ile-suc n = ||-leftTrue (ltNat n (suc n)) (eqNat n (suc n)) (ltNat-suc n)

add1 : (k : Nat) → addNat k 1 ≡ suc k
add1 k = trans (addNat-suc k 0) (cong suc (addNat-idʳ k))

pos-add1 : (k : Nat) → pos k + pos 1 ≡ pos (suc k)
pos-add1 k = cong (λ j → pos j) (add1 k)

record CReal : Type where
  no-eta-equality
  field
    lo : Nat → Integer
    hi : Nat → Integer
open CReal public
{-# COMPILE AGDA2HS CReal #-}

-- What makes a pair of sequences a name.
@0 IsName : CReal → Type
IsName x =
  ((n : Nat) → ile (lo x n) (hi x n) ≡ True) ×
  ((n : Nat) → (ile (pos 2 * lo x n) (lo x (suc n)) ≡ True) ×
               (ile (hi x (suc n)) (pos 2 * hi x n) ≡ True)) ×
  ((n : Nat) → ile (hi x n) (lo x n + pos 1) ≡ True)

-- Names are introduced only together with a checked certificate.
real : (l h : Nat → Integer) → @0 IsName (record { lo = l; hi = h }) → CReal
{-# COMPILE AGDA2HS real #-}
real l h ok = record { lo = l; hi = h }

-- Three names: zero, and a second name of zero (the intervals [-2⁻ⁿ, 0]).
zeroR : CReal
zeroR = real (λ _ → pos 0) (λ _ → pos 0)
  ((λ n → refl) , (λ n → refl , refl) , λ n → refl)

zeroR' : CReal
zeroR' = real (λ _ → negsuc 0) (λ _ → pos 0)
  ((λ n → refl) , (λ n → refl , refl) , λ n → refl)

@0 oneR-le : (n : Nat) → ile (pow2 n) (pow2 n) ≡ True
oneR-le n = ile-refl (pow2 n)

@0 oneR-nested : (n : Nat) → (ile (pos 2 * pow2 n) (pow2 (suc n)) ≡ True) ×
                            (ile (pow2 (suc n)) (pos 2 * pow2 n) ≡ True)
oneR-nested n =
  subst (λ z → ile (pos 2 * pow2 n) z ≡ True) (sym (pow2-suc n)) (ile-refl (pos 2 * pow2 n)) ,
  subst (λ z → ile z (pos 2 * pow2 n) ≡ True) (pow2-suc n) (ile-refl (pos 2 * pow2 n))

@0 oneR-small : (n : Nat) → ile (pow2 n) (pow2 n + pos 1) ≡ True
oneR-small n =
  subst (λ z → ile (pow2 n) z ≡ True) (sym (pos-add1 (pow2N n))) (ile-suc (pow2N n))

oneR : CReal
oneR = real pow2 pow2 (oneR-le , oneR-nested , oneR-small)

halfR : CReal
halfR = real hlo hhi (halfR-le , halfR-nested , halfR-small)
  where
  hlo : Nat → Integer
  hlo zero    = pos 0
  hlo (suc n) = pow2 n

  hhi : Nat → Integer
  hhi zero    = pos 1
  hhi (suc n) = pow2 n

  @0 halfR-le : (n : Nat) → ile (hlo n) (hhi n) ≡ True
  halfR-le zero    = refl
  halfR-le (suc n) = oneR-le n

  @0 halfR-nested : (n : Nat) → (ile (pos 2 * hlo n) (hlo (suc n)) ≡ True) × (ile (hhi (suc n)) (pos 2 * hhi n) ≡ True)
  halfR-nested zero    = refl , refl
  halfR-nested (suc n) = oneR-nested n

  @0 halfR-small : (n : Nat) → ile (hhi n) (hlo n + pos 1) ≡ True
  halfR-small zero    = refl
  halfR-small (suc n) = oneR-small n

-- Names of zero and apartness from zero.
contains0 : CReal → Nat → Bool
contains0 x n = ile (lo x n) (pos 0) && ile (pos 0) (hi x n)

isZeroName : CReal → Type
isZeroName x = (n : Nat) → contains0 x n ≡ True

Apart0 : CReal → Type
Apart0 x = Ex (λ n → not (contains0 x n))

-- Two names denote the same real number when their intervals overlap at every
-- level.  This is a Π-type (the function-space setoid), not an equality.
overlaps : CReal → CReal → Nat → Bool
overlaps x y n = ile (lo x n) (hi y n) && ile (lo y n) (hi x n)

Same : CReal → CReal → Type
Same x y = (n : Nat) → overlaps x y n ≡ True

pos≠negsuc : {n m : Nat} → pos n ≡ negsuc m → ⊥
pos≠negsuc e = true≠false (cong (λ { (pos _) → True ; (negsuc _) → False }) e)

-- The two names of zero are intensionally distinct ...
zeroR≠zeroR' : zeroR ≡ zeroR' → ⊥
zeroR≠zeroR' e = pos≠negsuc (cong (λ x → lo x zero) e)

-- ... and denote the same real number: `Same` is strictly coarser than `≡`.
zeroR≈zeroR' : Same zeroR zeroR'
zeroR≈zeroR' n = refl

¬Same-one-zero : Same oneR zeroR → ⊥
¬Same-one-zero s = true≠false (sym (s zero))

-- For a commutative multiplication, two left zeros are equal.
@0 twoZerosEqual : {c : Type} (_∙_ : c → c → c) → @0 (∀ x y → x ∙ y ≡ y ∙ x) →
  (z z' : c) → @0 (∀ x → z ∙ x ≡ z) → @0 (∀ x → z' ∙ x ≡ z') → z ≡ z'
twoZerosEqual _∙_ comm z z' hl hl' = trans (sym (hl z')) (trans (comm z z') (hl' z))

-- Hence no commutative multiplication on names has both names of zero as exact
-- zeros: the field law `x ⊙ y ≡ x` for `x = zero` cannot hold for every name of zero.
@0 noTwoZeroNames : (_∙_ : CReal → CReal → CReal) → @0 (∀ x y → x ∙ y ≡ y ∙ x) →
  @0 (∀ x → zeroR ∙ x ≡ zeroR) → @0 (∀ x → zeroR' ∙ x ≡ zeroR') → ⊥
noTwoZeroNames _∙_ comm hl hl' =
  zeroR≠zeroR' (twoZerosEqual _∙_ comm zeroR zeroR' hl hl')

-- The obstruction for inverses.  The ordered field below states
-- `inv-cancel : ∀ x → (x ≡ zeroF → ⊥) → inv x ⊙ x ≡ oneF`.  On names this is
-- unsatisfiable: apply it to zeroR' (which is ≢ zeroR), use commutativity, and the
-- fact that a multiplication that is correct at zero returns a name of zero.
@0 noIntensionalInverse : (_∙_ : CReal → CReal → CReal) (inv : CReal → CReal) →
  @0 (∀ x y → x ∙ y ≡ y ∙ x) →
  @0 (∀ x y → Same x zeroR → Same (x ∙ y) zeroR) →
  ¬ (∀ x → (x ≡ zeroR → ⊥) → inv x ∙ x ≡ oneR)
noIntensionalInverse _∙_ inv comm correct cancel =
  ¬Same-one-zero (subst (λ z → Same z zeroR) (cancel zeroR' (λ e → zeroR≠zeroR' (sym e))) sameProd)
  where
  sameProd : Same (inv zeroR' ∙ zeroR') zeroR
  sameProd = subst (λ z → Same z zeroR) (comm zeroR' (inv zeroR'))
              (correct zeroR' (inv zeroR') zeroR≈zeroR')

-- A name whose "is zero" predicate encodes an arbitrary Boolean sequence: the real
-- number Σₖ α k · 2⁻ᵏ⁺¹, given by its truncations.
partial : (Nat → Bool) → Nat → Nat
partial α zero    = zero
partial α (suc n) = addNat (mulNat 2 (partial α n)) (if α n then 1 else 0)

nameOf-name : (α : Nat → Bool) →
  IsName (record { lo = λ n → pos (partial α n) ; hi = λ n → pos (suc (partial α n)) })
nameOf-name α = le , (λ n → nestedL n , nestedR n) , small
  where
  twoP : Nat → Nat
  twoP n = mulNat 2 (partial α n)

  le : (n : Nat) → ile (pos (partial α n)) (pos (suc (partial α n))) ≡ True
  le n = ile-suc (partial α n)

  -- 2 * (k + 1) = (k + 1) + (k + 1) reduces to suc (suc (2 * k))
  two-suc : (k : Nat) → mulNat 2 (suc k) ≡ suc (suc (mulNat 2 k))
  two-suc k = mulNat-suc 2 k

  nestedL : (n : Nat) → ile (pos 2 * pos (partial α n)) (pos (partial α (suc n))) ≡ True
  nestedL n = caseBool (α n) left right
    where
    left : α n ≡ True → ile (pos 2 * pos (partial α n)) (pos (partial α (suc n))) ≡ True
    left t = subst (λ k → ile (pos (twoP n)) (pos k) ≡ True)
               (sym (trans (cong (λ b → addNat (twoP n) b) (ifTrueEqThen (α n) {1} {0} t)) (add1 (twoP n))))
               (ile-suc (twoP n))

    right : α n ≡ False → ile (pos 2 * pos (partial α n)) (pos (partial α (suc n))) ≡ True
    right f = subst (λ k → ile (pos (twoP n)) (pos k) ≡ True)
                (sym (trans (cong (λ b → addNat (twoP n) b) (ifFalseEqElse (α n) {1} {0} f)) (addNat-idʳ (twoP n))))
                (ile-refl (pos (twoP n)))

  nestedR : (n : Nat) → ile (pos (suc (partial α (suc n)))) (pos 2 * pos (suc (partial α n))) ≡ True
  nestedR n = caseBool (α n) left right
    where
    target : Nat
    target = mulNat 2 (suc (partial α n))

    -- target is suc (suc (2 * partial α n))
    atTarget : ile (pos (suc (suc (twoP n)))) (pos target) ≡ True
    atTarget = subst (λ w → ile (pos (suc (suc (twoP n)))) (pos w) ≡ True) (sym (two-suc (partial α n)))
                 (ile-refl (pos (suc (suc (twoP n)))))

    left : α n ≡ True → ile (pos (suc (partial α (suc n)))) (pos 2 * pos (suc (partial α n))) ≡ True
    left t = subst (λ k → ile (pos k) (pos target) ≡ True)
               (sym (cong suc (trans (cong (λ b → addNat (twoP n) b) (ifTrueEqThen (α n) {1} {0} t)) (add1 (twoP n)))))
               atTarget

    right : α n ≡ False → ile (pos (suc (partial α (suc n)))) (pos 2 * pos (suc (partial α n))) ≡ True
    right f = subst (λ k → ile (pos k) (pos target) ≡ True)
                (sym (cong suc (trans (cong (λ b → addNat (twoP n) b) (ifFalseEqElse (α n) {1} {0} f)) (addNat-idʳ (twoP n)))))
                (subst (λ w → ile (pos (suc (twoP n))) (pos w) ≡ True) (sym (two-suc (partial α n)))
                  (ile-suc (twoP n)))

  small : (n : Nat) → ile (pos (suc (partial α n))) (pos (partial α n) + pos 1) ≡ True
  small n = subst (λ z → ile (pos (suc (partial α n))) z ≡ True)
              (sym (pos-add1 (partial α n))) (ile-refl (pos (suc (partial α n))))

nameOf : (Nat → Bool) → CReal
nameOf α = real (λ n → pos (partial α n)) (λ n → pos (suc (partial α n))) (nameOf-name α)

contains-nameOf : (α : Nat → Bool) (n : Nat) → contains0 (nameOf α) n ≡ ile (pos (partial α n)) (pos 0)
contains-nameOf α n = andTrue (ile (pos (partial α n)) (pos 0))

ile-zero : (k : Nat) → ile (pos k) (pos 0) ≡ True → k ≡ zero
ile-zero zero    h = refl
ile-zero (suc k) h = magic (true≠false (sym h))

contains→partial-zero : (α : Nat → Bool) (n : Nat) → contains0 (nameOf α) n ≡ True → partial α n ≡ zero
contains→partial-zero α n h =
  ile-zero (partial α n) (&&-leftTrue (ile (pos (partial α n)) (pos 0)) True h)

partial-zero→contains : (α : Nat → Bool) (n : Nat) → partial α n ≡ zero → contains0 (nameOf α) n ≡ True
partial-zero→contains α n e =
  trans (contains-nameOf α n) (cong (λ k → ile (pos k) (pos 0)) e)

satFalse→partial-zero : (α : Nat → Bool) (n : Nat) → sat α n ≡ False → partial α n ≡ zero
satFalse→partial-zero α zero    h = refl
satFalse→partial-zero α (suc n) h with allFalse (α n) (sat α n) h
... | (fα , fsat) =
  trans (cong (λ k → addNat (mulNat 2 (partial α n)) k) (ifFalseEqElse (α n) {1} {0} fα))
    (trans (cong (λ k → addNat (mulNat 2 k) zero) (satFalse→partial-zero α n fsat)) refl)

mul2-zero : (k : Nat) → mulNat 2 k ≡ zero → k ≡ zero
mul2-zero zero    h = refl
mul2-zero (suc k) ()

satTrue→partial≢ : (α : Nat → Bool) (n : Nat) → sat α n ≡ True → ¬ (partial α n ≡ zero)
satTrue→partial≢ α zero    h = magic (true≠false (sym h))
satTrue→partial≢ α (suc n) h = caseBool (α n) left right
  where
  -- with α n ≡ True: partial α (suc n) = 2 * partial α n + 1 is a successor
  left : α n ≡ True → ¬ (partial α (suc n) ≡ zero)
  left t e =
    zero≠suc (sym (trans (sym (trans (cong (λ k → addNat (mulNat 2 (partial α n)) k) (ifTrueEqThen (α n) {1} {0} t))
                                      (add1 (mulNat 2 (partial α n)))))
                          e))

  -- with α n ≡ False: sat α n holds, so partial α n ≠ 0 by induction, and
  -- partial α (suc n) = 2 * partial α n
  right : α n ≡ False → ¬ (partial α (suc n) ≡ zero)
  right f e = satTrue→partial≢ α n (orFalse h f)
    (mul2-zero (partial α n)
      (trans (sym (trans (cong (λ k → addNat (mulNat 2 (partial α n)) k) (ifFalseEqElse (α n) {1} {0} f))
                          (addNat-idʳ (mulNat 2 (partial α n)))))
               e))

false→notTrue : {b : Bool} → b ≡ False → not b ≡ True
false→notTrue {False} refl = refl
false→notTrue {True}  ()

notEqFalse : {b : Bool} → ¬ (b ≡ False) → b ≡ True
notEqFalse {True}  h = refl
notEqFalse {False} h = magic (h refl)

-- The name of α is a name of zero exactly when α has no witness (up to the
-- double negation that the forward direction must keep).
¬isZero-nameOf : (α : Nat → Bool) → ¬¬ Ex α → ¬ isZeroName (nameOf α)
¬isZero-nameOf α h z = h notEx
  where
  notEx : ¬ Ex α
  notEx (k , hk) = satTrue→partial≢ α (suc k) (sat-true α k hk)
                     (contains→partial-zero α (suc k) (z (suc k)))

apart-nameOf→Ex : (α : Nat → Bool) → Apart0 (nameOf α) → Ex α
apart-nameOf→Ex α (n , hn) = sat-ex α n (notEqFalse notFalseSat)
  where
  notFalseSat : ¬ (sat α n ≡ False)
  notFalseSat fls =
    true≠false (trans (sym (partial-zero→contains α n (satFalse→partial-zero α n fls)))
                      (notTrue {b = contains0 (nameOf α) n} hn))

-- Markov's principle is exactly what turns "not a name of zero" into "apart from
-- zero" on names: both directions are proved, the second with the name of α.
mp→apart0 : MP → (x : CReal) → ¬ isZeroName x → Apart0 x
mp→apart0 mp x h with mp (λ n → not (contains0 x n)) (λ k → h (λ n → notEqFalse (λ t → k (n , false→notTrue t))))
... | (n , hn) = n , hn

apart0→mp : ((x : CReal) → ¬ isZeroName x → Apart0 x) → MP
apart0→mp f P h = apart-nameOf→Ex P (f (nameOf P) (¬isZero-nameOf P h))

------------------------------------------------------------------------
-- 5b. The names, generated coinductively on Haskell.Prim.Thunk

-- TypeTopology's dyadic reals are streams of dyadic approximations.  Here a name is
-- generated by a coinductive stream of intervals whose tail sits in a Thunk (the
-- sized coinductive record of the Agda2HS library); nothing below needs two such
-- streams to be equal.
Ivl : Type
Ivl = Integer × Integer

record IvlStream (@0 i : Size) : Type where
  coinductive
  field
    ivl : Ivl
    up  : Thunk (λ j → IvlStream j) i
open IvlStream public

-- The same interval at every level.
repeatI : Ivl → {@0 i : Size} → IvlStream i
repeatI v .ivl = v
repeatI v .up .force = repeatI v

-- The n-th interval of a stream.
level : IvlStream ∞ → Nat → Ivl
level s zero    = s .ivl
level s (suc n) = level (s .up .force) n

level-repeat : (v : Ivl) (n : Nat) → level (repeatI v) n ≡ v
level-repeat v zero    = refl
level-repeat v (suc n) = level-repeat v n

-- The name (section 5) of a stream.
nameOfS : IvlStream ∞ → CReal
nameOfS s = record { lo = λ n → fst (level s n) ; hi = λ n → snd (level s n) }

zeroS : IvlStream ∞
zeroS = repeatI (pos 0 , pos 0)

zeroS' : IvlStream ∞
zeroS' = repeatI (negsuc 0 , pos 0)

-- The two coinductively generated names of zero are distinct terms ...
zeroS≠zeroS' : nameOfS zeroS ≡ nameOfS zeroS' → ⊥
zeroS≠zeroS' e = pos≠negsuc (cong (λ r → lo r zero) e)

-- ... and denote the same number.
zeroS≈zeroS' : Same (nameOfS zeroS) (nameOfS zeroS')
zeroS≈zeroS' n =
  trans (cong₂ (λ p q → ile (fst p) (snd q) && ile (fst q) (snd p))
              (level-repeat (pos 0 , pos 0) n) (level-repeat (negsuc 0 , pos 0) n))
        refl

------------------------------------------------------------------------
-- 6. Econlib (Daniel Lyng): intuitionistic ports over an ordered field
--
-- Section order: the ordered-field record and its laws; the shared list-sum
-- lemmas (FieldSumOver); the cooperative-game carrier (TUGame); then the
-- ports in dependency order: Markov stationary, Bondareva-Shapley,
-- First Welfare Theorem, Sraffa (Vellupillai), precautionary saving.

------------------------------------------------------------------------
-- A constructive linearly ordered field, as a record.  The Econlib files live over ℝ
-- (noncomputable, with Mathlib's ring/linarith/norm_num); Agda2HS's `Rational` comes
-- without algebraic laws, so the ports run over an arbitrary ordered field and the
-- Lean `ring` / `linarith` steps become proofs from these laws.


record OrderedField (c : Set) : Type₁ where
  no-eta-equality
  infixl 6 _⊕_ _⊖_
  infixl 7 _⊙_
  infix  4 _≤F_
  field
    zeroF oneF half : c
    inv : c → c
    _⊕_ _⊖_ _⊙_ : c → c → c
    @0 _≤F_ : c → c → Type

    @0 ⊕-assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
    @0 ⊕-comm  : ∀ x y → x ⊕ y ≡ y ⊕ x
    @0 ⊕-0     : ∀ x → x ⊕ zeroF ≡ x
    @0 ⊖-self  : ∀ x → x ⊖ x ≡ zeroF
    @0 ⊖-def   : ∀ x y → x ⊖ y ≡ x ⊕ (zeroF ⊖ y)
    @0 ⊖-neg-distr : ∀ x y → zeroF ⊖ (x ⊕ y) ≡ (zeroF ⊖ x) ⊕ (zeroF ⊖ y)
    @0 ⊙-neg-distr : ∀ x y → x ⊙ (zeroF ⊖ y) ≡ zeroF ⊖ (x ⊙ y)
    @0 ⊙-assoc : ∀ x y z → (x ⊙ y) ⊙ z ≡ x ⊙ (y ⊙ z)
    @0 ⊙-comm  : ∀ x y → x ⊙ y ≡ y ⊙ x
    @0 ⊙-1     : ∀ x → oneF ⊙ x ≡ x
    @0 ⊙-0     : ∀ x → zeroF ⊙ x ≡ zeroF
    @0 ⊙-distr : ∀ x y z → x ⊙ (y ⊕ z) ≡ (x ⊙ y) ⊕ (x ⊙ z)

    @0 ≤F-refl    : ∀ x → x ≤F x
    @0 ≤F-trans   : ∀ x y z → x ≤F y → y ≤F z → x ≤F z
    @0 ≤F-antisym : ∀ x y → x ≤F y → y ≤F x → x ≡ y
    @0 ≤F-⊕-mono  : ∀ x y z → x ≤F y → (x ⊕ z) ≤F (y ⊕ z)
    @0 ≤F-⊙-mono  : ∀ x y z → zeroF ≤F z → x ≤F y → (x ⊙ z) ≤F (y ⊙ z)
    @0 ≤F-not     : ∀ x y → ¬ (x ≤F y) → y ≤F x
    @0 ≤F-stable  : ∀ x y → ¬¬ (x ≤F y) → x ≤F y
    @0 0≤1       : zeroF ≤F oneF
    @0 0<1       : ¬ (oneF ≤F zeroF)
    @0 0≤half    : zeroF ≤F half
    @0 half-half : half ⊕ half ≡ oneF
    @0 inv-cancel : ∀ x → (x ≡ zeroF → ⊥) → inv x ⊙ x ≡ oneF
{-# COMPILE AGDA2HS OrderedField #-}

-- The projections are exported under aliases: agda2hs requires the record module to
-- be opened publicly before it emits selectors, while the unaliased names must stay
-- free for `open OrderedField ord` inside the port modules below (opening the same
-- record twice under the same names is ambiguous for Agda).
open OrderedField public
  renaming ( zeroF to zeroF-proj; oneF to oneF-proj; half to half-proj; inv to inv-proj; _⊕_ to _⊕_-proj; _⊖_ to _⊖_-proj; _⊙_ to _⊙_-proj; _≤F_ to _≤F_-proj; ⊕-assoc to ⊕-assoc-proj; ⊕-comm to ⊕-comm-proj; ⊕-0 to ⊕-0-proj; ⊖-self to ⊖-self-proj; ⊖-def to ⊖-def-proj; ⊖-neg-distr to ⊖-neg-distr-proj; ⊙-neg-distr to ⊙-neg-distr-proj; ⊙-assoc to ⊙-assoc-proj; ⊙-comm to ⊙-comm-proj; ⊙-1 to ⊙-1-proj; ⊙-0 to ⊙-0-proj; ⊙-distr to ⊙-distr-proj; ≤F-refl to ≤F-refl-proj; ≤F-trans to ≤F-trans-proj; ≤F-antisym to ≤F-antisym-proj; ≤F-⊕-mono to ≤F-⊕-mono-proj; ≤F-⊙-mono to ≤F-⊙-mono-proj; ≤F-not to ≤F-not-proj; ≤F-stable to ≤F-stable-proj; 0≤1 to 0≤1-proj; 0<1 to 0<1-proj; 0≤half to 0≤half-proj; half-half to half-half-proj; inv-cancel to inv-cancel-proj )


-- Consequences of the ordered-field laws that the Econlib ports use.  This is a
-- separate module so that `open OrderedField F` is unambiguous here: the record
-- name is imported without the publicly opened projections.

module OrderedFieldLaws (c : Set) (F : OrderedField c) where
  open OrderedField F

  infix 4 _<F_

  @0 _<F_ : c → c → Type
  x <F y = (x ≤F y) × ¬ (x ≡ y)

  @0 ≤⊕MonoL : ∀ x y z → x ≤F y → (z ⊕ x) ≤F (z ⊕ y)
  @0 ≤⊕MonoL x y z p = subst₂ _≤F_ (sym (⊕-comm z x)) (sym (⊕-comm z y)) (≤F-⊕-mono x y z p)

  -- In a stable linear order, "not less" is "at least".
  @0 notLt≤ : ∀ x y → ¬ (y <F x) → x ≤F y
  @0 notLt≤ x y h = ≤F-stable x y goal
    where
    goal : ¬¬ (x ≤F y)
    goal n = h (≤F-not x y n , λ e → n (subst (λ w → x ≤F w) (sym e) (≤F-refl x)))

  @0 lt¬≤ : ∀ {x y} → x <F y → ¬ (y ≤F x)
  @0 lt¬≤ {x} {y} (p , ne) q = ne (≤F-antisym x y p q)

  @0 ≤refl' : ∀ x → x ≤F x
  @0 ≤refl' = ≤F-refl

  -- (a ⊕ b) ⊕ (c ⊕ d) = (a ⊕ c) ⊕ (b ⊕ d), from associativity and commutativity.
  @0 ⊕-swap : ∀ x y z w → (x ⊕ y) ⊕ (z ⊕ w) ≡ (x ⊕ z) ⊕ (y ⊕ w)
  ⊕-swap x y z w =
    begin
      (x ⊕ y) ⊕ (z ⊕ w)
    ≡⟨ ⊕-assoc x y (z ⊕ w) ⟩
      x ⊕ (y ⊕ (z ⊕ w))
    ≡⟨ cong (x ⊕_) (sym (⊕-assoc y z w)) ⟩
      x ⊕ ((y ⊕ z) ⊕ w)
    ≡⟨ cong (λ k → x ⊕ (k ⊕ w)) (⊕-comm y z) ⟩
      x ⊕ ((z ⊕ y) ⊕ w)
    ≡⟨ cong (x ⊕_) (⊕-assoc z y w) ⟩
      x ⊕ (z ⊕ (y ⊕ w))
    ≡⟨ sym (⊕-assoc x z (y ⊕ w)) ⟩
      (x ⊕ z) ⊕ (y ⊕ w)
    ∎

  -- Right-handed variants of the record's left-handed laws.
  @0 ⊙-distrʳ : ∀ x y z → (x ⊕ y) ⊙ z ≡ (x ⊙ z) ⊕ (y ⊙ z)
  ⊙-distrʳ x y z =
    trans (⊙-comm (x ⊕ y) z)
      (trans (⊙-distr z x y) (cong₂ _⊕_ (⊙-comm z x) (⊙-comm z y)))

  @0 ⊙-0ʳ : ∀ x → x ⊙ zeroF ≡ zeroF
  ⊙-0ʳ x = trans (⊙-comm x zeroF) (⊙-0 x)

  @0 ⊙-1ʳ : ∀ x → x ⊙ oneF ≡ x
  ⊙-1ʳ x = trans (⊙-comm x oneF) (⊙-1 x)

  -- left multiplication is monotone (the record's law is right multiplication)
  @0 ⊙-monoˡ : (a u v : c) → zeroF ≤F a → u ≤F v → (a ⊙ u) ≤F (a ⊙ v)
  ⊙-monoˡ a u v ha huv =
    subst₂ _≤F_ (⊙-comm u a) (⊙-comm v a) (≤F-⊙-mono u v a ha huv)

  -- The additive inverse (via the record's subtraction), and additive
  -- cancellation -- the faithfulness argument of the first welfare theorem.
  @0 neg : (x : c) → c
  neg x = zeroF ⊖ x

  @0 neg-cancel : (x : c) → x ⊕ neg x ≡ zeroF
  neg-cancel x = trans (sym (⊖-def x x)) (⊖-self x)

  @0 addCancelR : (x y k : c) → x ⊕ k ≡ y ⊕ k → x ≡ y
  addCancelR x y k e =
    begin
      x
    ≡⟨ sym (⊕-0 x) ⟩
      x ⊕ zeroF
    ≡⟨ cong (λ q → x ⊕ q) (sym (neg-cancel k)) ⟩
      x ⊕ (k ⊕ neg k)
    ≡⟨ sym (⊕-assoc x k (neg k)) ⟩
      (x ⊕ k) ⊕ neg k
    ≡⟨ cong (λ q → q ⊕ neg k) e ⟩
      (y ⊕ k) ⊕ neg k
    ≡⟨ ⊕-assoc y k (neg k) ⟩
      y ⊕ (k ⊕ neg k)
    ≡⟨ cong (λ q → y ⊕ q) (neg-cancel k) ⟩
      y ⊕ zeroF
    ≡⟨ ⊕-0 y ⟩
      y
    ∎

  @0 addCancelL : (x y k : c) → k ⊕ x ≡ k ⊕ y → x ≡ y
  addCancelL x y k e =
    addCancelR x y k (trans (trans (sym (⊕-comm k x)) e) (⊕-comm k y))

  ------------------------------------------------------------------

-- The obstruction of section 5, specialised to the ordered-field record: no
-- `OrderedField CReal` with the two names of zero in place can satisfy its laws.
-- The hypothesis `correct` is what "multiplication is right on real numbers"
-- means on names: a product with a factor naming zero is a name of zero.
@0 noOrderedFieldOnNames : (F : OrderedField CReal) → @0 (OrderedField.zeroF F ≡ zeroR) →
  @0 (OrderedField.oneF F ≡ oneR) →
  @0 (∀ x y → Same x zeroR → Same (OrderedField._⊙_ F x y) zeroR) → ⊥
noOrderedFieldOnNames F z0 o1 correct =
  noIntensionalInverse (OrderedField._⊙_ F) (OrderedField.inv F) (OrderedField.⊙-comm F) correct cancel'
  where
  open OrderedField F

  cancel' : ∀ x → (x ≡ zeroR → ⊥) → inv x ⊙ x ≡ oneR
  cancel' = subst (λ z → ∀ x → (x ≡ z → ⊥) → inv x ⊙ x ≡ oneR) z0
            (subst (λ o → ∀ x → (x ≡ zeroF → ⊥) → inv x ⊙ x ≡ o) o1 inv-cancel)

-- What a constructive inverse on names has to look like instead: a delay
-- computation (section 1) that halts on every name apart from zero.  It is a
-- specification, not an instance: constructing one needs multiplication on names.
record InverseOnNames (_∙_ : CReal → CReal → CReal) : Type where
  field
    invD : CReal → Delay CReal ∞
    @0 invD-halts : ∀ x → Apart0 x → Σₙ CReal (λ y → HasResult y (invD x))
    @0 invD-cancels : ∀ x y → Apart0 x → HasResult y (invD x) → Same (y ∙ x) oneR

-- Intuitionistic Agda2HS port of EconlibExamples/Equilibrium/MarkovStationary.lean
-- (Daniel Lyng, Econlib): the stationary functional of an i.i.d.-uniform two-state
-- kernel.  The Lean file's only non-bookkeeping field is `invariant` (`by ring`);
-- here all fields are proved over an arbitrary ordered field.



-- List sums over an ordered field, shared by the Bondareva-Shapley and
-- Welfare ports.  The library's own `sum` (a Foldable fold) never unfolds
-- definitionally for an abstract carrier, so the proofs need this
-- structurally-transparent variant; it is NOT a duplicate of anything
-- the Agda2HS library can provide.
module FieldSumOver (c : Set) (ord : OrderedField c) where
  open OrderedField ord
  open OrderedFieldLaws c ord

  sumB : List c → c
  sumB []       = zeroF
  sumB (x ∷ xs) = x ⊕ sumB xs
  {-# COMPILE AGDA2HS sumB #-}

  @0 zL : (k : c) → zeroF ⊕ k ≡ k
  zL k = trans (⊕-comm zeroF k) (⊕-0 k)

  @0 sumB-map-append : {A : Set} (f : A → c) (l r : List A) →
    sumB (map f (l ++ r)) ≡ sumB (map f l) ⊕ sumB (map f r)
  sumB-map-append f []       r = sym (zL _)
  sumB-map-append f (S ∷ Ss) r =
    trans (cong (λ k → f S ⊕ k) (sumB-map-append f Ss r))
      (sym (⊕-assoc (f S) (sumB (map f Ss)) (sumB (map f r))))

  @0 sumB-map-map : {A : Set} (f : List A → c) (p : A) (l : List (List A)) →
    sumB (map f (map (p ∷_) l)) ≡ sumB (map (λ S → f (p ∷ S)) l)
  sumB-map-map f p []       = refl
  sumB-map-map f p (S ∷ Ss) = cong (λ k → f (p ∷ S) ⊕ k) (sumB-map-map f p Ss)

  @0 sumB-cong : {A : Set} (u v : A → c) (l : List A) →
    ((s : A) → u s ≡ v s) → sumB (map u l) ≡ sumB (map v l)
  sumB-cong u v []       h = refl
  sumB-cong u v (S ∷ Ss) h = cong₂ _⊕_ (h S) (sumB-cong u v Ss h)

  @0 sumB-⊕ : {A : Set} (u v : A → c) (l : List A) →
    sumB (map (λ S → u S ⊕ v S) l) ≡ sumB (map u l) ⊕ sumB (map v l)
  sumB-⊕ u v []       = sym (⊕-0 _)
  sumB-⊕ u v (S ∷ Ss) =
    trans (cong (λ k → (u S ⊕ v S) ⊕ k) (sumB-⊕ u v Ss))
          (⊕-swap (u S) (v S) (sumB (map u Ss)) (sumB (map v Ss)))

  @0 sumB-⊙ʳ : {A : Set} (u : A → c) (k : c) (l : List A) →
    sumB (map (λ S → u S ⊙ k) l) ≡ sumB (map u l) ⊙ k
  sumB-⊙ʳ u k []       = sym (⊙-0 k)
  sumB-⊙ʳ u k (S ∷ Ss) =
    trans (cong (λ q → (u S ⊙ k) ⊕ q) (sumB-⊙ʳ u k Ss))
      (sym (⊙-distrʳ (u S) (sumB (map u Ss)) k))

  @0 sumB-⊙ˡ : {A : Set} (k : c) (u : A → c) (l : List A) →
    sumB (map (λ S → k ⊙ u S) l) ≡ k ⊙ sumB (map u l)
  sumB-⊙ˡ k u l =
    trans (sumB-cong (λ S → k ⊙ u S) (λ S → u S ⊙ k) l (λ S → ⊙-comm k (u S)))
      (trans (sumB-⊙ʳ u k l) (⊙-comm (sumB (map u l)) k))

  @0 sumB-const-zero : {A : Set} (l : List A) → sumB (map (λ _ → zeroF) l) ≡ zeroF
  sumB-const-zero []       = refl
  sumB-const-zero (S ∷ Ss) = trans (cong (λ k → zeroF ⊕ k) (sumB-const-zero Ss)) (zL zeroF)

  -- Fubini for lists: a double sum over two lists can be summed in either
  -- order (the exchange-economy cost bookkeeping depends on this).
  @0 sumB-swap : {A B : Set} (f : A → B → c) (l : List A) (m : List B) →
    sumB (map (λ a → sumB (map (f a) m)) l) ≡
    sumB (map (λ b → sumB (map (λ a → f a b) l)) m)
  sumB-swap f l []       = sumB-const-zero l
  sumB-swap f l (b ∷ bs) =
    trans (sumB-⊕ (λ a → f a b) (λ a → sumB (map (f a) bs)) l)
          (cong (λ k → sumB (map (λ a → f a b) l) ⊕ k) (sumB-swap f l bs))

  @0 sumB-le : {A : Set} (u v : A → c) (l : List A) →
    ((s : A) → u s ≤F v s) → sumB (map u l) ≤F sumB (map v l)
  sumB-le u v []       h = ≤F-refl _
  sumB-le u v (S ∷ Ss) h =
    ≤F-trans (u S ⊕ sumB (map u Ss)) (v S ⊕ sumB (map u Ss)) (v S ⊕ sumB (map v Ss))
      (≤F-⊕-mono (u S) (v S) (sumB (map u Ss)) (h S))
      (≤⊕MonoL (sumB (map u Ss)) (sumB (map v Ss)) (v S) (sumB-le u v Ss h))


-- A TU game on coalitions given as lists of players (Lean: TUGameOn
-- Player): the shared cooperative-game carrier of the ports below.
record TUGame (player : Set) (carrier : Set) : Type where
  no-eta-equality
  field
    value : List player → carrier
open TUGame public
{-# COMPILE AGDA2HS TUGame #-}


module MarkovOver (carrier : Set) (ord : OrderedField carrier) where
  open OrderedField ord

  open OrderedFieldLaws carrier ord


  one : carrier
  one = oneF

  -- One-step expectation of the kernel `shock z = uniform`, `next z e = e`.
  kernelExpect : (Bool → carrier) → Bool → carrier
  kernelExpect f _ = half ⊙ f False ⊕ half ⊙ f True
  {-# COMPILE AGDA2HS kernelExpect #-}

  -- The uniform average `π f = f false / 2 + f true / 2` (Lean: stationaryπ),
  -- as an executable function; the record below records its properties.
  uniformAverage : (Bool → carrier) → carrier
  uniformAverage f = f False ⊙ half ⊕ f True ⊙ half
  {-# COMPILE AGDA2HS uniformAverage #-}

  -- A unital, positive, linear, kernel-invariant aggregator (Lean: StationaryFunctional).
  -- Not compiled: its law fields are statements about the abstract field.
  record StationaryFunctional : Type where
    field
      aggregate : (Bool → carrier) → carrier
      @0 positive      : ∀ f → (∀ b → zeroF ≤F f b) → zeroF ≤F aggregate f
      @0 aggregate-add  : ∀ f g → aggregate (λ b → f b ⊕ g b) ≡ aggregate f ⊕ aggregate g
      @0 aggregate-smul : ∀ c f → aggregate (λ b → c ⊙ f b) ≡ c ⊙ aggregate f
      @0 aggregate-one  : aggregate (λ _ → one) ≡ one
      @0 invariant      : ∀ f → aggregate (kernelExpect f) ≡ aggregate f

  -- The uniform average `π f = f false / 2 + f true / 2` (Lean: stationaryπ).
  stationaryπ : StationaryFunctional
  stationaryπ .StationaryFunctional.aggregate f = uniformAverage f
  stationaryπ .StationaryFunctional.positive f h = goal
    where
    h0 : zeroF ⊙ half ≤F f False ⊙ half
    h0 = ≤F-⊙-mono zeroF (f False) half 0≤half (h False)
    h1 : zeroF ⊙ half ≤F f True ⊙ half
    h1 = ≤F-⊙-mono zeroF (f True) half 0≤half (h True)
    step : zeroF ⊙ half ⊕ zeroF ⊙ half ≤F f False ⊙ half ⊕ f True ⊙ half
    step = ≤F-trans _ _ _ (≤F-⊕-mono _ _ _ h0) (≤⊕MonoL _ _ _ h1)
    goal : zeroF ≤F f False ⊙ half ⊕ f True ⊙ half
    goal = subst (λ v → v ≤F f False ⊙ half ⊕ f True ⊙ half) (sym (eq)) step
      where
      eq : zeroF ≡ zeroF ⊙ half ⊕ zeroF ⊙ half
      eq = sym (trans (cong (λ k → k ⊕ k) (⊙-0 half)) (⊕-0 zeroF))
  stationaryπ .StationaryFunctional.aggregate-add f g =
    begin
      (f False ⊕ g False) ⊙ half ⊕ (f True ⊕ g True) ⊙ half
    ≡⟨ cong₂ (λ a b → a ⊕ b) (⊙-distrʳ (f False) (g False) half) (⊙-distrʳ (f True) (g True) half) ⟩
      (f False ⊙ half ⊕ g False ⊙ half) ⊕ (f True ⊙ half ⊕ g True ⊙ half)
    ≡⟨ ⊕-swap (f False ⊙ half) (g False ⊙ half) (f True ⊙ half) (g True ⊙ half) ⟩
      (f False ⊙ half ⊕ f True ⊙ half) ⊕ (g False ⊙ half ⊕ g True ⊙ half)
    ∎
  stationaryπ .StationaryFunctional.aggregate-smul c f =
    begin
      (c ⊙ f False) ⊙ half ⊕ (c ⊙ f True) ⊙ half
    ≡⟨ cong₂ (λ a b → a ⊕ b) (⊙-assoc c (f False) half) (⊙-assoc c (f True) half) ⟩
      c ⊙ (f False ⊙ half) ⊕ c ⊙ (f True ⊙ half)
    ≡⟨ sym (⊙-distr c (f False ⊙ half) (f True ⊙ half)) ⟩
      c ⊙ (f False ⊙ half ⊕ f True ⊙ half)
    ∎
  stationaryπ .StationaryFunctional.aggregate-one =
    begin
      one ⊙ half ⊕ one ⊙ half
    ≡⟨ cong₂ (λ a b → a ⊕ b) (⊙-1 half) (⊙-1 half) ⟩
      half ⊕ half
    ≡⟨ half-half ⟩
      one
    ∎
  stationaryπ .StationaryFunctional.invariant f = goal
    where
    x : carrier
    x = half ⊙ f False ⊕ half ⊙ f True
    xx : x ≡ f False ⊙ half ⊕ f True ⊙ half
    xx = cong₂ (λ a b → a ⊕ b) (⊙-comm half (f False)) (⊙-comm half (f True))
    goal : x ⊙ half ⊕ x ⊙ half ≡ f False ⊙ half ⊕ f True ⊙ half
    goal =
      begin
        x ⊙ half ⊕ x ⊙ half
      ≡⟨ sym (⊙-distr x half half) ⟩
        x ⊙ (half ⊕ half)
      ≡⟨ cong (x ⊙_) half-half ⟩
        x ⊙ one
      ≡⟨ ⊙-1ʳ x ⟩
        x
      ≡⟨ xx ⟩
        f False ⊙ half ⊕ f True ⊙ half
      ∎


module BondarevaShapleyOver (player : Set) (carrier : Set) (ord : OrderedField carrier) where
  open OrderedField ord
  open OrderedFieldLaws carrier ord
  open FieldSumOver carrier ord public

  -- All coalitions of a player list (the powerset, as a list of sublists).
  -- With `NoDup players` (below) the sublists are pairwise distinct, as Finset
  -- coalitions are in Lean.
  coalitions : List player → List (List player)
  coalitions players = foldr (λ x acc → map (x ∷_) acc ++ acc) ([] ∷ []) players
  {-# COMPILE AGDA2HS coalitions #-}


  -- Lean Core.lean: `coalitionPayoff` (the sum of the payoff vector over a
  -- coalition); the grand coalition is the whole player list.
  payoffSum : (x : player → carrier) → List player → carrier
  payoffSum x s = sumB (map x s)
  {-# COMPILE AGDA2HS payoffSum #-}

  -- Measure games are ADDITIVE: a game whose value is a payoff sum over
  -- the coalition splits over coalition union (this is `sumB-map-append`
  -- at the game level).  Additivity is stronger than superadditivity,
  -- so every measure game is superadditive; and at a Sraffa price
  -- system `sraffaCostBound` bounds every coalition's worth by such a
  -- measure (the endowment value at the prices).
  @0 payoffSum-append : (x : player → carrier) (s t : List player) →
    payoffSum x (s ++ t) ≡ payoffSum x s ⊕ payoffSum x t
  payoffSum-append x s t = sumB-map-append x s t

  -- Structural membership for the balance bookkeeping: definitionally
  -- transparent on cons (the library's `elem` is a fold, which never unfolds
  -- for an abstract Eq).
  memL : ⦃ _ : Eq player ⦄ → player → List player → Bool
  memL x []       = False
  memL x (y ∷ ys) = (x == y) || memL x ys

  data NoDup ⦃ iEqNd : Eq player ⦄ : List player → Type where
    ndNil  : NoDup []
    ndCons : (x : player) (xs : List player) → memL x xs ≡ False → NoDup xs → NoDup (x ∷ xs)

  -- The sum of the weights of the coalitions containing i (Lean: the sum over
  -- `Finset.univ.powerset.filter (i ∈ ·)`), computed by the same fold as
  -- `coalitions`: at a head p, the coalitions are p ∷ S and S for S over the
  -- coalitions of the tail; those containing i are, when i is p, all the p ∷ S
  -- ones, and when i is not p, the corresponding restricted ones of both kinds.
  balSum : ⦃ _ : Eq player ⦄ → (w : List player → carrier) (players : List player) (i : player) → carrier
  balSum w [] i = zeroF
  balSum w (p ∷ ps) i =
    if i == p
    then sumB (map (λ S → w (p ∷ S)) (coalitions ps)) ⊕ balSum w ps i
    else balSum (λ S → w (p ∷ S)) ps i ⊕ balSum w ps i

  -- Lean Core.lean: `IsCore` -- a payoff vector is in the core (Gillies 1959) when
  -- it is efficient for the grand coalition and gives every coalition at least
  -- its value.
  record IsCore (players : List player) (g : TUGame player carrier) (x : player → carrier) : Type where
    no-eta-equality
    constructor MkIsCore
    field
      efficient : payoffSum x players ≡ TUGame.value g players
      coalitionRational : (s : List player) → TUGame.value g s ≤F payoffSum x s
  open IsCore public

  -- Lean Balancedness.lean: `IsBalanced` -- nonnegative weights summing to one
  -- over the coalitions containing each player.
  record IsBalanced ⦃ _ : Eq player ⦄ (players : List player) (w : List player → carrier) : Type where
    no-eta-equality
    constructor MkIsBalanced
    field
      wNonneg : (s : List player) → zeroF ≤F w s
      wBalance : (i : player) → memL i players ≡ True → balSum w players i ≡ oneF
  open IsBalanced public

  -- Lean Balancedness.lean: the weighted sum of coalition values.
  weightedSum : (players : List player) (w : List player → carrier) (v : List player → carrier) → carrier
  weightedSum players w v = sumB (map (λ s → w s ⊙ v s) (coalitions players))
  {-# COMPILE AGDA2HS weightedSum #-}

  ------------------------------------------------------------------
  -- Boolean bookkeeping

  @0 orFL : (a b : Bool) → a ≡ False → (a || b) ≡ b
  orFL False b h = refl
  orFL True  b h = magic (exFalso refl h)

  @0 orFalseL : (a b : Bool) → (a || b) ≡ False → a ≡ False
  orFalseL False b h = refl
  orFalseL True  b h = magic (exFalso refl h)

  @0 orFalseR : (a b : Bool) → (a || b) ≡ False → b ≡ False
  orFalseR False b h = h
  orFalseR True  b h = magic (exFalso refl h)

  @0 orTrueD : (a b : Bool) → (a || b) ≡ True → Either (a ≡ True) (b ≡ True)
  orTrueD False b h = Right h
  orTrueD True  b h = Left refl
  -- balSum lemmas

  -- a player absent from the list contributes nothing
  @0 balSum-zero-fresh : ⦃ _ : Eq player ⦄ →
    (w : List player → carrier) (ps : List player) (x : player) →
    memL x ps ≡ False → balSum w ps x ≡ zeroF
  balSum-zero-fresh w [] x h = refl
  balSum-zero-fresh w (p ∷ ps) x h = caseBool (x == p)
    (λ t → magic (exFalso t (orFalseL (x == p) (memL x ps) h)))
    (λ f → trans (ifFalseEqElse (x == p) f)
             (trans (cong₂ _⊕_ (balSum-zero-fresh (λ S → w (p ∷ S)) ps x h')
                                (balSum-zero-fresh w ps x h'))
               (⊕-0 zeroF)))
    where
    h' : memL x ps ≡ False
    h' = orFalseR (x == p) (memL x ps) h

  -- balSum commutes with pointwise ⊕
  @0 balSum-⊕ : ⦃ _ : Eq player ⦄ →
    (u v : List player → carrier) (ps : List player) (i : player) →
    balSum (λ S → u S ⊕ v S) ps i ≡ balSum u ps i ⊕ balSum v ps i
  balSum-⊕ u v [] i = sym (⊕-0 _)
  balSum-⊕ u v (p ∷ ps) i = caseBool (i == p)
    (λ t → trans (ifTrueEqThen (i == p) t)
      (trans (cong₂ _⊕_ (sumB-⊕ (λ S → u (p ∷ S)) (λ S → v (p ∷ S)) (coalitions ps))
                        (balSum-⊕ u v ps i))
        (trans (⊕-swap (sumB (map (λ S → u (p ∷ S)) (coalitions ps)))
                       (sumB (map (λ S → v (p ∷ S)) (coalitions ps)))
                       (balSum u ps i) (balSum v ps i))
          (cong₂ _⊕_ (sym (ifTrueEqThen (i == p) t))
                     (sym (ifTrueEqThen (i == p) t))))))
    (λ f → trans (ifFalseEqElse (i == p) f)
      (trans (cong₂ _⊕_ (balSum-⊕ (λ S → u (p ∷ S)) (λ S → v (p ∷ S)) ps i)
                        (balSum-⊕ u v ps i))
        (trans (⊕-swap (balSum (λ S → u (p ∷ S)) ps i) (balSum (λ S → v (p ∷ S)) ps i)
                       (balSum u ps i) (balSum v ps i))
          (cong₂ _⊕_ (sym (ifFalseEqElse (i == p) f))
                     (sym (ifFalseEqElse (i == p) f))))))

  ------------------------------------------------------------------
  -- membership helpers

  @0 memL-head : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (p : player) (ps : List player) → memL p (p ∷ ps) ≡ True
  memL-head p ps = ||-leftTrue (p == p) (memL p ps) (eqReflexivity p)

  -- (i == p) ≡ True and i's membership force p's membership
  @0 eqForces : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (i p : player) (ps : List player) → (i == p) ≡ True → memL i ps ≡ True → memL p ps ≡ True
  eqForces i p ps h hmem = subst (λ k → memL k ps ≡ True) (equality i p h) hmem

  @0 memL2-false : ⦃ _ : Eq player ⦄ →
    (x y z : player) → (x == y) ≡ False → (x == z) ≡ False → memL x (y ∷ z ∷ []) ≡ False
  memL2-false x y z hy hz =
    trans (orFL (x == y) ((x == z) || False) hy) (orFL (x == z) False hz)

  @0 memL1-false : ⦃ _ : Eq player ⦄ →
    (x z : player) → (x == z) ≡ False → memL x (z ∷ []) ≡ False
  memL1-false x z hz = orFL (x == z) False hz

  ------------------------------------------------------------------
  @0 nd-tail : ⦃ _ : Eq player ⦄ → (p : player) (ps : List player) → NoDup (p ∷ ps) → NoDup ps
  nd-tail p ps (ndCons _ _ _ d) = d

  @0 nd-fresh : ⦃ _ : Eq player ⦄ → (p : player) (ps : List player) → NoDup (p ∷ ps) → memL p ps ≡ False
  nd-fresh p ps (ndCons _ _ f _) = f

  -- Bounded sums over the agents of a list only: the hypotheses below are
  -- membership-guarded, because a coalitional argument (core blocking,
  -- balanced collections) only constrains its own members.

  @0 sumB-le-mem : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ → (u v : player → carrier) (l : List player) →
    ((a : player) → memL a l ≡ True → u a ≤F v a) →
    sumB (map u l) ≤F sumB (map v l)
  sumB-le-mem u v []       h = ≤F-refl zeroF
  sumB-le-mem u v (p ∷ ps) h =
    ≤F-trans (u p ⊕ sumB (map u ps)) (v p ⊕ sumB (map u ps)) (v p ⊕ sumB (map v ps))
      (≤F-⊕-mono (u p) (v p) (sumB (map u ps)) (h p (memL-head p ps)))
      (≤⊕MonoL (sumB (map u ps)) (sumB (map v ps)) (v p) (tailLe))
    where
    tailLe : sumB (map u ps) ≤F sumB (map v ps)
    tailLe = sumB-le-mem u v ps (λ a t → h a (||-rightTrue (a == p) (memL a ps) t))

  -- One strict gainer among weak gainers makes the sum unequal: this is the
  -- list version of Lean's `FaithfulAggregation.faithful`.  The cancellation
  -- argument (x ⊕ c ≡ y ⊕ c → x ≡ y, by the additive inverse) pins the
  -- single strictness on the total.
  @0 sumB-lt-one : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (f g : player → carrier) (l : List player) (a₀ : player) →
    ((a : player) → memL a l ≡ True → f a ≤F g a) →
    memL a₀ l ≡ True → ¬ (f a₀ ≡ g a₀) →
    ¬ (sumB (map f l) ≡ sumB (map g l))
  sumB-lt-one f g []       a₀ hle mem hne = magic (exFalso mem refl)
  sumB-lt-one f g (p ∷ ps) a₀ hle mem hne = caseBool (a₀ == p)
    (λ t →
      λ e → hne (subst (λ k → f k ≡ g k) (sym (equality a₀ p t))
        (addCancelR (f p) (g p) (sumB (map f ps)) (antisymStep e))))
    (λ fab →
      λ e → tailNeq fab
        (addCancelL (sumB (map f ps)) (sumB (map g ps)) (f p)
          (subst (λ k → f p ⊕ sumB (map f ps) ≡ k ⊕ sumB (map g ps))
                 (sym (addCancelR (f p) (g p) (sumB (map f ps)) (antisymStep e))) e)))
    where
    tailLe : sumB (map f ps) ≤F sumB (map g ps)
    tailLe = sumB-le-mem f g ps (λ a t → hle a (||-rightTrue (a == p) (memL a ps) t))

    -- the middle quantity g p ⊕ Σf: above the weak left, below the right
    antisymStep : f p ⊕ sumB (map f ps) ≡ g p ⊕ sumB (map g ps) →
                  f p ⊕ sumB (map f ps) ≡ g p ⊕ sumB (map f ps)
    antisymStep e =
      ≤F-antisym (f p ⊕ sumB (map f ps)) (g p ⊕ sumB (map f ps))
        (≤F-⊕-mono (f p) (g p) (sumB (map f ps)) (hle p (memL-head p ps)))
        (subst (λ k → (g p ⊕ sumB (map f ps)) ≤F k) (sym e)
          (≤⊕MonoL (sumB (map f ps)) (sumB (map g ps)) (g p) tailLe))

    tailNeq : (a₀ == p) ≡ False → ¬ (sumB (map f ps) ≡ sumB (map g ps))
    tailNeq fab = sumB-lt-one f g ps a₀
      (λ a t → hle a (||-rightTrue (a == p) (memL a ps) t))
      (orFalse {(a₀ == p)} {memL a₀ ps} mem fab)
      hne

  -- The double-counting swap (the combinatorial heart of weak duality):
  -- under balance, the weighted sum of coalition payoffs is the total payoff.

  @0 swapL : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (ps : List player) (w : List player → carrier) (x : player → carrier) →
    NoDup ps →
    ((i : player) → memL i ps ≡ True → balSum w ps i ≡ oneF) →
    sumB (map (λ S → w S ⊙ payoffSum x S) (coalitions ps)) ≡ sumB (map x ps)
  swapL [] w x nd bal = trans (cong (λ k → k ⊕ zeroF) (⊙-0ʳ (w []))) (⊕-0 zeroF)
  swapL (p ∷ ps) w x nd bal = main
    where
    cps : List (List player)
    cps = coalitions ps

    w' : List player → carrier
    w' S = w (p ∷ S) ⊕ w S

    ndP : NoDup ps
    ndP = nd-tail p ps nd

    pFresh : memL p ps ≡ False
    pFresh = nd-fresh p ps nd

    -- the balance of w at any tail member, unfolded one step
    balTail : (i : player) → memL i ps ≡ True →
      balSum (λ S → w (p ∷ S)) ps i ⊕ balSum w ps i ≡ oneF
    balTail i hmem = caseBool (i == p)
      (λ t → magic (exFalso (eqForces i p ps t hmem) pFresh))
      (λ f → trans (sym (ifFalseEqElse (i == p) f))
                   (bal i (||-rightTrue (i == p) (memL i ps) hmem)))

    -- the balance of w' on the tail (what the induction hypothesis needs)
    balW' : (i : player) → memL i ps ≡ True → balSum w' ps i ≡ oneF
    balW' i hmem = trans (balSum-⊕ (λ S → w (p ∷ S)) w ps i) (balTail i hmem)

    -- the head balance: the p-prefixed weights sum to one
    W1≡1 : sumB (map (λ S → w (p ∷ S)) cps) ≡ oneF
    W1≡1 =
      trans (sym (trans (cong (λ k → sumB (map (λ S → w (p ∷ S)) (coalitions ps)) ⊕ k)
                            (balSum-zero-fresh w ps p pFresh))
                       (⊕-0 (sumB (map (λ S → w (p ∷ S)) (coalitions ps))))))
            (trans (sym (ifTrueEqThen (p == p) (eqReflexivity p)))
                   (bal p (memL-head p ps)))

    main : sumB (map (λ S → w S ⊙ payoffSum x S) (coalitions (p ∷ ps))) ≡ sumB (map x (p ∷ ps))
    main =
      begin
        sumB (map (λ S → w S ⊙ payoffSum x S) (coalitions (p ∷ ps)))
      ≡⟨ sumB-map-append (λ S → w S ⊙ payoffSum x S) (map (p ∷_) cps) cps ⟩
        sumB (map (λ S → w S ⊙ payoffSum x S) (map (p ∷_) cps)) ⊕
        sumB (map (λ S → w S ⊙ payoffSum x S) cps)
      ≡⟨ cong (λ k → k ⊕ sumB (map (λ S → w S ⊙ payoffSum x S) cps))
               (sumB-map-map (λ S → w S ⊙ payoffSum x S) p cps) ⟩
        sumB (map (λ S → w (p ∷ S) ⊙ payoffSum x (p ∷ S)) cps) ⊕
        sumB (map (λ S → w S ⊙ payoffSum x S) cps)
      ≡⟨ cong (λ k → k ⊕ sumB (map (λ S → w S ⊙ payoffSum x S) cps))
               (sumB-cong (λ S → w (p ∷ S) ⊙ payoffSum x (p ∷ S))
                          (λ S → (w (p ∷ S) ⊙ x p) ⊕ (w (p ∷ S) ⊙ payoffSum x S)) cps
                          (λ S → ⊙-distr (w (p ∷ S)) (x p) (payoffSum x S))) ⟩
        sumB (map (λ S → (w (p ∷ S) ⊙ x p) ⊕ (w (p ∷ S) ⊙ payoffSum x S)) cps) ⊕
        sumB (map (λ S → w S ⊙ payoffSum x S) cps)
      ≡⟨ cong (λ k → k ⊕ sumB (map (λ S → w S ⊙ payoffSum x S) cps))
               (sumB-⊕ (λ S → w (p ∷ S) ⊙ x p) (λ S → w (p ∷ S) ⊙ payoffSum x S) cps) ⟩
        (sumB (map (λ S → w (p ∷ S) ⊙ x p) cps) ⊕
         sumB (map (λ S → w (p ∷ S) ⊙ payoffSum x S) cps)) ⊕
        sumB (map (λ S → w S ⊙ payoffSum x S) cps)
      ≡⟨ ⊕-assoc (sumB (map (λ S → w (p ∷ S) ⊙ x p) cps))
                 (sumB (map (λ S → w (p ∷ S) ⊙ payoffSum x S) cps))
                 (sumB (map (λ S → w S ⊙ payoffSum x S) cps)) ⟩
        sumB (map (λ S → w (p ∷ S) ⊙ x p) cps) ⊕
        (sumB (map (λ S → w (p ∷ S) ⊙ payoffSum x S) cps) ⊕
         sumB (map (λ S → w S ⊙ payoffSum x S) cps))
      ≡⟨ cong (λ k → sumB (map (λ S → w (p ∷ S) ⊙ x p) cps) ⊕ k)
               (trans (sym (sumB-⊕ (λ S → w (p ∷ S) ⊙ payoffSum x S)
                                   (λ S → w S ⊙ payoffSum x S) cps))
                      (sumB-cong (λ S → (w (p ∷ S) ⊙ payoffSum x S) ⊕ (w S ⊙ payoffSum x S))
                                 (λ S → w' S ⊙ payoffSum x S) cps
                                 (λ S → sym (⊙-distrʳ (w (p ∷ S)) (w S) (payoffSum x S))))) ⟩
        sumB (map (λ S → w (p ∷ S) ⊙ x p) cps) ⊕
        sumB (map (λ S → w' S ⊙ payoffSum x S) cps)
      ≡⟨ cong₂ _⊕_ (sumB-⊙ʳ (λ S → w (p ∷ S)) (x p) cps) (swapL ps w' x ndP balW') ⟩
        (sumB (map (λ S → w (p ∷ S)) cps) ⊙ x p) ⊕ sumB (map x ps)
      ≡⟨ cong (λ k → k ⊙ x p ⊕ sumB (map x ps)) W1≡1 ⟩
        oneF ⊙ x p ⊕ sumB (map x ps)
      ≡⟨ cong (λ k → k ⊕ sumB (map x ps)) (⊙-1 (x p)) ⟩
        x p ⊕ sumB (map x ps)
      ∎

  ------------------------------------------------------------------
  -- Bondareva-Shapley, weak duality

  -- Lean BalancedCore.lean: `satisfiesBalancedInequalities_of_coreFeasible`.
  @0 bondarevaShapleyWeak : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (players : List player) → NoDup players → (g : TUGame player carrier) →
    (x : player → carrier) → IsCore players g x → (w : List player → carrier) →
    IsBalanced players w →
    weightedSum players w (TUGame.value g) ≤F TUGame.value g players
  bondarevaShapleyWeak players nd g x core w bal =
    ≤F-trans (weightedSum players w (TUGame.value g))
             (sumB (map (λ s → w s ⊙ payoffSum x s) (coalitions players)))
             (TUGame.value g players)
      (sumB-le (λ s → w s ⊙ TUGame.value g s) (λ s → w s ⊙ payoffSum x s)
        (coalitions players)
        (λ s → ⊙-monoˡ (w s) (TUGame.value g s) (payoffSum x s) (wNonneg bal s)
                 (coalitionRational core s)))
      (subst (λ k → sumB (map (λ s → w s ⊙ payoffSum x s) (coalitions players)) ≤F k)
             (trans (swapL players w x nd (wBalance bal)) (efficient core))
             (≤F-refl _))

  -- The contrapositive: a balanced collection strictly beating the grand
  -- coalition proves the core empty.  (This is the direction MajorityGame
  -- needs, and it is fully constructive.)
  @0 coreEmptyOfUnbalanced : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (players : List player) → NoDup players → (g : TUGame player carrier) →
    (w : List player → carrier) → IsBalanced players w →
    TUGame.value g players <F weightedSum players w (TUGame.value g) →
    (x : player → carrier) → ¬ IsCore players g x
  coreEmptyOfUnbalanced players nd g w bal strict x core =
    lt¬≤ strict (bondarevaShapleyWeak players nd g x core w bal)

  ------------------------------------------------------------------
  -- The majority game (EconlibExamples/GameTheory/MajorityGame.lean):
  -- v(S) = 1 iff |S| >= 2, three players.  Its core is empty: the balanced
  -- collection {AB, AC, BC} with weights 1/2 gives a weighted sum of 3/2.

  ex1 : List player → Bool
  ex1 []           = False
  ex1 (x ∷ [])     = True
  ex1 (x ∷ y ∷ ys) = False
  {-# COMPILE AGDA2HS ex1 #-}

  ex2 : List player → Bool
  ex2 []       = False
  ex2 (x ∷ xs) = ex1 xs
  {-# COMPILE AGDA2HS ex2 #-}

  ge2 : List player → Bool
  ge2 []       = False
  ge2 (x ∷ xs) = ex1 xs || ex2 xs
  {-# COMPILE AGDA2HS ge2 #-}

  majorityW : List player → carrier
  majorityW s = if ex2 s then half else zeroF
  {-# COMPILE AGDA2HS majorityW #-}

  majorityV : List player → carrier
  majorityV s = if ge2 s then oneF else zeroF
  {-# COMPILE AGDA2HS majorityV #-}

  majorityGame : TUGame player carrier
  majorityGame = record { value = majorityV }

  @0 half⊙1 : half ⊙ oneF ≡ half
  half⊙1 = trans (⊙-comm half oneF) (⊙-1 half)

  @0 ex2→ge2 : (s : List player) → ex2 s ≡ True → ge2 s ≡ True
  ex2→ge2 []       h = magic (exFalso h refl)
  ex2→ge2 (y ∷ ys) h = ||-leftTrue (ex1 ys) (ex2 ys) h

  -- the balance at the head player a: w(ab) + w(ac) = 1/2 + 1/2 = 1
  @0 balA : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (a b c : player) → (a == b) ≡ False → (a == c) ≡ False →
    balSum majorityW (a ∷ b ∷ c ∷ []) a ≡ oneF
  balA a b c ab ac =
    trans (ifTrueEqThen (a == a) (eqReflexivity a))
      (trans (cong (λ k → sumB (map (λ S → majorityW (a ∷ S)) (coalitions (b ∷ c ∷ []))) ⊕ k)
                   (balSum-zero-fresh majorityW (b ∷ c ∷ []) a (memL2-false a b c ab ac)))
        (trans (⊕-0 (sumB (map (λ S → majorityW (a ∷ S)) (coalitions (b ∷ c ∷ [])))))
          (trans (cong (λ k → zeroF ⊕ (half ⊕ (half ⊕ k))) (zL zeroF))
            (trans (cong (λ k → zeroF ⊕ (half ⊕ k)) (⊕-0 half))
              (trans (cong (λ k → zeroF ⊕ k) half-half) (zL oneF))))))

  -- the balance at the middle player b: w(ab) + w(bc) = 1/2 + 1/2 = 1
  @0 balB : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (a b c : player) → (b == a) ≡ False → (b == c) ≡ False →
    balSum majorityW (a ∷ b ∷ c ∷ []) b ≡ oneF
  balB a b c ba bc =
    trans (ifFalseEqElse (b == a) ba)
      (trans (cong₂ _⊕_ T1 T2) half-half)
    where
    -- the a-prefixed weights of the coalitions of [b,c] containing b: {ab}
    T1 : balSum (λ S → majorityW (a ∷ S)) (b ∷ c ∷ []) b ≡ half
    T1 =
      trans (ifTrueEqThen (b == b) (eqReflexivity b))
        (trans (cong (λ k → sumB (map (λ S → majorityW (a ∷ b ∷ S)) (coalitions (c ∷ []))) ⊕ k)
                     U₃)
          (trans (⊕-0 (sumB (map (λ S → majorityW (a ∷ b ∷ S)) (coalitions (c ∷ [])))))
            (trans (cong (λ k → zeroF ⊕ k) (⊕-0 half)) (zL half))))
      where
      U₃ : balSum (λ S → majorityW (a ∷ S)) (c ∷ []) b ≡ zeroF
      U₃ = trans (ifFalseEqElse (b == c) bc) (zL zeroF)

    -- the plain weights of the coalitions of [b,c] containing b: {bc}
    T2 : balSum majorityW (b ∷ c ∷ []) b ≡ half
    T2 =
      trans (ifTrueEqThen (b == b) (eqReflexivity b))
        (trans (cong (λ k → sumB (map (λ S → majorityW (b ∷ S)) (coalitions (c ∷ []))) ⊕ k)
                     V₂)
          (trans (⊕-0 (sumB (map (λ S → majorityW (b ∷ S)) (coalitions (c ∷ [])))))
            (trans (cong (λ k → half ⊕ k) (zL zeroF)) (⊕-0 half))))
      where
      V₂ : balSum majorityW (c ∷ []) b ≡ zeroF
      V₂ = trans (ifFalseEqElse (b == c) bc) (zL zeroF)

  -- the balance at the last player c: w(ac) + w(bc) = 1/2 + 1/2 = 1
  @0 balC : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (a b c : player) → (c == a) ≡ False → (c == b) ≡ False →
    balSum majorityW (a ∷ b ∷ c ∷ []) c ≡ oneF
  balC a b c ca cb =
    trans (ifFalseEqElse (c == a) ca)
      (trans (cong₂ _⊕_ U1 U2) half-half)
    where
    -- the a-prefixed weights of the coalitions of [b,c] containing c: {ac}
    U1 : balSum (λ S → majorityW (a ∷ S)) (b ∷ c ∷ []) c ≡ half
    U1 =
      trans (ifFalseEqElse (c == b) cb)
        (trans (cong₂ _⊕_ X1 X2) (zL half))
      where
      X1 : balSum (λ S → majorityW (a ∷ b ∷ S)) (c ∷ []) c ≡ zeroF
      X1 =
        trans (ifTrueEqThen (c == c) (eqReflexivity c))
          (trans (⊕-0 (zeroF ⊕ zeroF)) (zL zeroF))
      X2 : balSum (λ S → majorityW (a ∷ S)) (c ∷ []) c ≡ half
      X2 =
        trans (ifTrueEqThen (c == c) (eqReflexivity c))
          (trans (⊕-0 (half ⊕ zeroF)) (⊕-0 half))
    -- the plain weights of the coalitions of [b,c] containing c: {bc}
    U2 : balSum majorityW (b ∷ c ∷ []) c ≡ half
    U2 =
      trans (ifFalseEqElse (c == b) cb)
        (trans (cong₂ _⊕_ Y1 Y2) (⊕-0 half))
      where
      Y1 : balSum (λ S → majorityW (b ∷ S)) (c ∷ []) c ≡ half
      Y1 =
        trans (ifTrueEqThen (c == c) (eqReflexivity c))
          (trans (⊕-0 (half ⊕ zeroF)) (⊕-0 half))
      Y2 : balSum majorityW (c ∷ []) c ≡ zeroF
      Y2 =
        trans (ifTrueEqThen (c == c) (eqReflexivity c))
          (trans (⊕-0 (zeroF ⊕ zeroF)) (zL zeroF))

  -- the balanced collection for the majority game
  @0 majorityBalanced : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (a b c : player) → (a == b) ≡ False → (a == c) ≡ False → (b == c) ≡ False →
    IsBalanced (a ∷ b ∷ c ∷ []) majorityW
  majorityBalanced a b c ab ac bc = record { wNonneg = nn ; wBalance = bal }
    where
    nn : (s : List player) → zeroF ≤F majorityW s
    nn s = caseBool (ex2 s)
      (λ t → subst (λ k → zeroF ≤F k) (sym (ifTrueEqThen (ex2 s) {half} {zeroF} t)) 0≤half)
      (λ f → subst (λ k → zeroF ≤F k) (sym (ifFalseEqElse (ex2 s) {half} {zeroF} f)) (≤F-refl zeroF))

    bal : (i : player) → memL i (a ∷ b ∷ c ∷ []) ≡ True →
      balSum majorityW (a ∷ b ∷ c ∷ []) i ≡ oneF
    bal i h = caseEither (orTrueD (i == a) (memL i (b ∷ c ∷ [])) h)
      (λ ia → subst (λ k → balSum majorityW (a ∷ b ∷ c ∷ []) k ≡ oneF)
                    (sym (equality i a ia)) (balA a b c ab ac))
      (λ h2 → caseEither (orTrueD (i == b) (memL i (c ∷ [])) h2)
        (λ ib → subst (λ k → balSum majorityW (a ∷ b ∷ c ∷ []) k ≡ oneF)
                      (sym (equality i b ib))
                      (balB a b c (trans (eqSymmetry b a) ab) bc))
        (λ h3 → caseEither (orTrueD (i == c) (memL i []) h3)
          (λ ic → subst (λ k → balSum majorityW (a ∷ b ∷ c ∷ []) k ≡ oneF)
                        (sym (equality i c ic))
                        (balC a b c (trans (eqSymmetry c a) ac) (trans (eqSymmetry c b) bc)))
          (λ hc → magic (exFalso hc refl))))

  -- the weighted sum is 3/2 = 1 + 1/2 against a grand-coalition value of 1
  @0 wsMaj : (a b c : player) →
    weightedSum (a ∷ b ∷ c ∷ []) majorityW majorityV ≡ oneF ⊕ half
  wsMaj a b c =
    trans (sumB-cong (λ s → majorityW s ⊙ majorityV s)
                     (λ s → if ex2 s then half else zeroF)
                     (coalitions (a ∷ b ∷ c ∷ [])) majTerm)
      E-chain
    where
    majTerm : (s : List player) → majorityW s ⊙ majorityV s ≡ (if ex2 s then half else zeroF)
    majTerm s = caseBool (ex2 s)
      (λ t → trans (cong (λ k → k ⊙ majorityV s) (ifTrueEqThen (ex2 s) t))
               (trans (cong (λ k → half ⊙ k) (ifTrueEqThen (ge2 s) (ex2→ge2 s t)))
                 (trans half⊙1 (sym (ifTrueEqThen (ex2 s) {half} {zeroF} t)))))
      (λ f → trans (cong (λ k → k ⊙ majorityV s) (ifFalseEqElse (ex2 s) f))
               (trans (⊙-0 (majorityV s)) (sym (ifFalseEqElse (ex2 s) {half} {zeroF} f))))

    -- sumB [0, 1/2, 1/2, 0, 1/2, 0, 0, 0] = 1 + 1/2
    E-chain : sumB (map (λ s → if ex2 s then half else zeroF)
                        (coalitions (a ∷ b ∷ c ∷ []))) ≡ oneF ⊕ half
    E-chain =
      trans (cong (λ k → zeroF ⊕ (half ⊕ (half ⊕ (zeroF ⊕ (half ⊕ k))))) E1)
        (trans (cong (λ k → zeroF ⊕ (half ⊕ (half ⊕ (zeroF ⊕ k)))) (⊕-0 half))
          (trans (cong (λ k → zeroF ⊕ (half ⊕ (half ⊕ k))) (zL half))
            (trans (cong (λ k → zeroF ⊕ (half ⊕ k)) half-half)
              (trans (zL (half ⊕ oneF)) (⊕-comm half oneF)))))
      where
      E1 : zeroF ⊕ (zeroF ⊕ (zeroF ⊕ zeroF)) ≡ zeroF
      E1 =
        trans (cong (λ k → zeroF ⊕ (zeroF ⊕ k)) (zL zeroF))
          (trans (cong (λ k → zeroF ⊕ k) (zL zeroF)) (zL zeroF))

  ------------------------------------------------------------------
  -- Field bookkeeping for the strict inequality

  @0 sumInv : (a : carrier) → a ⊕ (zeroF ⊖ a) ≡ zeroF
  sumInv a = trans (sym (⊖-def a a)) (⊖-self a)

  @0 plusCancel : (a b c : carrier) → (a ≡ zeroF → ⊥) → a ⊕ b ≡ a ⊕ c → b ≡ c
  plusCancel a b c a0 e =
    begin
      b
    ≡⟨ sym (⊕-0 b) ⟩
      b ⊕ zeroF
    ≡⟨ cong (λ k → b ⊕ k) (sym (sumInv a)) ⟩
      b ⊕ (a ⊕ (zeroF ⊖ a))
    ≡⟨ sym (⊕-assoc b a (zeroF ⊖ a)) ⟩
      (b ⊕ a) ⊕ (zeroF ⊖ a)
    ≡⟨ cong (λ k → k ⊕ (zeroF ⊖ a)) (⊕-comm b a) ⟩
      (a ⊕ b) ⊕ (zeroF ⊖ a)
    ≡⟨ cong (λ k → k ⊕ (zeroF ⊖ a)) e ⟩
      (a ⊕ c) ⊕ (zeroF ⊖ a)
    ≡⟨ cong (λ k → k ⊕ (zeroF ⊖ a)) (⊕-comm a c) ⟩
      (c ⊕ a) ⊕ (zeroF ⊖ a)
    ≡⟨ ⊕-assoc c a (zeroF ⊖ a) ⟩
      c ⊕ (a ⊕ (zeroF ⊖ a))
    ≡⟨ cong (λ k → c ⊕ k) (sumInv a) ⟩
      c ⊕ zeroF
    ≡⟨ ⊕-0 c ⟩
      c
    ∎

  @0 oneF≠zero : ¬ (oneF ≡ zeroF)
  oneF≠zero e = 0<1 (subst (λ k → oneF ≤F k) e (≤F-refl oneF))

  @0 half≠zero : ¬ (half ≡ zeroF)
  half≠zero e =
    oneF≠zero (trans (sym half-half) (trans (cong (λ k → half ⊕ k) e) (trans (⊕-0 half) e)))

  @0 ¬half≤0 : ¬ (half ≤F zeroF)
  ¬half≤0 h =
    0<1 (≤F-trans oneF half zeroF
      (subst (λ k → oneF ≤F k) (zL half)
        (subst (λ k → k ≤F zeroF ⊕ half) half-half
          (≤F-⊕-mono half zeroF half h)))
      h)

  @0 le1 : oneF ≤F oneF ⊕ half
  le1 = subst₂ (λ x y → x ≤F y) (zL oneF) (⊕-comm half oneF)
    (≤F-⊕-mono zeroF half oneF 0≤half)

  @0 neq1 : ¬ (oneF ≡ oneF ⊕ half)
  neq1 e = half≠zero (plusCancel oneF half zeroF oneF≠zero
                        (trans (sym e) (sym (⊕-0 oneF))))

  @0 strict1 : oneF <F (oneF ⊕ half)
  strict1 = (le1 , neq1)

  -- Lean EconlibExamples/GameTheory/MajorityGame.lean: the majority game's
  -- core is empty -- constructively, from the balanced collection.
  @0 majorityCoreEmpty : ⦃ _ : Eq player ⦄ ⦃ _ : IsLawfulEq player ⦄ →
    (a b c : player) → (a == b) ≡ False → (a == c) ≡ False → (b == c) ≡ False →
    (x : player → carrier) → ¬ IsCore (a ∷ b ∷ c ∷ []) majorityGame x
  majorityCoreEmpty a b c ab ac bc x core =
    coreEmptyOfUnbalanced (a ∷ b ∷ c ∷ []) nd3 majorityGame majorityW
      (majorityBalanced a b c ab ac bc) strict x core
    where
    nd3 : NoDup (a ∷ b ∷ c ∷ [])
    nd3 = ndCons a (b ∷ c ∷ []) (memL2-false a b c ab ac)
           (ndCons b (c ∷ []) (memL1-false b c bc)
             (ndCons c [] refl ndNil))

    strict : TUGame.value majorityGame (a ∷ b ∷ c ∷ []) <F
             weightedSum (a ∷ b ∷ c ∷ []) majorityW (TUGame.value majorityGame)
    strict =
      (subst (λ k → oneF ≤F k) (sym (wsMaj a b c)) le1 ,
       λ e → neq1 (trans e (wsMaj a b c)))

-- Intuitionistic Agda2HS port of the core of
-- EconlibExamples/Preferences/PrecautionarySaving.lean (Daniel Lyng, Econlib):
-- precautionary saving under prudence (Kimball 1990), over an arbitrary ordered field.
--
-- Ported: `meanIncome`, `expectedMarginalUtility`, `eulerResidualCertain`,
-- `eulerResidualRisky`, the Jensen inequality for a convex marginal utility on the
-- concrete fair-coin lottery (`marginalUtility_mean_le_expected` at `logLottery`),
-- the algebraic core `precautionary_saving`, and its composition with the
-- first-order conditions (`precautionary_saving_optimal`, with Mathlib's
-- `IsLocalMax.deriv_eq_zero` and the derivative computations taken as hypotheses).
-- Not ported: the analytic Mathlib lemmas themselves.


-- A finite lottery: income realizations paired with probabilities.  The
-- hypotheses (nonnegativity, total mass one) are the predicate `IsLottery` below
-- (Lean: `FinLottery n` on `FinDist`).
record Lottery (carrier : Set) : Type where
  no-eta-equality
  field
    probs    : List carrier
    outcomes : List carrier
open Lottery public
{-# COMPILE AGDA2HS Lottery #-}


-- Intuitionistic Agda2HS port of the core of
-- Econlib/Equilibrium/Welfare.lean (Daniel Lyng, Econlib): the FIRST
-- welfare theorem.  In Lean this is proved by the cost lemmas
-- `preferred_costly`/`strictlyPreferred_costly` plus linear arithmetic over
-- the counting sum, and every step of that is constructive -- so the whole
-- theorem survives the port (its economic content is revealed preference, not
-- separation).  The SECOND welfare theorem (SecondWelfare.lean) is classical:
-- `classical` + `by_contra` + a finite-dimensional separating hyperplane (the
-- Farkas family again, like the missing half of Bondareva-Shapley) -- and is
-- NOT ported; see the report.  Also ported: `WalrasianEquilibrium.mem_core`
-- (every Walrasian equilibrium allocation lies in the core), and the bridge
-- to the Bondareva-Shapley port above: at a Walrasian price, every balanced
-- collection satisfies the coalitional-worth inequality -- Welfare.lean and
-- Balancedness.lean combined, constructively.
module WelfareOver (agent : Set) (good : Set) (carrier : Set) (ord : OrderedField carrier) where
  open OrderedField ord
  open OrderedFieldLaws carrier ord
  open FieldSumOver carrier ord

  module BS = BondarevaShapleyOver agent carrier ord

  -- Lean Economy.lean: the price-bundle inner product over a goods list.
  dotP : (goods : List good) (p x : good → carrier) → carrier
  dotP goods p x = sumB (map (λ l → p l ⊙ x l) goods)
  {-# COMPILE AGDA2HS dotP #-}

  -- Lean Economy.lean: `FeasibleOver` for the counting aggregation -- bundles
  -- nonnegative, aggregate consumption within aggregate endowment.
  @0 Feasible : (agents : List agent) (endow alloc : agent → good → carrier) → Type
  Feasible agents endow alloc =
    ((a : agent) (l : good) → zeroF ≤F alloc a l)
    × ((l : good) → sumB (map (λ a → alloc a l) agents) ≤F sumB (map (λ a → endow a l) agents))

  -- The coalitional cost bound of the Fubini step: the value of what the
  -- agents in the list hold of `x` is within the value of what they hold of
  -- `e`, at nonnegative prices, when `x` is aggregatively feasible against
  -- `e`.  (Shared by the first welfare theorem and core membership below.)
  @0 costBound : (goods : List good) (agents : List agent) (price : good → carrier)
    (x e : agent → good → carrier) →
    ((l : good) → zeroF ≤F price l) →
    ((l : good) → sumB (map (λ a → x a l) agents) ≤F sumB (map (λ a → e a l) agents)) →
    sumB (map (λ a → dotP goods price (x a)) agents) ≤F sumB (map (λ a → dotP goods price (e a)) agents)
  costBound goods agents price x e hpnn hagg =
    ≤F-trans (sumB (map (λ a → dotP goods price (x a)) agents)) midR (sumB (map (λ a → dotP goods price (e a)) agents))
      (subst (λ k → k ≤F midR) (sym leftEq) midLe)
      (subst (λ k → midR ≤F k) (sym rightEq) (≤F-refl midR))
    where
    pf : agent → good → carrier
    pf a l = price l ⊙ x a l

    pg : agent → good → carrier
    pg a l = price l ⊙ e a l

    leftEq : sumB (map (λ a → dotP goods price (x a)) agents) ≡
             sumB (map (λ l → sumB (map (λ a → pf a l) agents)) goods)
    leftEq = sumB-swap pf agents goods

    rightEq : sumB (map (λ a → dotP goods price (e a)) agents) ≡
              sumB (map (λ l → sumB (map (λ a → pg a l) agents)) goods)
    rightEq = sumB-swap pg agents goods

    midR : carrier
    midR = sumB (map (λ l → sumB (map (λ a → pg a l) agents)) goods)

    perGood : (l : good) → sumB (map (λ a → pf a l) agents) ≤F sumB (map (λ a → pg a l) agents)
    perGood l =
      subst (λ k → k ≤F sumB (map (λ a → pg a l) agents))
        (sym (sumB-⊙ˡ (price l) (λ a → x a l) agents))
        (subst (λ k → price l ⊙ sumB (map (λ a → x a l) agents) ≤F k)
               (sym (sumB-⊙ˡ (price l) (λ a → e a l) agents))
               (⊙-monoˡ (price l) (sumB (map (λ a → x a l) agents)) (sumB (map (λ a → e a l) agents))
                        (hpnn l) (hagg l)))

    midLe : sumB (map (λ l → sumB (map (λ a → pf a l) agents)) goods) ≤F midR
    midLe = sumB-le (λ l → sumB (map (λ a → pf a l) agents)) (λ l → sumB (map (λ a → pg a l) agents)) goods perGood

  -- **First welfare theorem** (Lean: `ParetoOptimalOver.of_preferred_costly`
  -- + `WalrasianEquilibrium.paretoOptimal`).  Preferences enter abstractly as
  -- the two revealed-preference cost bounds (exactly the hypotheses the Lean
  -- proof consumes from `preferred_costly`/`strictlyPreferred_costly` under
  -- local nonsatiation); the conclusion is the negative statement "no
  -- feasible reallocation dominates the allocation", so it is ¬¬-stable
  -- intuitionistically -- no school axiom is used or needed, and it holds
  -- under CT: computable economies keep the theorem.
  @0 firstWelfareTheorem : ⦃ _ : Eq agent ⦄ ⦃ _ : IsLawfulEq agent ⦄ →
    (agents : List agent) (goods : List good)
    (endow alloc : agent → good → carrier) (price : good → carrier) →
    (weak strict : agent → (good → carrier) → (good → carrier) → Type) →
    ((l : good) → zeroF ≤F price l) →
    ((a : agent) (z : good → carrier) → ((l : good) → zeroF ≤F z l) →
       weak a z (alloc a) → dotP goods price (endow a) ≤F dotP goods price z) →
    ((a : agent) (z : good → carrier) → ((l : good) → zeroF ≤F z l) →
       strict a z (alloc a) → dotP goods price (endow a) <F dotP goods price z) →
    (y : agent → good → carrier) (a₀ : agent) → BS.memL a₀ agents ≡ True →
    Feasible agents endow y →
    ((a : agent) → weak a (y a) (alloc a)) →
    strict a₀ (y a₀) (alloc a₀) →
    ⊥
  firstWelfareTheorem agents goods endow alloc price weak strict hpnn hweak hstrict y a₀ a₀mem hyfs hyw hyss =
    BS.sumB-lt-one ec yc agents a₀ hle a₀mem hne
      (sym (≤F-antisym (sumB (map (λ a → dotP goods price (y a)) agents))
                       (sumB (map (λ a → dotP goods price (endow a)) agents))
                (costBound goods agents price y endow hpnn (snd hyfs))
                (BS.sumB-le-mem ec yc agents hle)))
    where
    ec : agent → carrier
    ec a = dotP goods price (endow a)

    yc : agent → carrier
    yc a = dotP goods price (y a)

    hle : (a : agent) → BS.memL a agents ≡ True → ec a ≤F yc a
    hle a t = hweak a (y a) ((fst hyfs) a) (hyw a)

    hne : ¬ (ec a₀ ≡ yc a₀)
    hne e = snd (hstrict a₀ (y a₀) ((fst hyfs) a₀) hyss) e

  -- **Core membership** (Lean: `WalrasianEquilibrium.mem_core`).  A Walrasian
  -- equilibrium allocation cannot be blocked: a coalition whose reallocation
  -- every member strictly prefers would need strictly more endowment value
  -- than it has.  The coalition is nonempty (head p, tail ps); the strict-sum
  -- lemma is instantiated at the head.
  @0 weInCore : ⦃ _ : Eq agent ⦄ ⦃ _ : IsLawfulEq agent ⦄ → (goods : List good)
    (endow alloc y : agent → good → carrier) (price : good → carrier) →
    (strict : agent → (good → carrier) → (good → carrier) → Type) →
    ((l : good) → zeroF ≤F price l) →
    ((a : agent) (z : good → carrier) → ((l : good) → zeroF ≤F z l) →
       strict a z (alloc a) → dotP goods price (endow a) <F dotP goods price z) →
    (p : agent) (ps : List agent) →
    Feasible (p ∷ ps) endow y →
    ((a : agent) → BS.memL a (p ∷ ps) ≡ True → strict a (y a) (alloc a)) →
    ⊥
  weInCore goods endow alloc y price strict hpnn hstrict p ps hyfs hys =
    lt¬≤ strictSum (costBound goods (p ∷ ps) price y endow hpnn (snd hyfs))
    where
    ec : agent → carrier
    ec a = dotP goods price (endow a)

    yc : agent → carrier
    yc a = dotP goods price (y a)

    ynn : (a : agent) (l : good) → zeroF ≤F y a l
    ynn a l = (fst hyfs) a l

    hstr : (a : agent) → BS.memL a (p ∷ ps) ≡ True → ec a <F yc a
    hstr a t = hstrict a (y a) (ynn a) (hys a t)

    strictSum : sumB (map ec (p ∷ ps)) <F sumB (map yc (p ∷ ps))
    strictSum =
      ( BS.sumB-le-mem ec yc (p ∷ ps) (λ a t → fst (hstr a t))
      , BS.sumB-lt-one ec yc (p ∷ ps) p (λ a t → fst (hstr a t))
          (BS.memL-head p ps) (snd (hstr p (BS.memL-head p ps))) )

  -- **The bridge to Bondareva-Shapley** (Lean: Welfare.lean's cost bounds +
  -- Balancedness.lean's weak duality, combined constructively).  At a
  -- Walrasian price, if every coalition's worth in a cooperative game is
  -- within its endowment value (the coalitional cost bound the equilibrium
  -- supplies), then every balanced collection satisfies the Bondareva-Shapley
  -- inequality: the weighted coalitional worth does not exceed the grand
  -- coalition's endowment value.  With a strictly-beating balanced
  -- collection, this refutes the price as a Walrasian price -- the
  -- exchange-economy contrapositive of the majority game's empty core.
  @0 wePriceBalanced : ⦃ _ : Eq agent ⦄ ⦃ _ : IsLawfulEq agent ⦄ →
    (agents : List agent) (goods : List good)
    (endow : agent → good → carrier) (price : good → carrier) →
    (g : List agent → carrier) →
    BS.NoDup agents →
    ((s : List agent) → g s ≤F BS.payoffSum (λ a → dotP goods price (endow a)) s) →
    (w : List agent → carrier) → BS.IsBalanced agents w →
    BS.weightedSum agents w g ≤F
    sumB (map (λ a → dotP goods price (endow a)) agents)
  wePriceBalanced agents goods endow price g nd hbound w bal =
    ≤F-trans (BS.weightedSum agents w g)
             (BS.weightedSum agents w (BS.payoffSum (λ a → dotP goods price (endow a))))
             (sumB (map (λ a → dotP goods price (endow a)) agents))
      (BS.sumB-le (λ s → w s ⊙ g s) (λ s → w s ⊙ BS.payoffSum (λ a → dotP goods price (endow a)) s)
        (BS.coalitions agents)
        (λ s → ⊙-monoˡ (w s) (g s) (BS.payoffSum (λ a → dotP goods price (endow a)) s)
                 (BS.wNonneg bal s) (hbound s)))
      (subst (λ k → BS.weightedSum agents w (BS.payoffSum (λ a → dotP goods price (endow a))) ≤F k)
             (BS.swapL agents w (λ a → dotP goods price (endow a)) nd (BS.wBalance bal))
             (≤F-refl _))



-- Intuitionistic Agda2HS port of the constructive core of Sraffa's
-- "Production of Commodities by Means of Commodities" (1960), following
-- Velupillai's constructive interpretation ("Sraffa's Mathematical
-- Economics: A Constructive Interpretation", Journal of Economic
-- Methodology 15(4), 2008, DOI 10.1080/13501780802112858): Sraffa's
-- procedure is algorithmic -- a price system is something one CHECKS,
-- not an existence statement conjured by separation or fixed points.
-- Single-production techniques; the corn (one-good) model in closed
-- rational form; the cost-bound bridge to the First Welfare Theorem.
module SraffaOver (good : Set) (carrier : Set) (ord : OrderedField carrier) where
  open OrderedField ord
  open OrderedFieldLaws carrier ord
  open FieldSumOver carrier ord

  -- The technique enters as two plain functions (the record form with
  -- module parameters does not survive the backend): inputOf i j is the
  -- input of good i needed per unit of good j; labourOf j the direct
  -- labour per unit.

  -- the cost of sector j's inputs at prices p
  inputCost : (goods : List good) (inputOf : good → good → carrier) (p : good → carrier) (j : good) → carrier
  inputCost goods inputOf p j = sumB (map (λ i → p i ⊙ inputOf i j) goods)
  {-# COMPILE AGDA2HS inputCost #-}

  -- Sraffa ch. II: the price equations.  At rate of profit r and wage w,
  -- the price of every good equals its cost of production: inputs at
  -- their prices grossed up by the uniform rate, plus wages.
  -- Velupillai's point, made formal: a price system is a decidable
  -- VERIFICATION, not an existence statement.
  @0 IsPriceSystem : (goods : List good) (inputOf : good → good → carrier) (labourOf : good → carrier) →
    (r w : carrier) (p : good → carrier) → Type
  IsPriceSystem goods inputOf labourOf r w p =
    (j : good) → p j ≡ ((oneF ⊕ r) ⊙ inputCost goods inputOf p j) ⊕ (w ⊙ labourOf j)

  -- sRate ⊕ (oneF ⊖ sRate) ≡ oneF: the complementary-difference identity (the
  -- heart of every "profit plus wage = net product" computation).
  @0 subAdd : (sRate : carrier) → sRate ⊕ (oneF ⊖ sRate) ≡ oneF
  subAdd sRate =
    begin
      sRate ⊕ (oneF ⊖ sRate)
    ≡⟨ cong (λ k → sRate ⊕ k) (⊖-def oneF sRate) ⟩
      sRate ⊕ (oneF ⊕ (zeroF ⊖ sRate))
    ≡⟨ sym (⊕-assoc sRate oneF (zeroF ⊖ sRate)) ⟩
      (sRate ⊕ oneF) ⊕ (zeroF ⊖ sRate)
    ≡⟨ cong (λ k → k ⊕ (zeroF ⊖ sRate)) (⊕-comm sRate oneF) ⟩
      (oneF ⊕ sRate) ⊕ (zeroF ⊖ sRate)
    ≡⟨ ⊕-assoc oneF sRate (zeroF ⊖ sRate) ⟩
      oneF ⊕ (sRate ⊕ (zeroF ⊖ sRate))
    ≡⟨ cong (λ k → oneF ⊕ k) selfNeg ⟩
      oneF ⊕ zeroF
    ≡⟨ ⊕-0 oneF ⟩
      oneF
    ∎
    where
    selfNeg : sRate ⊕ (zeroF ⊖ sRate) ≡ zeroF
    selfNeg = trans (sym (⊖-def sRate sRate)) (⊖-self sRate)

  -- **The corn model in closed form** (Sraffa ch. I; Velupillai: the
  -- prices are computable, rational in the data).  With input α per unit
  -- corn, labour `lab` per unit, rate r, wage w, and d = 1 - (1+r)·α:
  -- the price solving  price = (1+r)·(α·price) + w·lab  is  (w·lab)/d.
  @0 cornSolution : (α lab w r d : carrier) →
    d ≡ (oneF ⊖ ((oneF ⊕ r) ⊙ α)) → ((d ≡ zeroF) → ⊥) →
    (w ⊙ lab) ⊙ inv d ≡
      ((oneF ⊕ r) ⊙ α) ⊙ ((w ⊙ lab) ⊙ inv d) ⊕ (w ⊙ lab)
  cornSolution α lab w r d hd d≠0 = sym main
    where
    sRate : carrier
    sRate = (oneF ⊕ r) ⊙ α

    dInv : d ⊙ inv d ≡ oneF
    dInv = trans (⊙-comm d (inv d)) (inv-cancel d d≠0)

    fact1 : sRate ⊙ ((w ⊙ lab) ⊙ inv d) ≡ (w ⊙ lab) ⊙ (inv d ⊙ sRate)
    fact1 = trans (⊙-comm sRate ((w ⊙ lab) ⊙ inv d)) (⊙-assoc (w ⊙ lab) (inv d) sRate)

    fact2 : (w ⊙ lab) ≡ (w ⊙ lab) ⊙ (d ⊙ inv d)
    fact2 = trans (sym (⊙-1ʳ (w ⊙ lab))) (cong (λ k → (w ⊙ lab) ⊙ k) (sym dInv))

    lemDistr : (inv d ⊙ sRate) ⊕ (d ⊙ inv d) ≡ inv d ⊙ (sRate ⊕ d)
    lemDistr =
      trans (cong (λ k → (inv d ⊙ sRate) ⊕ k) dInv)
        (trans (cong (λ k → (inv d ⊙ sRate) ⊕ k) (sym (inv-cancel d d≠0)))
          (sym (⊙-distr (inv d) sRate d)))

    key : sRate ⊕ d ≡ oneF
    key = trans (cong (λ k → sRate ⊕ k) hd) (subAdd sRate)

    main : sRate ⊙ ((w ⊙ lab) ⊙ inv d) ⊕ (w ⊙ lab) ≡ (w ⊙ lab) ⊙ inv d
    main =
      begin
        sRate ⊙ ((w ⊙ lab) ⊙ inv d) ⊕ (w ⊙ lab)
      ≡⟨ cong₂ _⊕_ fact1 fact2 ⟩
        ((w ⊙ lab) ⊙ (inv d ⊙ sRate)) ⊕ ((w ⊙ lab) ⊙ (d ⊙ inv d))
      ≡⟨ sym (⊙-distr (w ⊙ lab) (inv d ⊙ sRate) (d ⊙ inv d)) ⟩
        (w ⊙ lab) ⊙ ((inv d ⊙ sRate) ⊕ (d ⊙ inv d))
      ≡⟨ cong (λ k → (w ⊙ lab) ⊙ k) lemDistr ⟩
        (w ⊙ lab) ⊙ (inv d ⊙ (sRate ⊕ d))
      ≡⟨ cong (λ k → (w ⊙ lab) ⊙ (inv d ⊙ k)) key ⟩
        (w ⊙ lab) ⊙ (inv d ⊙ oneF)
      ≡⟨ cong (λ k → (w ⊙ lab) ⊙ k) (⊙-1ʳ (inv d)) ⟩
        (w ⊙ lab) ⊙ inv d
      ∎

  -- **The corn wage-profit frontier** (numéraire: the corn price is 1):
  -- 1 = (1+r)·α + w·lab has the solution w = (1 - (1+r)·α)/lab -- the
  -- linear classical frontier between the wage and the rate of profit.
  @0 cornWage : (α lab r : carrier) → ((lab ≡ zeroF) → ⊥) →
    oneF ≡ (((oneF ⊕ r) ⊙ α) ⊕ ((((oneF ⊖ ((oneF ⊕ r) ⊙ α)) ⊙ inv lab) ⊙ lab)))
  cornWage α lab r lab≠0 = sym chain
    where
    sRate : carrier
    sRate = (oneF ⊕ r) ⊙ α

    chain : sRate ⊕ (((oneF ⊖ sRate) ⊙ inv lab) ⊙ lab) ≡ oneF
    chain =
      begin
        sRate ⊕ (((oneF ⊖ sRate) ⊙ inv lab) ⊙ lab)
      ≡⟨ cong (λ k → sRate ⊕ k) (⊙-assoc (oneF ⊖ sRate) (inv lab) lab) ⟩
        sRate ⊕ ((oneF ⊖ sRate) ⊙ (inv lab ⊙ lab))
      ≡⟨ cong (λ k → sRate ⊕ ((oneF ⊖ sRate) ⊙ k)) (inv-cancel lab lab≠0) ⟩
        sRate ⊕ ((oneF ⊖ sRate) ⊙ oneF)
      ≡⟨ cong (λ k → sRate ⊕ k) (⊙-1ʳ (oneF ⊖ sRate)) ⟩
        sRate ⊕ (oneF ⊖ sRate)
      ≡⟨ subAdd sRate ⟩
        oneF
      ∎

  -- **THE BRIDGE TO THE FIRST WELFARE THEOREM**: at a Sraffa price system
  -- with nonnegative data, every sector's input cost is covered by its
  -- revenue -- exactly the cost-bound hypothesis `firstWelfareTheorem`
  -- consumes.  Sraffa prices SUPPORT production, and unlike the Second
  -- Welfare Theorem's supporting prices, NO separation theorem is
  -- needed to produce them: the "classical" route to the welfare
  -- theorem is constructive; the neoclassical route is not.
  @0 sraffaCostBound : (goods : List good) (inputOf : good → good → carrier) (labourOf : good → carrier) →
    (r w : carrier) (p : good → carrier) →
    IsPriceSystem goods inputOf labourOf r w p →
    zeroF ≤F r → zeroF ≤F w →
    ((i j : good) → zeroF ≤F inputOf i j) →
    ((j : good) → zeroF ≤F labourOf j) →
    ((i : good) → zeroF ≤F p i) →
    (j : good) → inputCost goods inputOf p j ≤F p j
  sraffaCostBound goods inputOf labourOf r w p ps hr hw hinn hlnn hpnn j =
    subst (λ k → inputCost goods inputOf p j ≤F k) (sym (ps j)) le
    where
    C : carrier
    C = inputCost goods inputOf p j

    0≤C : zeroF ≤F C
    0≤C = subst (λ k → k ≤F C) (sumB-const-zero goods)
      (sumB-le (λ i → zeroF) (λ i → p i ⊙ inputOf i j) goods
        (λ i → subst (λ k → k ≤F p i ⊙ inputOf i j) (⊙-0 (inputOf i j))
          (≤F-⊙-mono zeroF (p i) (inputOf i j) (hinn i j) (hpnn i))))

    rC≥0 : zeroF ≤F r ⊙ C
    rC≥0 = subst (λ k → k ≤F r ⊙ C) (⊙-0ʳ r) (⊙-monoˡ r zeroF C hr 0≤C)

    wl≥0 : zeroF ≤F w ⊙ labourOf j
    wl≥0 = subst (λ k → k ≤F w ⊙ labourOf j) (⊙-0ʳ w)
      (⊙-monoˡ w zeroF (labourOf j) hw (hlnn j))

    K≥0 : zeroF ≤F (r ⊙ C) ⊕ (w ⊙ labourOf j)
    K≥0 = ≤F-trans zeroF (zeroF ⊕ (w ⊙ labourOf j)) ((r ⊙ C) ⊕ (w ⊙ labourOf j))
      (subst (λ k → zeroF ≤F k) (sym (zL (w ⊙ labourOf j))) wl≥0)
      (≤F-⊕-mono zeroF (r ⊙ C) (w ⊙ labourOf j) rC≥0)

    C≤ : C ≤F C ⊕ ((r ⊙ C) ⊕ (w ⊙ labourOf j))
    C≤ = subst (λ k → k ≤F C ⊕ ((r ⊙ C) ⊕ (w ⊙ labourOf j))) (⊕-0 C)
      (≤⊕MonoL zeroF ((r ⊙ C) ⊕ (w ⊙ labourOf j)) C K≥0)

    le : C ≤F ((oneF ⊕ r) ⊙ C) ⊕ (w ⊙ labourOf j)
    le = subst (λ k → C ≤F k)
      (sym (trans (cong (λ k → k ⊕ (w ⊙ labourOf j))
                       (trans (⊙-distrʳ oneF r C) (cong (λ k → k ⊕ (r ⊙ C)) (⊙-1 C))))
                  (⊕-assoc C (r ⊙ C) (w ⊙ labourOf j))))
      C≤


module SavingOver (carrier : Set) (ord : OrderedField carrier) where
  open OrderedField ord

  open OrderedFieldLaws carrier ord


  sumF : List carrier → carrier
  sumF []       = zeroF
  sumF (x ∷ xs) = x ⊕ sumF xs
  {-# COMPILE AGDA2HS sumF #-}

  -- The lottery hypotheses, separated from the (compiled) data.
  @0 IsLottery : Lottery carrier → Type
  IsLottery l = (All (λ p → zeroF ≤F p) (Lottery.probs l)) ×
                (sumF (Lottery.probs l) ≡ oneF) ×
                (lengthNat (Lottery.probs l) ≡ lengthNat (Lottery.outcomes l))

  lotteryExpect : (carrier → carrier) → Lottery carrier → carrier
  lotteryExpect f l = sumF (zipWith (λ p y → p ⊙ f y) (Lottery.probs l) (Lottery.outcomes l))
  {-# COMPILE AGDA2HS lotteryExpect #-}

  meanIncome : Lottery carrier → carrier
  meanIncome l = lotteryExpect (λ y → y) l
  {-# COMPILE AGDA2HS meanIncome #-}

  expectedMarginalUtility : (carrier → carrier) → Lottery carrier → carrier → carrier
  expectedMarginalUtility du l s = lotteryExpect (λ y → du (s ⊕ y)) l
  {-# COMPILE AGDA2HS expectedMarginalUtility #-}

  eulerResidualCertain : (carrier → carrier) → carrier → Lottery carrier → carrier → carrier
  eulerResidualCertain du w l s = du (s ⊕ meanIncome l) ⊖ du (w ⊖ s)
  {-# COMPILE AGDA2HS eulerResidualCertain #-}

  eulerResidualRisky : (carrier → carrier) → carrier → Lottery carrier → carrier → carrier
  eulerResidualRisky du w l s = expectedMarginalUtility du l s ⊖ du (w ⊖ s)
  {-# COMPILE AGDA2HS eulerResidualRisky #-}

  -- Prudence as convexity of the marginal utility (midpoint form; sufficient for the
  -- fair lottery, which is the instance the Lean file computes with).
  @0 Convex : (carrier → carrier) → Type
  Convex g = ∀ x y → g (half ⊙ x ⊕ half ⊙ y) ≤F half ⊙ g x ⊕ half ⊙ g y

  one two three : carrier
  one   = oneF
  two   = one ⊕ one
  three = two ⊕ one

  @0 half≥0 : zeroF ≤F half
  half≥0 = 0≤half

  -- The concrete lottery of the Lean file: a fair coin over {1, 3}, mean 2.
  logLottery : Lottery carrier
  logLottery = record { probs = half ∷ half ∷ []; outcomes = oneF ∷ (oneF ⊕ oneF ⊕ oneF) ∷ [] }
  {-# COMPILE AGDA2HS logLottery #-}

  @0 logLotteryOK : IsLottery logLottery
  logLotteryOK = allCons {{half≥0}} {{allCons {{half≥0}} {{allNil}}}} ,
                 trans (cong (half ⊕_) (⊕-0 half)) half-half , refl

  @0 mulOne : (x : carrier) → x ⊙ one ≡ x
  mulOne x = trans (⊙-comm x oneF) (⊙-1 x)

  @0 ⊕0l : (x : carrier) → zeroF ⊕ x ≡ x
  ⊕0l x = trans (⊕-comm zeroF x) (⊕-0 x)

  -- half * three = (half * one + half * one) + half * one = (half + half) + half = 1 + half
  @0 half*three : half ⊙ three ≡ one ⊕ half
  half*three =
    begin
      half ⊙ three
    ≡⟨ ⊙-distr half two one ⟩
      half ⊙ two ⊕ half ⊙ one
    ≡⟨ cong (λ k → k ⊕ half ⊙ one) (⊙-distr half one one) ⟩
      (half ⊙ one ⊕ half ⊙ one) ⊕ half ⊙ one
    ≡⟨ cong (λ k → (k ⊕ half ⊙ one) ⊕ half ⊙ one) (mulOne half) ⟩
      (half ⊕ half ⊙ one) ⊕ half ⊙ one
    ≡⟨ cong (λ k → (half ⊕ k) ⊕ half ⊙ one) (mulOne half) ⟩
      (half ⊕ half) ⊕ half ⊙ one
    ≡⟨ cong (λ k → (half ⊕ half) ⊕ k) (mulOne half) ⟩
      (half ⊕ half) ⊕ half
    ≡⟨ cong (λ k → k ⊕ half) half-half ⟩
      one ⊕ half
    ∎

  -- meanIncome logLottery = 2  (Lean: logLottery_meanIncome)
  @0 logLotteryMeanIncome : meanIncome logLottery ≡ two
  logLotteryMeanIncome =
    begin
      half ⊙ one ⊕ (half ⊙ three ⊕ zeroF)
    ≡⟨ cong (λ k → half ⊙ one ⊕ k) (⊕-0 (half ⊙ three)) ⟩
      half ⊙ one ⊕ half ⊙ three
    ≡⟨ cong (λ k → k ⊕ half ⊙ three) (mulOne half) ⟩
      half ⊕ half ⊙ three
    ≡⟨ cong (λ k → half ⊕ k) half*three ⟩
      half ⊕ (one ⊕ half)
    ≡⟨ cong (λ k → half ⊕ k) (⊕-comm one half) ⟩
      half ⊕ (half ⊕ one)
    ≡⟨ sym (⊕-assoc half half one) ⟩
      (half ⊕ half) ⊕ one
    ≡⟨ cong (λ k → k ⊕ one) half-half ⟩
      one ⊕ one
    ∎

  -- Jensen's inequality at the fair lottery (Lean: marginalUtility_mean_le_expected,
  -- specialised to logLottery at saving level 0): the precautionary motive.
  @0 marginalUtilityMean≤expected : (du : carrier → carrier) → Convex du →
    du (zeroF ⊕ meanIncome logLottery) ≤F expectedMarginalUtility du logLottery zeroF
  marginalUtilityMean≤expected du cv = subst (λ v → du v ≤F expectedMarginalUtility du logLottery zeroF) (sym arg) goal
    where
    -- the midpoint of 0 + 1 and 0 + 3 is 0 + meanIncome
    arg : zeroF ⊕ meanIncome logLottery ≡ half ⊙ (zeroF ⊕ one) ⊕ half ⊙ (zeroF ⊕ three)
    arg =
      begin
        zeroF ⊕ meanIncome logLottery
      ≡⟨ cong (λ k → zeroF ⊕ k) logLotteryMeanIncome ⟩
        zeroF ⊕ two
      ≡⟨ ⊕0l two ⟩
        two
      ≡⟨ sym chain ⟩
        half ⊙ (zeroF ⊕ one) ⊕ half ⊙ (zeroF ⊕ three)
      ∎
      where
      chain : half ⊙ (zeroF ⊕ one) ⊕ half ⊙ (zeroF ⊕ three) ≡ two
      chain =
        begin
          half ⊙ (zeroF ⊕ one) ⊕ half ⊙ (zeroF ⊕ three)
        ≡⟨ cong₂ (λ a b → a ⊕ b) (trans (cong (half ⊙_) (⊕0l one)) (mulOne half)) (cong (half ⊙_) (⊕0l three)) ⟩
          half ⊕ half ⊙ three
        ≡⟨ cong (λ k → half ⊕ k) half*three ⟩
          half ⊕ (one ⊕ half)
        ≡⟨ cong (λ k → half ⊕ k) (⊕-comm one half) ⟩
          half ⊕ (half ⊕ one)
        ≡⟨ sym (⊕-assoc half half one) ⟩
          (half ⊕ half) ⊕ one
        ≡⟨ cong (λ k → k ⊕ one) half-half ⟩
          one ⊕ one
        ∎

    goal : du (half ⊙ (zeroF ⊕ one) ⊕ half ⊙ (zeroF ⊕ three)) ≤F expectedMarginalUtility du logLottery zeroF
    goal = subst (λ v → du (half ⊙ (zeroF ⊕ one) ⊕ half ⊙ (zeroF ⊕ three)) ≤F v) rhs (cv (zeroF ⊕ one) (zeroF ⊕ three))
      where
      rhs : half ⊙ du (zeroF ⊕ one) ⊕ half ⊙ du (zeroF ⊕ three) ≡ expectedMarginalUtility du logLottery zeroF
      rhs =
        begin
          half ⊙ du (zeroF ⊕ one) ⊕ half ⊙ du (zeroF ⊕ three)
        ≡⟨ sym (cong (λ k → half ⊙ du (zeroF ⊕ one) ⊕ k) (⊕-0 (half ⊙ du (zeroF ⊕ three)))) ⟩
          half ⊙ du (zeroF ⊕ one) ⊕ (half ⊙ du (zeroF ⊕ three) ⊕ zeroF)
        ∎

  -- Precautionary saving, Euler-residual form (Lean: precautionary_saving).
  @0 StrictAnti : (carrier → carrier) → Type
  StrictAnti Φ = ∀ x y → x <F y → Φ y <F Φ x

  @0 precautionarySaving : (ΦC ΦR : carrier → carrier) → StrictAnti ΦR → (sC sR : carrier) →
    ΦC sC ≤F ΦR sC → ΦC sC ≡ zeroF → ΦR sR ≡ zeroF → sC ≤F sR
  precautionarySaving ΦC ΦR anti sC sR pre hC hR = notLt≤ sC sR hyp
    where
    hyp : ¬ (sR <F sC)
    hyp (lt , ne) = lt¬≤ (anti sR sC (lt , ne)) le
      where
      -- ΦR sR = 0 = ΦC sC ≤F ΦR sC
      le : ΦR sR ≤F ΦR sC
      le = subst (λ v → v ≤F ΦR sC) (trans hC (sym hR)) pre

  -- Precautionary saving for actual maximizers (Lean: precautionary_saving_optimal).
  -- The two first-order conditions, which Mathlib derives from `IsLocalMax` via
  -- `deriv_eq_zero` and the identification of the derivative with the residual,
  -- enter as hypotheses.
  @0 precautionarySavingOptimal : (LocalMax : (carrier → carrier) → carrier → Type) →
    (V VC ΦR ΦC : carrier → carrier) →
    (du : carrier → carrier) → StrictAnti ΦR →
    (@0 focC : (s : carrier) → LocalMax VC s → ΦC s ≡ zeroF) →
    (@0 focR : (s : carrier) → LocalMax V s → ΦR s ≡ zeroF) →
    (sC sR : carrier) → LocalMax VC sC → LocalMax V sR → ΦC sC ≤F ΦR sC → sC ≤F sR
  precautionarySavingOptimal LocalMax V VC ΦR ΦC du anti focC focR sC sR mC mR pre =
    precautionarySaving ΦC ΦR anti sC sR pre (focC sC mC) (focR sR mR)

------------------------------------------------------------------------
-- 7. Constructive computable economics: Malthus, Velupillai, Turchin
--
-- A full port of the Malthusian labour economy of JohnChristianD's
-- Soft-TO-A2C-minGRU (MalthusianLabourMonolith.agda): its dyadic carrier,
-- its real frame, its labour-capacity accounting, its state-and-flow
-- ontology with the conservation laws, its ledgers, its elite
-- overproduction, its Delay search for the first labour shortage, and its
-- coinductive trajectory.  The upstream file states its quantities as
-- Dedekind cuts over a dyadic carrier whose *equality consumes function
-- extensionality* (it imports Haskell.Law.Extensionality as its one
-- allowed use) and whose cut apparatus needs dependent funext, which it
-- purged.  In the present combination of axioms both routes are closed:
-- section 2 proves lemma29, CT plus any function extensionality is
-- refutable.  So the reals of this port are the intensional dyadic names of
-- section 5 -- no cuts, no powersets, no quotients, no truncation interface
-- -- and the equality of quantities is the proof-relevant setoid Dq
-- (mutual ≤ on cross-multiplied numerators) instead of the extensional
-- equality of Dedekind cuts.
--
-- Sources: T. R. Malthus (geometric population against arithmetic land);
-- K. V. Velupillai, Computable Economics (economies as programs: no
-- algorithm decides equilibrium); P. Turchin, structural-demographic theory
-- (elite overproduction); the repository above for the state space, its
-- conservation laws, and its coinductive time.

------------------------------------------------------------------------
-- 7.0 Natural-number groundwork

leB : Nat → Nat → Bool
leB u v = ltNat u v || eqNat u v

eqNat→≡ : (u v : Nat) → eqNat u v ≡ True → u ≡ v
eqNat→≡ zero    zero    h = refl
eqNat→≡ zero    (suc v) h = magic (exFalso h refl)
eqNat→≡ (suc u) zero    h = magic (exFalso h refl)
eqNat→≡ (suc u) (suc v) h = cong suc (eqNat→≡ u v h)

≡→eqNat : (u v : Nat) → u ≡ v → eqNat u v ≡ True
≡→eqNat u .u refl = eqNat-refl u

ltTrue→< : (u v : Nat) → ltNat u v ≡ True → u <ᴺ v
ltTrue→< zero    zero    h = magic (exFalso h refl)
ltTrue→< zero    (suc v) h = s≤s z≤n
ltTrue→< (suc u) zero    h = magic (exFalso h refl)
ltTrue→< (suc u) (suc v) h = s≤s (ltTrue→< u v h)

<→ltTrue : (u v : Nat) → u <ᴺ v → ltNat u v ≡ True
<→ltTrue zero    zero    ()
<→ltTrue zero    (suc v) (s≤s z≤n) = refl
<→ltTrue (suc u) zero    ()
<→ltTrue (suc u) (suc v) (s≤s p) = <→ltTrue u v p

≤-cases : (u v : Nat) → u ≤ v → Either (u ≡ v) (u <ᴺ v)
≤-cases zero    zero    p             = Left refl
≤-cases zero    (suc v) z≤n           = Right (s≤s z≤n)
≤-cases (suc u) zero    ()
≤-cases (suc u) (suc v) (s≤s p) with ≤-cases u v p
... | Left  e = Left (cong suc e)
... | Right l = Right (s≤s l)

leB-refl : (u : Nat) → leB u u ≡ True
leB-refl zero    = refl
leB-refl (suc u) = leB-refl u

leB→≤ : (u v : Nat) → leB u v ≡ True → u ≤ v
leB→≤ u v h = caseBool (ltNat u v)
  (λ t → <ᴺ-≤ (ltTrue→< u v t))
  (λ f → subst (λ w → u ≤ w) (eqNat→≡ u v (orFalse h f)) (≤-refl u))

≤→leB : (u v : Nat) → u ≤ v → leB u v ≡ True
≤→leB u v p with ≤-cases u v p
... | Left  refl = leB-refl u
... | Right l    = ||-leftTrue (ltNat u v) (eqNat u v) (<→ltTrue u v l)

ile-pos-le : (u v : Nat) → u ≤ v → ile (pos u) (pos v) ≡ True
ile-pos-le u v p with ≤-cases u v p
... | Left  refl = ||-rightTrue (ltNat u u) (eqNat u u) (eqNat-refl u)
... | Right l    = ||-leftTrue (ltNat u v) (eqNat u v) (<→ltTrue u v l)

sucInj : (x y : Nat) → suc x ≡ suc y → x ≡ y
sucInj x .x refl = refl

≤-pred : (a b : Nat) → suc a ≤ suc b → a ≤ b
≤-pred a b (s≤s p) = p

≤-not-suc : (n m : Nat) → n ≤ suc m → eqNat n (suc m) ≡ False → n ≤ m
≤-not-suc n m le ne with ≤-cases n (suc m) le
... | Left  e = magic (exFalso (≡→eqNat n (suc m) e) ne)
... | Right l = ≤-pred n m l

two≤one : suc (suc zero) ≤ suc zero → ⊥
two≤one (s≤s ())

one≤two : suc zero ≤ suc (suc zero)
one≤two = s≤s z≤n

mulNat-monoʳ : (u v w : Nat) → u ≤ v → mulNat u w ≤ mulNat v w
mulNat-monoʳ zero    v       w p = z≤n
mulNat-monoʳ (suc u) (suc v) w (s≤s p) = ≤-+l w (mulNat-monoʳ u v w p)

mulNat-monoˡ : (u v w : Nat) → u ≤ v → mulNat w u ≤ mulNat w v
mulNat-monoˡ u v w p =
  subst (λ y → mulNat w u ≤ y) (mulNat-comm v w)
        (subst (λ x → x ≤ mulNat v w) (sym (mulNat-comm w u))
               (mulNat-monoʳ u v w p))

mul2-double : (t : Nat) → mulNat 2 t ≡ t + t
mul2-double t = cong (λ w → t + w) (addNat-idʳ t)

mul2-suc : (t : Nat) → mulNat 2 (suc t) ≡ (mulNat 2 t) + 2
mul2-suc t =
  trans (cong (λ w → mulNat 2 w) (sym (add1 t)))
        (mulNat-distributeˡ-addNat 2 t 1)

mulSwap : (x P : Nat) → mulNat x (mulNat 2 P) ≡ mulNat 2 (mulNat x P)
mulSwap x P =
  trans (mulNat-comm x (mulNat 2 P))
    (trans (mulNat-assoc 2 P x) (cong (λ w → mulNat 2 w) (mulNat-comm P x)))

pow2N-ge1 : (n : Nat) → 1 ≤ pow2N n
pow2N-ge1 zero    = s≤s z≤n
pow2N-ge1 (suc n) = ≤-trans (x≤x+1 1) (mulNat-monoˡ 1 (pow2N n) 2 (pow2N-ge1 n))

pow2N≥suc : (n : Nat) → suc n ≤ pow2N n
pow2N≥suc zero    = s≤s z≤n
pow2N≥suc (suc n) =
  subst (λ w → suc (suc n) ≤ w) (sym (mul2-double (pow2N n)))
    (≤-trans (subst (λ w → w ≤ (pow2N n + 1)) (add1 (suc n)) (≤-+r 1 (pow2N≥suc n)))
             (≤-+l (pow2N n) (pow2N-ge1 n)))

addMono0 : (x y : Nat) → x ≤ addNat x y
addMono0 zero    y = z≤n
addMono0 (suc x) y = s≤s (addMono0 x y)

bit≤1 : (b : Bool) → (if b then 1 else 0) ≤ 1
bit≤1 b = caseBool b
  (λ t → subst (λ w → w ≤ 1) (sym (ifTrueEqThen b {1} {0} t)) (≤-refl 1))
  (λ f → subst (λ w → w ≤ 1) (sym (ifFalseEqElse b {1} {0} f)) z≤n)

-- The builtin subtraction matches on its second argument (n - zero = n,
-- zero - suc m = zero, suc n - suc m = n - m), so every proof about it
-- splits on the subtrahend.
monus-le-self : (t d : Nat) → monusNat t d ≤ t
monus-le-self t       zero    = ≤-refl t
monus-le-self zero    (suc d) = z≤n
monus-le-self (suc t) (suc d) = ≤-trans (monus-le-self t d) (x≤x+1 t)

monus-mono : (a c d : Nat) → a ≤ c → monusNat a d ≤ monusNat c d
monus-mono a        c       zero    p = p
monus-mono zero    c       (suc d) p = z≤n
monus-mono (suc a) zero    (suc d) ()
monus-mono (suc a) (suc c) (suc d) (s≤s p) = monus-mono a c d p

monus-anti2 : (c b d : Nat) → d ≤ b → monusNat c b ≤ monusNat c d
monus-anti2 c        zero    zero    p       = ≤-refl c
monus-anti2 c        zero    (suc d) ()
monus-anti2 c        (suc b) zero    p       = monus-le-self c (suc b)
monus-anti2 zero    (suc b) (suc d) p       = z≤n
monus-anti2 (suc c) (suc b) (suc d) (s≤s p) = monus-anti2 c b d p

monus-mono2 : (a c b d : Nat) → a ≤ c → d ≤ b → monusNat a b ≤ monusNat c d
monus-mono2 a c b d ac db = ≤-trans (monus-mono a c b ac) (monus-anti2 c b d db)

monus-le : (u v w : Nat) → addNat u w ≤ v → u ≤ monusNat v w
monus-le u       v       zero    h = subst (λ k → k ≤ v) (addNat-idʳ u) h
monus-le zero    zero    (suc w) ()
monus-le (suc u) zero    (suc w) ()
monus-le u       (suc v) (suc w) h with ≤-cases (addNat u (suc w)) (suc v) h
... | Left e =
  monus-le u v w
    (subst (λ k → addNat u w ≤ k)
           (sucInj (addNat u w) v (trans (sym (addNat-suc u w)) e))
           (≤-refl (addNat u w)))
... | Right l =
  monus-le u v w (<ᴺ-≤ (subst (λ k → k ≤ v) (addNat-suc u w) (≤-pred _ _ l)))

------------------------------------------------------------------------
-- 7.1 The intensional dyadic rationals (the runtime carrier)

record Dy : Type where
  no-eta-equality
  constructor MkDy
  pattern
  field
    dnum : Integer
    dexp : Nat
open Dy public
{-# COMPILE AGDA2HS Dy #-}

-- Two to the exponent, as runtime code: the library's _^_ is GHC's (^),
-- so no Nat-pattern recursion is needed anywhere in the compiled carrier.
pow2I : Nat → Integer
pow2I n = 2 ^ n
{-# COMPILE AGDA2HS pow2I #-}

-- The strict order on quantities, cross-multiplied (the repo's
-- dyadicLessBool).  Both arguments are scaled to the common exponent
-- k+l, so no normalisation is needed and no proof of lowest terms.
dLtB : Dy → Dy → Bool
dLtB (MkDy m k) (MkDy n l) = m * pow2I l < n * pow2I k
{-# COMPILE AGDA2HS dLtB #-}

-- The non-strict order (the repo's dyadicLessEqual = not (right < left)).
dLe : Dy → Dy → Bool
dLe x y = not (dLtB y x)
{-# COMPILE AGDA2HS dLe #-}

zeroDy oneDy twoDy : Dy
zeroDy = MkDy 0 zero
oneDy  = MkDy 1 zero
twoDy  = MkDy 2 zero
{-# COMPILE AGDA2HS zeroDy #-}
{-# COMPILE AGDA2HS oneDy #-}
{-# COMPILE AGDA2HS twoDy #-}

nnDy : Dy → Bool
nnDy d = dLe zeroDy d
{-# COMPILE AGDA2HS nnDy #-}

natDy : Nat → Dy
natDy n = MkDy (fromIntegral n) zero
{-# COMPILE AGDA2HS natDy #-}

dAdd : Dy → Dy → Dy
dAdd (MkDy m k) (MkDy n l) = MkDy (m * pow2I l + n * pow2I k) (k + l)
{-# COMPILE AGDA2HS dAdd #-}

dNeg : Dy → Dy
dNeg (MkDy m k) = MkDy (negate m) k
{-# COMPILE AGDA2HS dNeg #-}

dSub : Dy → Dy → Dy
dSub x y = dAdd x (dNeg y)
{-# COMPILE AGDA2HS dSub #-}

dMul : Dy → Dy → Dy
dMul (MkDy m k) (MkDy n l) = MkDy (m * n) (k + l)
{-# COMPILE AGDA2HS dMul #-}

-- The repo's dyadicPositivePart.
dPos : Dy → Dy
dPos value = if dLtB value zeroDy then zeroDy else value
{-# COMPILE AGDA2HS dPos #-}

-- The intensional equality of quantities: mutual ≤.  The upstream repo
-- consumes function extensionality to identify its Dedekind cuts (and had
-- to purge PropExt besides); here the conservation laws of the economy are
-- Dq certificates, and no extensional principle is consumed anywhere.
Dq : Dy → Dy → Type
Dq x y = (dLe x y ≡ True) × (dLe y x ≡ True)

-- The setoid structure of Dq.  (Upstream got reflexivity from its
-- lowest-terms normaliser and identity from funext; the intensional
-- carrier states both as the pair of order facts.)
Dq-sym : {x y : Dy} → Dq x y → Dq y x
Dq-sym (a , b) = (b , a)

------------------------------------------------------------------------
-- 7.2 Names for dyadic rationals (the reals of the model)

dmStep : (b : Nat) → Nat × Nat → Nat × Nat
dmStep b (q , r) = if eqNat (suc r) b then (suc q , zero) else (q , suc r)

longDiv : (a b : Nat) → Nat × Nat
longDiv zero    b = zero , zero
longDiv (suc a) b = dmStep b (longDiv a b)

divQuot : (a b : Nat) → Nat
divQuot a b = fst (longDiv a b)

divRem : (a b : Nat) → Nat
divRem a b = snd (longDiv a b)

divByOne : (a : Nat) → longDiv a 1 ≡ (a , zero)
divByOne zero    = refl
divByOne (suc a) = trans (cong (dmStep 1) (divByOne a)) refl

mod2 : Nat → Bool
mod2 zero    = False
mod2 (suc n) = not (mod2 n)

bitsOf : Nat → Nat → Nat → Bool
bitsOf r k i = if ltNat i k then mod2 (divQuot r (pow2N (monusNat k (suc i)))) else False

partial-zero : (α : Nat → Bool) → ((i : Nat) → α i ≡ False) → (n : Nat) → partial α n ≡ zero
partial-zero α h zero    = refl
partial-zero α h (suc n) =
  trans (cong (λ w → addNat (mulNat 2 (partial α n)) w) (ifFalseEqElse (α n) {1} {0} (h n)))
    (trans (addNat-idʳ (mulNat 2 (partial α n)))
      (cong (λ w → mulNat 2 w) (partial-zero α h n)))

-- The name of a real number with integer part q and binary expansion α:
-- the level-n numerator is q·2^n + partial α n.  For q = 0 this is the nameOf
-- of section 5; the integer part is what the economics needs.
nameOfQ : (q : Nat) → (Nat → Bool) → CReal
nameOfQ q α = real loN hiN (le , (λ n → nestL n , nestR n) , width)
  where
  X : Nat → Nat
  X n = addNat (mulNat q (pow2N n)) (partial α n)

  loN : Nat → Integer
  loN n = pos (X n)

  hiN : Nat → Integer
  hiN n = pos (suc (X n))

  B : Nat → Nat
  B n = if α n then 1 else 0

  -- X (suc n) = 2 · X n + [α n]
  X-step : (n : Nat) → X (suc n) ≡ addNat (mulNat 2 (X n)) (B n)
  X-step n =
    trans (cong (λ w → addNat w (addNat (mulNat 2 (partial α n)) (B n)))
             (mulSwap q (pow2N n)))
      (trans (sym (addNat-assoc (mulNat 2 (mulNat q (pow2N n))) (mulNat 2 (partial α n)) (B n)))
        (cong (λ w → addNat w (B n))
          (sym (mulNat-distributeˡ-addNat 2 (mulNat q (pow2N n)) (partial α n)))))

  le : (n : Nat) → ile (loN n) (hiN n) ≡ True
  le n = ile-suc (X n)

  nestL : (n : Nat) → ile (mulInteger (pos 2) (loN n)) (loN (suc n)) ≡ True
  nestL n = ile-pos-le (mulNat 2 (X n)) (X (suc n))
    (subst (λ w → mulNat 2 (X n) ≤ w) (sym (X-step n)) (addMono0 (mulNat 2 (X n)) (B n)))

  nestR : (n : Nat) → ile (hiN (suc n)) (mulInteger (pos 2) (hiN n)) ≡ True
  nestR n =
    ile-pos-le (suc (X (suc n))) (mulNat 2 (suc (X n)))
      (subst (λ w → suc w ≤ mulNat 2 (suc (X n))) (sym (X-step n))
        (subst (λ w → w ≤ mulNat 2 (suc (X n))) (addNat-suc (mulNat 2 (X n)) (B n))
          (subst (λ w → addNat (mulNat 2 (X n)) (suc (B n)) ≤ w) (sym (mul2-suc (X n)))
            (≤-+l (mulNat 2 (X n)) (s≤s (bit≤1 (α n)))))))

  width : (n : Nat) → ile (hiN n) (addInteger (loN n) (pos 1)) ≡ True
  width n = subst (λ w → ile (pos (suc (X n))) w ≡ True)
    (sym (cong (λ k → pos k) (add1 (X n))))
    (ile-refl (pos (suc (X n))))

-- The dyadic rational a/2^k as a name: integer part a div 2^k, binary
-- expansion the k bits of the remainder.
nameOfDy : (a k : Nat) → CReal
nameOfDy a k = nameOfQ (divQuot a (pow2N k)) (bitsOf (divRem a (pow2N k)) k)

-- Integer names are exact: the level-n numerator is a·2^n.
nameOfDyInt : (a n : Nat) → CReal.lo (nameOfDy a zero) n ≡ pos (mulNat a (pow2N n))
nameOfDyInt a n =
  subst (λ w → pos (addNat (mulNat w (pow2N n)) (partial (bitsOf (divRem a 1) zero) n))
                ≡ pos (mulNat a (pow2N n)))
    (sym (cong fst (divByOne a)))
    (trans (cong (λ w → pos (addNat (mulNat a (pow2N n)) w))
             (partial-zero (bitsOf (divRem a 1) zero) (λ i → refl) n))
      (cong (λ w → pos w) (addNat-idʳ (mulNat a (pow2N n)))))

------------------------------------------------------------------------
-- 7.2b Labour-capacity accounting (the repo's LabourAccount, over Dy)

record LabourAccount : Type where
  no-eta-equality
  constructor MkLabourAccount
  field
    workers             : Nat
    hoursPerWorker      : Dy
    skillFactor         : Dy
    labourDemand        : Dy
    labourUsed          : Dy
    @0 hoursNN          : nnDy hoursPerWorker ≡ True
    @0 skillNN          : nnDy skillFactor ≡ True
    @0 demandNN         : nnDy labourDemand ≡ True
    @0 useNN            : nnDy labourUsed ≡ True
    @0 usedWithinCapacity :
      dLe labourUsed (dMul (natDy workers) (dMul hoursPerWorker skillFactor)) ≡ True
    @0 usedWithinDemand : dLe labourUsed labourDemand ≡ True
open LabourAccount public
{-# COMPILE AGDA2HS LabourAccount #-}

-- Labour capacity is W × H × S in exact dyadic arithmetic (the repo's
-- labourCapacity / labourSurplus / labourShortage).
labourCapacity : LabourAccount → Dy
labourCapacity account =
  dMul (natDy (workers account)) (dMul (hoursPerWorker account) (skillFactor account))
{-# COMPILE AGDA2HS labourCapacity #-}

labourSurplus : LabourAccount → Dy
labourSurplus account = dPos (dSub (labourCapacity account) (labourUsed account))
{-# COMPILE AGDA2HS labourSurplus #-}

labourShortage : LabourAccount → Dy
labourShortage account = dPos (dSub (labourDemand account) (labourUsed account))
{-# COMPILE AGDA2HS labourShortage #-}

-- The Ashraf-Galor Cobb-Douglas elasticity α, as a numerator over a power
-- of two: 0 < α < 1 (the repo's CobbDouglasElasticity).
record CobbDouglasElasticity : Type where
  no-eta-equality
  constructor MkCobbDouglasElasticity
  field
    elasticityNumerator : Nat
    elasticityScale     : Nat
    @0 elasticityPositive : ltNat zero elasticityNumerator ≡ True
    @0 elasticityBelowOne : ltNat elasticityNumerator (pow2N elasticityScale) ≡ True
open CobbDouglasElasticity public
{-# COMPILE AGDA2HS CobbDouglasElasticity #-}

nnCReal : CReal → Bool
nnCReal r = ile (pos 0) (CReal.lo r zero)

-- The repo's MalthusianRealParameters: each real parameter is a Dedekind
-- cut plus a certified runtime approximation.  In the intensional setting
-- one name is both: a CReal IS its own approximation, its section-5 IsName
-- certificate playing the roles of lowerEndpointSound,
-- upperEndpointSound and enclosureWidth at once, and its endpoints at
-- level n being the dyadic quantitities MkDy (lo r n) n.
record MalthusianRealParameters : Type where
  no-eta-equality
  constructor MkMalthusianRealParameters
  field
    totalFactorProductivity landQuality subsistenceIncome
      fertilityPreference childRearingTimeCost : CReal
    elasticity : CobbDouglasElasticity
    @0 tfpNN       : nnCReal totalFactorProductivity ≡ True
    @0 landNN      : nnCReal landQuality ≡ True
    @0 subsIncNN   : nnCReal subsistenceIncome ≡ True
    @0 fertNN      : nnCReal fertilityPreference ≡ True
    @0 childCostNN : nnCReal childRearingTimeCost ≡ True
open MalthusianRealParameters public
{-# COMPILE AGDA2HS MalthusianRealParameters #-}

-- The repo's MalthusianRealFrame: the evaluated real quantities of one
-- period (output per worker, real wage, observed subsistence need,
-- children per adult), again as names.
record MalthusianRealFrame : Type where
  no-eta-equality
  constructor MkMalthusianRealFrame
  field
    outputPerWorker realWage observedNeed childrenPerAdult : CReal
    @0 opwNN   : nnCReal outputPerWorker ≡ True
    @0 wageNN  : nnCReal realWage ≡ True
    @0 needNN  : nnCReal observedNeed ≡ True
    @0 childNN : nnCReal childrenPerAdult ≡ True
open MalthusianRealFrame public
{-# COMPILE AGDA2HS MalthusianRealFrame #-}

-- The dyadic endpoints of a name at a precision (the repo's
-- outputPerWorkerLower / outputPerWorkerUpper via lowerEndpoint /
-- upperEndpoint).
lowerDy : CReal → Nat → Dy
lowerDy r n = MkDy (CReal.lo r n) n
{-# COMPILE AGDA2HS lowerDy #-}

upperDy : CReal → Nat → Dy
upperDy r n = MkDy (CReal.hi r n) n
{-# COMPILE AGDA2HS upperDy #-}

outputPerWorkerLower : MalthusianRealFrame → Nat → Dy
outputPerWorkerLower frame precision = lowerDy (outputPerWorker frame) precision
{-# COMPILE AGDA2HS outputPerWorkerLower #-}

outputPerWorkerUpper : MalthusianRealFrame → Nat → Dy
outputPerWorkerUpper frame precision = upperDy (outputPerWorker frame) precision
{-# COMPILE AGDA2HS outputPerWorkerUpper #-}

------------------------------------------------------------------------
-- 7.3 The economy: state, flows, conservation (the repo's Economy and
-- PeriodFlow, with Dq in place of the repo's funext-consuming equality)

record Economy : Type where
  no-eta-equality
  constructor MkEconomy
  field
    population               : Nat
    labour                   : LabourAccount
    foodStock                : Dy
    subsistenceFoodPerPerson : Dy
    elitePositions           : Nat
    incumbentElites          : Nat
    eliteAspirants           : Nat
    publicDebt               : Dy
    @0 foodNN                : nnDy foodStock ≡ True
    @0 subsistenceNN         : nnDy subsistenceFoodPerPerson ≡ True
open Economy public
{-# COMPILE AGDA2HS Economy #-}

-- The conservative exact output of one period: the workforce times the
-- lower dyadic endpoint of the output-per-worker name (the repo's
-- foodOutput / foodAvailable / subsistenceRequirement / foodShortfall).
foodOutput : Economy → MalthusianRealFrame → Nat → Dy
foodOutput state frame precision =
  dMul (natDy (workers (labour state))) (dPos (outputPerWorkerLower frame precision))
{-# COMPILE AGDA2HS foodOutput #-}

foodAvailable : Economy → MalthusianRealFrame → Nat → Dy
foodAvailable state frame precision =
  dAdd (foodStock state) (foodOutput state frame precision)
{-# COMPILE AGDA2HS foodAvailable #-}

subsistenceRequirement : Economy → Dy
subsistenceRequirement state =
  dMul (natDy (population state)) (subsistenceFoodPerPerson state)
{-# COMPILE AGDA2HS subsistenceRequirement #-}

foodShortfall : Economy → MalthusianRealFrame → Nat → Dy
foodShortfall state frame precision =
  dPos (dSub (subsistenceRequirement state) (foodAvailable state frame precision))
{-# COMPILE AGDA2HS foodShortfall #-}

-- The repo's elite overproduction index: aspirants plus incumbents, over
-- the fixed supply of positions.
eliteOverproduction : Economy → Nat
eliteOverproduction state =
  monusNat (addNat (incumbentElites state) (eliteAspirants state)) (elitePositions state)
{-# COMPILE AGDA2HS eliteOverproduction #-}

-- One period of the economy, in the shape of the repo's PeriodFlow: the
-- flows, plus the conservation laws they satisfy.  In the repo the laws
-- are stated as propositional equalities of its normalised dyadics; here
-- the equality of dyadic quantities is Dq, so they are carried as erased
-- laws of the record in the setoid, and the arithmetic identities of its
-- normaliser become order-pair certificates.
record PeriodFlow (@0 st : Economy) (@0 frame : MalthusianRealFrame)
                  (@0 precision : Nat) : Type where
  no-eta-equality
  constructor MkPeriodFlow
  field
    births            : Nat
    deaths            : Nat
    workforceEntries  : Nat
    workforceExits    : Nat
    @0 deathsWithinPopulation : deaths ≤ addNat (population st) births
    nextLabour        : LabourAccount
    @0 workforceConservation :
      addNat (workers nextLabour) workforceExits
        ≡ addNat (workers (labour st)) workforceEntries
    @0 nextWorkersWithinPopulation :
      workers nextLabour ≤ monusNat (addNat (population st) births) deaths
    foodConsumption : Dy
    nextFoodStock   : Dy
    @0 foodConsumptionNN : nnDy foodConsumption ≡ True
    @0 nextFoodStockNN   : nnDy nextFoodStock ≡ True
    @0 foodConservation :
      Dq (dAdd nextFoodStock foodConsumption)
         (dAdd (foodStock st) (foodOutput st frame precision))
    eliteAdmissions : Nat
    eliteExits      : Nat
    @0 eliteExitsWithinSupply :
      eliteExits ≤ addNat (eliteAspirants st) eliteAdmissions
    publicRevenue  : Dy
    publicSpending : Dy
    nextPublicDebt : Dy
    @0 publicRevenueNN  : nnDy publicRevenue ≡ True
    @0 publicSpendingNN : nnDy publicSpending ≡ True
    @0 fiscalConservation :
      Dq nextPublicDebt (dSub (dAdd (publicDebt st) publicSpending) publicRevenue)
open PeriodFlow public
{-# COMPILE AGDA2HS PeriodFlow #-}

populationAfter : {frame : MalthusianRealFrame} {precision : Nat} →
  (st : Economy) → PeriodFlow st frame precision → Nat
populationAfter st flow = monusNat (addNat (population st) (births flow)) (deaths flow)
{-# COMPILE AGDA2HS populationAfter #-}

foodStockAfter : {frame : MalthusianRealFrame} {precision : Nat} →
  (st : Economy) → PeriodFlow st frame precision → Dy
foodStockAfter st flow = nextFoodStock flow
{-# COMPILE AGDA2HS foodStockAfter #-}

publicDebtAfter : {frame : MalthusianRealFrame} {precision : Nat} →
  (st : Economy) → PeriodFlow st frame precision → Dy
publicDebtAfter st flow = nextPublicDebt flow
{-# COMPILE AGDA2HS publicDebtAfter #-}

eliteAspirantsAfter : {frame : MalthusianRealFrame} {precision : Nat} →
  (st : Economy) → PeriodFlow st frame precision → Nat
eliteAspirantsAfter st flow =
  monusNat (addNat (eliteAspirants st) (eliteAdmissions flow)) (eliteExits flow)
{-# COMPILE AGDA2HS eliteAspirantsAfter #-}

advanceEconomy : {frame : MalthusianRealFrame} {precision : Nat} →
  (st : Economy) → PeriodFlow st frame precision → Economy
advanceEconomy st flow =
  MkEconomy (populationAfter st flow)
            (nextLabour flow)
            (foodStockAfter st flow)
            (subsistenceFoodPerPerson st)
            (elitePositions st)
            (incumbentElites st)
            (eliteAspirantsAfter st flow)
            (publicDebtAfter st flow)
            (nextFoodStockNN flow)
            (subsistenceNN st)
{-# COMPILE AGDA2HS advanceEconomy #-}

-- The repo's workersBoundedAfterStep: the one-step accessor of the
-- nextWorkersWithinPopulation law.
@0 workersBoundedAfterStep : {frame : MalthusianRealFrame} {precision : Nat} →
  (st : Economy) (flow : PeriodFlow st frame precision) →
  leB (workers (labour (advanceEconomy st flow)))
      (population (advanceEconomy st flow)) ≡ True
workersBoundedAfterStep st flow = ≤→leB _ _ (nextWorkersWithinPopulation flow)

-- The intensional extra over the repo: the law itself is derivable from
-- weaker data.  If entries are bounded by births, deaths by exits, and the
-- workforce fits the population, then the next workforce fits the next
-- population -- proved with the monus lemmas, not assumed.
@0 nextWorkersWithin : {frame : MalthusianRealFrame} {precision : Nat} →
  (st : Economy) (flow : PeriodFlow st frame precision) →
  workers (labour st) ≤ population st →
  workforceEntries flow ≤ births flow → deaths flow ≤ workforceExits flow →
  workers (nextLabour flow) ≤ populationAfter st flow
nextWorkersWithin st flow wLeP eLeB dLeE =
  ≤-trans
    (monus-le (workers (nextLabour flow))
              (addNat (workers (labour st)) (workforceEntries flow)) (workforceExits flow)
      (subst (λ w → addNat (workers (nextLabour flow)) (workforceExits flow) ≤ w)
             (workforceConservation flow)
             (≤-refl (addNat (workers (nextLabour flow)) (workforceExits flow)))))
    (monus-mono2 (addNat (workers (labour st)) (workforceEntries flow))
                 (addNat (population st) (births flow))
                 (workforceExits flow) (deaths flow)
      (≤-trans (≤-+r (workforceEntries flow) wLeP) (≤-+l (population st) eLeB))
      dLeE)

-- Turchin's structural-demographic pressure, assembled (the repo's
-- StructuralPressure / structuralPressure).
record StructuralPressure : Type where
  no-eta-equality
  constructor MkStructuralPressure
  field
    unusedLabourCapacity : Dy
    unfilledLabourDemand : Dy
    subsistenceGap       : Dy
    eliteOverhang        : Nat
open StructuralPressure public
{-# COMPILE AGDA2HS StructuralPressure #-}

structuralPressure : Economy → MalthusianRealFrame → Nat → StructuralPressure
structuralPressure state frame precision =
  MkStructuralPressure
    (labourSurplus (labour state))
    (labourShortage (labour state))
    (foodShortfall state frame precision)
    (eliteOverproduction state)
{-# COMPILE AGDA2HS structuralPressure #-}

-- The repo's three ledgers, each with its conservation law (Dq where the
-- quantities are dyadic, plain arithmetic identity where they are counts).
record FoodLedger : Type where
  no-eta-equality
  constructor MkFoodLedger
  field
    openingFood newFood householdUse publicUse seedUse physicalLoss closingFood : Dy
    @0 foodLedgerLaw :
      Dq (dAdd (dAdd (dAdd householdUse publicUse) seedUse)
               (dAdd physicalLoss closingFood))
         (dAdd openingFood newFood)
open FoodLedger public
{-# COMPILE AGDA2HS FoodLedger #-}

@0 foodLedgerConserves : (ledger : FoodLedger) →
  Dq (dAdd (dAdd (dAdd (householdUse ledger) (publicUse ledger)) (seedUse ledger))
           (dAdd (physicalLoss ledger) (closingFood ledger)))
     (dAdd (openingFood ledger) (newFood ledger))
foodLedgerConserves ledger = foodLedgerLaw ledger

record PopulationLedger : Type where
  no-eta-equality
  constructor MkPopulationLedger
  field
    openingPopulation birthsRecorded immigration deathsRecorded emigration
      closingPopulation : Nat
    @0 populationLedgerLaw :
      addNat (addNat closingPopulation deathsRecorded) emigration
        ≡ addNat (addNat openingPopulation birthsRecorded) immigration
open PopulationLedger public
{-# COMPILE AGDA2HS PopulationLedger #-}

@0 populationLedgerConserves : (ledger : PopulationLedger) →
  addNat (addNat (closingPopulation ledger) (deathsRecorded ledger)) (emigration ledger)
    ≡ addNat (addNat (openingPopulation ledger) (birthsRecorded ledger)) (immigration ledger)
populationLedgerConserves ledger = populationLedgerLaw ledger

record FiscalLedger : Type where
  no-eta-equality
  constructor MkFiscalLedger
  field
    openingDebt expenditure revenue closingDebt : Dy
    @0 fiscalLedgerLaw : Dq closingDebt (dSub (dAdd openingDebt expenditure) revenue)
open FiscalLedger public
{-# COMPILE AGDA2HS FiscalLedger #-}

@0 fiscalLedgerConserves : (ledger : FiscalLedger) →
  Dq (closingDebt ledger)
     (dSub (dAdd (openingDebt ledger) (expenditure ledger)) (revenue ledger))
fiscalLedgerConserves ledger = fiscalLedgerLaw ledger

------------------------------------------------------------------------
-- 7.3c The model, the shortage search, and its constructive soundness

-- The repo's MalthusianModel: an accounting precision, the real
-- parameters, an evaluator producing the real frame of a period, and the
-- period flow.  (The repo's propositional-truncation interface is gone
-- with its cuts.)
record MalthusianModel : Type where
  no-eta-equality
  constructor MkMalthusianModel
  field
    accountingPrecision : Nat
    realParameters      : MalthusianRealParameters
    realFrame           : MalthusianRealParameters → Economy → MalthusianRealFrame
    periodFlow          : (state : Economy) (frame : MalthusianRealFrame) →
                          PeriodFlow state frame accountingPrecision
open MalthusianModel public
{-# COMPILE AGDA2HS MalthusianModel #-}

economyNext : MalthusianModel → Economy → Economy
economyNext model state =
  advanceEconomy state
    (periodFlow model state (realFrame model (realParameters model) state))
{-# COMPILE AGDA2HS economyNext #-}

-- The trajectory, as the repo's on-demand stream would have it and as
-- the sequence dependent choice computes: both are dcSeq under the
-- transition.
economyAt : MalthusianModel → Economy → Nat → Economy
economyAt model state = dcSeq state (λ _ → economyNext model)

-- The first labour shortage, by an unbounded Delay search over the
-- evolving state (the repo's firstLabourShortageFrom / firstLabourShortage).
-- The recursive step lives in its own definition: the recursion must not
-- sit inside an if-branch (the branch's constraint lambda blocks the size
-- solver).
mutual
  firstLabourShortageLater : (model : MalthusianModel) (state : Economy) (elapsed : Nat) →
    {@0 i : Size} → Delay Nat i
  firstLabourShortageLater model state elapsed =
    later (λ where .force → firstLabourShortageFrom model (economyNext model state) (suc elapsed))

  firstLabourShortageFrom : (model : MalthusianModel) (state : Economy) (elapsed : Nat) →
    {@0 i : Size} → Delay Nat i
  firstLabourShortageFrom model state elapsed =
    if dLtB zeroDy (labourShortage (labour state))
    then now elapsed
    else firstLabourShortageLater model state elapsed

{-# COMPILE AGDA2HS firstLabourShortageFrom #-}
{-# COMPILE AGDA2HS firstLabourShortageLater #-}

firstLabourShortage : (model : MalthusianModel) (state : Economy) →
  {@0 i : Size} → Delay Nat i
firstLabourShortage model state = firstLabourShortageFrom model state zero
{-# COMPILE AGDA2HS firstLabourShortage #-}

-- The repo's firstLabourShortageWithWitness, kept as erased proof
-- plumbing (the compiled Delay is the value itself).
@0 firstLabourShortageWithWitness :
  (search : Delay Nat ∞) → {@0 elapsed : Nat} → @0 HasResult elapsed search → Nat
firstLabourShortageWithWitness search witness = runDelay search witness

@0 nothing≠just : {v : Nat} → Nothing ≡ Just v → ⊥
nothing≠just ()

record LabourShortageOccurrence (search : Delay Nat ∞) : Type where
  constructor MkLabourShortageOccurrence
  field
    shortageElapsed : Nat
    @0 shortageHasResult : HasResult shortageElapsed search
open LabourShortageOccurrence public

@0 peek→HasResult : (k : Nat) (d : Delay Nat ∞) (v : Nat) →
  peek k d ≡ Just v → HasResult v d
peek→HasResult _       (now x)    v h =
  subst (λ w → HasResult w (now x)) (justEq h) HasResult.now
  where
  justEq : {x y : Nat} → Just x ≡ Just y → x ≡ y
  justEq refl = refl
peek→HasResult zero    (later t)  v h = magic (nothing≠just h)
peek→HasResult (suc k) (later t)  v h = later ⦃ peek→HasResult k (t .force) v h ⦄

-- The repo truncates this (its host evidence is not an Agda proof); the
-- constructive search carries the witness untruncated.
@0 EventuallyLabourShortage : MalthusianModel → Economy → Type
EventuallyLabourShortage model initial =
  LabourShortageOccurrence (firstLabourShortage model initial)

-- One trajectory lemma: stepping first, then iterating, is iterating
-- first, then stepping.
@0 economyAt-from : (model : MalthusianModel) (state : Economy) (j : Nat) →
  economyAt model (economyNext model state) j ≡ economyAt model state (suc j)
economyAt-from model state zero    = refl
economyAt-from model state (suc j) =
  cong (economyNext model) (economyAt-from model state j)

-- THE constructive soundness theorem the repo lacks: if the shortage
-- predicate holds at some date along the trajectory, the Delay search
-- halts, and it halts at the elapsed date it was at when the shortage
-- appeared (j steps from the search's current state, j ≤ d).
FirstFrom : (model : MalthusianModel) (state : Economy) (elapsed d : Nat) → Type
FirstFrom model state elapsed d =
  Σₙ Nat (λ k → Σₙ Nat (λ j → (leB j d ≡ True) ×
    (peek k (firstLabourShortageFrom model state elapsed) ≡ Just (addNat elapsed j))))

@0 firstFromSound : (model : MalthusianModel) (state : Economy) (elapsed d : Nat) →
  dLtB zeroDy (labourShortage (labour (economyAt model state d))) ≡ True →
  FirstFrom model state elapsed d
firstFromSound model state elapsed zero h =
  caseBool (dLtB zeroDy (labourShortage (labour state))) foundStep absurdStep
  where
  foundStep : dLtB zeroDy (labourShortage (labour state)) ≡ True →
    FirstFrom model state elapsed zero
  foundStep t =
    zero , (zero , (≤→leB zero zero (≤-refl zero) ,
      trans (cong (λ w → peek zero w)
             (ifTrueEqThen (dLtB zeroDy (labourShortage (labour state)))
               {now elapsed} {firstLabourShortageLater model state elapsed} t))
            (sym (cong Just (addNat-idʳ elapsed)))))

  absurdStep : dLtB zeroDy (labourShortage (labour state)) ≡ False →
    FirstFrom model state elapsed zero
  absurdStep f = magic (exFalso h f)

firstFromSound model state elapsed (suc d) h =
  caseBool (dLtB zeroDy (labourShortage (labour state))) foundStep deeper
  where
  foundStep : dLtB zeroDy (labourShortage (labour state)) ≡ True →
    FirstFrom model state elapsed (suc d)
  foundStep t =
    zero , (zero , (≤→leB zero (suc d) z≤n ,
      trans (cong (λ w → peek zero w)
             (ifTrueEqThen (dLtB zeroDy (labourShortage (labour state)))
               {now elapsed} {firstLabourShortageLater model state elapsed} t))
            (sym (cong Just (addNat-idʳ elapsed)))))

  deeper : dLtB zeroDy (labourShortage (labour state)) ≡ False →
    FirstFrom model state elapsed (suc d)
  deeper f = step (firstFromSound model (economyNext model state) (suc elapsed) d h')
    where
    h' : dLtB zeroDy (labourShortage (labour (economyAt model (economyNext model state) d)))
         ≡ True
    h' = subst (λ w → dLtB zeroDy (labourShortage (labour w)) ≡ True)
               (sym (economyAt-from model state d)) h

    step : FirstFrom model (economyNext model state) (suc elapsed) d →
           FirstFrom model state elapsed (suc d)
    step (k , (j , (jle , pk))) =
      suc k , (suc j , (≤→leB (suc j) (suc d) (s≤s (leB→≤ j d jle)) ,
        trans (cong (λ w → peek (suc k) w)
               (ifFalseEqElse (dLtB zeroDy (labourShortage (labour state)))
                 {now elapsed} {firstLabourShortageLater model state elapsed} f))
              (trans pk (cong Just (sym (addNat-suc elapsed j))))))

@0 eventually-sound : (model : MalthusianModel) (state : Economy) (d : Nat) →
  dLtB zeroDy (labourShortage (labour (economyAt model state d))) ≡ True →
  EventuallyLabourShortage model state
eventually-sound model state d h with firstFromSound model state zero d h
... | (k , (j , (_ , pk))) =
  MkLabourShortageOccurrence (addNat zero j)
    (peek→HasResult k (firstLabourShortage model state) (addNat zero j) pk)

-- The combo's MP theorem on the economy, the economic counterpart of
-- TypeTopology's MP-gives-that-not-not-continuous-functions-are-continuous:
-- the shortage predicate is the DECIDABLE dyadic comparison dLtB (where
-- TypeTopology's modulus predicate needs their funext-parameterized
-- compactness of ℕ∞ to be decidable), so MP exits the double negation:
-- "the economy cannot avoid a shortage" gives an actual shortage date and a
-- halting witness for the search.
@0 shortageStable : (model : MalthusianModel) (state : Economy) → MP →
  ¬¬ Ex (λ d → dLtB zeroDy (labourShortage (labour (economyAt model state d)))) →
  EventuallyLabourShortage model state
shortageStable model state mp h with
  mp (λ d → dLtB zeroDy (labourShortage (labour (economyAt model state d)))) h
... | (d , pd) = eventually-sound model state d pd

------------------------------------------------------------------------
-- 7.4 Malthus: geometric population against arithmetic land

record MalthusTrap : Type where
  field
    subs landBase landIncr popl0 rate : Nat
    @0 subsGe1  : suc zero ≤ subs
    @0 popl0Ge1 : suc zero ≤ popl0
    @0 rateGe2  : suc (suc zero) ≤ rate
open MalthusTrap public

landSeq : MalthusTrap → Nat → Nat
landSeq me zero    = landBase me
landSeq me (suc n) = addNat (landSeq me n) (landIncr me)

-- The wage is at least subsistence exactly when s·P ≤ Y (Y/P ≥ s stated
-- without division: cross-multiplied).
mutual
  popSeq : MalthusTrap → Nat → Nat
  popSeq me zero    = popl0 me
  popSeq me (suc n) = if unchecked me n then mulNat (rate me) (popSeq me n) else popSeq me n

  unchecked : MalthusTrap → Nat → Bool
  unchecked me n = leB (mulNat (subs me) (popSeq me n)) (landSeq me n)

@0 growChain : (me : MalthusTrap) (N : Nat) →
  ((n : Nat) → n ≤ N → unchecked me n ≡ True) →
  mulNat (popl0 me) (pow2N N) ≤ popSeq me N
growChain me zero allU =
  subst (λ w → w ≤ popl0 me) (sym (mulNat-idʳ (popl0 me))) (≤-refl (popl0 me))
growChain me (suc N) allU =
  subst (λ w → w ≤ popSeq me (suc N)) (sym (mulSwap (popl0 me) (pow2N N)))
    (subst (λ w → mulNat 2 (mulNat (popl0 me) (pow2N N)) ≤ w)
      (sym (ifTrueEqThen (unchecked me N) {mulNat (rate me) (popSeq me N)} {popSeq me N}
             (allU N (x≤x+1 N))))
      (≤-trans (mulNat-monoˡ (mulNat (popl0 me) (pow2N N)) (popSeq me N) 2
                 (growChain me N (λ n p → allU n (≤-trans p (x≤x+1 N)))))
        (mulNat-monoʳ 2 (rate me) (popSeq me N) (rateGe2 me))))

allU0 : (me : MalthusTrap) → not (unchecked me zero) ≡ False →
  (n : Nat) → n ≤ zero → unchecked me n ≡ True
allU0 me f zero    le = notFalse f
allU0 me f (suc n) ()

allU2 : (me : MalthusTrap) (m : Nat) →
  ((n : Nat) → n ≤ m → unchecked me n ≡ True) →
  not (unchecked me (suc m)) ≡ False →
  (n : Nat) → n ≤ suc m → unchecked me n ≡ True
allU2 me m allU f n le = caseBool (eqNat n (suc m))
  (λ e → subst (λ w → unchecked me w ≡ True) (sym (eqNat→≡ n (suc m) e)) (notFalse f))
  (λ ne → allU n (≤-not-suc n m le ne))

searchChecked : (me : MalthusTrap) (m : Nat) →
  Either (Σₙ Nat λ n → (n ≤ m) × (not (unchecked me n) ≡ True))
         ((n : Nat) → n ≤ m → unchecked me n ≡ True)
searchChecked me zero = caseBool (not (unchecked me zero))
  (λ t → Left (zero , (z≤n , t)))
  (λ f → Right (allU0 me f))
searchChecked me (suc m) with searchChecked me m
... | Left (n , (nlem , t)) = Left (n , (≤-lift nlem , t))
... | Right allU = caseBool (not (unchecked me (suc m)))
  (λ t → Left (suc m , (≤-refl (suc m) , t)))
  (λ f → Right (allU2 me m allU f))

-- The Malthusian trap, constructively (Velupillai's finite search): either
-- the subsistence check binds at some date, or the population passes any
-- given bound; and the disjunction is computed by a bounded search up to B.
@0 malthusDichotomy : (me : MalthusTrap) (B : Nat) →
  Either (Σₙ Nat λ n → not (unchecked me n) ≡ True)
         (Σₙ Nat λ n → B ≤ popSeq me n)
malthusDichotomy me B with searchChecked me B
... | Left (n , (_ , t)) = Left (n , t)
... | Right allU = Right (B , bound)
  where
  bound : B ≤ popSeq me B
  bound =
    ≤-trans (≤-trans (x≤x+1 B) (pow2N≥suc B))
      (≤-trans (subst (λ w → w ≤ mulNat (popl0 me) (pow2N B)) (mulNat-idˡ (pow2N B))
                 (mulNat-monoʳ 1 (popl0 me) (pow2N B) (popl0Ge1 me)))
        (growChain me B allU))

------------------------------------------------------------------------
-- 7.5 Turchin: elite overproduction and its threshold

aspTraj : Nat → Nat → Nat
aspTraj a zero    = a
aspTraj a (suc n) = mulNat 2 (aspTraj a n)

aspPow : (a n : Nat) → aspTraj a n ≡ mulNat a (pow2N n)
aspPow a zero    = sym (mulNat-idʳ a)
aspPow a (suc n) =
  trans (cong (λ w → mulNat 2 w) (aspPow a n)) (sym (mulSwap a (pow2N n)))

-- Elite aspirants double every period (credentialing), positions are
-- fixed: the overproduction index passes every bound.
overproductionDivergence : (st : Economy) (a0 B : Nat) → 1 ≤ a0 →
  Σₙ Nat λ n → B ≤ monusNat (addNat (incumbentElites st) (aspTraj a0 n)) (elitePositions st)
overproductionDivergence st a0 B a0ge1 =
  addNat (elitePositions st) B ,
    monus-le B X (elitePositions st)
      (subst (λ k → k ≤ X) (addNat-comm (elitePositions st) B) (≤-trans chain1 chain2))
  where
  n : Nat
  n = addNat (elitePositions st) B

  X : Nat
  X = addNat (incumbentElites st) (aspTraj a0 n)

  chain1 : addNat (elitePositions st) B ≤ pow2N n
  chain1 = ≤-trans (x≤x+1 (addNat (elitePositions st) B)) (pow2N≥suc n)

  chain2 : pow2N n ≤ X
  chain2 =
    ≤-trans (subst (λ w → w ≤ mulNat a0 (pow2N n)) (mulNat-idˡ (pow2N n))
               (mulNat-monoʳ 1 a0 (pow2N n) a0ge1))
      (subst (λ w → w ≤ X) (aspPow a0 n)
        (subst (λ w → aspTraj a0 n ≤ w) (addNat-comm (aspTraj a0 n) (incumbentElites st))
          (addMono0 (aspTraj a0 n) (incumbentElites st))))

-- Turchin's intra-elite competition: aspirants per position pass any
-- threshold c.
turchinThreshold : (st : Economy) (a0 c : Nat) → 1 ≤ a0 →
  Σₙ Nat λ n → mulNat c (elitePositions st) ≤ aspTraj a0 n
turchinThreshold st a0 c a0ge1 =
  mulNat c (elitePositions st) , ≤-trans chain1 chain2
  where
  n : Nat
  n = mulNat c (elitePositions st)

  chain1 : mulNat c (elitePositions st) ≤ pow2N n
  chain1 = ≤-trans (x≤x+1 (mulNat c (elitePositions st))) (pow2N≥suc n)

  chain2 : pow2N n ≤ aspTraj a0 n
  chain2 =
    ≤-trans (subst (λ w → w ≤ mulNat a0 (pow2N n)) (mulNat-idˡ (pow2N n))
               (mulNat-monoʳ 1 a0 (pow2N n) a0ge1))
      (subst (λ w → mulNat a0 (pow2N n) ≤ w) (sym (aspPow a0 n))
        (≤-refl (mulNat a0 (pow2N n))))

-- An elite-aspirant trajectory driven by a program: aspirants double in
-- every period after the program announces its own halting.  Destabilization
-- of the polity is then exactly the halting problem.
aspFromCode : Prog → Nat → Nat
aspFromCode e zero    = suc zero
aspFromCode e (suc n) =
  if sat (isK0step e) (suc n) then mulNat 2 (aspFromCode e n) else aspFromCode e n

aspGe1 : (e : Prog) (n : Nat) → 1 ≤ aspFromCode e n
aspGe1 e zero    = s≤s z≤n
aspGe1 e (suc n) = caseBool (sat (isK0step e) (suc n))
  (λ t → subst (λ w → 1 ≤ w)
     (sym (ifTrueEqThen (sat (isK0step e) (suc n)) {mulNat 2 (aspFromCode e n)} {aspFromCode e n} t))
     (≤-trans (x≤x+1 1) (mulNat-monoˡ 1 (aspFromCode e n) 2 (aspGe1 e n))))
  (λ f → subst (λ w → 1 ≤ w)
     (sym (ifFalseEqElse (sat (isK0step e) (suc n)) {mulNat 2 (aspFromCode e n)} {aspFromCode e n} f))
     (aspGe1 e n))

noK0→allFalse : (e : Prog) → ¬ K0 e → (k : Nat) → isK0step e k ≡ False
noK0→allFalse e h k = caseBool (isK0step e k)
  (λ t → magic (h (K0-from-step e k t)))
  (λ f → f)

noK0→const : (e : Prog) → ¬ K0 e → (n : Nat) → aspFromCode e n ≡ suc zero
noK0→const e h zero    = refl
noK0→const e h (suc n) =
  trans (ifFalseEqElse (sat (isK0step e) (suc n)) {mulNat 2 (aspFromCode e n)} {aspFromCode e n}
           (sat-false (isK0step e) (suc n) (noK0→allFalse e h)))
    (noK0→const e h n)

sat→K0 : (e : Prog) (k : Nat) → sat (isK0step e) k ≡ True → K0 e
sat→K0 e k t = K0-from-step e (fst w) (snd w)
  where
    w : Ex (isK0step e)
    w = sat-ex (isK0step e) k t

Destabilize : Nat → Prog → Type
Destabilize T e = Σₙ Nat (λ n → leB T (aspFromCode e n) ≡ True)

-- If the polity destabilizes, the program halts.
dest→K0 : (T : Nat) → 2 ≤ T → (e : Prog) → Destabilize T e → K0 e
dest→K0 T tge2 e (n , hn) = aspSplit e n (leB→≤ T (aspFromCode e n) hn)
  where
  aspSplit : (e : Prog) (n : Nat) → T ≤ aspFromCode e n → K0 e
  aspSplit e zero    hle = magic (two≤one (≤-trans tge2 hle))
  aspSplit e (suc m) hle = caseBool (sat (isK0step e) (suc m))
    (λ t → sat→K0 e (suc m) t)
    (λ f → aspSplit e m
      (subst (λ w → T ≤ w)
        (ifFalseEqElse (sat (isK0step e) (suc m)) {mulNat 2 (aspFromCode e m)} {aspFromCode e m} f)
        hle))

satMono : (p : Nat → Bool) (k : Nat) → sat p k ≡ True → sat p (suc k) ≡ True
satMono p k h = ||-rightTrue (p k) (sat p k) h

satFrom : (p : Nat → Bool) (k m : Nat) → k ≤ m → sat p k ≡ True → sat p m ≡ True
satFrom p k zero    z≤n h = magic (exFalso h refl)
satFrom p k (suc m) le    h = caseBool (eqNat k (suc m))
  (λ e → subst (λ w → sat p w ≡ True) (eqNat→≡ k (suc m) e) h)
  (λ ne → satMono p m (satFrom p k m (≤-not-suc k m le ne) h))

-- If the program halts, the polity destabilizes.
halts→dest : (T : Nat) → 1 ≤ T → (e : Prog) → K0 e → Destabilize T e
halts→dest T tge1 e (n0 , (b , h)) =
  addNat n0 T , ≤→leB T (aspFromCode e (addNat n0 T)) bound
  where
  stepTrue : sat (isK0step e) (suc n0) ≡ True
  stepTrue = sat-true (isK0step e) n0 (K0-to-step e n0 b h)

  aspFrom : (j : Nat) → aspFromCode e (addNat n0 j) ≡ mulNat (aspFromCode e n0) (pow2N j)
  aspFrom zero    =
    trans (cong (λ w → aspFromCode e w) (addNat-idʳ n0)) (sym (mulNat-idʳ (aspFromCode e n0)))
  aspFrom (suc j) =
    trans (cong (λ w → aspFromCode e w) (addNat-suc n0 j))
      (trans (ifTrueEqThen (sat (isK0step e) (suc (addNat n0 j)))
               {mulNat 2 (aspFromCode e (addNat n0 j))} {aspFromCode e (addNat n0 j)}
               (satFrom (isK0step e) (suc n0) (suc (addNat n0 j)) (s≤s (addMono0 n0 j)) stepTrue))
        (trans (cong (λ w → mulNat 2 w) (aspFrom j))
          (sym (mulSwap (aspFromCode e n0) (pow2N j)))))

  bound : T ≤ aspFromCode e (addNat n0 T)
  bound =
    ≤-trans (≤-trans (x≤x+1 T) (pow2N≥suc T))
      (≤-trans (subst (λ w → w ≤ mulNat (aspFromCode e n0) (pow2N T)) (mulNat-idˡ (pow2N T))
                 (mulNat-monoʳ 1 (aspFromCode e n0) (pow2N T) (aspGe1 e n0)))
        (subst (λ w → mulNat (aspFromCode e n0) (pow2N T) ≤ w) (sym (aspFrom T))
          (≤-refl (mulNat (aspFromCode e n0) (pow2N T)))))

-- Under CT, no Boolean function decides destabilization.
ct¬destDecider : (T : Nat) → 2 ≤ T → CT → ¬ Decides Prog (Destabilize T)
ct¬destDecider T tge2 ct (d , (yes , no)) =
  ct¬dec-K0 ct (d , (sound , completeK0))
  where
  sound : ∀ c → d c ≡ True → K0 c
  sound c h = dest→K0 T tge2 c (yes c h)

  completeK0 : ∀ c → d c ≡ False → ¬ K0 c
  completeK0 c f hK = no c f (halts→dest T (≤-trans one≤two tge2) c hK)

-- Under MP, destabilization is double-negation stable.
destStable : (T : Nat) → MP → (e : Prog) → ¬¬ (Destabilize T e) → Destabilize T e
destStable T mp e h = mp (λ n → leB T (aspFromCode e n)) h

-- The signature theorem of the constructive axiomatic combo (CT + s-m-n + MP
-- + truncated Brouwer continuity) on Turchin: MP stabilizes exactly what CT
-- proves undecidable -- destabilization can be forced by ¬¬-reasoning but
-- never decided.
stabilizeTheUndecidable : (T : Nat) → 2 ≤ T → CT → MP →
  (¬ Decides Prog (Destabilize T))
  × ((e : Prog) → ¬¬ (Destabilize T e) → Destabilize T e)
stabilizeTheUndecidable T tge2 ct mp = (ct¬destDecider T tge2 ct) , (destStable T mp)

------------------------------------------------------------------------
-- 7.6 Velupillai: economies as programs

-- A computable economy is a program (section 1); it is in equilibrium when
-- its run settles with the marker.  Velupillai's thesis, as a theorem of
-- this development: under Church's thesis there is no algorithm deciding
-- equilibrium, and under Markov's principle equilibrium is stable.
InEquilibrium : Prog → Type
InEquilibrium = K0

velupillaiUndecidable : CT → ¬ Decides Prog InEquilibrium
velupillaiUndecidable = ct¬dec-K0

velupillaiStable : MP → (e : Prog) → ¬¬ InEquilibrium e → InEquilibrium e
velupillaiStable = haltsStable

------------------------------------------------------------------------
-- 7.7 The generic first-shortage search (the repo's Delay search shape)

-- The repo searches for the first labour shortage with Haskell.Extra.Delay:
-- "a potentially infinite runtime computation".  The same search shape for
-- an arbitrary Boolean predicate: unbounded, productive by construction.
mutual
  searchFrom : (p : Nat → Bool) (n : Nat) → {@0 i : Size} → Delay Nat i
  searchFrom p n = if p n then now n else searchFrom-later p n

  searchFrom-later : (p : Nat → Bool) (n : Nat) → {@0 i : Size} → Delay Nat i
  searchFrom-later p n = later (λ where .force → searchFrom p (suc n))

-- Soundness: if the predicate holds somewhere, the search halts and
-- returns a witness of it.  (The repo's "host evidence is not an Agda
-- proof"; this one is.)
searchFrom-sound : (p : Nat → Bool) (n d : Nat) → p (addNat n d) ≡ True →
  Σₙ Nat (λ k → Σₙ Nat (λ v → (p v ≡ True) × (peek k (searchFrom p n) ≡ Just v)))
searchFrom-sound p n zero h =
  zero , (n , (h' ,
    cong (λ w → peek zero w)
      (ifTrueEqThen (p n) {now n} {searchFrom-later p n} h')))
  where
  h' : p n ≡ True
  h' = trans (sym (cong (λ w → p w) (addNat-idʳ n))) h
searchFrom-sound p n (suc d) h = caseBool (p n) foundStep deeper
  where
  foundStep : p n ≡ True →
    Σₙ Nat (λ k → Σₙ Nat (λ v → (p v ≡ True) × (peek k (searchFrom p n) ≡ Just v)))
  foundStep t = zero , (n , (t ,
    cong (λ w → peek zero w)
      (ifTrueEqThen (p n) {now n} {searchFrom-later p n} t)))

  deeper : p n ≡ False →
    Σₙ Nat (λ k → Σₙ Nat (λ v → (p v ≡ True) × (peek k (searchFrom p n) ≡ Just v)))
  deeper f = step (searchFrom-sound p (suc n) d h')
    where
    h' : p (addNat (suc n) d) ≡ True
    h' = trans (sym (cong (λ w → p w) (addNat-suc n d))) h

    step : Σₙ Nat (λ k → Σₙ Nat (λ v → (p v ≡ True) × (peek k (searchFrom p (suc n)) ≡ Just v))) →
           Σₙ Nat (λ k → Σₙ Nat (λ v → (p v ≡ True) × (peek k (searchFrom p n) ≡ Just v)))
    step (k , (v , (pv , pk))) =
      suc k , (v , (pv ,
        trans (cong (λ w → peek (suc k) w)
                 (ifFalseEqElse (p n) {now n} {searchFrom-later p n} f))
          pk))

------------------------------------------------------------------------
-- 7.8 The infinite run, by dependent choice

-- DDC is a theorem of plain type theory here (section 4), so the infinite
-- evolution of the economy exists in every school of this file: a total
-- transition yields an infinite trajectory.
@0 infiniteRun : (model : MalthusianModel) (state : Economy) →
  Σₙ (Nat → Economy) (λ traj →
    (traj zero ≡ state) × ((n : Nat) → traj (suc n) ≡ economyNext model (traj n)))
infiniteRun model state =
  DC {X = Economy} {R = λ _ st' st'' → st'' ≡ economyNext model st'} state
     (λ _ st' → economyNext model st' , refl)

-- and that run is economyAt: dependent choice computes the trajectory the
-- coinductive stream represents.
@0 economyAt-is-theRun : (model : MalthusianModel) (state : Economy) →
  (economyAt model state zero ≡ state)
  × ((n : Nat) → economyAt model state (suc n) ≡ economyNext model (economyAt model state n))
economyAt-is-theRun model state = (refl , λ n → refl)

------------------------------------------------------------------------
-- 7.9 Rewriting, with content at last
--
-- --rewriting needs a rewrite relation; with none registered Agda answers
-- "No binding for builtin thing REWRITE".  The library's _≡_
-- (Agda.Builtin.Equality, re-exported by Haskell.Prim) can be registered
-- as that relation with one pragma, and then proved equations of this
-- file become definitional.  No new import, no postulate: the relation is
-- already in scope.
--
-- --confluence-check is NOT vacuous either -- and that is why it had to
-- leave the option line.  Its global check rejects every rule that
-- overlaps a builtin clause, because it joins critical pairs by builtin
-- unfolding only, and Agda's builtin arithmetic is stuck on variables:
--
--   Global confluence check failed: mulNat (suc n) 1 can be rewritten to
--   either suc n or addNat 1 (mulNat n 1)   [rule mulOneR, rejected]
--   Global confluence check failed: addNat (suc n) 0 can be rewritten to
--   either suc n or suc (addNat n 0)       [rule addNatZeroR, rejected]
--   Global confluence check failed: mulNat 1 t unfolds to addNat t
--   (mulNat 0 t) which should further unfold to t but it does not.
--                                          [rule mulOneL, rejected]
--
-- The two rules below ARE hand-checked joinable (mulNat 1 t unfolds to
-- addNat t (mulNat 0 t) = addNat t zero, which the first rule reduces; the
-- overlap addNat (suc n) 0 joins at suc n in two steps) -- the checker
-- just never re-applies rules on the clause side.  Keeping it would
-- confine --rewriting to rules that restate definitional clauses, i.e. to
-- no-ops; so it is dropped and the rules are kept.

{-# BUILTIN REWRITE _≡_ #-}

-- The library's `addNat-idʳ` states `x + 0 ≡ x` over the Num CLASS method,
-- whose LHS reduces to the builtin and is rejected as a rule
-- (RewriteLHSReduces) -- so the rule must be stated on the builtin directly.
-- `mulNat 1 t` needs no rule of its own: builtin unfolding gives
-- `addNat t (mulNat 0 t)` = `addNat t zero`, which this rule reduces.
addNatZeroR : (t : Nat) → addNat t zero ≡ t
addNatZeroR zero    = refl
addNatZeroR (suc t) = cong suc (addNatZeroR t)

{-# REWRITE addNatZeroR #-}

mulNat1-definitional : (t : Nat) → mulNat 1 t ≡ t
mulNat1-definitional t = refl

addNatZero-definitional : (t : Nat) → addNat t zero ≡ t
addNatZero-definitional t = refl
