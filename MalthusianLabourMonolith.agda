{-
Constructive Malthusian model with labour-capacity accounting.

The real interface is Dedekind's lower/upper-cut construction ported from
TWA.Thesis.AndrewSneap.DyadicReals. Haskell.Prim.Thunk supplies the productive
infinite trajectory; Haskell.Extra.Delay supplies the potentially unbounded
first-shortage search. The three cut-closure proofs left unfinished upstream
are explicit erased arguments, not postulates.
-}
{-# OPTIONS
--erasure
--no-projection-like
--prop
--sized-types
--no-fast-reduce
--no-positivity-check
--cubical=no-glue
--with-K
--no-termination-check
#-}

module MalthusianLabourMonolith where

open import Agda.Builtin.Reflection public hiding (Type; abs; absurd; pi; set)
open import Haskell.Prelude public hiding (Double)
open import Haskell.Prim public hiding (exFalso; ↑_)
open import Haskell.Prim.Thunk public hiding (↑_)
open import Haskell.Extra.Delay public
open import Haskell.Extra.Erase public
open import Haskell.Extra.Sigma public
open import Haskell.Extra.Nat public
open import Haskell.Extra.Dec public
open import Haskell.Extra.Refinement public
open import Haskell.Law.Equality public
open import Haskell.Law.Extensionality public



{-
==============================================================================
I. CANONICAL DYADS AND DEDEKIND REALS
==============================================================================

DyadicRational is TypeTopology's lowest-terms integer-over-power-of-two
carrier, represented by Haskell.Extra.Refinement.∃. ℝ-d is the single
Malthusian real representation: TypeTopology's lower/upper Dedekind cuts,
represented by Haskell.Extra.Erase over nested universe-polymorphic builtin
Sigma pairs. Powersets are
Ω-valued; truncated existentials and located disjunctions use the explicit
PropTruncation parameter, as in TypeTopology UF.Powerset and UF.PropTrunc.
-}

{-
Agda2HS keeps runtime Nat representation abstract. The dyadic normalizer
decides zero through Extra.Dec and uses Extra.Nat.predNat for each nonzero
exponent step. Runtime finite spines use one Integer countdown helper and
Prelude foldl; proof-only finite replication stays in erased evidence.
-}

@0 natZeroIsTrue :
  ∀ {n} → IsTrue (eqNat n zero) → n ≡ zero
natZeroIsTrue {zero} _ = refl
natZeroIsTrue {suc n} ()

@0 natZeroIsFalse :
  ∀ {n} → IsFalse (eqNat n zero) → n ≡ zero → ⊥
natZeroIsFalse {zero} ()
natZeroIsFalse {suc n} _ ()

natZeroDec : (n : Nat) → Dec (n ≡ zero)
natZeroDec n =
  case testBool (eqNat n zero) of λ where
    (Right evidence) → True ⟨ natZeroIsTrue evidence ⟩
    (Left evidence)  → False ⟨ natZeroIsFalse evidence ⟩

{-# COMPILE AGDA2HS natZeroDec #-}



{- 
The carrier is TypeTopology's canonical lowest-terms dyad:
an integer numerator over a power of two, with exponent zero or an odd
numerator. The proof field is erased for Agda2HS; unlike an unnormalized
pair, every inhabitant already has the TypeTopology normal form.

Arithmetic normalizes each result by repeatedly halving an even numerator
while decreasing its denominator exponent. Thus equality is ordinary
equality of canonical carriers; no cross-multiplication equivalence relation
is needed. Cross-multiplication remains only in the order comparison below.
-}

integerOdd : Integer → Bool
integerOdd value = snd (divMod value 2) == 1

{-# COMPILE AGDA2HS integerOdd #-}

lowestTerms : Integer → Nat → Set
lowestTerms numerator exponent =
  Either
    (IsTrue (eqNat exponent zero))
    (IsFalse (eqNat exponent zero) × IsTrue (integerOdd numerator))

DyadicRational : Type
DyadicRational =
  ∃ (Integer × Nat) (λ pair → lowestTerms (fst pair) (snd pair))

dyadicNumeratorValue : DyadicRational → Integer
dyadicNumeratorValue = fst ∘ value

denominatorPower : DyadicRational → Nat
denominatorPower = snd ∘ value

-- Agda2HS keeps runtime Nat abstract, so build a finite spine using Integer.
{-# TERMINATING #-}
finiteSpineFromInteger : Integer → List ⊤
finiteSpineFromInteger count =
  if count <= 0
  then []
  else tt ∷ finiteSpineFromInteger (count - 1)

finiteSpine : Nat → List ⊤
finiteSpine count = finiteSpineFromInteger (toInteger count)

{-# COMPILE AGDA2HS finiteSpineFromInteger #-}
{-# COMPILE AGDA2HS finiteSpine #-}

pow2Natural : Nat → Integer
pow2Natural count =
  foldl (λ accumulator _ → accumulator * 2) 1 (finiteSpine count)

{-# COMPILE AGDA2HS pow2Natural #-}

integerOddDec : (value : Integer) → Dec (IsTrue (integerOdd value))
integerOddDec value = iDecIsTrue

@0 exFalso : ∀ {ℓ} {A : Type ℓ} → ⊥ → A
exFalso ()

@0 natNonzeroFromNotEqual :
  ∀ {n} → (n ≡ zero → ⊥) → IsFalse (eqNat n zero)
natNonzeroFromNotEqual {zero} nonzero = exFalso (nonzero refl)
natNonzeroFromNotEqual {suc n} _ = IsFalse.itsFalse

{-# COMPILE AGDA2HS integerOddDec #-}

normaliseDyadic : Integer → Nat → DyadicRational
normaliseDyadic numerator exponent
  with natZeroDec exponent
... | True ⟨ refl ⟩ =
  (numerator , zero) ⟨ Left IsTrue.itsTrue ⟩
... | False ⟨ nonzero ⟩
  with integerOddDec numerator
... | True ⟨ oddValue ⟩ =
  (numerator , exponent) ⟨ Right (natNonzeroFromNotEqual nonzero , oddValue) ⟩
... | False ⟨ _ ⟩
  with predNat exponent nonzero
... | predecessor ⟨ refl ⟩ =
  normaliseDyadic (div numerator 2) predecessor

{-# COMPILE AGDA2HS normaliseDyadic #-}

dyadicAdd : DyadicRational → DyadicRational → DyadicRational
dyadicAdd left right =
  normaliseDyadic
    (dyadicNumeratorValue left *
       pow2Natural (denominatorPower right) +
     dyadicNumeratorValue right *
       pow2Natural (denominatorPower left))
    (denominatorPower left + denominatorPower right)

dyadicNegate : DyadicRational → DyadicRational
dyadicNegate value =
  normaliseDyadic
    (negate (dyadicNumeratorValue value))
    (denominatorPower value)

dyadicSubtract : DyadicRational → DyadicRational → DyadicRational
dyadicSubtract left right =
  dyadicAdd left (dyadicNegate right)

dyadicMultiply : DyadicRational → DyadicRational → DyadicRational
dyadicMultiply left right =
  normaliseDyadic
    (dyadicNumeratorValue left * dyadicNumeratorValue right)
    (denominatorPower left + denominatorPower right)

dyadicHalf : DyadicRational → DyadicRational
dyadicHalf value =
  normaliseDyadic
    (dyadicNumeratorValue value)
    (suc (denominatorPower value))

dyadicFromInteger : Integer → DyadicRational
dyadicFromInteger value = normaliseDyadic value zero

dyadicFromNat : Nat → DyadicRational
dyadicFromNat value = normaliseDyadic (fromNat value) zero

dyadicZero : DyadicRational
dyadicZero = normaliseDyadic 0 zero

dyadicLessBool : DyadicRational → DyadicRational → Bool
dyadicLessBool left right =
  dyadicNumeratorValue left *
    pow2Natural (denominatorPower right)
  <
  dyadicNumeratorValue right *
    pow2Natural (denominatorPower left)

dyadicLessEqual : DyadicRational → DyadicRational → Bool
dyadicLessEqual left right = not (dyadicLessBool right left)

dyadicPositivePart : DyadicRational → DyadicRational
dyadicPositivePart value =
  if dyadicLessBool value dyadicZero then dyadicZero else value

{-# COMPILE AGDA2HS dyadicFromNat #-}
{-# COMPILE AGDA2HS dyadicZero #-}
{-# COMPILE AGDA2HS dyadicLessBool #-}
{-# COMPILE AGDA2HS dyadicLessEqual #-}
{-# COMPILE AGDA2HS dyadicPositivePart #-}

{-# COMPILE AGDA2HS dyadicAdd #-}
{-# COMPILE AGDA2HS dyadicNegate #-}
{-# COMPILE AGDA2HS dyadicSubtract #-}
{-# COMPILE AGDA2HS dyadicMultiply #-}
{-# COMPILE AGDA2HS dyadicHalf #-}
{-# COMPILE AGDA2HS dyadicFromInteger #-}

{-
==============================================================================
I.a. PROPOSITION-VALUED CUT MEMBERSHIP AND ACCOUNTING SEARCH
==============================================================================

The cut construction uses the explicit Ω-valued powerset and
PropTruncation interfaces. Truncation is proof-only; the separate
Haskell.Extra.Delay search still represents a potentially infinite runtime
computation for first labour shortage.
-}

{-
==============================================================================
I.b. DEDEKIND REALS FROM DYADIC CUTS
==============================================================================

This is the TypeTopology lower/upper-cut construction, specialized to the
dyadic carrier above.  Powersets are Ω-valued; inhabitedness, roundedness,
locatedness and existential witnesses use an explicit propositional
truncation structure, as in UF.Powerset and UF.PropTrunc.

The source DyadicReals module leaves the three cut-closure proofs for
negation, addition and dyadic embedding unfinished.  They remain explicit,
erased closure arguments here rather than being postulated.
-}

IsProp : Set → Set
IsProp A = (x y : A) → x ≡ y

-- Propositional extensionality as a local erased postulate: the exact
-- statement of Agda.Builtin.Erased.Propext, kept local so the infective
-- --erased-propext flag and its builtin import can be dropped.
postulate
  @0 propExt :
    {A B : Set} →
    IsProp A → IsProp B → (A → B) → (B → A) → A ≡ B

@0 equalityProofsAreProp :
  ∀ {A : Set} {x y : A} → IsProp (x ≡ y)
equalityProofsAreProp refl refl = refl

@0 isPropPi :
  {A : Set} {B : A → Set} →
  (∀ x → IsProp (B x)) →
  IsProp ((x : A) → B x)
isPropPi pointwise f g =
  ext (λ x → pointwise x (f x) (g x))

@0 isPropArrow :
  {A B : Set} →
  IsProp B →
  IsProp (A → B)
isPropArrow {A} pointwise =
  isPropPi (λ (_ : A) → pointwise)

@0 isPropProduct :
  {A B : Set} →
  IsProp A → IsProp B →
  IsProp (A × B)
isPropProduct propA propB (x , y) (x' , y') =
  cong₂ (_,_) (propA x x') (propB y y')

@0 isPropIsProp :
  {A : Set} → IsProp (IsProp A)
isPropIsProp first second =
  ext
    (λ x →
      ext
        (λ y → equalityProofsAreProp (first x y) (second x y)))

record PropTruncation : Set₁ where
  no-eta-equality
  field
    Trunc : Set → Set
    @0 truncIsProp : {A : Set} → IsProp (Trunc A)
    @0 squash : {A : Set} → A → Trunc A
    @0 truncRec :
      {A P : Set} → IsProp P → (A → P) → Trunc A → P
open PropTruncation public

record Ω : Set₁ where
  constructor MkΩ
  field
    holds : Set
    @0 holdsIsProp : IsProp holds
open Ω public

@0 omegaExt :
  (P Q : Ω) →
  (holds P → holds Q) →
  (holds Q → holds P) →
  P ≡ Q
omegaExt (MkΩ A propA) (MkΩ B propB) forward backward
  with propExt propA propB forward backward
... | refl = cong (λ evidence → MkΩ A evidence) (isPropIsProp propA propB)

Powerset : Set → Set₁
Powerset A = A → Ω

_∈_ : {A : Set} → A → Powerset A → Set
x ∈ P = holds (P x)

_⊆_ : {A : Set} → Powerset A → Powerset A → Set
P ⊆ Q = ∀ x → x ∈ P → x ∈ Q

@0 subset-extensionality :
  {A : Set} {P Q : Powerset A} →
  P ⊆ Q → Q ⊆ P → P ≡ Q
subset-extensionality {P = P} {Q = Q} forward backward =
  ext (λ x → omegaExt (P x) (Q x) (forward x) (backward x))

record _↔_ (P Q : Set) : Set where
  constructor iff
  field
    forward : P → Q
    backward : Q → P
open _↔_ public

infix 2 _↔_

@0 isPropIff :
  {P Q : Set} →
  IsProp P → IsProp Q →
  IsProp (P ↔ Q)
isPropIff propP propQ (iff f g) (iff f' g')
  with isPropArrow propQ f f' | isPropArrow propP g g'
... | refl | refl = refl

_∧_ : Set → Set → Set
P ∧ Q = P × Q

infixr 4 _∧_

Exists :
  (pt : PropTruncation) →
  {A : Set} → @0 (A → Set) → Set
Exists pt {A} P = Trunc pt (∃ A P)

truncatedOr : PropTruncation → Set → Set → Set
truncatedOr pt P Q = Trunc pt (Either P Q)

isTrueIsProp : (b : Bool) → IsProp (IsTrue b)
isTrueIsProp False () ()
isTrueIsProp True IsTrue.itsTrue IsTrue.itsTrue = refl

isTrueΩ : Bool → Ω
isTrueΩ b = MkΩ (IsTrue b) (isTrueIsProp b)

isEqualΩ : {A : Set} → A → A → Ω
isEqualΩ x y = MkΩ (x ≡ y) equalityProofsAreProp

infix 4 _ℝd<_ _ℝd≤_

_ℝd<_ _ℝd≤_ : DyadicRational → DyadicRational → Set
x ℝd< y = holds (isTrueΩ (dyadicLessBool x y))
x ℝd≤ y = holds (isTrueΩ (dyadicLessEqual x y))

inhabited-left :
  PropTruncation → Powerset DyadicRational → Set
inhabited-left pt L = Exists pt (λ q → q ∈ L)

inhabited-right :
  PropTruncation → Powerset DyadicRational → Set
inhabited-right pt R = Exists pt (λ q → q ∈ R)

rounded-left :
  PropTruncation → Powerset DyadicRational → Set
rounded-left pt L =
  (q : DyadicRational) →
  (q ∈ L) ↔ Exists pt (λ p → (q ℝd< p) ∧ (p ∈ L))

rounded-right :
  PropTruncation → Powerset DyadicRational → Set
rounded-right pt R =
  (q : DyadicRational) →
  (q ∈ R) ↔ Exists pt (λ p → (p ℝd< q) ∧ (p ∈ R))

disjoint :
  Powerset DyadicRational → Powerset DyadicRational → Set
disjoint L R =
  (p q : DyadicRational) →
  p ∈ L → q ∈ R → p ℝd< q

located :
  PropTruncation →
  Powerset DyadicRational → Powerset DyadicRational → Set
located pt L R =
  (p q : DyadicRational) →
  (p ℝd< q) → truncatedOr pt (p ∈ L) (q ∈ R)

record isCut
    (@0 pt : PropTruncation)
    (L R : Powerset DyadicRational) : Set where
  constructor MkIsCut
  field
    @0 inhabitedLeft : inhabited-left pt L
    @0 inhabitedRight : inhabited-right pt R
    @0 roundedLeft : rounded-left pt L
    @0 roundedRight : rounded-right pt R
    @0 cutsDisjoint : disjoint L R
    @0 cutsLocated : located pt L R
open isCut public

@0 isPropRoundedLeft :
  (pt : PropTruncation) (L : Powerset DyadicRational) →
  IsProp (rounded-left pt L)
isPropRoundedLeft pt L =
  isPropPi (λ q →
    isPropIff (holdsIsProp (L q)) (truncIsProp pt))

@0 isPropRoundedRight :
  (pt : PropTruncation) (R : Powerset DyadicRational) →
  IsProp (rounded-right pt R)
isPropRoundedRight pt R =
  isPropPi (λ q →
    isPropIff (holdsIsProp (R q)) (truncIsProp pt))

@0 isPropDisjoint :
  (L R : Powerset DyadicRational) →
  IsProp (disjoint L R)
isPropDisjoint L R =
  isPropPi (λ p →
    isPropPi (λ q →
      isPropArrow
        (isPropArrow (holdsIsProp (isTrueΩ (dyadicLessBool p q))))))

@0 isPropLocated :
  (pt : PropTruncation)
  (L R : Powerset DyadicRational) →
  IsProp (located pt L R)
isPropLocated pt L R =
  isPropPi (λ p →
    isPropPi (λ q →
      isPropArrow (truncIsProp pt)))

@0 isCut-is-prop :
  (pt : PropTruncation)
  (L R : Powerset DyadicRational) →
  IsProp (isCut pt L R)
isCut-is-prop pt L R
  (MkIsCut il ir rl rr dj lc)
  (MkIsCut il' ir' rl' rr' dj' lc')
  with truncIsProp pt il il'
     | truncIsProp pt ir ir'
     | isPropRoundedLeft pt L rl rl'
     | isPropRoundedRight pt R rr rr'
     | isPropDisjoint L R dj dj'
     | isPropLocated pt L R lc lc'
... | refl | refl | refl | refl | refl | refl = refl

record DedekindCutData (@0 pt : PropTruncation) : Set₁ where
  constructor MkDedekindCutData
  field
    lowerCutData : Powerset DyadicRational
    upperCutData : Powerset DyadicRational
    @0 cutDataWitness : isCut pt lowerCutData upperCutData
open DedekindCutData public

ℝ-d : (@0 pt : PropTruncation) → Set₁
ℝ-d pt = Erase (DedekindCutData pt)

lower-cut-of : {@0 pt : PropTruncation} → ℝ-d pt → Powerset DyadicRational
lower-cut-of (Erased (MkDedekindCutData L R _)) = L

upper-cut-of : {@0 pt : PropTruncation} → ℝ-d pt → Powerset DyadicRational
upper-cut-of (Erased (MkDedekindCutData L R _)) = R

realIsCut :
  {@0 pt : PropTruncation} (x : ℝ-d pt) →
  isCut pt (lower-cut-of x) (upper-cut-of x)
realIsCut (Erased (MkDedekindCutData L R cut)) = cut

in-lower-cut :
  {@0 pt : PropTruncation} →
  DyadicRational → ℝ-d pt → Set
in-lower-cut q x = q ∈ lower-cut-of x

in-upper-cut :
  {@0 pt : PropTruncation} →
  DyadicRational → ℝ-d pt → Set
in-upper-cut q x = q ∈ upper-cut-of x

inhabited-from-real-L :
  {@0 pt : PropTruncation} →
  (x : ℝ-d pt) → inhabited-left pt (lower-cut-of x)
inhabited-from-real-L x = inhabitedLeft (realIsCut x)

inhabited-from-real-R :
  {@0 pt : PropTruncation} →
  (x : ℝ-d pt) → inhabited-right pt (upper-cut-of x)
inhabited-from-real-R x = inhabitedRight (realIsCut x)

rounded-from-real-L1 :
  {@0 pt : PropTruncation} →
  (x : ℝ-d pt) (q : DyadicRational) →
  in-lower-cut q x →
  Exists pt (λ p → (q ℝd< p) ∧ in-lower-cut p x)
rounded-from-real-L1 x q member =
  forward (roundedLeft (realIsCut x) q) member

rounded-from-real-L2 :
  {@0 pt : PropTruncation} →
  (x : ℝ-d pt) (q : DyadicRational) →
  Exists pt (λ p → (q ℝd< p) ∧ in-lower-cut p x) →
  in-lower-cut q x
rounded-from-real-L2 x q witnessValue =
  backward (roundedLeft (realIsCut x) q) witnessValue

rounded-from-real-R1 :
  {@0 pt : PropTruncation} →
  (x : ℝ-d pt) (q : DyadicRational) →
  in-upper-cut q x →
  Exists pt (λ p → (p ℝd< q) ∧ in-upper-cut p x)
rounded-from-real-R1 x q member =
  forward (roundedRight (realIsCut x) q) member

rounded-from-real-R2 :
  {@0 pt : PropTruncation} →
  (x : ℝ-d pt) (q : DyadicRational) →
  Exists pt (λ p → (p ℝd< q) ∧ in-upper-cut p x) →
  in-upper-cut q x
rounded-from-real-R2 x q witnessValue =
  backward (roundedRight (realIsCut x) q) witnessValue

located-from-real :
  {@0 pt : PropTruncation} →
  (x : ℝ-d pt) (p q : DyadicRational) →
  p ℝd< q →
  truncatedOr pt (in-lower-cut p x) (in-upper-cut q x)
located-from-real x p q = cutsLocated (realIsCut x) p q

_ℝ-d≤_ :
  {@0 pt : PropTruncation} →
  ℝ-d pt → ℝ-d pt → Set
x ℝ-d≤ y = ∀ q → in-lower-cut q x → in-lower-cut q y

_ℤ[1/2]<ℝ-d_ :
  {@0 pt : PropTruncation} →
  DyadicRational → ℝ-d pt → Set
_ℤ[1/2]<ℝ-d_ = in-lower-cut

_ℝ-d<ℤ[1/2]_ :
  {@0 pt : PropTruncation} →
  ℝ-d pt → DyadicRational → Set
_ℝ-d<ℤ[1/2]_ x q = in-upper-cut q x

same-cuts-gives-equality :
  {@0 pt : PropTruncation} →
  (x y : ℝ-d pt) →
  x ℝ-d≤ y → y ℝ-d≤ x →
  ((q : DyadicRational) → in-upper-cut q x → in-upper-cut q y) →
  ((q : DyadicRational) → in-upper-cut q y → in-upper-cut q x) →
  x ≡ y
same-cuts-gives-equality {pt = pt}
  (Erased (MkDedekindCutData Lx Rx cx))
  (Erased (MkDedekindCutData Ly Ry cy))
  lowerForward lowerBackward upperForward upperBackward
  with subset-extensionality lowerForward lowerBackward
     | subset-extensionality upperForward upperBackward
... | refl | refl
  with isCut-is-prop pt Lx Rx cx cy
... | refl = refl

negationLower :
  {@0 pt : PropTruncation} → ℝ-d pt → Powerset DyadicRational
negationLower x p = in-upper-cut (dyadicNegate p) x

negationUpper :
  {@0 pt : PropTruncation} → ℝ-d pt → Powerset DyadicRational
negationUpper x q = in-lower-cut (dyadicNegate q) x

ℝd- :
  {@0 pt : PropTruncation} →
  (x : ℝ-d pt) →
  (@0 closure : isCut pt (negationLower x) (negationUpper x)) →
  ℝ-d pt
ℝd- x closure =
  Erased (MkDedekindCutData (negationLower x) (negationUpper x) closure)

additionLower :
  {@0 pt : PropTruncation} →
  ℝ-d pt → ℝ-d pt → Powerset DyadicRational
additionLower {pt = pt} x y p =
  Exists pt (λ pair →
    (in-lower-cut (fst pair) x) ∧
    (in-lower-cut (snd pair) y) ∧
    (isEqualΩ p (dyadicAdd (fst pair) (snd pair))))

additionUpper :
  {@0 pt : PropTruncation} →
  ℝ-d pt → ℝ-d pt → Powerset DyadicRational
additionUpper {pt = pt} x y q =
  Exists pt (λ pair →
    (in-upper-cut (fst pair) x) ∧
    (in-upper-cut (snd pair) y) ∧
    (isEqualΩ q (dyadicAdd (fst pair) (snd pair))))

_ℝd+_ :
  {@0 pt : PropTruncation} →
  (x y : ℝ-d pt) →
  (@0 closure : isCut pt (additionLower x y) (additionUpper x y)) →
  ℝ-d pt
_ℝd+_ x y closure =
  Erased (MkDedekindCutData (additionLower x y) (additionUpper x y) closure)

dyadicLowerCut : DyadicRational → Powerset DyadicRational
dyadicLowerCut x p = isTrueΩ (dyadicLessEqual p x)

dyadicUpperCut : DyadicRational → Powerset DyadicRational
dyadicUpperCut x q = isTrueΩ (dyadicLessEqual x q)

ℤ[1/2]-to-ℝ-d :
  {@0 pt : PropTruncation} →
  (x : DyadicRational) →
  (@0 closure : isCut pt (dyadicLowerCut x) (dyadicUpperCut x)) →
  ℝ-d pt
ℤ[1/2]-to-ℝ-d x closure =
  Erased (MkDedekindCutData (dyadicLowerCut x) (dyadicUpperCut x) closure)

{-
A runtime approximation is a precision-indexed pair of dyadic endpoints.
Its cut-membership and width certificates are erased. This is the bridge
between a proof-only Dedekind real and the exact runtime arithmetic used by
the Malthusian transition.
-}
record DyadicCutApproximation {@0 pt : PropTruncation}
    (@0 real : ℝ-d pt) : Type where
  no-eta-equality
  constructor MkDyadicCutApproximation
  field
    lowerEndpoint : Nat → DyadicRational
    upperEndpoint : Nat → DyadicRational
    @0 lowerEndpointSound :
      (precision : Nat) →
      in-lower-cut (lowerEndpoint precision) real
    @0 upperEndpointSound :
      (precision : Nat) →
      in-upper-cut (upperEndpoint precision) real
    @0 enclosureWidth :
      (precision : Nat) →
      IsTrue
        (dyadicLessEqual
          (dyadicSubtract
            (upperEndpoint precision)
            (lowerEndpoint precision))
          (normaliseDyadic 1 precision))
open DyadicCutApproximation public

{-# COMPILE AGDA2HS DyadicCutApproximation #-}

record CobbDouglasElasticity : Type where
  no-eta-equality
  constructor MkCobbDouglasElasticity
  field
    elasticityNumerator : Nat
    elasticityScale     : Nat
    @0 elasticityPositive :
      IsTrue (zero < elasticityNumerator)
    @0 elasticityBelowOne :
      IsTrue
        (fromNat elasticityNumerator <
         pow2Natural elasticityScale)
open CobbDouglasElasticity public

{-# COMPILE AGDA2HS CobbDouglasElasticity #-}

private variable
  pt : PropTruncation

record MalthusianRealParameters {@0 pt : PropTruncation} : Set₁ where
  no-eta-equality
  constructor MkMalthusianRealParameters
  field
    @0 totalFactorProductivityReal : ℝ-d pt
    totalFactorProductivity :
      DyadicCutApproximation totalFactorProductivityReal
    @0 landQualityReal : ℝ-d pt
    landQuality :
      DyadicCutApproximation landQualityReal
    elasticity : CobbDouglasElasticity
    @0 subsistenceIncomeReal : ℝ-d pt
    subsistenceIncome :
      DyadicCutApproximation subsistenceIncomeReal
    @0 fertilityPreferenceReal : ℝ-d pt
    fertilityPreference :
      DyadicCutApproximation fertilityPreferenceReal
    @0 childRearingTimeCostReal : ℝ-d pt
    childRearingTimeCost :
      DyadicCutApproximation childRearingTimeCostReal
open MalthusianRealParameters public

{-# COMPILE AGDA2HS MalthusianRealParameters #-}

record MalthusianRealFrame {@0 pt : PropTruncation} : Set₁ where
  no-eta-equality
  constructor MkMalthusianRealFrame
  field
    @0 outputPerWorkerReal : ℝ-d pt
    outputPerWorkerApproximation :
      DyadicCutApproximation outputPerWorkerReal
    @0 realWageReal : ℝ-d pt
    realWage : DyadicCutApproximation realWageReal
    @0 observedNeedReal : ℝ-d pt
    observedNeed : DyadicCutApproximation observedNeedReal
    @0 childrenPerAdultReal : ℝ-d pt
    childrenPerAdult : DyadicCutApproximation childrenPerAdultReal
open MalthusianRealFrame public

{-# COMPILE AGDA2HS MalthusianRealFrame #-}

{-
The continuous reference law is the Ashraf-Galor Cobb-Douglas specification:

    Yₜ = (Aₜ X)^α Lₜ^(1-α)
    yₜ = (Aₜ X / Lₜ)^α

The model receives a MalthusianRealFrame from an explicit evaluator. That
boundary must provide dyadic enclosures for output per worker, real wages,
and subsistence need. This file supplies the exact-real representation and
the discrete resource model; it does not claim to implement arbitrary
irrational exponentiation or to prove an evaluator correct.
-}

{-
==============================================================================
II. LABOUR-CAPACITY ACCOUNTING OVER EXACT DYADIC RATIONALS
==============================================================================

Population and workforce sizes are Nat counts. Hours, skill-adjusted
capacity, labour demand, labour use, food, and public finance are exact
dyadic rationals. Proof fields certify non-negativity and feasibility;
they erase from extracted Haskell.
-}

record LabourAccount : Type where
  no-eta-equality
  constructor MkLabourAccount
  field
    workers             : Nat
    hoursPerWorker      : DyadicRational
    skillFactor         : DyadicRational
    labourDemand        : DyadicRational
    labourUsed          : DyadicRational
    @0 hoursNonnegative :
      IsTrue (dyadicLessEqual dyadicZero hoursPerWorker)
    @0 skillNonnegative :
      IsTrue (dyadicLessEqual dyadicZero skillFactor)
    @0 demandNonnegative :
      IsTrue (dyadicLessEqual dyadicZero labourDemand)
    @0 useNonnegative :
      IsTrue (dyadicLessEqual dyadicZero labourUsed)
    @0 usedWithinCapacity :
      IsTrue
        (dyadicLessEqual labourUsed
          (dyadicMultiply (dyadicFromNat workers)
            (dyadicMultiply hoursPerWorker skillFactor)))
    @0 usedWithinDemand :
      IsTrue (dyadicLessEqual labourUsed labourDemand)
open LabourAccount public

labourCapacity : LabourAccount → DyadicRational
labourCapacity account =
  dyadicMultiply (dyadicFromNat (workers account))
    (dyadicMultiply (hoursPerWorker account) (skillFactor account))

labourSurplus : LabourAccount → DyadicRational
labourSurplus account =
  dyadicPositivePart
    (dyadicSubtract (labourCapacity account) (labourUsed account))

labourShortage : LabourAccount → DyadicRational
labourShortage account =
  dyadicPositivePart
    (dyadicSubtract (labourDemand account) (labourUsed account))

{-# COMPILE AGDA2HS LabourAccount #-}
{-# COMPILE AGDA2HS labourCapacity #-}
{-# COMPILE AGDA2HS labourSurplus #-}
{-# COMPILE AGDA2HS labourShortage #-}

outputPerWorkerLower : MalthusianRealFrame → Nat → DyadicRational
outputPerWorkerLower frame precision =
  lowerEndpoint (outputPerWorkerApproximation frame) precision

outputPerWorkerUpper : MalthusianRealFrame → Nat → DyadicRational
outputPerWorkerUpper frame precision =
  upperEndpoint (outputPerWorkerApproximation frame) precision

{-# COMPILE AGDA2HS outputPerWorkerLower #-}
{-# COMPILE AGDA2HS outputPerWorkerUpper #-}

record Economy : Type where
  no-eta-equality
  constructor MkEconomy
  field
    population               : Nat
    labour                   : LabourAccount
    foodStock                : DyadicRational
    subsistenceFoodPerPerson : DyadicRational
    elitePositions           : Nat
    incumbentElites          : Nat
    eliteAspirants            : Nat
    publicDebt               : DyadicRational
    @0 foodStockNonnegative :
      IsTrue (dyadicLessEqual dyadicZero foodStock)
    @0 subsistenceNonnegative :
      IsTrue (dyadicLessEqual dyadicZero subsistenceFoodPerPerson)
open Economy public

foodOutput :
  Economy → MalthusianRealFrame → Nat → DyadicRational
foodOutput state frame precision =
  dyadicMultiply
    (dyadicFromNat (workers (labour state)))
    (dyadicPositivePart (outputPerWorkerLower frame precision))

foodAvailable :
  Economy → MalthusianRealFrame → Nat → DyadicRational
foodAvailable state frame precision =
  dyadicAdd (foodStock state) (foodOutput state frame precision)

subsistenceRequirement : Economy → DyadicRational
subsistenceRequirement state =
  dyadicMultiply
    (dyadicFromNat (population state))
    (subsistenceFoodPerPerson state)

foodShortfall :
  Economy → MalthusianRealFrame → Nat → DyadicRational
foodShortfall state frame precision =
  dyadicPositivePart
    (dyadicSubtract
      (subsistenceRequirement state)
      (foodAvailable state frame precision))

natMonus : Nat → Nat → Nat
natMonus = monusNat

{-# COMPILE AGDA2HS natMonus #-}

eliteOverproduction : Economy → Nat
eliteOverproduction state =
  natMonus
    (incumbentElites state + eliteAspirants state)
    (elitePositions state)

{-
PeriodFlow is indexed by current state, real frame, and accounting precision.
It carries exact next-period accounts and erased certificates for workforce,
food, and fiscal conservation. Natural subtraction is guarded by explicit
non-overdraw proofs.
-}

record PeriodFlow
    (@0 state : Economy)
    (@0 frame : MalthusianRealFrame)
    (@0 precision : Nat) : Type where
  no-eta-equality
  constructor MkPeriodFlow
  field
    births            : Nat
    deaths            : Nat
    workforceEntries  : Nat
    workforceExits    : Nat
    @0 deathsWithinPopulation :
      IsTrue (deaths <= population state + births)

    nextLabour : LabourAccount
    @0 workforceConservation :
      workers nextLabour + workforceExits
        ≡ workers (labour state) + workforceEntries
    @0 nextWorkersWithinPopulation :
      IsTrue (workers nextLabour <= natMonus (population state + births) deaths)

    foodConsumption : DyadicRational
    nextFoodStock   : DyadicRational
    @0 foodConsumptionNonnegative :
      IsTrue (dyadicLessEqual dyadicZero foodConsumption)
    @0 nextFoodStockNonnegative :
      IsTrue (dyadicLessEqual dyadicZero nextFoodStock)
    @0 foodConservation :
      _≡_
        (dyadicAdd nextFoodStock foodConsumption)
        (dyadicAdd (foodStock state) (foodOutput state frame precision))

    eliteAdmissions : Nat
    eliteExits      : Nat
    @0 eliteExitsWithinSupply :
      IsTrue (eliteExits <= eliteAspirants state + eliteAdmissions)

    publicRevenue  : DyadicRational
    publicSpending : DyadicRational
    nextPublicDebt : DyadicRational
    @0 publicRevenueNonnegative :
      IsTrue (dyadicLessEqual dyadicZero publicRevenue)
    @0 publicSpendingNonnegative :
      IsTrue (dyadicLessEqual dyadicZero publicSpending)
    @0 fiscalConservation :
      _≡_
        nextPublicDebt
        (dyadicSubtract
          (dyadicAdd (publicDebt state) publicSpending)
          publicRevenue)
open PeriodFlow public

populationAfter :
  ∀ {frame : MalthusianRealFrame} {precision : Nat} →
  (state : Economy) → PeriodFlow state frame precision → Nat
populationAfter state flow =
  natMonus (population state + births flow) (deaths flow)

foodStockAfter :
  ∀ {frame : MalthusianRealFrame} {precision : Nat} →
  (state : Economy) → PeriodFlow state frame precision → DyadicRational
foodStockAfter state flow = nextFoodStock flow

publicDebtAfter :
  ∀ {frame : MalthusianRealFrame} {precision : Nat} →
  (state : Economy) → PeriodFlow state frame precision → DyadicRational
publicDebtAfter state flow = nextPublicDebt flow

eliteAspirantsAfter :
  ∀ {frame : MalthusianRealFrame} {precision : Nat} →
  (state : Economy) → PeriodFlow state frame precision → Nat
eliteAspirantsAfter state flow =
  natMonus (eliteAspirants state + eliteAdmissions flow) (eliteExits flow)

advanceEconomy :
  (state : Economy) →
  (frame : MalthusianRealFrame) →
  (precision : Nat) →
  PeriodFlow state frame precision →
  Economy
advanceEconomy state frame precision flow =
  MkEconomy
    (populationAfter state flow)
    (nextLabour flow)
    (foodStockAfter state flow)
    (subsistenceFoodPerPerson state)
    (elitePositions state)
    (incumbentElites state)
    (eliteAspirantsAfter state flow)
    (publicDebtAfter state flow)
    (nextFoodStockNonnegative flow)
    (subsistenceNonnegative state)

record StructuralPressure : Type where
  no-eta-equality
  constructor MkStructuralPressure
  field
    unusedLabourCapacity : DyadicRational
    unfilledLabourDemand : DyadicRational
    subsistenceGap        : DyadicRational
    eliteOverhang         : Nat
open StructuralPressure public

structuralPressure :
  Economy → MalthusianRealFrame → Nat → StructuralPressure
structuralPressure state frame precision =
  MkStructuralPressure
    (labourSurplus (labour state))
    (labourShortage (labour state))
    (foodShortfall state frame precision)
    (eliteOverproduction state)

{-# COMPILE AGDA2HS Economy #-}
{-# COMPILE AGDA2HS PeriodFlow #-}
{-# COMPILE AGDA2HS populationAfter #-}
{-# COMPILE AGDA2HS foodOutput #-}
{-# COMPILE AGDA2HS foodAvailable #-}
{-# COMPILE AGDA2HS subsistenceRequirement #-}
{-# COMPILE AGDA2HS foodShortfall #-}
{-# COMPILE AGDA2HS foodStockAfter #-}
{-# COMPILE AGDA2HS publicDebtAfter #-}
{-# COMPILE AGDA2HS eliteAspirantsAfter #-}
{-# COMPILE AGDA2HS advanceEconomy #-}
{-# COMPILE AGDA2HS eliteOverproduction #-}
{-# COMPILE AGDA2HS StructuralPressure #-}
{-# COMPILE AGDA2HS structuralPressure #-}

@0 workersBoundedAfterStep :
  (state : Economy) (frame : MalthusianRealFrame) (precision : Nat)
  (flow : PeriodFlow state frame precision) →
  IsTrue
    (workers (labour (advanceEconomy state frame precision flow))
      <= population (advanceEconomy state frame precision flow))
workersBoundedAfterStep state frame precision flow =
  nextWorkersWithinPopulation flow

{-
Labour capacity is W × H × S in exact dyadic rational arithmetic.
The production response is supplied as a certified real per-worker
output. At each chosen precision its lower dyadic endpoint is multiplied
by the workforce count, yielding a conservative exact dyadic output value.
No fixed land-slot cap replaces the Cobb-Douglas production specification.
-}

record FoodLedger : Type where
  no-eta-equality
  constructor MkFoodLedger
  field
    openingFood       : DyadicRational
    newFood           : DyadicRational
    householdUse      : DyadicRational
    publicUse         : DyadicRational
    seedUse           : DyadicRational
    physicalLoss      : DyadicRational
    closingFood       : DyadicRational
    @0 foodConservation :
      _≡_
        (dyadicAdd
          (dyadicAdd
            (dyadicAdd householdUse publicUse)
            seedUse)
          (dyadicAdd physicalLoss closingFood))
        (dyadicAdd openingFood newFood)
open FoodLedger public

@0 foodLedgerConserves : (ledger : FoodLedger) →
  _≡_
    (dyadicAdd
      (dyadicAdd
        (dyadicAdd (householdUse ledger) (publicUse ledger))
        (seedUse ledger))
      (dyadicAdd (physicalLoss ledger) (closingFood ledger)))
    (dyadicAdd (openingFood ledger) (newFood ledger))
foodLedgerConserves ledger = FoodLedger.foodConservation ledger

record PopulationLedger : Type where
  no-eta-equality
  constructor MkPopulationLedger
  field
    openingPopulation : Nat
    birthsRecorded    : Nat
    immigration       : Nat
    deathsRecorded    : Nat
    emigration        : Nat
    closingPopulation : Nat
    @0 populationConservation :
      closingPopulation + deathsRecorded + emigration
        ≡ openingPopulation + birthsRecorded + immigration
open PopulationLedger public

@0 populationLedgerConserves : (ledger : PopulationLedger) →
  closingPopulation ledger + deathsRecorded ledger + emigration ledger
    ≡ openingPopulation ledger + birthsRecorded ledger + immigration ledger
populationLedgerConserves ledger = populationConservation ledger

record FiscalLedger : Type where
  no-eta-equality
  constructor MkFiscalLedger
  field
    openingDebt : DyadicRational
    expenditure : DyadicRational
    revenue     : DyadicRational
    closingDebt : DyadicRational
    @0 fiscalConservation :
      _≡_
        closingDebt
        (dyadicSubtract (dyadicAdd openingDebt expenditure) revenue)
open FiscalLedger public

@0 fiscalLedgerConserves : (ledger : FiscalLedger) →
  _≡_
    (closingDebt ledger)
    (dyadicSubtract
      (dyadicAdd (openingDebt ledger) (expenditure ledger))
      (revenue ledger))
fiscalLedgerConserves ledger = FiscalLedger.fiscalConservation ledger

{-# COMPILE AGDA2HS FoodLedger #-}
{-# COMPILE AGDA2HS PopulationLedger #-}
{-# COMPILE AGDA2HS FiscalLedger #-}

{-
==============================================================================
IV. COINDUCTIVE ECONOMIC TIME AND EVENT SEARCH
==============================================================================

An infinite trajectory is an on-demand stream of finite states. Each tail
is forced only when requested. This proves productive infinite-time
representation, not convergence or eventual crisis.

Delay is useful for a different operation: searching for the first period
in which labour demand exceeds capacity. The search may run forever when no shortage occurs. Extracting a result
requires a HasResult witness through Haskell.Extra.Delay.runDelay.
-}

record MalthusianModel : Set₁ where
  no-eta-equality
  constructor MkMalthusianModel
  field
    @0 propositionalTruncations : PropTruncation
    accountingPrecision : Nat
    realParameters :
      MalthusianRealParameters {pt = propositionalTruncations}
    realFrame :
      (parameters : MalthusianRealParameters {pt = propositionalTruncations}) →
      (state : Economy) →
      MalthusianRealFrame {pt = propositionalTruncations}
    periodFlow          :
      (state : Economy) →
      (frame : MalthusianRealFrame {pt = propositionalTruncations}) →
      PeriodFlow state frame accountingPrecision
open MalthusianModel public

economyNext : MalthusianModel → Economy → Economy
economyNext model state =
  let precision = accountingPrecision model
      frame = realFrame model (realParameters model) state
      flow = periodFlow model state frame
  in advanceEconomy state frame precision flow

firstLabourShortageFrom :
  ∀ {@0 i} → MalthusianModel → Economy → Nat → Delay Nat i
firstLabourShortageFrom {i = i} model state elapsed =
  if dyadicLessBool dyadicZero (labourShortage (labour state))
  then Haskell.Extra.Delay.now elapsed
  else Haskell.Extra.Delay.later {i = i}
    (λ where .force {j} → firstLabourShortageFrom {i = j} model (economyNext model state) (suc elapsed))

{-# COMPILE AGDA2HS firstLabourShortageFrom #-}

firstLabourShortage :
  ∀ {@0 i} → MalthusianModel → Economy → Delay Nat i
firstLabourShortage {i = i} model state =
  firstLabourShortageFrom {i = i} model state 0

{-# COMPILE AGDA2HS firstLabourShortage #-}

firstLabourShortageWithWitness :
  (search : Delay Nat ∞) →
  {@0 elapsed : Nat} →
  @0 HasResult elapsed search →
  Nat
firstLabourShortageWithWitness search witness =
  runDelay search witness

{-# COMPILE AGDA2HS firstLabourShortageWithWitness #-}

record LabourShortageOccurrence
    (search : Delay Nat ∞) : Type where
  constructor MkLabourShortageOccurrence
  field
    shortageElapsed : Nat
    @0 shortageHasResult : HasResult shortageElapsed search

EventuallyLabourShortage :
  MalthusianModel → Economy → Set
EventuallyLabourShortage model initial =
  Trunc
    (propositionalTruncations model)
    (LabourShortageOccurrence (firstLabourShortage model initial))

data MalthusianStream {@0 pt : PropTruncation} (@0 i : Size) : Set₁ where
  MalthusianCons :
    Economy →
    MalthusianRealFrame {pt = pt} →
    Thunk (λ j → MalthusianStream {pt = pt} j) i →
    MalthusianStream {pt = pt} i

{-# COMPILE AGDA2HS MalthusianStream #-}

malthusianNext :
  ∀ {@0 i} → (model : MalthusianModel) → Economy →
    MalthusianStream {pt = propositionalTruncations model} i
malthusianNext {i = i} model state =
  let nextState = economyNext model state
  in MalthusianCons
       nextState
       (realFrame model (realParameters model) nextState)
       (λ where .force {j} → malthusianNext {i = j} model nextState)

malthusianTrajectory :
  ∀ {@0 i} → (model : MalthusianModel) → Economy →
    MalthusianStream {pt = propositionalTruncations model} i
malthusianTrajectory {i = i} model state =
  MalthusianCons
    state
    (realFrame model (realParameters model) state)
    (λ where .force {j} → malthusianNext {i = j} model state)

{-# COMPILE AGDA2HS MalthusianModel #-}
{-# COMPILE AGDA2HS economyNext #-}
{-# COMPILE AGDA2HS malthusianNext #-}
{-# COMPILE AGDA2HS malthusianTrajectory #-}

{-
==============================================================================
V. CONSTRUCTIVE THEOREM BOUNDARY
==============================================================================

The theorems below establish exact dyadic labour feasibility, workforce
conservation, and one-step accounting. The coinductive stream exposes every
finite state on demand. It does not assert convergence or eventual crisis.
-}

@0 labourUseIsBounded :
  ∀ account →
  IsTrue (dyadicLessEqual (labourUsed account) (labourCapacity account))
labourUseIsBounded account = usedWithinCapacity account

economyAt : MalthusianModel → Economy → Nat → Economy
economyAt model state periods =
  foldl
    (λ previous _ → economyNext model previous)
    state
    (finiteSpine periods)

{-# COMPILE AGDA2HS economyAt #-}

@0 foldlRepeatStep :
  {A : Type} →
  (step : A → A) →
  (state : A) →
  (periods : Nat) →
  foldl (λ previous (_ : ⊤) → step previous)
    (step state)
    (replicateNat periods tt)
  ≡
  step
    (foldl (λ previous (_ : ⊤) → step previous)
      state
      (replicateNat periods tt))
foldlRepeatStep step state zero = refl
foldlRepeatStep step state (suc periods) =
  foldlRepeatStep step (step state) periods

@0 economyAtNext :
  (model : MalthusianModel) (initial : Economy) (period : Nat) →
  economyAt model initial (suc period) ≡
    economyNext model (economyAt model initial period)
economyAtNext model initial period =
  foldlRepeatStep (economyNext model) initial period

@0 workersBoundedAtPositiveTime :
  ∀ model initial n →
  IsTrue
    (workers (labour (economyAt model initial (suc n)))
      <= population (economyAt model initial (suc n)))
workersBoundedAtPositiveTime model initial n
  rewrite economyAtNext model initial n =
  let state = economyAt model initial n
      frame = realFrame model (realParameters model) state
  in nextWorkersWithinPopulation (periodFlow model state frame)

@0 malthusianHead :
  ∀ {@0 pt : PropTruncation} {@0 i} →
  MalthusianStream {pt = pt} i → Economy
malthusianHead (MalthusianCons current _ _) = current

@0 malthusianStreamHead :
  (model : MalthusianModel) (state : Economy) →
  malthusianHead (malthusianTrajectory {i = ∞} model state) ≡ state
malthusianStreamHead model state = refl
