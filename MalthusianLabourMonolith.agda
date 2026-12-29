{-
Constructive Malthusian model with labour-capacity accounting.

The computational foundation follows CanonicalLearnerMonolith.
Thunk provides productive observation of the infinite trajectory.
Delay is used only for the unbounded first-labour-shortage search, whose
result requires a HasResult witness. Erased propositional extensionality turns
mutual inclusion into equality of cut-membership propositions. The erased set
quotient identifies cuts by their pointwise lower- and upper-membership
equalities.
-}
{-# OPTIONS
--erasure
--no-projection-like
--prop
--sized-types
--no-fast-reduce
--no-positivity-check
--erased-propext
--erased-quotients
#-}

module MalthusianLabourMonolith where

open import Agda.Builtin.Reflection public hiding (Type; abs; absurd; pi; set)
open import Haskell.Prelude public hiding (Double)
open import Haskell.Prim using (eqNat)
open import Haskell.Extra.Sigma public
open import Haskell.Prim.Thunk public hiding (↑_)
open import Haskell.Extra.Delay public
open import Agda.Builtin.Erased.Propext public
open import Agda.Builtin.Erased.Quotient public hiding (_/_; set)
open import Haskell.Extra.Dec public
open import Haskell.Extra.Nat public
open import Haskell.Extra.Refinement public

module Refl = Agda.Builtin.Reflection
module PublicHaskellPrelude = Haskell.Prelude
module PublicThunk = Haskell.Prim.Thunk


{-
==============================================================================
I. ON-DEMAND DYADIC REALS
==============================================================================

A DyadicReal is an integer part followed by an infinite sized binary digit
stream. Its delayed tail is a Haskell.Prim.Thunk. At precision n, the observer
returns the exact dyadic interval [Nₙ / 2ⁿ, (Nₙ + 1) / 2ⁿ].

The proof layer pairs the runtime observer with an erased Dedekind-cut
certificate and a quotient real representation. Propext turns mutual
inclusion of proposition-valued lower and upper memberships into equality of
those propositions. The erased set quotient identifies cuts whose lower- and
upper-membership predicates are pointwise equal.

This represents constructive reals supplied by computable binary expansions.
It does not claim that every abstract Bishop real has such a computable
expansion, or that arbitrary fractional powers have already been evaluated.
-}

record DyadicInterval : Type where
  no-eta-equality
  constructor MkDyadicInterval
  field
    lowerNumerator : Integer
    precisionBits  : Nat
open DyadicInterval public

upperNumerator : DyadicInterval → Integer
upperNumerator interval = lowerNumerator interval + 1

intervalWidthNumerator : DyadicInterval → Integer
intervalWidthNumerator interval =
  upperNumerator interval - lowerNumerator interval

{-# COMPILE AGDA2HS DyadicInterval #-}
{-# COMPILE AGDA2HS upperNumerator #-}
{-# COMPILE AGDA2HS intervalWidthNumerator #-}

data BinaryDigits (@0 i : Size) : Type where
  BitCons : Bool → Thunk (λ j → BinaryDigits j) i → BinaryDigits i

{-# COMPILE AGDA2HS BinaryDigits #-}

record DyadicReal : Type where
  no-eta-equality
  constructor MkDyadicReal
  field
    integerPart      : Integer
    fractionalDigits : BinaryDigits ∞
open DyadicReal public

{-# COMPILE AGDA2HS DyadicReal #-}

bitInteger : Bool → Integer
bitInteger False = 0
bitInteger True  = 1

{-# COMPILE AGDA2HS bitInteger #-}

{-
The v1.5 backend emits Nat zero/suc as 0/succ but still rejects direct Nat
patterns in compiled definitions. Its predNat/ifDec interface provides a
pattern-free recursor. Each step consumes exactly one binary digit, with no
intermediate marker list.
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
natZeroDec n with testBool (eqNat n zero)
... | Right evidence = True ⟨ natZeroIsTrue evidence ⟩
... | Left evidence  = False ⟨ natZeroIsFalse evidence ⟩

{-# COMPILE AGDA2HS natZeroDec #-}

data NatView (@0 n : Nat) : Type where
  zeroView : (@0 zeroProof : n ≡ zero) → NatView n
  sucView :
    (predecessor : Nat) →
    (@0 successorProof : n ≡ suc predecessor) →
    NatView n

{-# COMPILE AGDA2HS NatView #-}

natView : (n : Nat) → NatView n
natView n with natZeroDec n
... | True ⟨ refl ⟩ = zeroView refl
... | False ⟨ nonzero ⟩
  with predNat n nonzero
... | predecessor ⟨ refl ⟩ = sucView predecessor refl

{-# COMPILE AGDA2HS natView #-}

natRec :
  (A : @0 Nat → Type) →
  A zero →
  ((n : Nat) → A n → A (suc n)) →
  (n : Nat) → A n
natRec A zeroCase step n with natView n
... | zeroView refl = zeroCase
... | sucView predecessor refl =
  step predecessor (natRec A zeroCase step predecessor)

{-# COMPILE AGDA2HS natRec #-}

@0 natRecSuc :
  (A : @0 Nat → Type) →
  (zeroCase : A zero) →
  (step : (n : Nat) → A n → A (suc n)) →
  (n : Nat) →
  natRec A zeroCase step (suc n) ≡
    step n (natRec A zeroCase step n)
natRecSuc A zeroCase step n
  with natView (suc n)
... | zeroView ()
... | sucView predecessor refl = refl

binaryHead : BinaryDigits ∞ → Bool
binaryHead (BitCons bit _) = bit

{-# COMPILE AGDA2HS binaryHead #-}

binaryTail : BinaryDigits ∞ → BinaryDigits ∞
binaryTail (BitCons _ rest) = rest .force

{-# COMPILE AGDA2HS binaryTail #-}

binaryPrefixStep :
  BinaryDigits ∞ × Integer → BinaryDigits ∞ × Integer
binaryPrefixStep (digits , accumulator) =
  (binaryTail digits, 2 * accumulator + bitInteger (binaryHead digits))

{-# COMPILE AGDA2HS binaryPrefixStep #-}

binaryPrefixState :
  BinaryDigits ∞ → Integer → Nat → BinaryDigits ∞ × Integer
binaryPrefixState digits accumulator count =
  natRec
    (λ _ → BinaryDigits ∞ × Integer)
    (digits , accumulator)
    (λ _ state → binaryPrefixStep state)
    count

{-# COMPILE AGDA2HS binaryPrefixState #-}

binaryNumeratorFrom : BinaryDigits ∞ → Nat → Integer → Integer
binaryNumeratorFrom digits count accumulator =
  snd (binaryPrefixState digits accumulator count)

{-# COMPILE AGDA2HS binaryNumeratorFrom #-}

@0 binaryDigitAt : BinaryDigits ∞ → Nat → Bool
binaryDigitAt digits n =
  binaryHead (fst (binaryPrefixState digits 0 n))

@0 binaryPrefixStateSuc :
  (digits : BinaryDigits ∞) (accumulator : Integer) (n : Nat) →
  binaryPrefixState digits accumulator (suc n) ≡
    binaryPrefixStep (binaryPrefixState digits accumulator n)
binaryPrefixStateSuc digits accumulator n =
  natRecSuc
    (λ _ → BinaryDigits ∞ × Integer)
    (digits , accumulator)
    (λ _ state → binaryPrefixStep state)
    n

@0 binaryPrefixStepNumerator :
  (state : BinaryDigits ∞ × Integer) →
  snd (binaryPrefixStep state) ≡
    2 * snd state + bitInteger (binaryHead (fst state))
binaryPrefixStepNumerator (digits , accumulator) = refl

dyadicNumerator : DyadicReal → Nat → Integer
dyadicNumerator real n =
  binaryNumeratorFrom (fractionalDigits real) n (integerPart real)

dyadicApproximation : DyadicReal → Nat → DyadicInterval
dyadicApproximation real n =
  MkDyadicInterval (dyadicNumerator real n) n

{-# COMPILE AGDA2HS dyadicNumerator #-}
{-# COMPILE AGDA2HS dyadicApproximation #-}

@0 equalityTrans :
  ∀ {ℓ} {A : Set ℓ} {x y z : A} →
  x ≡ y → y ≡ z → x ≡ z
equalityTrans refl second = second

@0 equalityCong :
  ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} {B : Set ℓ₂}
    {x y : A} (f : A → B) →
  x ≡ y → f x ≡ f y
equalityCong f refl = refl

@0 equalitySymmetry :
  ∀ {ℓ} {A : Set ℓ} {x y : A} →
  x ≡ y → y ≡ x
equalitySymmetry refl = refl

@0 binaryPrefixStateFstIndependent :
  (digits : BinaryDigits ∞) (leftAccumulator rightAccumulator : Integer)
  (n : Nat) →
  fst (binaryPrefixState digits leftAccumulator n) ≡
    fst (binaryPrefixState digits rightAccumulator n)
binaryPrefixStateFstIndependent digits leftAccumulator rightAccumulator zero = refl
binaryPrefixStateFstIndependent digits leftAccumulator rightAccumulator (suc n) =
  equalityTrans
    (equalityCong fst
      (binaryPrefixStateSuc digits leftAccumulator n))
    (equalityTrans
      (equalityCong binaryTail
        (binaryPrefixStateFstIndependent
          digits leftAccumulator rightAccumulator n))
      (equalityCong fst
        (equalitySymmetry
          (binaryPrefixStateSuc digits rightAccumulator n))))

@0 binaryNumeratorStep :
  (digits : BinaryDigits ∞) (n : Nat) (accumulator : Integer) →
  binaryNumeratorFrom digits (suc n) accumulator ≡
    2 * binaryNumeratorFrom digits n accumulator +
      bitInteger (binaryDigitAt digits n)
binaryNumeratorStep digits n accumulator =
  equalityTrans
    (equalityCong snd (binaryPrefixStateSuc digits accumulator n))
    (equalityTrans
      (binaryPrefixStepNumerator
        (binaryPrefixState digits accumulator n))
      (equalityCong
        (λ bitValue →
          2 * snd (binaryPrefixState digits accumulator n) + bitValue)
        (equalityCong
          (λ remaining → bitInteger (binaryHead remaining))
          (binaryPrefixStateFstIndependent digits accumulator 0 n))))

@0 dyadicNumeratorRefines :
  ∀ (real : DyadicReal) (n : Nat) →
  dyadicNumerator real (suc n) ≡
    2 * dyadicNumerator real n +
      bitInteger (binaryDigitAt (fractionalDigits real) n)
dyadicNumeratorRefines real n =
  binaryNumeratorStep (fractionalDigits real) n (integerPart real)

@0 intervalUpperIsSuccessor :
  ∀ interval →
  upperNumerator interval ≡ lowerNumerator interval + 1
intervalUpperIsSuccessor interval = refl

@0 approximationHasRequestedPrecision :
  ∀ real n →
  precisionBits (dyadicApproximation real n) ≡ n
approximationHasRequestedPrecision real n = refl

@0 binaryDigitIsBounded :
  ∀ bit → IsTrue (bitInteger bit <= 1)
binaryDigitIsBounded False = Haskell.Prelude.IsTrue.itsTrue
binaryDigitIsBounded True  = Haskell.Prelude.IsTrue.itsTrue

{-
The interval width is exactly one numerator unit, hence 2⁻ⁿ at precision n.
The refinement equation and the 0-or-1 digit bound show that each next
interval is nested inside the previous interval. The modulus is explicit:
precision n gives width 2⁻ⁿ.

Integer-valued exact reals have the constant zero fractional stream.
-}

zeroDigits : ∀ {@0 i} → BinaryDigits i
zeroDigits {i = i} =
  BitCons False (λ where .force {j} → zeroDigits {i = j})

{-# COMPILE AGDA2HS zeroDigits #-}

integerAsDyadicReal : Integer → DyadicReal
integerAsDyadicReal n = MkDyadicReal n (zeroDigits {i = ∞})

{-# COMPILE AGDA2HS integerAsDyadicReal #-}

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

record DyadicRational : Type where
  no-eta-equality
  constructor MkDyadicRational
  field
    dyadicNumeratorValue : Integer
    denominatorPower    : Nat
    @0 lowestTerms :
      Either
        (IsTrue (eqNat denominatorPower zero))
        (IsFalse (eqNat denominatorPower zero) ×
         IsTrue (integerOdd dyadicNumeratorValue))
open DyadicRational public

{-# COMPILE AGDA2HS DyadicRational #-}

pow2Natural : Nat → Integer
pow2Natural count =
  natRec
    (λ _ → Integer)
    1
    (λ _ previous → 2 * previous)
    count

{-# COMPILE AGDA2HS pow2Natural #-}

integerOddDec : (value : Integer) → Dec (IsTrue (integerOdd value))
integerOddDec value = iDecIsTrue

@0 natSuccessorNonzero : (n : Nat) → IsFalse (eqNat (suc n) zero)
natSuccessorNonzero n = IsFalse.itsFalse

normaliseDyadicStep :
  (exponent : Nat) →
  (Integer → DyadicRational) →
  Integer →
  DyadicRational
normaliseDyadicStep exponent previous value =
  ifDec (integerOddDec value)
    (λ {{oddValue}} →
      MkDyadicRational value (suc exponent)
        (Right (natSuccessorNonzero exponent , oddValue)))
    (λ {{_}} → previous (div value 2))

{-# COMPILE AGDA2HS integerOddDec #-}
{-# COMPILE AGDA2HS normaliseDyadicStep #-}

normaliseDyadic : Integer → Nat → DyadicRational
normaliseDyadic numerator exponent =
  natRec
    (λ _ → Integer → DyadicRational)
    (λ value →
      MkDyadicRational value zero (Left IsTrue.itsTrue))
    (λ n previous value → normaliseDyadicStep n previous value)
    exponent
    numerator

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

{-# COMPILE AGDA2HS dyadicAdd #-}
{-# COMPILE AGDA2HS dyadicNegate #-}
{-# COMPILE AGDA2HS dyadicSubtract #-}
{-# COMPILE AGDA2HS dyadicMultiply #-}
{-# COMPILE AGDA2HS dyadicHalf #-}
{-# COMPILE AGDA2HS dyadicFromInteger #-}

{-
==============================================================================
I.a. DETAILED CUTS AND PROPOSITIONAL TRUNCATION
==============================================================================

Truncation is a proof-irrelevant proposition in Agda's Prop sort. Its
constructor embeds a witness, while Agda restricts elimination from Prop
to proposition-valued targets. This needs --prop.

DyadicCut retains the erased evidence that its lower/upper membership
predicates satisfy the cut laws. Propext turns mutual inclusion into equality
of membership propositions. The erased set quotient identifies cuts whenever
both lower- and upper-membership predicates are pointwise equal.
-}

data Trunc {ℓ} (A : Set ℓ) : Prop ℓ where
  squash : A → Trunc A

dyadicLessBool : DyadicRational → DyadicRational → Bool
dyadicLessBool left right =
  dyadicNumeratorValue left *
    pow2Natural (denominatorPower right)
  <
  dyadicNumeratorValue right *
    pow2Natural (denominatorPower left)


dyadicZero : DyadicRational
dyadicZero = normaliseDyadic 0 zero

dyadicFromNat : Nat → DyadicRational
dyadicFromNat n = normaliseDyadic (fromNat n) zero

dyadicLessEqual : DyadicRational → DyadicRational → Bool
dyadicLessEqual left right = not (dyadicLessBool right left)

dyadicPositivePart : DyadicRational → DyadicRational
dyadicPositivePart value =
  if dyadicLessBool value dyadicZero then dyadicZero else value

{-# COMPILE AGDA2HS dyadicZero #-}
{-# COMPILE AGDA2HS dyadicFromNat #-}
{-# COMPILE AGDA2HS dyadicLessEqual #-}
{-# COMPILE AGDA2HS dyadicPositivePart #-}

dyadicIntervalLower : DyadicInterval → DyadicRational
dyadicIntervalLower interval =
  normaliseDyadic (lowerNumerator interval) (precisionBits interval)

dyadicIntervalUpper : DyadicInterval → DyadicRational
dyadicIntervalUpper interval =
  normaliseDyadic (upperNumerator interval) (precisionBits interval)

{-# COMPILE AGDA2HS dyadicLessBool #-}
{-# COMPILE AGDA2HS dyadicIntervalLower #-}
{-# COMPILE AGDA2HS dyadicIntervalUpper #-}

record DyadicCut : Set₁ where
  constructor MkDyadicCut
  field
    @0 lowerCut : DyadicRational → Set
    @0 upperCut : DyadicRational → Set

    @0 lowerIsProposition :
      ∀ q → (x y : lowerCut q) → x ≡ y
    @0 upperIsProposition :
      ∀ q → (x y : upperCut q) → x ≡ y

    @0 lowerInhabited :
      Trunc (Σ[ q ∈ DyadicRational ] lowerCut q)
    @0 upperInhabited :
      Trunc (Σ[ q ∈ DyadicRational ] upperCut q)

    @0 lowerRounded :
      ∀ q → lowerCut q →
        Trunc
          (Σ[ p ∈ DyadicRational ]
            (IsTrue (dyadicLessBool q p) × lowerCut p))
    @0 upperRounded :
      ∀ q → upperCut q →
        Trunc
          (Σ[ p ∈ DyadicRational ]
            (IsTrue (dyadicLessBool p q) × upperCut p))

    @0 cutsSeparated :
      ∀ p q → lowerCut p → upperCut q →
        IsTrue (dyadicLessBool p q)
    @0 cutsLocated :
      ∀ p q → IsTrue (dyadicLessBool p q) →
        Trunc (Either (lowerCut p) (upperCut q))

open DyadicCut public

record DyadicCutEquivalent
    (left right : DyadicCut) : Set₁ where
  constructor MkDyadicCutEquivalent
  field
    @0 lowerEquality :
      ∀ q → lowerCut left q ≡ lowerCut right q
    @0 upperEquality :
      ∀ q → upperCut left q ≡ upperCut right q
open DyadicCutEquivalent public

{-
This is TypeTopology's lower-cut inclusion order on Dedekind cuts. Mutual
lower and upper inclusions yield equality of the two cut predicates by
propositional extensionality, as in same-cuts-gives-equality.
-}
@0 DyadicCutLe : DyadicCut → DyadicCut → Set
DyadicCutLe left right =
  ∀ q → lowerCut left q → lowerCut right q

@0 dyadicCutLeRefl : ∀ cut → DyadicCutLe cut cut
dyadicCutLeRefl cut q member = member

@0 dyadicCutLeTrans :
  ∀ {left middle right} →
  DyadicCutLe left middle →
  DyadicCutLe middle right →
  DyadicCutLe left right
dyadicCutLeTrans first second q member =
  second q (first q member)

@0 cutEquivalentFromInclusions :
  ∀ {left right} →
  DyadicCutLe left right →
  DyadicCutLe right left →
  (∀ q → upperCut left q → upperCut right q) →
  (∀ q → upperCut right q → upperCut left q) →
  DyadicCutEquivalent left right
cutEquivalentFromInclusions {left} {right}
  lowerForward lowerBackward upperForward upperBackward =
  MkDyadicCutEquivalent
    (λ q →
      propext
        (lowerIsProposition left q)
        (lowerIsProposition right q)
        (lowerForward q)
        (lowerBackward q))
    (λ q →
      propext
        (upperIsProposition left q)
        (upperIsProposition right q)
        (upperForward q)
        (upperBackward q))

@0 equalitySym :
  ∀ {ℓ} {A : Set ℓ} {x y : A} →
  x ≡ y → y ≡ x
equalitySym refl = refl

@0 cutEquivalentRefl :
  ∀ cut → DyadicCutEquivalent cut cut
cutEquivalentRefl cut =
  MkDyadicCutEquivalent
    (λ q → refl)
    (λ q → refl)

@0 cutEquivalentSym :
  ∀ {left right} →
  DyadicCutEquivalent left right →
  DyadicCutEquivalent right left
cutEquivalentSym equivalent =
  MkDyadicCutEquivalent
    (λ q → equalitySym (lowerEquality equivalent q))
    (λ q → equalitySym (upperEquality equivalent q))

@0 cutEquivalentTrans :
  ∀ {left middle right} →
  DyadicCutEquivalent left middle →
  DyadicCutEquivalent middle right →
  DyadicCutEquivalent left right
cutEquivalentTrans first second =
  MkDyadicCutEquivalent
    (λ q → equalityTrans (lowerEquality first q) (lowerEquality second q))
    (λ q → equalityTrans (upperEquality first q) (upperEquality second q))

DedekindReal : Set₁
DedekindReal =
  Agda.Builtin.Erased.Quotient._/_ DyadicCut DyadicCutEquivalent

@0 realFromCut : DyadicCut → DedekindReal
realFromCut cut = [ cut ]

DedekindRealEquivalent : DedekindReal → DedekindReal → Set₁
DedekindRealEquivalent = _≡_

@0 realFromCutRespectsEquivalence :
  ∀ left right →
  DyadicCutEquivalent left right →
  DedekindRealEquivalent (realFromCut left) (realFromCut right)
realFromCutRespectsEquivalence left right equivalent =
  resp equivalent

record DyadicSearchRealizes
    (search : DyadicReal) (cut : DyadicCut) : Set₁ where
  constructor MkDyadicSearchRealizes
  field
    @0 lowerSearchSound :
      ∀ q n →
        IsTrue
          (dyadicLessBool q
            (dyadicIntervalLower (dyadicApproximation search n))) →
        lowerCut cut q
    @0 lowerSearchComplete :
      ∀ q → lowerCut cut q →
        Trunc
          (Σ[ n ∈ Nat ]
            IsTrue
              (dyadicLessBool q
                (dyadicIntervalLower (dyadicApproximation search n))))

    @0 upperSearchSound :
      ∀ q n →
        IsTrue
          (dyadicLessBool
            (dyadicIntervalUpper (dyadicApproximation search n)) q) →
        upperCut cut q
    @0 upperSearchComplete :
      ∀ q → upperCut cut q →
        Trunc
          (Σ[ n ∈ Nat ]
            IsTrue
              (dyadicLessBool
                (dyadicIntervalUpper (dyadicApproximation search n)) q))
open DyadicSearchRealizes public

record CertifiedDyadicReal : Set₁ where
  no-eta-equality
  constructor MkCertifiedDyadicReal
  field
    dyadicSearch : DyadicReal
    @0 dedekindCut : DyadicCut
    @0 MkDyadicSearchRealizesCut :
      DyadicSearchRealizes dyadicSearch dedekindCut
open CertifiedDyadicReal public

@0 certifiedDedekindReal : CertifiedDyadicReal → DedekindReal
certifiedDedekindReal real = realFromCut (dedekindCut real)

{-# COMPILE AGDA2HS CertifiedDyadicReal #-}

{-
A CertifiedDyadicReal has two views of the same value. dyadicSearch is
the runtime observer and computes exact enclosing dyadic intervals on
demand. dedekindCut is the proof-level extensional real. The erased
realization witness states that every strict cut membership is eventually
certified by a sufficiently narrow search interval, and every strict
interval bound belongs to the corresponding cut.
-}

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

record MalthusianRealParameters : Set₁ where
  no-eta-equality
  constructor MkMalthusianRealParameters
  field
    totalFactorProductivity : CertifiedDyadicReal
    landQuality             : CertifiedDyadicReal
    elasticity              : CobbDouglasElasticity
    subsistenceIncome       : CertifiedDyadicReal
    fertilityPreference    : CertifiedDyadicReal
    childRearingTimeCost   : CertifiedDyadicReal
open MalthusianRealParameters public

{-# COMPILE AGDA2HS MalthusianRealParameters #-}

record MalthusianRealFrame : Set₁ where
  no-eta-equality
  constructor MkMalthusianRealFrame
  field
    outputPerWorker : CertifiedDyadicReal
    realWage        : CertifiedDyadicReal
    observedNeed    : CertifiedDyadicReal
    childrenPerAdult : CertifiedDyadicReal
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
  dyadicIntervalLower
    (dyadicApproximation
      (dyadicSearch (outputPerWorker frame))
      precision)

outputPerWorkerUpper : MalthusianRealFrame → Nat → DyadicRational
outputPerWorkerUpper frame precision =
  dyadicIntervalUpper
    (dyadicApproximation
      (dyadicSearch (outputPerWorker frame))
      precision)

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

natMonusStep : Nat → (Nat → Nat) → Nat → Nat
natMonusStep left previous right =
  ifDec (natZeroDec right)
    (λ where {{refl}} → suc left)
    (λ {{nonzero}} →
      case predNat right nonzero of λ where
        (predecessor ⟨ refl ⟩) → previous predecessor)

{-# COMPILE AGDA2HS natMonusStep #-}

natMonus : Nat → Nat → Nat
natMonus left right =
  natRec
    (λ _ → Nat → Nat)
    (λ _ → zero)
    natMonusStep
    left
    right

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
    accountingPrecision : Nat
    realParameters      : MalthusianRealParameters
    realFrame           :
      MalthusianRealParameters → Economy → MalthusianRealFrame
    periodFlow          :
      (state : Economy) →
      (frame : MalthusianRealFrame) →
      PeriodFlow state frame accountingPrecision
open MalthusianModel public

economyNext : MalthusianModel → Economy → Economy
economyNext model state =
  let frame = realFrame model (realParameters model) state
      precision = accountingPrecision model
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
  MalthusianModel → Economy → Prop
EventuallyLabourShortage model initial =
  Trunc (LabourShortageOccurrence (firstLabourShortage model initial))

data MalthusianStream (@0 i : Size) : Set₁ where
  MalthusianCons :
    Economy →
    MalthusianRealFrame →
    Thunk (λ j → MalthusianStream j) i →
    MalthusianStream i

{-# COMPILE AGDA2HS MalthusianStream #-}

malthusianNext :
  ∀ {@0 i} → MalthusianModel → Economy → MalthusianStream i
malthusianNext {i = i} model state =
  let nextState = economyNext model state
  in MalthusianCons
       nextState
       (realFrame model (realParameters model) nextState)
       (λ where .force {j} → malthusianNext {i = j} model nextState)

malthusianTrajectory :
  ∀ {@0 i} → MalthusianModel → Economy → MalthusianStream i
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
  natRec
    (λ _ → Economy)
    state
    (λ _ previous → economyNext model previous)
    periods

{-# COMPILE AGDA2HS economyAt #-}

@0 economyAtNext :
  (model : MalthusianModel) (initial : Economy) (period : Nat) →
  economyAt model initial (suc period) ≡
    economyNext model (economyAt model initial period)
economyAtNext model initial period =
  natRecSuc
    (λ _ → Economy)
    initial
    (λ _ previous → economyNext model previous)
    period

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
  ∀ {@0 i} → MalthusianStream i → Economy
malthusianHead (MalthusianCons current _ _) = current

@0 malthusianStreamHead :
  (model : MalthusianModel) (state : Economy) →
  malthusianHead (malthusianTrajectory {i = ∞} model state) ≡ state
malthusianStreamHead model state = refl


