{-
Constructive Malthusian model with labour-capacity accounting.

The options and Agda2HS base imports match CanonicalLearnerMonolith.
The additional Delay import is used only for a witness-sensitive search
for the first labour-shortage period.
-}
{-# OPTIONS
--erasure
--no-projection-like
--prop
--sized-types
--no-eta-equality
--type-in-type
--no-fast-reduce
--no-termination-check
--lossy-unification
--double-check
--confluence-check
--erased-funext
--erased-propext
--erased-quotients
#-}

module MalthusianLabourMonolith where

open import Agda.Builtin.Reflection public hiding (Type; abs; absurd; pi)
open import Haskell.Prelude public hiding (Double)
open import Haskell.Extra.Sigma public
open import Haskell.Prim.Thunk public hiding (↑_)
open import Haskell.Extra.Delay public
open import Haskell.Prim using (itsTrue)

import Agda.Builtin.Erased.Funext as ErasedFunext
import Agda.Builtin.Erased.Propext as ErasedPropext
import Agda.Builtin.Erased.Quotient as ErasedQuotient

module Refl = Agda.Builtin.Reflection
module PublicHaskellPrelude = Haskell.Prelude
module PublicThunk = Haskell.Prim.Thunk
module PublicDelay = Haskell.Extra.Delay

{-
Propositional truncation from Agda 2.9 erased set quotients.

The quotient is formed by the indiscrete relation. Its point constructor is
computationally the identity; its quotient equations and recursor are erased.
This gives a proof-only existential interface without Cubical Agda or an
extra library postulate.
-}

IsProposition : Type → Type
IsProposition A = (x y : A) → x ≡ y

pathSym : {A : Type} {x y : A} → x ≡ y → y ≡ x
pathSym refl = refl

pathTrans :
  {A : Type} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
pathTrans refl refl = refl

pathTransSym :
  {A : Type} {x y : A} (p : x ≡ y) →
  pathTrans p (pathSym p) ≡ refl
pathTransSym refl = refl

IsPropositionToSet :
  {A : Type} → IsProposition A → Is-set A
IsPropositionToSet prop p q =
  pathTrans (pathSym (propPrimePath p)) (propPrimePath q)
  where
    propPrime : (x y : A) → x ≡ y
    propPrime x y = pathTrans (prop x y) (pathSym (prop y y))

    propPrimePath : {x y : A} (p : x ≡ y) →
                    propPrime x y ≡ p
    propPrimePath refl = pathTransSym refl

∥_∥ : Type → Type
∥ A ∥ = A / (λ _ _ → ⊤)

∣_∣ : {A : Type} → A → ∥ A ∥
∣ x ∣ = [ x ]

@0 truncationIsProposition :
  {A : Type} → IsProposition (∥ A ∥)
truncationIsProposition {A} x y =
  qrec (λ y → x ≡ y)
    (λ y →
      qrec (λ x → x ≡ [ y ])
        (λ _ → resp tt)
        (λ _ → set _ _)
        (λ _ → IsPropositionToSet (λ p q → set _ _))
        x)
    (λ _ → set _ _)
    (λ _ → IsPropositionToSet (λ p q → set _ _))
    y

@0 truncationRec :
  {A B : Type} →
  IsProposition B →
  (A → B) →
  ∥ A ∥ →
  B
truncationRec prop f =
  qrec _ f
    (λ _ → prop _ _)
    (λ _ → IsPropositionToSet prop)


{-
==============================================================================
I. ON-DEMAND DYADIC REALS
==============================================================================

A DyadicReal is an integer part followed by an infinite binary digit stream.
The tail is delayed by Haskell.Prim.Thunk. At precision n, the observer
returns the exact dyadic interval [Nₙ / 2ⁿ, (Nₙ + 1) / 2ⁿ].

The proof layer below pairs a runtime observer with a Dedekind cut and an
erased realization certificate. Extensional equality identifies cuts that
have the same lower and upper predicates.

This represents constructive reals supplied by computable binary expansions.
It does not claim that every abstract Bishop real has such a computable
expansion, or that arbitrary fractional powers have already been evaluated.
-}

record DyadicInterval : Type where
  constructor mkDyadicInterval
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
  bitCons : Bool → Thunk BinaryDigits i → BinaryDigits i

{-# COMPILE AGDA2HS BinaryDigits #-}

record DyadicReal : Type where
  constructor dyadicReal
  field
    integerPart      : Integer
    fractionalDigits : BinaryDigits ∞
open DyadicReal public

{-# COMPILE AGDA2HS DyadicReal #-}

bitInteger : Bool → Integer
bitInteger False = 0
bitInteger True  = 1

{-# COMPILE AGDA2HS bitInteger #-}

binaryNumeratorFrom :
  ∀ {@0 i} → BinaryDigits i → Nat → Integer → Integer
binaryNumeratorFrom digits n accumulator =
  if n == 0
  then accumulator
  else
    binaryNumeratorFrom
      (case digits of λ where
        (bitCons _ rest) → rest .force)
      (n - 1)
      (2 * accumulator +
        bitInteger (case digits of λ where
          (bitCons bit _) → bit))

{-# COMPILE AGDA2HS binaryNumeratorFrom #-}

dyadicNumerator : DyadicReal → Nat → Integer
dyadicNumerator real n =
  binaryNumeratorFrom (fractionalDigits real) n (integerPart real)

dyadicApproximation : DyadicReal → Nat → DyadicInterval
dyadicApproximation real n =
  mkDyadicInterval (dyadicNumerator real n) n

{-# COMPILE AGDA2HS dyadicNumerator #-}
{-# COMPILE AGDA2HS dyadicApproximation #-}

@0 binaryDigitAt : ∀ {@0 i} → BinaryDigits i → Nat → Bool
binaryDigitAt (bitCons bit _) zero = bit
binaryDigitAt (bitCons _ rest) (suc n) =
  binaryDigitAt (rest .force) n

@0 binaryNumeratorStep :
  ∀ {@0 i} (digits : BinaryDigits i) (n : Nat) (accumulator : Integer) →
  binaryNumeratorFrom digits (suc n) accumulator ≡
    2 * binaryNumeratorFrom digits n accumulator +
      bitInteger (binaryDigitAt digits n)
binaryNumeratorStep (bitCons bit rest) zero accumulator = refl
binaryNumeratorStep (bitCons bit rest) (suc n) accumulator =
  binaryNumeratorStep
    (rest .force)
    n
    (2 * accumulator + bitInteger bit)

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
binaryDigitIsBounded False = itsTruesTrue
binaryDigitIsBounded True  = itsTruesTrue

{-
The interval width is exactly one numerator unit, hence 2⁻ⁿ at precision n.
The refinement equation and the 0-or-1 digit bound show that each next
interval is nested inside the previous interval. The modulus is explicit:
precision n gives width 2⁻ⁿ.

Integer-valued exact reals have the constant zero fractional stream.
-}

zeroDigits : ∀ {@0 i} → BinaryDigits i
zeroDigits = bitCons False (λ where .force → zeroDigits)

{-# COMPILE AGDA2HS zeroDigits #-}

integerAsDyadicReal : Integer → DyadicReal
integerAsDyadicReal n = dyadicReal n zeroDigits

{-# COMPILE AGDA2HS integerAsDyadicReal #-}

{-
A dyadic rational is represented without normalization or quotienting:
numerator / 2^denominatorPower. Equality of representations is intensional.
-}

record DyadicRational : Type where
  constructor dyadicRational
  field
    dyadicNumeratorValue : Integer
    denominatorPower      : Nat
open DyadicRational public

{-# COMPILE AGDA2HS DyadicRational #-}

private
  pow2Integer : Integer → Integer
  pow2Integer n =
    if n == 0
    then 1
    else 2 * pow2Integer (n - 1)

  {-# COMPILE AGDA2HS pow2Integer #-}

pow2Natural : Nat → Integer
pow2Natural n = pow2Integer (fromNat n)

{-# COMPILE AGDA2HS pow2Natural #-}

dyadicAdd : DyadicRational → DyadicRational → DyadicRational
dyadicAdd left right =
  dyadicRational
    (dyadicNumeratorValue left *
       pow2Natural (denominatorPower right) +
     dyadicNumeratorValue right *
       pow2Natural (denominatorPower left))
    (denominatorPower left + denominatorPower right)

dyadicNegate : DyadicRational → DyadicRational
dyadicNegate value =
  dyadicRational (negate (dyadicNumeratorValue value))
                 (denominatorPower value)

dyadicSubtract : DyadicRational → DyadicRational → DyadicRational
dyadicSubtract left right =
  dyadicAdd left (dyadicNegate right)

dyadicMultiply : DyadicRational → DyadicRational → DyadicRational
dyadicMultiply left right =
  dyadicRational
    (dyadicNumeratorValue left * dyadicNumeratorValue right)
    (denominatorPower left + denominatorPower right)

dyadicHalf : DyadicRational → DyadicRational
dyadicHalf value =
  dyadicRational
    (dyadicNumeratorValue value)
    (suc (denominatorPower value))

dyadicFromInteger : Integer → DyadicRational
dyadicFromInteger value = dyadicRational value zero

@0 DyadicRationalEquivalent :
  DyadicRational → DyadicRational → Type
DyadicRationalEquivalent left right =
  IsTrue
    (dyadicNumeratorValue left *
       pow2Natural (denominatorPower right) ==
     dyadicNumeratorValue right *
       pow2Natural (denominatorPower left))

{-# COMPILE AGDA2HS dyadicAdd #-}
{-# COMPILE AGDA2HS dyadicNegate #-}
{-# COMPILE AGDA2HS dyadicSubtract #-}
{-# COMPILE AGDA2HS dyadicMultiply #-}
{-# COMPILE AGDA2HS dyadicHalf #-}
{-# COMPILE AGDA2HS dyadicFromInteger #-}

{-
==============================================================================
I.a. DEDekIND CUTS AND IMPREDICATIVE PROPOSITIONAL TRUNCATION
==============================================================================

A Dedekind real over the dyadics is a pair of located lower and upper cuts.
The cut representation identifies different binary expansions of the same
real and different numerator/denominator representations of the same dyadic.

ResizedProposition is Escardo's proposition-as-a-type encoding. Its carrier
is Set₁, while the collection of such propositions lives in Type. This use
of --type-in-type supplies the resizing step. It is logically inconsistent
as an unrestricted Agda option, so every use here is proof-only and erased.

Trunc quantifies over all propositions and supports elimination only into a
proposition. Function extensionality proves proof irrelevance of Trunc.
Propositional extensionality and function extensionality turn pointwise cut
equivalence into equality of cut predicates. The quotient identifies cuts
extensionally.
-}

IsProposition : ∀ {ℓ} → Set ℓ → Set ℓ
IsProposition A = (x y : A) → x ≡ y

pathSym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
pathSym refl = refl

pathTrans :
  ∀ {ℓ} {A : Set ℓ} {x y z : A} →
  x ≡ y → y ≡ z → x ≡ z
pathTrans refl refl = refl

pathTransSym :
  ∀ {ℓ} {A : Set ℓ} {x y : A} (p : x ≡ y) →
  pathTrans p (pathSym p) ≡ refl
pathTransSym refl = refl

IsPropositionToSet :
  ∀ {ℓ} {A : Set ℓ} →
  IsProposition A → ErasedQuotient.Is-set A
IsPropositionToSet prop p q =
  pathTrans (pathSym (propPrimePath p)) (propPrimePath q)
  where
    propPrime : (x y : A) → x ≡ y
    propPrime x y = pathTrans (prop x y) (pathSym (prop y y))

    propPrimePath : {x y : A} (p : x ≡ y) →
                    propPrime x y ≡ p
    propPrimePath refl = pathTransSym refl

Trunc : ∀ {ℓ} → Set ℓ → Set ℓ
Trunc A = ErasedQuotient._/_ A (λ _ _ → ⊤)

truncate : ∀ {ℓ} {A : Set ℓ} → A → Trunc A
truncate = ErasedQuotient.[_]

Trunc-rec :
  ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} {B : Set ℓ₂} →
  IsProposition B →
  (A → B) →
  Trunc A →
  B
Trunc-rec prop f =
  ErasedQuotient.qrec _ f
    (λ _ → prop _ _)
    (λ _ → IsPropositionToSet prop)

@0 Trunc-is-proposition :
  ∀ {ℓ} {A : Set ℓ} →
  IsProposition (Trunc A)
Trunc-is-proposition {A} x y =
  ErasedQuotient.qrec (λ y → x ≡ y)
    (λ y →
      ErasedQuotient.qrec (λ x → x ≡ ErasedQuotient.[ y ])
        (λ _ → ErasedQuotient.resp tt)
        (λ _ → ErasedQuotient.set _ _)
        (λ _ → IsPropositionToSet (λ p q → ErasedQuotient.set _ _))
        x)
    (λ _ → ErasedQuotient.set _ _)
    (λ _ → IsPropositionToSet (λ p q → ErasedQuotient.set _ _))
    y

dyadicLessBool : DyadicRational → DyadicRational → Bool
dyadicLessBool left right =
  dyadicNumeratorValue left *
    pow2Natural (denominatorPower right)
  <
  dyadicNumeratorValue right *
    pow2Natural (denominatorPower left)

dyadicIntervalLower : DyadicInterval → DyadicRational
dyadicIntervalLower interval =
  dyadicRational
    (lowerNumerator interval)
    (precisionBits interval)

dyadicIntervalUpper : DyadicInterval → DyadicRational
dyadicIntervalUpper interval =
  dyadicRational
    (upperNumerator interval)
    (precisionBits interval)

{-# COMPILE AGDA2HS dyadicLessBool #-}
{-# COMPILE AGDA2HS dyadicIntervalLower #-}
{-# COMPILE AGDA2HS dyadicIntervalUpper #-}

record DyadicCut : Type where
  constructor dyadicCut
  field
    @0 lowerCut : DyadicRational → Set₁
    @0 upperCut : DyadicRational → Set₁

    @0 lowerIsProposition :
      ∀ q → ErasedPropext.Is-proposition (lowerCut q)
    @0 upperIsProposition :
      ∀ q → ErasedPropext.Is-proposition (upperCut q)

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

    @0 lowerRepresentationInvariant :
      ∀ p q → DyadicRationalEquivalent p q →
        lowerCut p → lowerCut q
    @0 upperRepresentationInvariant :
      ∀ p q → DyadicRationalEquivalent p q →
        upperCut p → upperCut q
open DyadicCut public

record DyadicCutEquivalent
    (left right : DyadicCut) : Type where
  constructor mkDyadicCutEquivalent
  field
    @0 lowerForward :
      ∀ q → lowerCut left q → lowerCut right q
    @0 lowerBackward :
      ∀ q → lowerCut right q → lowerCut left q
    @0 upperForward :
      ∀ q → upperCut left q → upperCut right q
    @0 upperBackward :
      ∀ q → upperCut right q → upperCut left q
open DyadicCutEquivalent public

@0 cutEquivalentRefl :
  ∀ cut → DyadicCutEquivalent cut cut
cutEquivalentRefl cut =
  mkDyadicCutEquivalent
    (λ q member → member)
    (λ q member → member)
    (λ q member → member)
    (λ q member → member)

@0 cutEquivalentSym :
  ∀ {left right} →
  DyadicCutEquivalent left right →
  DyadicCutEquivalent right left
cutEquivalentSym equivalent =
  mkDyadicCutEquivalent
    (lowerBackward equivalent)
    (lowerForward equivalent)
    (upperBackward equivalent)
    (upperForward equivalent)

@0 cutEquivalentTrans :
  ∀ {left middle right} →
  DyadicCutEquivalent left middle →
  DyadicCutEquivalent middle right →
  DyadicCutEquivalent left right
cutEquivalentTrans first second =
  mkDyadicCutEquivalent
    (λ q member → lowerForward second q (lowerForward first q member))
    (λ q member → lowerBackward first q (lowerBackward second q member))
    (λ q member → upperForward second q (upperForward first q member))
    (λ q member → upperBackward first q (upperBackward second q member))

@0 lowerCutExtensionality :
  ∀ left right →
  DyadicCutEquivalent left right →
  lowerCut left ≡ lowerCut right
lowerCutExtensionality left right equivalent =
  ErasedFunext.funext
    (λ q →
      ErasedPropext.propext
        (lowerIsProposition left q)
        (lowerIsProposition right q)
        (lowerForward equivalent q)
        (lowerBackward equivalent q))

@0 upperCutExtensionality :
  ∀ left right →
  DyadicCutEquivalent left right →
  upperCut left ≡ upperCut right
upperCutExtensionality left right equivalent =
  ErasedFunext.funext
    (λ q →
      ErasedPropext.propext
        (upperIsProposition left q)
        (upperIsProposition right q)
        (upperForward equivalent q)
        (upperBackward equivalent q))

DedekindReal : Type
DedekindReal =
  ErasedQuotient._/_ DyadicCut DyadicCutEquivalent

realFromCut : DyadicCut → DedekindReal
realFromCut = ErasedQuotient.[_]

@0 realFromCutRespectsEquivalence :
  ∀ left right →
  DyadicCutEquivalent left right →
  realFromCut left ≡ realFromCut right
realFromCutRespectsEquivalence left right equivalent =
  ErasedQuotient.resp equivalent

record DyadicSearchRealizes
    (search : DyadicReal) (cut : DyadicCut) : Type where
  constructor dyadicSearchRealizes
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

record CertifiedDyadicReal : Type where
  constructor certifiedDyadicReal
  field
    dyadicSearch : DyadicReal
    @0 dedekindCut : DyadicCut
    @0 dyadicSearchRealizesCut :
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
  constructor mkCobbDouglasElasticity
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

record MalthusianRealParameters : Type where
  constructor malthusianRealParameters
  field
    totalFactorProductivity : CertifiedDyadicReal
    landQuality             : CertifiedDyadicReal
    elasticity              : CobbDouglasElasticity
    subsistenceIncome       : CertifiedDyadicReal
open MalthusianRealParameters public

{-# COMPILE AGDA2HS MalthusianRealParameters #-}

record MalthusianRealFrame : Type where
  constructor malthusianRealFrame
  field
    outputPerWorker : CertifiedDyadicReal
    realWage        : CertifiedDyadicReal
    observedNeed    : CertifiedDyadicReal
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
II. LABOUR AS A PERIODIC PRODUCTIVE FLOW
==============================================================================

People and labour services are separate quantities. workers is a population
count. hoursPerWorker and skillFactor convert that stock into effective
labour capacity for one period. Used labour is bounded by that capacity.
Unused labour capacity is a flow for that period, not stored human time.
-}

minNat : Nat → Nat → Nat
minNat left right = if left <= right then left else right

{-# COMPILE AGDA2HS minNat #-}

@0 minNatBoundLeft :
  ∀ left right → IsTrue (minNat left right <= left)
minNatBoundLeft zero right = itsTrue
minNatBoundLeft (suc left) zero = itsTrue
minNatBoundLeft (suc left) (suc right) =
  minNatBoundLeft left right

record LabourAccount : Type where
  constructor mkLabourAccount
  field
    workers         : Nat
    hoursPerWorker  : Nat
    skillFactor     : Nat
    labourDemand    : Nat
    labourUsed      : Nat
    @0 usedWithinCapacity :
      IsTrue (labourUsed <= workers * hoursPerWorker * skillFactor)
open LabourAccount public

labourCapacity : LabourAccount → Nat
labourCapacity account =
  workers account * hoursPerWorker account * skillFactor account

makeLabourAccount :
  Nat → Nat → Nat → Nat → LabourAccount
makeLabourAccount people hours skill demand =
  mkLabourAccount
    people hours skill demand
    (minNat (people * hours * skill) demand)
    (minNatBoundLeft (people * hours * skill) demand)

labourSurplus : LabourAccount → Nat
labourSurplus account =
  labourCapacity account - labourUsed account

labourShortage : LabourAccount → Nat
labourShortage account =
  labourDemand account - labourUsed account

productiveLabour : Nat → LabourAccount → Nat
productiveLabour landSlots account =
  minNat landSlots (labourUsed account)

landInducedLabourDisplacement : Nat → LabourAccount → Nat
landInducedLabourDisplacement landSlots account =
  labourUsed account - productiveLabour landSlots account

landBoundedLabour :
  ∀ landSlots account →
  IsTrue (productiveLabour landSlots account <= landSlots)
landBoundedLabour landSlots account =
  minNatBoundLeft landSlots (labourUsed account)

{-# COMPILE AGDA2HS LabourAccount #-}
{-# COMPILE AGDA2HS labourCapacity #-}
{-# COMPILE AGDA2HS makeLabourAccount #-}
{-# COMPILE AGDA2HS labourSurplus #-}
{-# COMPILE AGDA2HS labourShortage #-}
{-# COMPILE AGDA2HS productiveLabour #-}
{-# COMPILE AGDA2HS landInducedLabourDisplacement #-}

{-
==============================================================================
III. ECONOMIC STATE AND RESOURCE ACCOUNTING
==============================================================================
-}

record Economy : Type where
  constructor mkEconomy
  field
    population       : Nat
    labour           : LabourAccount
    landSlots        : Nat
    foodStock                 : Nat
    foodProductivity          : Nat
    subsistenceFoodPerPerson  : Nat
    elitePositions            : Nat
    incumbentElites  : Nat
    eliteAspirants   : Nat
    publicDebt       : Integer
open Economy public

record PeriodFlow : Type where
  constructor mkPeriodFlow
  field
    births             : Nat
    deaths             : Nat
    workforceEntries   : Nat
    workforceExits     : Nat
    labourDemandNext   : Nat
    foodConsumption    : Nat
    eliteAdmissions    : Nat
    eliteExits          : Nat
    publicRevenue      : Nat
    publicSpending     : Nat
open PeriodFlow public

populationAfter : Economy → PeriodFlow → Nat
populationAfter state flow =
  population state + births flow - deaths flow

candidateWorkersAfter : Economy → PeriodFlow → Nat
candidateWorkersAfter state flow =
  workers (labour state) +
  workforceEntries flow -
  workforceExits flow

workersAfter : Economy → PeriodFlow → Nat
workersAfter state flow =
  minNat
    (populationAfter state flow)
    (candidateWorkersAfter state flow)

foodOutput : Economy → Nat
foodOutput state =
  foodProductivity state *
  productiveLabour (landSlots state) (labour state)

foodStockAfter : Economy → PeriodFlow → Nat
foodStockAfter state flow =
  foodStock state + foodOutput state - foodConsumption flow

eliteAspirantsAfter : Economy → PeriodFlow → Nat
eliteAspirantsAfter state flow =
  eliteAspirants state + eliteAdmissions flow - eliteExits flow

natToInteger : Nat → Integer
natToInteger = fromNat

publicDebtAfter : Economy → PeriodFlow → Integer
publicDebtAfter state flow =
  publicDebt state +
  natToInteger (publicSpending flow) -
  natToInteger (publicRevenue flow)

advanceEconomy : Economy → PeriodFlow → Economy
advanceEconomy state flow =
  mkEconomy
    (populationAfter state flow)
    (makeLabourAccount
      (workersAfter state flow)
      (hoursPerWorker (labour state))
      (skillFactor (labour state))
      (labourDemandNext flow))
    (landSlots state)
    (foodStockAfter state flow)
    (foodProductivity state)
    (subsistenceFoodPerPerson state)
    (elitePositions state)
    (incumbentElites state)
    (eliteAspirantsAfter state flow)
    (publicDebtAfter state flow)

eliteOverproduction : Economy → Nat
eliteOverproduction state =
  incumbentElites state + eliteAspirants state -
  elitePositions state

subsistenceRequirement : Economy → Nat
subsistenceRequirement state =
  population state * subsistenceFoodPerPerson state

foodAvailable : Economy → Nat
foodAvailable state =
  foodStock state + foodOutput state

foodShortfall : Economy → Nat
foodShortfall state =
  subsistenceRequirement state - foodAvailable state

structuralPressure : Economy → Nat
structuralPressure state =
  labourSurplus (labour state) +
  landInducedLabourDisplacement (landSlots state) (labour state) +
  foodShortfall state +
  eliteOverproduction state

{-# COMPILE AGDA2HS Economy #-}
{-# COMPILE AGDA2HS PeriodFlow #-}
{-# COMPILE AGDA2HS populationAfter #-}
{-# COMPILE AGDA2HS candidateWorkersAfter #-}
{-# COMPILE AGDA2HS workersAfter #-}
{-# COMPILE AGDA2HS foodOutput #-}
{-# COMPILE AGDA2HS foodStockAfter #-}
{-# COMPILE AGDA2HS eliteAspirantsAfter #-}
{-# COMPILE AGDA2HS natToInteger #-}
{-# COMPILE AGDA2HS publicDebtAfter #-}
{-# COMPILE AGDA2HS advanceEconomy #-}
{-# COMPILE AGDA2HS eliteOverproduction #-}
{-# COMPILE AGDA2HS subsistenceRequirement #-}
{-# COMPILE AGDA2HS foodAvailable #-}
{-# COMPILE AGDA2HS foodShortfall #-}
{-# COMPILE AGDA2HS structuralPressure #-}

@0 workersBoundedAfterStep :
  ∀ state flow →
  IsTrue
    (workers (labour (advanceEconomy state flow)) <=
     population (advanceEconomy state flow))
workersBoundedAfterStep state flow =
  minNatBoundLeft
    (populationAfter state flow)
    (candidateWorkersAfter state flow)

{-
The food-production fixture has a hard land-slot cap:
foodOutput = foodProductivity × min(landSlots, labourUsed).
It is a discrete accounting model with finite productive land slots.
It is not advertised as a numerical implementation of the continuous
Cobb-Douglas law above.
-}

record FoodLedger : Type where
  constructor mkFoodLedger
  field
    openingFood       : Nat
    newFood           : Nat
    householdUse      : Nat
    publicUse         : Nat
    seedUse           : Nat
    physicalLoss      : Nat
    closingFood       : Nat
    @0 foodConservation :
      householdUse + publicUse + seedUse + physicalLoss + closingFood
        ≡ openingFood + newFood
open FoodLedger public

foodLedgerConserves : (ledger : FoodLedger) →
  householdUse ledger + publicUse ledger + seedUse ledger +
    physicalLoss ledger + closingFood ledger
  ≡ openingFood ledger + newFood ledger
foodLedgerConserves ledger = foodConservation ledger

record PopulationLedger : Type where
  constructor mkPopulationLedger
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

populationLedgerConserves : (ledger : PopulationLedger) →
  closingPopulation ledger + deathsRecorded ledger + emigration ledger
    ≡ openingPopulation ledger + birthsRecorded ledger + immigration ledger
populationLedgerConserves ledger = populationConservation ledger

record FiscalLedger : Type where
  constructor mkFiscalLedger
  field
    openingDebt : Integer
    expenditure : Integer
    revenue     : Integer
    closingDebt : Integer
    @0 fiscalConservation :
      closingDebt ≡ openingDebt + expenditure - revenue
open FiscalLedger public

fiscalLedgerConserves : (ledger : FiscalLedger) →
  closingDebt ledger ≡
    openingDebt ledger + expenditure ledger - revenue ledger
fiscalLedgerConserves ledger = fiscalConservation ledger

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

firstLabourShortage :
  ∀ {@0 i} →
  (Economy → PeriodFlow) →
  Economy →
  Delay Nat i
firstLabourShortage flow initial = seek initial 0
  where
    seek : ∀ {@0 j} → Economy → Nat → Delay Nat j
    seek state elapsed =
      if labourShortage (labour state) == 0
      then PublicDelay.later (λ where .force → fmap suc (seek (advanceEconomy state (flow state)) (suc elapsed)))
      else PublicDelay.now elapsed

{-# COMPILE AGDA2HS firstLabourShortage #-}

firstLabourShortageWithWitness :
  (search : Delay Nat ∞) →
  {@0 elapsed : Nat} →
  @0 HasResult elapsed search →
  Nat
firstLabourShortageWithWitness search witness =
  runDelay search witness

{-# COMPILE AGDA2HS firstLabourShortageWithWitness #-}

data MalthusianStream (@0 i : Size) : Type where
  malthusianCons :
    Economy →
    MalthusianRealFrame →
    Thunk MalthusianStream i →
    MalthusianStream i

{-# COMPILE AGDA2HS MalthusianStream #-}

record MalthusianModel : Type where
  constructor malthusianModel
  field
    realParameters : MalthusianRealParameters
    realFrame      :
      MalthusianRealParameters → Economy → MalthusianRealFrame
    periodFlow     : Economy → MalthusianRealFrame → PeriodFlow
open MalthusianModel public

malthusianTrajectory :
  ∀ {@0 i} → MalthusianModel → Economy → MalthusianStream i
malthusianTrajectory model state =
  let frame = realFrame model (realParameters model) state
  in malthusianCons state frame
       (λ where .force →
         malthusianTrajectory model
           (advanceEconomy state (periodFlow model state frame)))

{-# COMPILE AGDA2HS MalthusianModel #-}
{-# COMPILE AGDA2HS malthusianTrajectory #-}

{-
==============================================================================
V. CONSTRUCTIVE THEOREM BOUNDARY
==============================================================================

The theorems below establish accounting and one-step invariants. The
coinductive streams establish an infinite sequence of observable states.
They do not assert that every trajectory converges, reaches subsistence,
or reaches elite overproduction.
-}

@0 labourUseIsBounded :
  ∀ account →
  IsTrue (labourUsed account <= labourCapacity account)
labourUseIsBounded account = usedWithinCapacity account

@0 productiveLabourIsLandBounded :
  ∀ state →
  IsTrue
    (productiveLabour (landSlots state) (labour state)
      <= landSlots state)
productiveLabourIsLandBounded state =
  landBoundedLabour (landSlots state) (labour state)

economyAt :
  Economy →
  (Economy → PeriodFlow) →
  Nat →
  Economy
economyAt initial flow zero = initial
economyAt initial flow (suc n) =
  advanceEconomy
    (economyAt initial flow n)
    (flow (economyAt initial flow n))

@0 workersBoundedAtPositiveTime :
  ∀ initial flow n →
  IsTrue
    (workers (labour (economyAt initial flow (suc n))) <=
     population (economyAt initial flow (suc n)))
workersBoundedAtPositiveTime initial flow n =
  workersBoundedAfterStep
    (economyAt initial flow n)
    (flow (economyAt initial flow n))


