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

{-
Agda2HS v1.5 supplies the runtime predecessor operation through Extra.Nat.
The generic recursor below uses only the Prelude Bool decision and that
primitive; proof-only Nat views and generated with-functions are avoided.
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

natRec :
  (A : @0 Nat → Type) →
  A zero →
  ((n : Nat) → A n → A (suc n)) →
  (n : Nat) → A n
natRec A zeroCase step n =
  case natZeroDec n of λ where
    (True ⟨ refl ⟩) → zeroCase
    (False ⟨ nonzero ⟩) →
      case predNat n nonzero of λ where
        (predecessor ⟨ refl ⟩) →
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
  with natZeroDec (suc n)
... | True ⟨ () ⟩
... | False ⟨ nonzero ⟩
  with predNat (suc n) nonzero
... | predecessor ⟨ refl ⟩ = refl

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
pow2Natural count = 2 ^ count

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

{-
==============================================================================
I.b. DEDEKIND REALS FROM DYADIC CUTS
==============================================================================

This is a direct Agda2HS port of the definitions in
TWA.Thesis.AndrewSneap.DyadicReals.  Agda's Prop sort supplies the
proof-irrelevant powerset values and propositional truncation.  The three
upstream unfinished cut-closure proofs remain explicit erased arguments:
negation, addition, and embedding of a dyadic rational.
-}

Powerset : Set → Set₁
Powerset A = A → Prop

_∈_ : {A : Set} → A → Powerset A → Prop
x ∈ P = P x

_⊆_ : {A : Set} → Powerset A → Powerset A → Set₁
P ⊆ Q = ∀ x → x ∈ P → x ∈ Q

subset-extensionality :
  {A : Set} {P Q : Powerset A} →
  P ⊆ Q → Q ⊆ P → P ≡ Q
subset-extensionality {P = P} {Q = Q} forward backward =
  funext (λ x →
    propext
      (λ _ _ → refl)
      (λ _ _ → refl)
      (forward x)
      (backward x))

record _∧_ (P Q : Prop) : Prop where
  constructor _,_
  field
    leftAnd  : P
    rightAnd : Q
open _∧_ public

infixr 4 _∧_

record _↔_ (P Q : Prop) : Prop where
  constructor iff
  field
    forward : P → Q
    backward : Q → P
open _↔_ public

infix 2 _↔_

data _∨_ (P Q : Prop) : Prop where
  inl : P → P ∨ Q
  inr : Q → P ∨ Q

infixr 3 _∨_

data Exists {A : Set} (P : A → Prop) : Prop where
  witness : (x : A) → P x → Exists P

record Holds (A : Set) : Prop where
  constructor hold
  field
    evidence : A
open Holds public

IsTrueProp : Bool → Prop
IsTrueProp b = Holds (IsTrue b)

IsEqualProp : {A : Set} → A → A → Prop
IsEqualProp x y = Holds (x ≡ y)

infix 4 _ℝd<_ _ℝd≤_

_ℝd<_ _ℝd≤_ : DyadicRational → DyadicRational → Prop
x ℝd< y = IsTrueProp (dyadicLessBool x y)
x ℝd≤ y = IsTrueProp (dyadicLessEqual x y)

inhabited-left : Powerset DyadicRational → Prop
inhabited-left L = Exists (λ q → q ∈ L)

inhabited-right : Powerset DyadicRational → Prop
inhabited-right R = Exists (λ q → q ∈ R)

rounded-left : Powerset DyadicRational → Prop
rounded-left L =
  (q : DyadicRational) →
  (q ∈ L) ↔
    Exists (λ p → (q ℝd< p) ∧ (p ∈ L))

rounded-right : Powerset DyadicRational → Prop
rounded-right R =
  (q : DyadicRational) →
  (q ∈ R) ↔
    Exists (λ p → (p ℝd< q) ∧ (p ∈ R))

disjoint : Powerset DyadicRational → Powerset DyadicRational → Prop
disjoint L R =
  (p q : DyadicRational) →
  p ∈ L → q ∈ R → p ℝd< q

located : Powerset DyadicRational → Powerset DyadicRational → Prop
located L R =
  (p q : DyadicRational) →
  (p ℝd< q) → (p ∈ L ∨ q ∈ R)

record isCut
    (L R : Powerset DyadicRational) : Prop where
  constructor MkIsCut
  field
    inhabitedLeft : inhabited-left L
    inhabitedRight : inhabited-right R
    roundedLeft : rounded-left L
    roundedRight : rounded-right R
    cutsDisjoint : disjoint L R
    cutsLocated : located L R
open isCut public

record ℝ-d : Set₁ where
  constructor Mkℝ-d
  field
    @0 lowerCutData : Powerset DyadicRational
    @0 upperCutData : Powerset DyadicRational
    @0 realIsCut : isCut lowerCutData upperCutData
open ℝ-d public

lower-cut-of : ℝ-d → Powerset DyadicRational
lower-cut-of = lowerCutData

upper-cut-of : ℝ-d → Powerset DyadicRational
upper-cut-of = upperCutData

in-lower-cut : DyadicRational → ℝ-d → Prop
in-lower-cut q x = q ∈ lower-cut-of x

in-upper-cut : DyadicRational → ℝ-d → Prop
in-upper-cut q x = q ∈ upper-cut-of x

inhabited-from-real-L : (x : ℝ-d) → inhabited-left (lower-cut-of x)
inhabited-from-real-L x = inhabitedLeft (realIsCut x)

inhabited-from-real-R : (x : ℝ-d) → inhabited-right (upper-cut-of x)
inhabited-from-real-R x = inhabitedRight (realIsCut x)

rounded-from-real-L1 :
  (x : ℝ-d) (q : DyadicRational) →
  in-lower-cut q x →
  Exists (λ p → (q ℝd< p) ∧ in-lower-cut p x)
rounded-from-real-L1 x q member =
  forward (roundedLeft (realIsCut x) q) member

rounded-from-real-L2 :
  (x : ℝ-d) (q : DyadicRational) →
  Exists (λ p → (q ℝd< p) ∧ in-lower-cut p x) →
  in-lower-cut q x
rounded-from-real-L2 x q witnessValue =
  backward (roundedLeft (realIsCut x) q) witnessValue

rounded-from-real-R1 :
  (x : ℝ-d) (q : DyadicRational) →
  in-upper-cut q x →
  Exists (λ p → (p ℝd< q) ∧ in-upper-cut p x)
rounded-from-real-R1 x q member =
  forward (roundedRight (realIsCut x) q) member

rounded-from-real-R2 :
  (x : ℝ-d) (q : DyadicRational) →
  Exists (λ p → (p ℝd< q) ∧ in-upper-cut p x) →
  in-upper-cut q x
rounded-from-real-R2 x q witnessValue =
  backward (roundedRight (realIsCut x) q) witnessValue

located-from-real :
  (x : ℝ-d) (p q : DyadicRational) →
  p ℝd< q →
  (in-lower-cut p x ∨ in-upper-cut q x)
located-from-real x p q = cutsLocated (realIsCut x) p q

_ℝ-d≤_ : ℝ-d → ℝ-d → Set₁
x ℝ-d≤ y = ∀ q → in-lower-cut q x → in-lower-cut q y

@0 dyadicCutInclusionRefl : (x : ℝ-d) → x ℝ-d≤ x
dyadicCutInclusionRefl x q member = member

@0 dyadicCutInclusionTrans :
  ∀ {x y z : ℝ-d} → x ℝ-d≤ y → y ℝ-d≤ z → x ℝ-d≤ z
dyadicCutInclusionTrans first second q member =
  second q (first q member)

same-cuts-gives-equality :
  (x y : ℝ-d) →
  x ℝ-d≤ y → y ℝ-d≤ x →
  ((q : DyadicRational) → in-upper-cut q x → in-upper-cut q y) →
  ((q : DyadicRational) → in-upper-cut q y → in-upper-cut q x) →
  x ≡ y
same-cuts-gives-equality
  (Mkℝ-d Lx Rx _) (Mkℝ-d Ly Ry _) lowerForward lowerBackward
  upperForward upperBackward
  with subset-extensionality lowerForward lowerBackward
     | subset-extensionality upperForward upperBackward
... | refl | refl = refl

negationLower : ℝ-d → Powerset DyadicRational
negationLower x p = in-upper-cut (dyadicNegate p) x

negationUpper : ℝ-d → Powerset DyadicRational
negationUpper x q = in-lower-cut (dyadicNegate q) x

ℝd- :
  (x : ℝ-d) →
  (@0 closure : isCut (negationLower x) (negationUpper x)) →
  ℝ-d
ℝd- x closure =
  Mkℝ-d (negationLower x) (negationUpper x) closure

additionLower : ℝ-d → ℝ-d → Powerset DyadicRational
additionLower x y p =
  Exists (λ pair →
    (in-lower-cut (fst pair) x) ∧
    ((in-lower-cut (snd pair) y) ∧
     IsEqualProp p (dyadicAdd (fst pair) (snd pair)))

additionUpper : ℝ-d → ℝ-d → Powerset DyadicRational
additionUpper x y q =
  Exists (λ pair →
    (in-upper-cut (fst pair) x) ∧
    ((in-upper-cut (snd pair) y) ∧
     IsEqualProp q (dyadicAdd (fst pair) (snd pair)))

_ℝd+_ :
  (x y : ℝ-d) →
  (@0 closure : isCut (additionLower x y) (additionUpper x y)) →
  ℝ-d
_ℝd+_ x y closure =
  Mkℝ-d (additionLower x y) (additionUpper x y) closure

dyadicLowerCut : DyadicRational → Powerset DyadicRational
dyadicLowerCut x p = IsTrueProp (dyadicLessEqual p x)

dyadicUpperCut : DyadicRational → Powerset DyadicRational
dyadicUpperCut x q = IsTrueProp (dyadicLessEqual x q)

ℤ[1/2]-to-ℝ-d :
  (x : DyadicRational) →
  (@0 closure : isCut (dyadicLowerCut x) (dyadicUpperCut x)) →
  ℝ-d
ℤ[1/2]-to-ℝ-d x closure =
  Mkℝ-d (dyadicLowerCut x) (dyadicUpperCut x) closure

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


