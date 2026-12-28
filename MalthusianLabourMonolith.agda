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
#-}

module MalthusianLabourMonolith where

open import Agda.Builtin.Reflection public hiding (Type; abs; absurd; pi)
open import Haskell.Prelude public hiding (Double)
open import Haskell.Extra.Sigma public
open import Haskell.Prim.Thunk public hiding (↑_)
open import Haskell.Extra.Delay public

module Refl = Agda.Builtin.Reflection
module PublicHaskellPrelude = Haskell.Prelude
module PublicThunk = Haskell.Prim.Thunk
module PublicDelay = Haskell.Extra.Delay

{-
==============================================================================
I. ON-DEMAND DYADIC REALS
==============================================================================

A DyadicReal is an integer part followed by an infinite binary digit stream.
The tail is delayed by Haskell.Prim.Thunk. No quotient of functions or
extensional equality is used.

At precision n, binaryNumeratorFrom returns an integer Nₙ. The represented
real is enclosed by [Nₙ / 2ⁿ, (Nₙ + 1) / 2ⁿ]. Each next digit refines the
interval to one of its two dyadic halves.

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
binaryDigitIsBounded False = it
binaryDigitIsBounded True  = it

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

pow2Nat : Nat → Nat
pow2Nat n =
  if n == 0
  then 1
  else 2 * pow2Nat (n - 1)

{-# COMPILE AGDA2HS pow2Nat #-}

maxNat : Nat → Nat → Nat
maxNat left right = if left <= right then right else left

{-# COMPILE AGDA2HS maxNat #-}

dyadicScaleNumerator : DyadicRational → Nat → Integer
dyadicScaleNumerator value targetScale =
  dyadicNumeratorValue value *
  fromNat (pow2Nat (targetScale - denominatorPower value))

dyadicCommonScale : DyadicRational → DyadicRational → Nat
dyadicCommonScale left right =
  maxNat (denominatorPower left) (denominatorPower right)

dyadicAdd : DyadicRational → DyadicRational → DyadicRational
dyadicAdd left right =
  let scale = dyadicCommonScale left right
  in dyadicRational
       (dyadicScaleNumerator left scale +
        dyadicScaleNumerator right scale)
       scale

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
       fromNat (pow2Nat (denominatorPower right)) ==
     dyadicNumeratorValue right *
       fromNat (pow2Nat (denominatorPower left)))

{-# COMPILE AGDA2HS dyadicScaleNumerator #-}
{-# COMPILE AGDA2HS dyadicCommonScale #-}
{-# COMPILE AGDA2HS dyadicAdd #-}
{-# COMPILE AGDA2HS dyadicNegate #-}
{-# COMPILE AGDA2HS dyadicSubtract #-}
{-# COMPILE AGDA2HS dyadicMultiply #-}
{-# COMPILE AGDA2HS dyadicHalf #-}
{-# COMPILE AGDA2HS dyadicFromInteger #-}

record CobbDouglasElasticity : Type where
  constructor mkCobbDouglasElasticity
  field
    elasticityNumerator : Nat
    elasticityScale     : Nat
    @0 elasticityPositive :
      IsTrue (zero < elasticityNumerator)
    @0 elasticityBelowOne :
      IsTrue (elasticityNumerator < pow2Nat elasticityScale)
open CobbDouglasElasticity public

{-# COMPILE AGDA2HS CobbDouglasElasticity #-}

record MalthusianRealParameters : Type where
  constructor malthusianRealParameters
  field
    totalFactorProductivity : DyadicReal
    landQuality             : DyadicReal
    elasticity              : CobbDouglasElasticity
    subsistenceIncome       : DyadicReal
open MalthusianRealParameters public

{-# COMPILE AGDA2HS MalthusianRealParameters #-}

record MalthusianRealFrame : Type where
  constructor malthusianRealFrame
  field
    outputPerWorker : DyadicReal
    realWage        : DyadicReal
    observedNeed    : DyadicReal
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
minNatBoundLeft zero right = it
minNatBoundLeft (suc left) zero = it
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
in which labour demand exceeds capacity. The result can diverge when no
such period exists. Extracting a result requires HasResult evidence through
Haskell.Extra.Delay.runDelay; no Markov principle or classical existence
conversion is built in.
-}

data EconomyStream (@0 i : Size) : Type where
  economyCons : Economy → Thunk EconomyStream i → EconomyStream i

{-# COMPILE AGDA2HS EconomyStream #-}

economyTrajectory :
  ∀ {@0 i} →
  (Economy → PeriodFlow) →
  Economy →
  EconomyStream i
economyTrajectory flow state =
  economyCons state
    (λ where .force →
      economyTrajectory flow
        (advanceEconomy state (flow state)))

{-# COMPILE AGDA2HS economyTrajectory #-}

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
      then
        PublicDelay.later
          (λ where .force →
            fmap suc
              (seek
                (advanceEconomy state (flow state))
                (suc elapsed)))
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
  malthusianCons
    state
    (realFrame model (realParameters model) state)
    (λ where .force →
      let frame = realFrame model (realParameters model) state
      in malthusianTrajectory model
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

@0 economyStreamHead :
  ∀ {@0 i} flow state →
  (case economyTrajectory {i} flow state of λ where
    (economyCons current _) → current) ≡ state
economyStreamHead flow state = refl

