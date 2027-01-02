{-# OPTIONS
--erasure
--no-projection-like
--prop
--sized-types
--injective-type-constructors
--no-eta-equality
--rewriting
--local-confluence-check
--erased-propext
#-}

-- Flag policy (2026-12-31): retain the remaining local options shown below.
-- Exact splitting and the positivity bypass are removed; termination
-- checking remains enabled.  The two bespoke Integer countdowns that had
-- motivated earlier bypasses are gone: rangeList uses the minimal
-- Nat-native runtime bridge because Haskell.Data.List.replicateNat lacks a
-- v1.5 COMPILE mapping; integerPowerOfTwoSigned walks NatRangeStream fuel.
-- --with-K is dropped (it is Agda's default, and there is no cubical flag
-- left to override it); --cubical=no-glue is dropped everywhere because on
-- Agda 2.9.0 (built user-locally with -O0 -fasm -j1) the agda2hs 1.5
-- library itself fails under it (Num a is not usable at the required
-- modality @ω, Haskell/Prim/Num.agda) before any project code.
--
-- funext policy: this module consumes no funext and imports no
-- extensionality.  In plain MLTT funext is not derivable (K does not supply
-- it); where the builtin _≡_ form is genuinely needed it is carried as an
-- explicit erased assumed argument in the TWA.Thesis style (Sneap's
-- DyadicReals takes fe : FunExt as a module parameter), as
-- RussianSchoolEconomics' FunExtND does; the ONE file importing
-- Haskell.Law.Extensionality is the Malthusian real-number carrier.
--
-- Int/Word policy (2026-12-30): this module is the neural-network
-- executable -- the runtime -- and keeps Int and Word, as does the other
-- runtime Agda2HS module, PF2eAStarSim.  Every proof-only file hides them
-- and runs its proof layer in Integer (arbitrary precision rather than
-- fixed-bit). Import sets are kept module-local: each monolith opens only
-- the public Agda2HS modules it actually consumes, while shared options and
-- runtime representation policy remain aligned.
-- Resource note (2026-12-31, updated): the 2026-12-31 QTT refactor fixed
-- the audit's FALSE rejection of networkShapeValid -- the actual cause was
-- unquoted 'unknown' Term placeholders in non-visible (hidden/instance)
-- compiler-managed argument slots of Number.fromNat applications, now
-- classified as Atkey usage 0 with no runtime trace.  Class-dictionary
-- constructors (trusted instances) are leaves rather than strict-positivity
-- objects, and the closure walk is a flat worklist (one audited node per
-- step, state reset per node via runSpeculative) instead of the DFS that
-- nested fuel-deep continuations.  The module now elaborates END TO END on
-- Agda 2.9.0 with the termination checker ON; the single remaining
-- environment-bound item is the certificate elaboration's raw heap use:
-- evaluating the audit over the full closure exceeds the 4 GB box (a few
-- hundred audited nodes fit; the full walk needs more RAM).
-- Integer policy (2027-01-02): every network kernel -- fixedMul,
-- fixedDiv, the decoupled L2 weight update, fixedSqrtRatio and the
-- sparsemax gradient -- runs on native Word wide arithmetic (128-bit
-- schoolbook products, Knuth Algorithm D division, 128-bit Newton square
-- root) with no Integer intermediate; Integer remains only in the
-- log/exp series guards, whose Q64/Q128 scales need more than 128 bits.
-- Hot kernels place shared intermediates in where-clauses because
-- Agda2HS inlines let-bindings at every use.
-- The kernel was also refactored this sweep: the runtime log1p series
-- iterates bounded-width terms (the old walker's growing num^k/den^k
-- operands past 2^1700 were the dominant per-call cost), and the ln(2)
-- constant is an exact rational accumulated once and rounded a single
-- time -- Sneap's |q~| discipline.  The nativist trust-list fixes of
-- 2026-12-30 (Haskell.Prelude.zipWith / local Nat list adapters /
-- Haskell.Prelude.reverse / map / _++_ as runtime mappings; imported
-- primitives remain explicit audit leaves) remain in force.
--
-- Second 2026-12-31 sweep (redundant-bespoke deletion): every one-line
-- delegation that merely renamed an agda2hs native was deleted and the
-- call sites use the natives directly -- natLeBool (Ord _<=_), the
-- Word<->Integer conversion wrappers and word32Nat (Integral
-- toInteger/fromInteger), listLengthNat (lengthNat), absAff/minFixed/
-- maxFixed/networkMaxNat (Num abs, Ord min/max), reverseMinGruList
-- (reverse), appendList/appendMaskBits (_++_), integerLog2Kernel (an
-- alias hop), and the Q28.36 fixedAdd/fixedSub interface (_+_/_-_,
-- 52 prefix applications rewritten infix).  Deliberately RETAINED as
-- non-duplicates: listSumFixed and networkSumNat (Foldable.sum would
-- pull the class-dictionary chain into the audit closure -- documented
-- audit-locality), word32/word32Half/word32Odd (Philox semantic
-- wrappers with real arithmetic), fixedZero/fixedOne/fixedDiv/fixedMul
-- (the Q28.36 semantic API; fixedOne is 2^36, not a library value), and
-- the record-field projection namings.

-- https://agda.github.io/agda2hs/tutorials.html

module CanonicalLearnerMonolith where

open import Agda.Builtin.Reflection public hiding (Type; abs; absurd; pi; set)
open import Haskell.Prelude public hiding (Double; lengthNat; replicateNat; _!!_; _!!ᴺ_)
open import Haskell.Prim.Thunk public hiding (↑_)
open import Haskell.Extra.Nat public
open import Haskell.Extra.Dec public
open import Haskell.Extra.Refinement public
open import Agda.Builtin.Equality.Rewrite public hiding (_=_)
open import Agda.Builtin.Erased.Propext public

postulate
  S : Set
  F : Set → Set → Set
  G : (Set → Set) → Set → Set → Set
  rewF : (A : Set) → F A A ≡ S
  rewG : (A : Set → Set) (X Y : Set) → G A X Y ≡ F (A X) (A Y)
{-# REWRITE rewF rewG #-}

test : (A : Set → Set) → G A _ _
test A x = {!!}

-- Compile the local Nat-native replication bridge at its call sites.


module Refl = Agda.Builtin.Reflection

-- Agda2HS 1.5 drops Prim.List re-exports from generated Haskell.
-- Keep this small Nat-native adapter local so runtime code has a real
-- definition in this module rather than an unresolved backend re-export.
lengthNat : List a → Nat
lengthNat [] = zero
lengthNat (_ ∷ xs) = suc (lengthNat xs)

{-# COMPILE AGDA2HS lengthNat #-}

@0 natZeroIsTrue :
  ∀ {n} → IsTrue (eqNat n zero) → n ≡ zero
natZeroIsTrue {zero} _ = refl
natZeroIsTrue {suc n} ()

@0 natZeroIsTrueFromEqual :
  ∀ {n} → n ≡ zero → IsTrue (eqNat n zero)
natZeroIsTrueFromEqual refl = IsTrue.itsTrue

natZeroDec : (n : Nat) → Dec (n ≡ zero)
natZeroDec n =
  mapDec (natZeroIsTrue {n}) (natZeroIsTrueFromEqual {n}) iDecIsTrue

{-# COMPILE AGDA2HS natZeroDec #-}

-- Agda2HS 1.5 exposes Haskell.Data.List.replicateNat without a
-- usable COMPILE mapping. This Nat-native bridge uses erased predecessor
-- evidence; no machine-Int conversion or separate successor proof is needed.
replicateNatRuntimeWith : (n : Nat) → Dec (n ≡ zero) → a → List a
replicateNatRuntimeWith n (True ⟨ refl ⟩) x = []
replicateNatRuntimeWith n (False ⟨ nonzero ⟩) x =
  case predNat n nonzero of λ where
    (predecessor ⟨ refl ⟩) →
      x ∷ replicateNatRuntimeWith predecessor (natZeroDec predecessor) x

{-# COMPILE AGDA2HS replicateNatRuntimeWith #-}

replicateNatRuntime : Nat → a → List a
replicateNatRuntime n x = replicateNatRuntimeWith n (natZeroDec n) x

{-# COMPILE AGDA2HS replicateNatRuntime #-}




{-
  ============================================================================
  SECTION I. SHARED FOUNDATIONS
  ============================================================================
-}

{-
  Explicit duplicators for the scalar types admitted by the affine
  runtime. Their semantics are defined here, once, and extracted directly.
-}
dupInt : Int -> (Int × Int)
dupInt x = x , x

dupInteger : Integer -> (Integer × Integer)
dupInteger x = x , x

dupNat : Nat -> (Nat × Nat)
dupNat x = x , x

dupBool : Bool -> (Bool × Bool)
dupBool x = x , x

@0 dupIntSpec : ∀ x -> dupInt x ≡ (x , x)
dupIntSpec x = refl

@0 dupIntegerSpec : ∀ x -> dupInteger x ≡ (x , x)
dupIntegerSpec x = refl

@0 dupNatSpec : ∀ x -> dupNat x ≡ (x , x)
dupNatSpec x = refl

@0 dupBoolSpec : ∀ x -> dupBool x ≡ (x , x)
dupBoolSpec x = refl

{-# COMPILE AGDA2HS dupInt #-}
{-# COMPILE AGDA2HS dupInteger #-}
{-# COMPILE AGDA2HS dupNat #-}
{-# COMPILE AGDA2HS dupBool #-}

-- One generic affine split; caller supplies a duplicator for a permitted scalar.
withPair : ∀ {a b c : Set} -> (a × b) -> (a -> b -> c) -> c
withPair (x , y) k = k x y

split2 :
  ∀ {a b : Set} ->
  (a -> a × a) -> a -> (a -> a -> b) -> b
split2 duplicate x k = withPair (duplicate x) k

{-# COMPILE AGDA2HS withPair #-}
{-# COMPILE AGDA2HS split2 #-}

-- Haskell record fields remain lazy in the shared GHC wrapper; use the sized thunk directly.
-- A finite traversal spine. Its erased length index proves finite
-- consumption; each runtime node contains only a delayed tail.
data NatRangeStream : (@0 count : Nat) → Set where
  NatRangeDone : NatRangeStream zero
  NatRangeYield :
    ∀ {@0 count : Nat} →
    Thunk (λ _ → NatRangeStream count) ∞ →
    NatRangeStream (suc count)

{-# COMPILE AGDA2HS NatRangeStream #-}


-- Agda2HS rejects zero and suc constructor patterns, so runtime loops are
-- driven by the structural NatRangeStream fuel; the erased count tag is the
-- list's actual lengthNat (definitionally equal to the requested count at
-- runtime), and the constructors keep their index refinement so every
-- existing fold still passes the termination checker.

rangeList : Nat → List Bool
rangeList count = replicateNatRuntime count True

rangeStreamFromList : (xs : List Bool) → NatRangeStream (lengthNat xs)
rangeStreamFromList [] = NatRangeDone
rangeStreamFromList (marker ∷ rest) =
  NatRangeYield
    (Haskell.Prim.Thunk.delay (λ { j } → rangeStreamFromList rest))

{-# COMPILE AGDA2HS rangeList #-}
{-# COMPILE AGDA2HS rangeStreamFromList #-}



{-
  Finite-width bit operations, defined in Agda over Agda2HS Word and Int.
  Word operations use native 64-bit class-method arithmetic end to end:
  Num Word for add/doubling and Integral Word for the div/mod splits --
  no Integer magnitude appears in the bit layer. The Philox kernel uses
  the same fold at width 32, preserving its four-lane invariant, and its
  32x32 mulhilo products are exact in the native Word multiply. Integer
  powers of two remain only for the wide transcendental guard scales
  (2^64 and above), where a 64-bit carrier provably cannot hold them.

  Word constants are written as Integer literals narrowed through the
  trusted Num.fromInteger bridge (a module-init CAF; no Integer survives
  into any kernel's runtime arithmetic). Word equality and order are
  native class methods: Eq Word / Ord Word dictionaries are trusted by
  the affine audit exactly like their Int counterparts, so every kernel
  below compares Word against Word and never detours through Integer.
-}
word64Zero : Word
word64Zero = fromInteger 0

word64One : Word
word64One = fromInteger 1

word64Two : Word
word64Two = fromInteger 2

wordThree : Word
wordThree = fromInteger 3

word64FullMask : Word
word64FullMask = fromInteger 18446744073709551615

-- Ladder constants for the constant-time shifts and log2: the divisor
-- set 2^(2^i) {2,4,16,256,65536,2^32} for the binary-decomposed walks and
-- the log2 bit addends {4,8,16,32}; 1 and 2 come from word64One/word64Two.
wordFour : Word
wordFour = fromInteger 4

wordEight : Word
wordEight = fromInteger 8

wordFifteen : Word
wordFifteen = fromInteger 15

wordSixteen : Word
wordSixteen = fromInteger 16

wordThirtyTwo : Word
wordThirtyTwo = fromInteger 32

wordSixtyFour : Word
wordSixtyFour = fromInteger 64

word255 : Word
word255 = fromInteger 255

word256 : Word
word256 = fromInteger 256

word65535 : Word
word65535 = fromInteger 65535

word65536 : Word
word65536 = fromInteger 65536

word4294967296 : Word
word4294967296 = fromInteger 4294967296

-- 2^32 - 1: "value >= 2^32" is written as "value > 2^32 - 1" so the
-- audit only ever meets the trusted Ord methods _<_ and _>_.
word4294967295 : Word
word4294967295 = fromInteger 4294967295

-- 2^28 and 2^36: the Q28.36 fixed-point split of a 64-bit magnitude.
word268435456 : Word
word268435456 = fromInteger 268435456

word68719476736 : Word
word68719476736 = fromInteger 68719476736

-- Radicand clamp (2^63 - 1)^2 = (2^62 - 1) * 2^64 + 1 and the 2^28,
-- 2^56, 2^63 constants of the 192-bit L2 numerator and the sign test.
word268435455 : Word
word268435455 = fromInteger 268435455

word72057594037927936 : Word
word72057594037927936 = fromInteger 72057594037927936

word9223372036854775807 : Word
word9223372036854775807 = fromInteger 9223372036854775807

word4611686018427387903 : Word
word4611686018427387903 = fromInteger 4611686018427387903

-- Floor(log2 v) for v >= 1; 0 for v = 0 (total, unlike Hackage's
-- integer-logarithms wordLog2 which errors on 0). Six binary-search
-- steps, each one compare + one native division by a power-of-two
-- constant: instruction-level O(1), the pure-Agda counterpart of the
-- machine wordLog2#/clz path.
wordLog2Floor : Word -> Word
wordLog2Floor value =
  (if big32 then wordThirtyTwo else word64Zero)
   + (if big16 then wordSixteen else word64Zero)
   + (if big8 then wordEight else word64Zero)
   + (if big4 then wordFour else word64Zero)
   + (if big2 then word64Two else word64Zero)
   + (if big1 then word64One else word64Zero)
  where
    big32 : Bool
    big32 = value > word4294967295
    v32 : Word
    v32 = if big32 then div value word4294967296 else value
    big16 : Bool
    big16 = v32 > word65535
    v16 : Word
    v16 = if big16 then div v32 word65536 else v32
    big8 : Bool
    big8 = v16 > word255
    v8 : Word
    v8 = if big8 then div v16 word256 else v16
    big4 : Bool
    big4 = v8 > wordFifteen
    v4 : Word
    v4 = if big4 then div v8 wordSixteen else v8
    big2 : Bool
    big2 = v4 > wordThree
    v2 : Word
    v2 = if big2 then div v4 wordFour else v4
    big1 : Bool
    big1 = v2 > word64One

-- Word/Integer conversions through the trusted Integral.toInteger and
-- Num.fromInteger class methods only.


{-# COMPILE AGDA2HS word64Zero #-}
{-# COMPILE AGDA2HS word64One #-}
{-# COMPILE AGDA2HS word64Two #-}
{-# COMPILE AGDA2HS wordThree #-}
{-# COMPILE AGDA2HS word64FullMask #-}
{-# COMPILE AGDA2HS wordFour #-}
{-# COMPILE AGDA2HS wordEight #-}
{-# COMPILE AGDA2HS wordFifteen #-}
{-# COMPILE AGDA2HS wordSixteen #-}
{-# COMPILE AGDA2HS wordThirtyTwo #-}
{-# COMPILE AGDA2HS wordSixtyFour #-}
{-# COMPILE AGDA2HS word255 #-}
{-# COMPILE AGDA2HS word256 #-}
{-# COMPILE AGDA2HS word65535 #-}
{-# COMPILE AGDA2HS word65536 #-}
{-# COMPILE AGDA2HS word4294967296 #-}
{-# COMPILE AGDA2HS word4294967295 #-}
{-# COMPILE AGDA2HS word268435456 #-}
{-# COMPILE AGDA2HS word68719476736 #-}
{-# COMPILE AGDA2HS word268435455 #-}
{-# COMPILE AGDA2HS word72057594037927936 #-}
{-# COMPILE AGDA2HS word9223372036854775807 #-}
{-# COMPILE AGDA2HS word4611686018427387903 #-}
{-# COMPILE AGDA2HS wordLog2Floor #-}

data BitOperation : Set where
  BitAndOp BitOrOp BitXorOp : BitOperation

{-# COMPILE AGDA2HS BitOperation #-}

applyWordBitOp : BitOperation -> Bool -> Bool -> Bool
applyWordBitOp BitAndOp left right =
  if left then right else False
applyWordBitOp BitOrOp left right =
  if left then True else right
applyWordBitOp BitXorOp left right =
  if left then not right else right

{-# COMPILE AGDA2HS applyWordBitOp #-}

wordBitStep :
  BitOperation ->
  Word × (Word × (Word × Word)) ->
  Word ->
  Word × (Word × (Word × Word))
wordBitStep operation (acc , (left , (right , place))) _ =
  case divMod left word64Two of λ where
    (leftQuotient , leftBit) →
      case divMod right word64Two of λ where
        (rightQuotient , rightBit) →
          (acc + (if applyWordBitOp operation
                     (leftBit == word64One) (rightBit == word64One)
                  then place else word64Zero) ,
           (leftQuotient , (rightQuotient , place + place)))

{-# COMPILE AGDA2HS wordBitStep #-}

wordBitStepsFrom :
  ∀ {@0 count : Nat} ->
  BitOperation ->
  NatRangeStream count ->
  Word × (Word × (Word × Word)) ->
  Word × (Word × (Word × Word))
wordBitStepsFrom operation NatRangeDone state = state
wordBitStepsFrom operation (NatRangeYield remaining) state =
  wordBitStepsFrom operation (remaining .force)
    (wordBitStep operation state word64Zero)

{-# COMPILE AGDA2HS wordBitStepsFrom #-}

wordBitwise : BitOperation -> Nat -> Word -> Word -> Word
wordBitwise operation width left right =
  let (result , _) =
        wordBitStepsFrom operation (rangeStreamFromList (rangeList width))
          (word64Zero , (left , (right , word64One)))
  in result

{-# COMPILE AGDA2HS wordBitwise #-}

andWord64 : Word -> Word -> Word
andWord64 = wordBitwise BitAndOp 64

orWord64 : Word -> Word -> Word
orWord64 = wordBitwise BitOrOp 64

xorWord64 : Word -> Word -> Word
xorWord64 = wordBitwise BitXorOp 64

complementWord64 : Word -> Word
complementWord64 value = xorWord64 value word64FullMask

-- Constant-time shifts: the runtime amount is binary-decomposed over the
-- 2^(2^i) ladder in at most six compare + single mul/div steps (a mul/div
-- by a power-of-two constant lowers to a machine shift), replacing the
-- previous width-walking folds. A nonpositive amount leaves the value
-- unchanged; an amount >= 64 yields 0 (logical shift semantics, identical
-- results to the earlier walks and to the original Integer formulas).
shiftLWord64 : Word -> Int -> Word
shiftLWord64 value amount =
  if amount >= 64
  then word64Zero
  else if amount <= 0
       then value
       else (let r32 = amount
                 v32 = value
                   * (if r32 >= 32 then word4294967296 else word64One)
                 r16 = r32 - (if r32 >= 32 then 32 else 0)
                 v16 = v32 * (if r16 >= 16 then word65536 else word64One)
                 r8 = r16 - (if r16 >= 16 then 16 else 0)
                 v8 = v16 * (if r8 >= 8 then word256 else word64One)
                 r4 = r8 - (if r8 >= 8 then 8 else 0)
                 v4 = v8 * (if r4 >= 4 then wordSixteen else word64One)
                 r2 = r4 - (if r4 >= 4 then 4 else 0)
                 v2 = v4 * (if r2 >= 2 then wordFour else word64One)
                 r1 = r2 - (if r2 >= 2 then 2 else 0)
             in v2 * (if r1 == 1 then word64Two else word64One))

shiftRWord64 : Word -> Int -> Word
shiftRWord64 value amount =
  if amount >= 64
  then word64Zero
  else if amount <= 0
       then value
       else (let r32 = amount
                 v32 = div value
                       (if r32 >= 32 then word4294967296 else word64One)
                 r16 = r32 - (if r32 >= 32 then 32 else 0)
                 v16 = div v32 (if r16 >= 16 then word65536 else word64One)
                 r8 = r16 - (if r16 >= 16 then 16 else 0)
                 v8 = div v16 (if r8 >= 8 then word256 else word64One)
                 r4 = r8 - (if r8 >= 8 then 8 else 0)
                 v4 = div v8 (if r4 >= 4 then wordSixteen else word64One)
                 r2 = r4 - (if r4 >= 4 then 4 else 0)
                 v2 = div v4 (if r2 >= 2 then wordFour else word64One)
                 r1 = r2 - (if r2 >= 2 then 2 else 0)
             in div v2 (if r1 == 1 then word64Two else word64One))

wordPowerOfTwo : Int -> Word
wordPowerOfTwo amount = shiftLWord64 word64One amount

{-# COMPILE AGDA2HS wordPowerOfTwo #-}

-- The two shifted halves of a rotation are bit-disjoint, so their OR is
-- their sum; both shifts are constant-time above.
rotateLWord64 : Word -> Int -> Word
rotateLWord64 value amount =
  let offset = mod amount 64
  in if offset == 0
     then value
     else shiftLWord64 value offset + shiftRWord64 value (64 - offset)

rotateRWord64 : Word -> Int -> Word
rotateRWord64 value amount =
  let offset = mod amount 64
  in if offset == 0
     then value
     else shiftRWord64 value offset + shiftLWord64 value (64 - offset)

bitWord64 : Int -> Word
bitWord64 index =
  if index < 64
  then wordPowerOfTwo index
  else word64Zero

testBitWord64 : Word -> Int -> Bool
testBitWord64 value index =
  if index < 64
  then mod (shiftRWord64 value index) word64Two == word64One
  else False

setBitWord64 : Word -> Int -> Word
setBitWord64 value index = orWord64 value (bitWord64 index)

clearBitWord64 : Word -> Int -> Word
clearBitWord64 value index =
  andWord64 value (complementWord64 (bitWord64 index))

complementBitWord64 : Word -> Int -> Word
complementBitWord64 value index = xorWord64 value (bitWord64 index)

intToWord64Bits : Int -> Word
intToWord64Bits value = fromInteger (toInteger value)

word64BitsToInt : Word -> Int
word64BitsToInt value = fromInteger (toInteger value)

-- popCount (64-step bit walk) was removed: it is unreachable from the RL
-- learner and the affine audit, and it was the last linear-time kernel.
-- The pure-Agda O(1) counts below cover the leading/trailing-zero paths.

-- Constant-time leading/trailing zero counts: clz is 63 - floorLog2 and
-- ctz binary-searches from the bottom with mod 2^(2^i) tests -- six
-- compares + native divisions each, the pure-Agda counterpart of the
-- machine LZCNT/TZCNT paths.
countLeadingZerosWord64 : Word -> Int
countLeadingZerosWord64 value =
  if value == word64Zero
  then 64
  else 63 - word64BitsToInt (wordLog2Floor value)

countTrailingZerosWord64 : Word -> Int
countTrailingZerosWord64 value =
  if value == word64Zero
  then 64
  else (if z32 then 32 else 0) + (if z16 then 16 else 0)
     + (if z8 then 8 else 0) + (if z4 then 4 else 0)
     + (if z2 then 2 else 0) + (if z1 then 1 else 0)
  where
    z32 : Bool
    z32 = mod value word4294967296 == word64Zero
    v32 : Word
    v32 = div value (if z32 then word4294967296 else word64One)
    z16 : Bool
    z16 = mod v32 word65536 == word64Zero
    v16 : Word
    v16 = div v32 (if z16 then word65536 else word64One)
    z8 : Bool
    z8 = mod v16 word256 == word64Zero
    v8 : Word
    v8 = div v16 (if z8 then word256 else word64One)
    z4 : Bool
    z4 = mod v8 wordSixteen == word64Zero
    v4 : Word
    v4 = div v8 (if z4 then wordSixteen else word64One)
    z2 : Bool
    z2 = mod v4 wordFour == word64Zero
    v2 : Word
    v2 = div v4 (if z2 then wordFour else word64One)
    z1 : Bool
    z1 = mod v2 word64Two == word64Zero

finiteBitSizeWord64 : Nat
finiteBitSizeWord64 = 64

isSignedWord64 : Bool
isSignedWord64 = False

zeroBitsWord64 : Word
zeroBitsWord64 = word64Zero

{-# COMPILE AGDA2HS andWord64 #-}
{-# COMPILE AGDA2HS orWord64 #-}
{-# COMPILE AGDA2HS xorWord64 #-}
{-# COMPILE AGDA2HS complementWord64 #-}
{-# COMPILE AGDA2HS shiftLWord64 #-}
{-# COMPILE AGDA2HS shiftRWord64 #-}
{-# COMPILE AGDA2HS rotateLWord64 #-}
{-# COMPILE AGDA2HS rotateRWord64 #-}
{-# COMPILE AGDA2HS bitWord64 #-}
{-# COMPILE AGDA2HS testBitWord64 #-}
{-# COMPILE AGDA2HS setBitWord64 #-}
{-# COMPILE AGDA2HS clearBitWord64 #-}
{-# COMPILE AGDA2HS complementBitWord64 #-}
{-# COMPILE AGDA2HS countLeadingZerosWord64 #-}
{-# COMPILE AGDA2HS countTrailingZerosWord64 #-}
{-# COMPILE AGDA2HS finiteBitSizeWord64 #-}
{-# COMPILE AGDA2HS isSignedWord64 #-}
{-# COMPILE AGDA2HS zeroBitsWord64 #-}

andInt64 : Int -> Int -> Int
andInt64 left right =
  word64BitsToInt (andWord64 (intToWord64Bits left) (intToWord64Bits right))

orInt64 : Int -> Int -> Int
orInt64 left right =
  word64BitsToInt (orWord64 (intToWord64Bits left) (intToWord64Bits right))

xorInt64 : Int -> Int -> Int
xorInt64 left right =
  word64BitsToInt (xorWord64 (intToWord64Bits left) (intToWord64Bits right))

complementInt64 : Int -> Int
complementInt64 value =
  word64BitsToInt (complementWord64 (intToWord64Bits value))

shiftLInt64 : Int -> Int -> Int
shiftLInt64 value amount =
  word64BitsToInt (shiftLWord64 (intToWord64Bits value) amount)

-- Arithmetic shift right: floor(v / 2^amount) on the signed machine Int.
-- The sign fill is the complement trick 2^64 - 2^(64-amount) = NOT
-- (2^(64-amount) - 1), exact in native Word arithmetic (verified against
-- exact s64 floor division, including Int min and amount 0..63).
shiftRInt64 : Int -> Int -> Int
shiftRInt64 value amount =
  if amount <= 0
  then value
  else if amount >= 64
       then (if value < 0 then -1 else 0)
       else (let shifted = div (intToWord64Bits value) (wordPowerOfTwo amount)
                 signFill =
                   if value < 0
                   then complementWord64
                          (wordPowerOfTwo (64 - amount) - word64One)
                   else 0
             in word64BitsToInt (if value < 0 then shifted + signFill else shifted))

rotateLInt64 : Int -> Int -> Int
rotateLInt64 value amount =
  word64BitsToInt (rotateLWord64 (intToWord64Bits value) amount)

rotateRInt64 : Int -> Int -> Int
rotateRInt64 value amount =
  word64BitsToInt (rotateRWord64 (intToWord64Bits value) amount)

bitInt64 : Int -> Int
bitInt64 index = word64BitsToInt (bitWord64 index)

testBitInt64 : Int -> Int -> Bool
testBitInt64 value index = testBitWord64 (intToWord64Bits value) index

setBitInt64 : Int -> Int -> Int
setBitInt64 value index =
  word64BitsToInt (setBitWord64 (intToWord64Bits value) index)

clearBitInt64 : Int -> Int -> Int
clearBitInt64 value index =
  word64BitsToInt (clearBitWord64 (intToWord64Bits value) index)

complementBitInt64 : Int -> Int -> Int
complementBitInt64 value index =
  word64BitsToInt (complementBitWord64 (intToWord64Bits value) index)

countLeadingZerosInt64 : Int -> Int
countLeadingZerosInt64 value = countLeadingZerosWord64 (intToWord64Bits value)

countTrailingZerosInt64 : Int -> Int
countTrailingZerosInt64 value = countTrailingZerosWord64 (intToWord64Bits value)

finiteBitSizeInt64 : Nat
finiteBitSizeInt64 = 64

isSignedInt64 : Bool
isSignedInt64 = True

zeroBitsInt64 : Int
zeroBitsInt64 = 0

{-# COMPILE AGDA2HS intToWord64Bits #-}
{-# COMPILE AGDA2HS word64BitsToInt #-}
{-# COMPILE AGDA2HS andInt64 #-}
{-# COMPILE AGDA2HS orInt64 #-}
{-# COMPILE AGDA2HS xorInt64 #-}
{-# COMPILE AGDA2HS complementInt64 #-}
{-# COMPILE AGDA2HS shiftLInt64 #-}
{-# COMPILE AGDA2HS shiftRInt64 #-}
{-# COMPILE AGDA2HS rotateLInt64 #-}
{-# COMPILE AGDA2HS rotateRInt64 #-}
{-# COMPILE AGDA2HS bitInt64 #-}
{-# COMPILE AGDA2HS testBitInt64 #-}
{-# COMPILE AGDA2HS setBitInt64 #-}
{-# COMPILE AGDA2HS clearBitInt64 #-}
{-# COMPILE AGDA2HS complementBitInt64 #-}
{-# COMPILE AGDA2HS countLeadingZerosInt64 #-}
{-# COMPILE AGDA2HS countTrailingZerosInt64 #-}
{-# COMPILE AGDA2HS finiteBitSizeInt64 #-}
{-# COMPILE AGDA2HS isSignedInt64 #-}
{-# COMPILE AGDA2HS zeroBitsInt64 #-}


{-
  Wide unsigned arithmetic over native Word (2027-01-02): the Q28.36
  product and quotient kernels no longer touch Integer.

  wordMulWide        64x64 -> 128-bit (high , low) by 32-bit schoolbook;
                     every partial product fits in Word exactly.
  wordDiv128By64     floor((high * 2^64 + low) / divisor), the low 64
                     bits, for any nonzero divisor.  divisors < 2^32 take
                     two native 64/32 digit divisions; larger divisors
                     take Knuth Algorithm D (TAOCP 4.3.1) over two 32-bit
                     quotient digits: one normalization (O(1) clz), two
                     digit estimates with at most two correction steps
                     each, and the add-back step.  Instruction-level O(1),
                     data-independent control flow, no allocation.
  wordMagnitude      |Int| as a Word bit pattern (minBound -> 2^63).

  Semantics preserved bit for bit against the previous Integer kernels,
  including the modulo-2^64 wrap of out-of-range results and the
  'divide by zero' exception of a zero denominator (verified against
  the Integer formulation on ~10^6 random and adversarial cases).
-}
wordMagnitude : Int -> Word
wordMagnitude value =
  if value < 0 then word64Zero - intToWord64Bits value else intToWord64Bits value

-- Agda2HS inlines every let-binding at each use, so the hot kernels below
-- place their shared intermediates in where-clauses, which compile to
-- ordinary (shared, lazily evaluated) Haskell bindings.
wordMulWide : Word -> Word -> Word × Word
wordMulWide left right =
  (highHigh + div lowHigh word4294967296 + div highLow word4294967296
     + div middle word4294967296 ,
   mod lowLow word4294967296 + mod middle word4294967296 * word4294967296)
  where
    leftLow : Word
    leftLow = mod left word4294967296
    leftHigh : Word
    leftHigh = div left word4294967296
    rightLow : Word
    rightLow = mod right word4294967296
    rightHigh : Word
    rightHigh = div right word4294967296
    lowLow : Word
    lowLow = leftLow * rightLow
    lowHigh : Word
    lowHigh = leftLow * rightHigh
    highLow : Word
    highLow = leftHigh * rightLow
    highHigh : Word
    highHigh = leftHigh * rightHigh
    middle : Word
    middle = div lowLow word4294967296 + mod lowHigh word4294967296
           + mod highLow word4294967296

-- Knuth D3: the quotient-digit estimate (estimate , remainder).
wordDivEstimate : Word -> Word -> Word -> Word × Word
wordDivEstimate top second divisorHigh =
  if top == divisorHigh
  then (word4294967296 - word64One , word4294967296 + second)
  else divMod (top * word4294967296 + second) divisorHigh

-- Knuth D4, one correction step: the estimate is one too large while
-- estimate * divisorLow > remainder * 2^32 + lowDigit.
wordDivCorrect : Word -> Word -> Word -> Word -> Word -> Word × Word
wordDivCorrect estimate remainder divisorLow lowDigit divisorHigh =
  if remainder < word4294967296
  then (if estimate * divisorLow > remainder * word4294967296 + lowDigit
        then (estimate - word64One , remainder + divisorHigh)
        else (estimate , remainder))
  else (estimate , remainder)

-- Knuth D5/D6: subtract estimate * divisor from the (top , middle , low)
-- digit window; a borrow out adds the divisor back and lowers the digit.
wordDivMultiplySubtract : Word -> Word -> Word -> Word -> Word -> Word × (Word × Word)
wordDivMultiplySubtract estimate top middle low divisor =
  if borrowOut
  then (estimate - word64One ,
        (div restored word4294967296 , mod restored word4294967296))
  else (estimate , (div difference word4294967296 ,
                    mod difference word4294967296))
  where
    wideProduct : Word × Word
    wideProduct = wordMulWide estimate divisor
    productHigh : Word
    productHigh = Haskell.Prelude.fst wideProduct
    productLow : Word
    productLow = Haskell.Prelude.snd wideProduct
    window : Word
    window = middle * word4294967296 + low
    difference : Word
    difference = window - productLow
    restored : Word
    restored = difference + divisor
    borrowOut : Bool
    borrowOut =
      productHigh + (if window < productLow then word64One else word64Zero) > top

-- One digit of Algorithm D: the quotient digit plus the new window.
wordDivDigit : Word -> Word -> Word -> Word -> Word -> Word -> Word × (Word × Word)
wordDivDigit top middle low divisor divisorHigh divisorLow =
  wordDivMultiplySubtract (Haskell.Prelude.fst correctedTwice) top middle low divisor
  where
    estimate : Word × Word
    estimate = wordDivEstimate top middle divisorHigh
    corrected : Word × Word
    corrected =
      wordDivCorrect (Haskell.Prelude.fst estimate) (Haskell.Prelude.snd estimate)
                     divisorLow low divisorHigh
    correctedTwice : Word × Word
    correctedTwice =
      wordDivCorrect (Haskell.Prelude.fst corrected) (Haskell.Prelude.snd corrected)
                     divisorLow low divisorHigh

-- Knuth Algorithm D for divisor >= 2^32 with top < divisor (the quotient
-- then fits in 64 bits).  Normalization shifts the divisor so that its
-- top digit has its leading bit set; the numerator shifts equally.
wordDivWideByLarge : Word -> Word -> Word -> Word
wordDivWideByLarge top low divisor =
  Haskell.Prelude.fst firstDigit * word4294967296 + Haskell.Prelude.fst secondDigit
  where
    divisorHigh : Word
    divisorHigh = div divisor word4294967296
    shift : Int
    shift = countLeadingZerosWord64 divisorHigh - 32
    normalized : Word
    normalized = shiftLWord64 divisor shift
    normalizedHigh : Word
    normalizedHigh = div normalized word4294967296
    normalizedLow : Word
    normalizedLow = mod normalized word4294967296
    lowShifted : Word
    lowShifted = shiftLWord64 low shift
    topShifted : Word
    topShifted = shiftLWord64 top shift
               + (if shift == 0 then word64Zero else shiftRWord64 low (64 - shift))
    firstDigit : Word × (Word × Word)
    firstDigit =
      wordDivDigit (div topShifted word4294967296) (mod topShifted word4294967296)
                   (div lowShifted word4294967296) normalized normalizedHigh normalizedLow
    secondDigit : Word × (Word × Word)
    secondDigit =
      wordDivDigit (Haskell.Prelude.fst (Haskell.Prelude.snd firstDigit))
                   (Haskell.Prelude.snd (Haskell.Prelude.snd firstDigit))
                   (mod lowShifted word4294967296) normalized normalizedHigh normalizedLow

-- Divisor < 2^32: the incoming remainder is below the divisor, so each
-- 64/32 digit division is a single native division.
wordDivSmall : Word -> Word -> Word -> Word
wordDivSmall top low divisor =
  shiftLWord64 (Haskell.Prelude.fst highDigit) 32 + Haskell.Prelude.fst lowDigit
  where
    highDigit : Word × Word
    highDigit = divMod (shiftLWord64 top 32 + shiftRWord64 low 32) divisor
    lowDigit : Word × Word
    lowDigit =
      divMod (shiftLWord64 (Haskell.Prelude.snd highDigit) 32
                + mod low word4294967296) divisor

wordDiv128By64 : Word -> Word -> Word -> Word
wordDiv128By64 high low divisor =
  if divisor < word4294967296
  then wordDivSmall (mod high divisor) low divisor
  else wordDivWideByLarge (mod high divisor) low divisor
{-# COMPILE AGDA2HS wordMagnitude #-}
{-# COMPILE AGDA2HS wordMulWide #-}
{-# COMPILE AGDA2HS wordDivEstimate #-}
{-# COMPILE AGDA2HS wordDivCorrect #-}
{-# COMPILE AGDA2HS wordDivMultiplySubtract #-}
{-# COMPILE AGDA2HS wordDivDigit #-}
{-# COMPILE AGDA2HS wordDivWideByLarge #-}
{-# COMPILE AGDA2HS wordDivSmall #-}
{-# COMPILE AGDA2HS wordDiv128By64 #-}

-- Division by a 128-bit divisor (divisorHigh , divisorLow) with the
-- quotient known to be below 2^63 (the caller has excluded saturation).
-- Normalize the divisor into [2^127, 2^128), split the shifted numerator
-- into (top , middle) and low halves, take Q = floor(high / divisorHigh),
-- then the quotient is Q or Q - 1 according as
-- (Q's remainder) * 2^64 + low reaches Q * divisorLow.
wordDiv128By128 : Word -> Word -> Word -> Word -> Word
wordDiv128By128 numeratorHigh numeratorLow divisorHigh divisorLow =
  if remainder > productHigh
     || (remainder == productHigh && not (low < productLow))
  then estimate
  else estimate - word64One
  where
    shift : Int
    shift = countLeadingZerosWord64 divisorHigh
    top : Word
    top = if shift == 0 then word64Zero else shiftRWord64 numeratorHigh (64 - shift)
    middle : Word
    middle = shiftLWord64 numeratorHigh shift
           + (if shift == 0 then word64Zero else shiftRWord64 numeratorLow (64 - shift))
    low : Word
    low = shiftLWord64 numeratorLow shift
    divisorHighShifted : Word
    divisorHighShifted = shiftLWord64 divisorHigh shift
           + (if shift == 0 then word64Zero else shiftRWord64 divisorLow (64 - shift))
    divisorLowShifted : Word
    divisorLowShifted = shiftLWord64 divisorLow shift
    estimate : Word
    estimate = wordDiv128By64 top middle divisorHighShifted
    remainder : Word
    remainder = middle - Haskell.Prelude.snd (wordMulWide estimate divisorHighShifted)
    tailProduct : Word × Word
    tailProduct = wordMulWide estimate divisorLowShifted
    productHigh : Word
    productHigh = Haskell.Prelude.fst tailProduct
    productLow : Word
    productLow = Haskell.Prelude.snd tailProduct

{-# COMPILE AGDA2HS wordDiv128By128 #-}


{-
  Signed wide arithmetic for the optimizer step and the square root.
  A 128-bit signed value is a two's-complement (high , low) pair; a
  192-bit magnitude is carried as three limbs through function
  arguments.  Both kernels reproduce the previous Integer results bit
  for bit (verified on ~10^6 random and adversarial cases), including
  the modulo-2^64 wrap of the optimizer quotient.
-}
wordNeg128 : Word × Word -> Word × Word
wordNeg128 (high , low) =
  (word64Zero - high - (if low == word64Zero then word64Zero else word64One) ,
   word64Zero - low)

wordAdd128 : Word × Word -> Word × Word -> Word × Word
wordAdd128 (leftHigh , leftLow) (rightHigh , rightLow) =
  (leftHigh + rightHigh + (if carryLow then word64One else word64Zero) , low)
  where
    low : Word
    low = leftLow + rightLow
    carryLow : Bool
    carryLow = low < leftLow

wordSub128 : Word × Word -> Word × Word -> Word × Word
wordSub128 (leftHigh , leftLow) (rightHigh , rightLow) =
  (leftHigh - rightHigh - (if borrowLow then word64One else word64Zero) , low)
  where
    low : Word
    low = leftLow - rightLow
    borrowLow : Bool
    borrowLow = leftLow < rightLow

wordIsNegative128 : Word × Word -> Bool
wordIsNegative128 (high , _) = high > word9223372036854775807

wordAbs128 : Word × Word -> Word × Word
wordAbs128 value =
  if wordIsNegative128 value then wordNeg128 value else value

-- Signed 128-bit product of two Ints, two's complement.
wordMul128Signed : Int -> Int -> Word × Word
wordMul128Signed left right =
  if (left < 0) /= (right < 0)
  then wordNeg128 (wordMulWide (wordMagnitude left) (wordMagnitude right))
  else wordMulWide (wordMagnitude left) (wordMagnitude right)

-- |magnitude| * 2^36 as a 128-bit magnitude.
wordShift36 : Word -> Word × Word
wordShift36 magnitude =
  (shiftRWord64 magnitude 28 , shiftLWord64 (mod magnitude word268435456) 36)

-- 192-bit magnitudes (top , middle , low) travel as three arguments.
-- left >= right over 192-bit magnitudes (top , middle , low).
wordAtLeast192 : Word -> Word -> Word -> Word -> Word -> Word -> Bool
wordAtLeast192 leftTop leftMiddle leftLow rightTop rightMiddle rightLow =
  if leftTop > rightTop then True
  else if leftTop < rightTop then False
  else if leftMiddle > rightMiddle then True
  else if leftMiddle < rightMiddle then False
  else not (leftLow < rightLow)

wordAdd192 :
  Word -> Word -> Word -> Word -> Word -> Word -> Word × (Word × Word)
wordAdd192 leftTop leftMiddle leftLow rightTop rightMiddle rightLow =
  (leftTop + rightTop + (if carryMiddle then word64One else word64Zero) ,
   (middle , low))
  where
    low : Word
    low = leftLow + rightLow
    sumMiddle : Word
    sumMiddle = leftMiddle + rightMiddle
    middle : Word
    middle = sumMiddle + (if low < leftLow then word64One else word64Zero)
    carryMiddle : Bool
    carryMiddle =
      if sumMiddle < leftMiddle then True
      else if low < leftLow then sumMiddle == word64FullMask
      else False

-- left - right; requires left >= right.
wordSub192 :
  Word -> Word -> Word -> Word -> Word -> Word -> Word × (Word × Word)
wordSub192 leftTop leftMiddle leftLow rightTop rightMiddle rightLow =
  (leftTop - rightTop - (if borrowMiddle then word64One else word64Zero) ,
   (middle , low))
  where
    low : Word
    low = leftLow - rightLow
    borrowLow : Bool
    borrowLow = leftLow < rightLow
    differenceMiddle : Word
    differenceMiddle = leftMiddle - rightMiddle
    middle : Word
    middle = differenceMiddle - (if borrowLow then word64One else word64Zero)
    borrowMiddle : Bool
    borrowMiddle =
      if leftMiddle < rightMiddle then True
      else if borrowLow then differenceMiddle == word64Zero
      else False

-- The decoupled-weight-decay update
--   trunc(((2^72 - lr * decay) * w +/- lr * 2^36 * dir) / 2^72)
-- as a Word bit pattern (ascent: +, descent: -).  The numerator
-- w * 2^72 - lr * (decay * w -/+ 2^36 * dir) is formed in 192-bit
-- sign-magnitude: |lr * P| from two 128-bit partial products, |w| * 2^72
-- as three limbs, and the quotient is the numerator shifted by 72.
wordL2Quotient : Int -> Int -> Int -> Int -> Bool -> Word
wordL2Quotient learningRate decay weight direction ascent =
  if numeratorNegative
  then word64Zero - quotient
  else quotient
  where
    decayProduct : Word × Word
    decayProduct = wordMul128Signed decay weight
    stepMagnitude : Word × Word
    stepMagnitude = wordShift36 (wordMagnitude direction)
    stepProduct : Word × Word
    stepProduct =
      if direction < 0 then wordNeg128 stepMagnitude else stepMagnitude
    p : Word × Word
    p = if ascent then wordSub128 decayProduct stepProduct
       else wordAdd128 decayProduct stepProduct
    pMagnitude : Word × Word
    pMagnitude = wordAbs128 p
    pHigh : Word
    pHigh = Haskell.Prelude.fst pMagnitude
    pLow : Word
    pLow = Haskell.Prelude.snd pMagnitude
    rateMagnitude : Word
    rateMagnitude = wordMagnitude learningRate
    highProduct : Word × Word
    highProduct = wordMulWide rateMagnitude pHigh
    lowProduct : Word × Word
    lowProduct = wordMulWide rateMagnitude pLow
    productNegative : Bool
    productNegative = (learningRate < 0) /= wordIsNegative128 p
    productMiddle : Word
    productMiddle = Haskell.Prelude.snd highProduct + Haskell.Prelude.fst lowProduct
    productLow : Word
    productLow = Haskell.Prelude.snd lowProduct
    productTop : Word
    productTop =
      Haskell.Prelude.fst highProduct
      + (if productMiddle < Haskell.Prelude.snd highProduct then word64One else word64Zero)
    weightTop : Word
    weightTop = shiftRWord64 (wordMagnitude weight) 56
    weightMiddle : Word
    weightMiddle = shiftLWord64 (mod (wordMagnitude weight) word72057594037927936) 8
    weightNegative : Bool
    weightNegative = weight < 0
    weightAtLeast : Bool
    weightAtLeast = wordAtLeast192 weightTop weightMiddle word64Zero productTop productMiddle productLow
    -- numerator = w * 2^72 - lr * P
    numeratorNegative : Bool
    numeratorNegative =
      if weightNegative /= productNegative then weightNegative
      else if weightAtLeast then weightNegative
      else not productNegative
    limbs : Word × (Word × Word)
    limbs =
      if weightNegative /= productNegative
      then wordAdd192 weightTop weightMiddle word64Zero productTop productMiddle productLow
      else if weightAtLeast
      then wordSub192 weightTop weightMiddle word64Zero productTop productMiddle productLow
      else wordSub192 productTop productMiddle productLow weightTop weightMiddle word64Zero
    quotient : Word
    quotient = shiftLWord64 (mod (Haskell.Prelude.fst limbs) word256) 56
             + shiftRWord64 (Haskell.Prelude.fst (Haskell.Prelude.snd limbs)) 8

-- Newton iteration over a 128-bit radicand (high , low), seeded strictly
-- above the root: at most six divisions for any radicand below 2^126.
wordSquareBelow128 : Word -> Word × Word -> Bool
wordSquareBelow128 root radicand =
  if squareHigh < radicandHigh then True
  else if squareHigh == radicandHigh then squareLow <= radicandLow
  else False
  where
    square : Word × Word
    square = wordMulWide root root
    squareHigh : Word
    squareHigh = Haskell.Prelude.fst square
    squareLow : Word
    squareLow = Haskell.Prelude.snd square
    radicandHigh : Word
    radicandHigh = Haskell.Prelude.fst radicand
    radicandLow : Word
    radicandLow = Haskell.Prelude.snd radicand

wordSqrt128From :
  ∀ {@0 count : Nat} → NatRangeStream count -> Word × Word -> Word -> Word
wordSqrt128From NatRangeDone _ y = y
wordSqrt128From (NatRangeYield remaining) radicand y =
  if wordSquareBelow128 y radicand
  then y
  else wordSqrt128From (remaining .force) radicand
         (shiftRWord64 (y + wordDiv128By64 (Haskell.Prelude.fst radicand)
                        (Haskell.Prelude.snd radicand) y) 1)

-- 2^(floor(e/2) + 1) with e = floor(log2 radicand): strictly above the root.
wordSqrt128 : Word × Word -> Word
wordSqrt128 radicand =
  wordSqrt128From (rangeStreamFromList (rangeList 12)) radicand
    (shiftLWord64 word64One
      (word64BitsToInt (div (logExponent + word64Two) word64Two)))
  where
    logExponent : Word
    logExponent = if Haskell.Prelude.fst radicand == word64Zero
               then wordLog2Floor (Haskell.Prelude.snd radicand)
               else wordSixtyFour + wordLog2Floor (Haskell.Prelude.fst radicand)

-- floor(n * 2^72 / d), clamped to (2^63 - 1)^2 = (2^62 - 1) * 2^64 + 1.
wordSqrtRatioRadicand : Word -> Word -> Word × Word
wordSqrtRatioRadicand numerator denominator =
  if quotientHigh > word268435455
  then (word4611686018427387903 , word64One)
  else if high > word4611686018427387903
       then (word4611686018427387903 , word64One)
       else if high == word4611686018427387903 && low > word64One
            then (word4611686018427387903 , word64One)
            else (high , low)
  where
    numeratorHigh : Word
    numeratorHigh = shiftRWord64 numerator 28
    numeratorLow : Word
    numeratorLow = shiftLWord64 (mod numerator word268435456) 36
    quotientHigh : Word
    quotientHigh = div numeratorHigh denominator
    quotientLow : Word
    quotientLow = wordDiv128By64 numeratorHigh numeratorLow denominator
    remainder : Word
    remainder = numeratorLow - Haskell.Prelude.snd (wordMulWide quotientLow denominator)
    tailQuotient : Word
    tailQuotient =
      wordDiv128By64 (shiftRWord64 remainder 28)
        (shiftLWord64 (mod remainder word268435456) 36) denominator
    highBase : Word
    highBase = quotientHigh * word68719476736 + shiftRWord64 quotientLow 28
    lowBase : Word
    lowBase = shiftLWord64 (mod quotientLow word268435456) 36
    low : Word
    low = lowBase + tailQuotient
    high : Word
    high = highBase + (if low < lowBase then word64One else word64Zero)

{-# COMPILE AGDA2HS wordNeg128 #-}
{-# COMPILE AGDA2HS wordAdd128 #-}
{-# COMPILE AGDA2HS wordSub128 #-}
{-# COMPILE AGDA2HS wordIsNegative128 #-}
{-# COMPILE AGDA2HS wordAbs128 #-}
{-# COMPILE AGDA2HS wordMul128Signed #-}
{-# COMPILE AGDA2HS wordShift36 #-}
{-# COMPILE AGDA2HS wordAtLeast192 #-}
{-# COMPILE AGDA2HS wordAdd192 #-}
{-# COMPILE AGDA2HS wordSub192 #-}
{-# COMPILE AGDA2HS wordL2Quotient #-}
{-# COMPILE AGDA2HS wordSquareBelow128 #-}
{-# COMPILE AGDA2HS wordSqrt128From #-}
{-# COMPILE AGDA2HS wordSqrt128 #-}
{-# COMPILE AGDA2HS wordSqrtRatioRadicand #-}


-- Powers of two for the transcendental kernels. The signed variant has a
-- constant-time fast path for exponents below 64 (every runtime call
-- site: the log normalization stays within 36, fixedExp's integer parts
-- within 40, and bit indices are below 64) built from the O(1) Word
-- ladder; the structural NatRangeStream walk remains as the total
-- fallback for out-of-range exponents (unreachable in the learner).
integerPowerOfTwoFrom :
  ∀ {@0 count : Nat} → NatRangeStream count → Integer → Integer
integerPowerOfTwoFrom NatRangeDone acc = acc
integerPowerOfTwoFrom (NatRangeYield remaining) acc =
  integerPowerOfTwoFrom (remaining .force) (2 * acc)

integerPowerOfTwo : Nat -> Integer
integerPowerOfTwo exponent =
  integerPowerOfTwoFrom (rangeStreamFromList (rangeList exponent)) 1

-- Signed power of two over Integer exponents; fast path above.
integerPowerOfTwoSignedFrom :
  ∀ {@0 count : Nat} → NatRangeStream count → Integer → Integer
integerPowerOfTwoSignedFrom NatRangeDone _ = 1
integerPowerOfTwoSignedFrom (NatRangeYield remaining) exponent =
  if exponent <= 0
  then 1
  else 2 * integerPowerOfTwoSignedFrom (remaining .force) (exponent - 1)

integerPowerOfTwoSigned : Integer -> Integer
integerPowerOfTwoSigned exponent =
  if exponent <= 0
  then 1
  else if exponent < 64
       then toInteger (shiftLWord64 word64One
              (Haskell.Prelude.fromInteger exponent))
       else integerPowerOfTwoSignedFrom
              (rangeStreamFromList (rangeList 130)) exponent

{-# COMPILE AGDA2HS integerPowerOfTwoFrom #-}
{-# COMPILE AGDA2HS integerPowerOfTwoSignedFrom #-}
{-# COMPILE AGDA2HS integerPowerOfTwo #-}
{-# COMPILE AGDA2HS integerPowerOfTwoSigned #-}

{-
  Q28.36 arithmetic uses signed Int storage. The network kernels --
  fixedMul and fixedDiv -- are Integer-free: the product is a 32-bit
  schoolbook 128-bit multiply, the quotient the Knuth Algorithm D
  division above (both sign-magnitude, results wrapped modulo 2^64 like
  the previous fromInteger narrowing). Arbitrary-precision Integer
  remains only where the mathematics need more than 128 bits: the
  log/exp series guards (Q64/Q128 scales) and their widened fusions.
  The raw scale is 2^36; its signed Int range represents
  [-2^27, 2^27 - 2^-36].  Multiplication and division truncate toward
  zero. fixedDiv and fixedRatio require nonzero denominators (a zero
  denominator raises 'divide by zero'). fixedSqrt maps nonpositive
  inputs to zero. The Philox kernel, the bit layer, and every lane
  conversion below run on native Int/Word class arithmetic.
-}
integerPowerFrom :
  ∀ {@0 count : Nat} → NatRangeStream count → Integer → Integer → Integer
integerPowerFrom NatRangeDone acc _ = acc
integerPowerFrom (NatRangeYield remaining) acc base =
  integerPowerFrom (remaining .force) (base * acc) base

integerPower : Nat -> Integer -> Integer
integerPower exponent base =
  integerPowerFrom (rangeStreamFromList (rangeList exponent)) 1 base

-- Integer base-2 logarithm, Hackage integer-logarithms compatible on the
-- defined domain (2^r <= n < 2^(r+1) for n >= 1) and total instead of
-- erroring for n <= 0 (0 there). Word-sized arguments -- every learner
-- call site -- take the constant-time wordLog2Floor path; the wide
-- fallback strips 64 bits per step (fuel 8 covers every admitted
-- radicand below 2^512; the sqrt seed callers stay below 2^260).
integerLog2WideFrom :
  ∀ {@0 count : Nat} → NatRangeStream count → Integer → Int → Int
integerLog2WideFrom NatRangeDone _ acc = acc
integerLog2WideFrom (NatRangeYield remaining) value acc =
  if value < 18446744073709551616
  then acc + word64BitsToInt (wordLog2Floor (fromInteger value))
  else integerLog2WideFrom (remaining .force)
         (div value 18446744073709551616) (acc + 64)

integerLog2 : Integer -> Int
integerLog2 value =
  if value < 18446744073709551616
  then word64BitsToInt (wordLog2Floor (fromInteger value))
  else integerLog2WideFrom (rangeStreamFromList (rangeList 8)) value 0

{-# COMPILE AGDA2HS integerPowerFrom #-}
{-# COMPILE AGDA2HS integerPower #-}
{-# COMPILE AGDA2HS integerLog2WideFrom #-}
{-# COMPILE AGDA2HS integerLog2 #-}

fixedScale : Integer
fixedScale = 68719476736

-- Q128 guard scale for the integer exp2 root product.
fixedLogGuardScale : Integer
fixedLogGuardScale = 340282366920938463463374607431768211456

{-# COMPILE AGDA2HS fixedLogGuardScale #-}

fixedMaxInteger : Integer
fixedMaxInteger = 9223372036854775807

fixedMinInteger : Integer
fixedMinInteger = 0 - (fixedMaxInteger + 1)

-- The Int saturation bounds of the sparsemax gradient (Int64 extrema).
fixedMaxInt : Int
fixedMaxInt = 9223372036854775807

fixedMinInt : Int
fixedMinInt = 0 - fixedMaxInt - 1

fixedZero : Int
fixedZero = 0

fixedOne : Int
fixedOne = 68719476736

-- Sign-magnitude quotient of |numerator| * 2^36 by |denominator|:
-- trunc((n * 2^36) / d) wrapped to Int, identical to the Integer kernel
-- quot (toInteger n * 2^36) (toInteger d) narrowed through fromInteger.
fixedDiv : Int -> Int -> Int
fixedDiv numerator denominator =
  word64BitsToInt (if negative then word64Zero - quotient else quotient)
  where
    magnitude : Word
    magnitude = wordMagnitude numerator
    quotient : Word
    quotient = wordDiv128By64 (shiftRWord64 magnitude 28)
                 (shiftLWord64 (mod magnitude word268435456) 36)
                 (wordMagnitude denominator)
    negative : Bool
    negative = (numerator < 0) /= (denominator < 0)

fixedRatio : Int -> Int -> Int
fixedRatio = fixedDiv

-- Sign-magnitude product: trunc((l * r) / 2^36) wrapped to Int.  The
-- 128-bit magnitude is shifted right by 36 (the low 64 bits of the
-- shift are (high mod 2^36) * 2^28 + low / 2^36).
fixedMul : Int -> Int -> Int
fixedMul left right =
  word64BitsToInt (if negative then word64Zero - quotient else quotient)
  where
    wideProduct : Word × Word
    wideProduct = wordMulWide (wordMagnitude left) (wordMagnitude right)
    quotient : Word
    quotient = shiftLWord64 (mod (Haskell.Prelude.fst wideProduct) word68719476736) 28
             + shiftRWord64 (Haskell.Prelude.snd wideProduct) 36
    negative : Bool
    negative = (left < 0) /= (right < 0)


{-
  Pure integer logarithm through the classical log1p series.

  Binary normalization gives m in [1,2). Set z=(m-1)/m, so 0<=z<=1/2
  and log(m)=-log(1-z)=sum_{k>=1} z^k/k. The RUNTIME walker iterates the
  term ratio directly at fixed output scale -- term_{k+1} =
  term_k * z * k/(k+1) -- so every operand stays bounded at
  Q28.36 x 2^64 guard width (roughly 2^137) instead of growing with
  num^k/den^k (the 2026-12-31 kernel refactor: the old walker's
  numeratorPower/denominatorPower grew past 2^1700 per call, which was
  the dominant per-call cost). The omitted tail satisfies
  R_48 <= 1/(49*2^48), less than one Q28.36 raw unit; the iterated
  truncation stays below the geometric 48/2^64 bound, same class as
  the previous per-term error budget.

  The ln(2) constant is now computed as an EXACT rational and rounded
  ONCE at the end (TWA.Thesis.AndrewSneap.DyadicReals' |q~| discipline:
  ln2Lower = floor( (sum_{k=1..256} 2^(256-k)/k) ) with the sum
  accumulated as an exact rational P/Q, Q = 256!). The tail beyond 256
  terms is below 2^-265, so the single final rounding is the only
  approximation -- no per-term truncation at all. fixedLn2Guard uses the
  resulting lower Q128 integer approximation.
  Both fixedLog and fixedLog1pInteger share this positive-log kernel.
-}
fixedLogSeriesGuardScale : Integer
fixedLogSeriesGuardScale = 18446744073709551616

{-# COMPILE AGDA2HS fixedLogSeriesGuardScale #-}

fixedLog1pBounded :
  ∀ {@0 count : Nat} →
  NatRangeStream count ->
  Integer -> Integer -> Integer -> Integer -> Integer -> Integer
fixedLog1pBounded NatRangeDone _ _ _ _ total = total
fixedLog1pBounded (NatRangeYield remaining)
  numerator denominator term index total =
  fixedLog1pBounded (remaining .force)
    numerator denominator
    (quot (term * numerator * index) (denominator * (index + 1)))
    (index + 1) (total + term)

{-# COMPILE AGDA2HS fixedLog1pBounded #-}

fixedLogMantissaRaw : Integer -> Int
fixedLogMantissaRaw raw =
  if raw <= fixedScale
  then fixedZero
  else
    let numerator = raw - fixedScale
        denominator = raw
        outputScale = fixedScale * fixedLogSeriesGuardScale
        firstTerm = quot (outputScale * numerator) denominator
        series = fixedLog1pBounded (rangeStreamFromList (rangeList 48))
          numerator denominator firstTerm 1 0
    in Haskell.Prelude.fromInteger
         (quot series fixedLogSeriesGuardScale)

{-# COMPILE AGDA2HS fixedLogMantissaRaw #-}

fixedLn2ComputeScale : Integer
fixedLn2ComputeScale = integerPowerOfTwo 256

{-# COMPILE AGDA2HS fixedLn2ComputeScale #-}

-- Exact rational accumulation of sum_{k=1..256} 2^(256-k)/k as (P , Q):
-- P' = P*k + Q*power, Q' = Q*k with power halving in lockstep; every
-- step is exact, so the only rounding is the single final quot below.
ln2ExactAcc :
  ∀ {@0 count : Nat} → NatRangeStream count →
  Integer → Integer → Integer → Integer → Integer × Integer
ln2ExactAcc NatRangeDone _ _ numeratorAcc denominatorAcc =
  (numeratorAcc , denominatorAcc)
ln2ExactAcc (NatRangeYield remaining) k power numeratorAcc denominatorAcc =
  ln2ExactAcc (remaining .force) (k + 1) (quot power 2)
    (numeratorAcc * k + denominatorAcc * power)
    (denominatorAcc * k)

{-# COMPILE AGDA2HS ln2ExactAcc #-}

fixedLn2SeriesLower : Integer
fixedLn2SeriesLower =
  let (numeratorResult , denominatorResult) =
        ln2ExactAcc (rangeStreamFromList (rangeList 256))
          1 (integerPowerOfTwo 255) 0 1
  in quot numeratorResult denominatorResult

{-# COMPILE AGDA2HS fixedLn2SeriesLower #-}

fixedLn2GuardLower : Integer
fixedLn2GuardLower =
  quot fixedLn2SeriesLower (integerPowerOfTwo 128)

{-# COMPILE AGDA2HS fixedLn2GuardLower #-}

fixedLn2Guard : Integer
fixedLn2Guard = fixedLn2GuardLower

{-# COMPILE AGDA2HS fixedLn2Guard #-}

fixedLogPositiveFromLog2 : Integer -> Int -> Int
fixedLogPositiveFromLog2 raw binaryExponent =
  let exponent = toInteger binaryExponent - 36
      normalized =
        if binaryExponent < 36
        then raw * integerPowerOfTwoSigned (36 - toInteger binaryExponent)
        else quot raw
               (integerPowerOfTwoSigned (toInteger binaryExponent - 36))
      mantissaLog = toInteger (fixedLogMantissaRaw normalized)
      exponentLog =
        quot (exponent * fixedLn2Guard * fixedScale)
             (integerPowerOfTwo 128)
  in Haskell.Prelude.fromInteger (mantissaLog + exponentLog)

fixedLogPositive : Integer -> Int
fixedLogPositive raw =
  if raw <= 0
  then Haskell.Prelude.fromInteger fixedMinInteger
  else fixedLogPositiveFromLog2 raw (integerLog2 raw)

{-# COMPILE AGDA2HS fixedLogPositiveFromLog2 #-}
{-# COMPILE AGDA2HS fixedLogPositive #-}

fixedLog : Int -> Int
fixedLog value =
  if value <= fixedZero
  then Haskell.Prelude.fromInteger fixedMinInteger
  else fixedLogPositive (toInteger value)

{-# COMPILE AGDA2HS fixedLog #-}

fixedLog1pInteger : Int -> Int
fixedLog1pInteger value =
  let argument = fixedScale + toInteger value
  in if argument <= 0
     then Haskell.Prelude.fromInteger fixedMinInteger
     else fixedLogPositive argument

{-# COMPILE AGDA2HS fixedLog1pInteger #-}

{-
  Pure Agda floor square root over Integer, Newton form. The seed is the
  2^(2^i) ladder value 2^ceil(e/2) with e = integerLog2 of the radicand:
  it is always at least the root and within a factor sqrt(2) of it, so the
  integer Newton step y <- (y + v div y) div 2 -- which never descends
  below the floor root -- meets the convergence check (y^2 <= v <
  (y+1)^2) in under six iterations for every admitted radicand (below
  2^260, including the Q128 exp2 root ladder), versus 130 bisection
  halvings before. The structural fuel keeps the termination checker
  satisfied without a bypass; exhausted fuel returns the current iterate,
  unreachable for the admitted bounds.
-}
widePowerLadderTwo : Integer
widePowerLadderTwo = fromInteger 2

widePowerLadderFour : Integer
widePowerLadderFour = fromInteger 4

widePowerLadderSixteen : Integer
widePowerLadderSixteen = fromInteger 16

widePowerLadderTwoFiftySix : Integer
widePowerLadderTwoFiftySix = fromInteger 256

widePowerLadderSixtyFiveK : Integer
widePowerLadderSixtyFiveK = fromInteger 65536

widePowerLadderTwoPow32 : Integer
widePowerLadderTwoPow32 = fromInteger 4294967296

widePowerLadderTwoPow64 : Integer
widePowerLadderTwoPow64 = fromInteger 18446744073709551616

widePowerLadderTwoPow128 : Integer
widePowerLadderTwoPow128 =
  fromInteger 340282366920938463463374607431768211456

-- 2^exponent for 0 <= exponent <= 255 by binary decomposition over the
-- ladder: at most eight multiplications, O(1) in the instruction-count
-- sense. A nonpositive exponent yields 1.
widePowerOfTwo : Int -> Integer
widePowerOfTwo exponent =
  if exponent <= 0
  then 1
  else (let e128 = if exponent >= 128 then 128 else 0
            a128 = if exponent >= 128 then widePowerLadderTwoPow128 else 1
            e64 = if exponent - e128 >= 64 then 64 else 0
            a64 = if exponent - e128 >= 64 then widePowerLadderTwoPow64 else 1
            e32 = if exponent - e128 - e64 >= 32 then 32 else 0
            a32 = if exponent - e128 - e64 >= 32
                    then widePowerLadderTwoPow32 else 1
            e16 = if exponent - e128 - e64 - e32 >= 16 then 16 else 0
            a16 = if exponent - e128 - e64 - e32 >= 16
                    then widePowerLadderSixtyFiveK else 1
            e8 = if exponent - e128 - e64 - e32 - e16 >= 8 then 8 else 0
            a8 = if exponent - e128 - e64 - e32 - e16 >= 8
                   then widePowerLadderTwoFiftySix else 1
            e4 = if exponent - e128 - e64 - e32 - e16 - e8 >= 4 then 4 else 0
            a4 = if exponent - e128 - e64 - e32 - e16 - e8 >= 4
                   then widePowerLadderSixteen else 1
            e2 = if exponent - e128 - e64 - e32 - e16 - e8 - e4 >= 2
                   then 2 else 0
            a2 = if exponent - e128 - e64 - e32 - e16 - e8 - e4 >= 2
                   then widePowerLadderFour else 1
        in if exponent - e128 - e64 - e32 - e16 - e8 - e4 - e2 == 1
           then a128 * a64 * a32 * a16 * a8 * a4 * a2 * widePowerLadderTwo
           else a128 * a64 * a32 * a16 * a8 * a4 * a2)

integerSquareRootNewtonFrom :
  ∀ {@0 count : Nat} → NatRangeStream count → Integer → Integer → Integer
integerSquareRootNewtonFrom NatRangeDone _ y = y
integerSquareRootNewtonFrom (NatRangeYield remaining) value y =
  if y * y <= value
  then (if (y + 1) * (y + 1) > value
        then y
        else integerSquareRootNewtonFrom (remaining .force) value
               (div (y + div value y) 2))
  else integerSquareRootNewtonFrom (remaining .force) value
         (div (y + div value y) 2)

integerSquareRootNewton : Integer -> Integer
integerSquareRootNewton value =
  let exponent = integerLog2 value
  in integerSquareRootNewtonFrom
       (rangeStreamFromList (rangeList 130)) value
       (widePowerOfTwo (div (exponent + 1) 2))

fixedIntegerSquareRoot : Integer -> Integer
fixedIntegerSquareRoot value =
  if value <= 0
  then 0
  else integerSquareRootNewton value

{-# COMPILE AGDA2HS widePowerLadderTwo #-}
{-# COMPILE AGDA2HS widePowerLadderFour #-}
{-# COMPILE AGDA2HS widePowerLadderSixteen #-}
{-# COMPILE AGDA2HS widePowerLadderTwoFiftySix #-}
{-# COMPILE AGDA2HS widePowerLadderSixtyFiveK #-}
{-# COMPILE AGDA2HS widePowerLadderTwoPow32 #-}
{-# COMPILE AGDA2HS widePowerLadderTwoPow64 #-}
{-# COMPILE AGDA2HS widePowerLadderTwoPow128 #-}
{-# COMPILE AGDA2HS widePowerOfTwo #-}
{-# COMPILE AGDA2HS integerSquareRootNewtonFrom #-}
{-# COMPILE AGDA2HS integerSquareRootNewton #-}
{-# COMPILE AGDA2HS fixedIntegerSquareRoot #-}

{-
  exp(x) = 2^(x/ln 2). Split x/ln 2 into an integer and an 80-bit
  fractional part. The fractional factor is a product of 2^(1/2^k)
  selected by its binary digits. Each root is computed by the local exact
  integerSquareRootSearch at Q128 guard precision.
-}
fixedExp2RootsFromRange :
  ∀ {@0 count : Nat} →
  NatRangeStream count -> Integer -> List Integer
fixedExp2RootsFromRange NatRangeDone _ = []
fixedExp2RootsFromRange (NatRangeYield remaining) previousRoot =
  let root = fixedIntegerSquareRoot
        (previousRoot * fixedLogGuardScale)
  in root ∷
     fixedExp2RootsFromRange (remaining .force) root

{-# COMPILE AGDA2HS fixedExp2RootsFromRange #-}

fixedExp2Roots : List Integer
fixedExp2Roots =
  fixedExp2RootsFromRange (rangeStreamFromList (rangeList 80)) (2 * fixedLogGuardScale)

{-# COMPILE AGDA2HS fixedExp2Roots #-}

fixedExp2FractionFromRoots :
  List Integer -> Integer -> Integer -> Integer -> Integer
fixedExp2FractionFromRoots [] _ _ product = product
fixedExp2FractionFromRoots (root ∷ roots) fraction bitPlace product =
  let bit = mod (quot fraction bitPlace) 2
      nextProduct =
        if bit == 1
        then quot (product * root) fixedLogGuardScale
        else product
  in fixedExp2FractionFromRoots roots fraction
       (quot bitPlace 2) nextProduct

{-# COMPILE AGDA2HS fixedExp2FractionFromRoots #-}

fixedExp : Int -> Int
fixedExp value =
  if value <= fixedRatio (0 - 26) 1
  then fixedZero
  else if value >= fixedRatio 19 1
       then Haskell.Prelude.fromInteger fixedMaxInteger
  else
    let exponentGuard =
          div (toInteger value * fixedLogGuardScale * fixedLogGuardScale)
              (fixedScale * fixedLn2Guard)
        integerPart = div exponentGuard fixedLogGuardScale
        fractionalPart = mod exponentGuard fixedLogGuardScale
        fractionalBits =
          quot fractionalPart (integerPowerOfTwo 48)
        multiplier =
          fixedExp2FractionFromRoots fixedExp2Roots fractionalBits
            (integerPowerOfTwo 79) fixedLogGuardScale
        power =
          integerPowerOfTwoSigned
            (if integerPart < 0 then 0 - integerPart else integerPart)
        raw =
          if integerPart < 0
          then quot (multiplier * fixedScale)
                    (fixedLogGuardScale * power)
          else quot (multiplier * fixedScale * power)
                    fixedLogGuardScale
    in if raw > fixedMaxInteger
       then Haskell.Prelude.fromInteger fixedMaxInteger
       else if raw < 0 then fixedZero
            else Haskell.Prelude.fromInteger raw

{-# COMPILE AGDA2HS fixedExp #-}

-- sqrt(n / d) in Q28.36: floor(sqrt(n * 2^72 / d)) over 128-bit Word
-- arithmetic, clamped to (2^63 - 1)^2 exactly like the Integer kernel.
fixedSqrtRatio : Int -> Int -> Int
fixedSqrtRatio numerator denominator =
  if numerator <= fixedZero || denominator <= fixedZero
  then fixedZero
  else word64BitsToInt
         (wordSqrt128 (wordSqrtRatioRadicand (wordMagnitude numerator)
                                             (wordMagnitude denominator)))

fixedSqrt : Int -> Int
fixedSqrt value = fixedSqrtRatio value fixedOne

{-# COMPILE AGDA2HS fixedSqrtRatio #-}
{-# COMPILE AGDA2HS fixedSqrt #-}




{-
  Q28.36 decoupled L2 update over native Word wide arithmetic (no
  Integer):
    w_(t+1) = trunc(((2^72 - lr * decay) * w +/- lr * 2^36 * dir) / 2^72)
  (descent - / ascent +).  The signed 192-bit numerator is formed once
  and shifted by 72; the result wraps to Int exactly like the previous
  fromInteger narrowing of the widened Integer quotient.
-}
fixedL2WeightUpdateWithStep : Int -> Int -> Int -> Int -> Int
fixedL2WeightUpdateWithStep learningRate l2Decay direction weight =
  word64BitsToInt (wordL2Quotient learningRate l2Decay weight direction False)

{-# COMPILE AGDA2HS fixedL2WeightUpdateWithStep #-}

fixedL2WeightAscentWithStep : Int -> Int -> Int -> Int -> Int
fixedL2WeightAscentWithStep learningRate l2Decay direction weight =
  word64BitsToInt (wordL2Quotient learningRate l2Decay weight direction True)

{-# COMPILE AGDA2HS fixedL2WeightAscentWithStep #-}


{-# COMPILE AGDA2HS fixedScale #-}
{-# COMPILE AGDA2HS fixedMaxInteger #-}
{-# COMPILE AGDA2HS fixedMinInteger #-}
{-# COMPILE AGDA2HS fixedMaxInt #-}
{-# COMPILE AGDA2HS fixedMinInt #-}
{-# COMPILE AGDA2HS fixedZero #-}
{-# COMPILE AGDA2HS fixedOne #-}
{-# COMPILE AGDA2HS fixedRatio #-}
{-# COMPILE AGDA2HS fixedMul #-}
{-# COMPILE AGDA2HS fixedDiv #-}



record AffPair (a b : Set) : Set where
  no-eta-equality; pattern
  constructor MkAffPair
  field
    affFst : a
    affSnd : b

open AffPair public

withAffPair : ∀ {a b c : Set} -> AffPair a b -> (a -> b -> c) -> c
withAffPair (MkAffPair x y) k = k x y

{-# COMPILE AGDA2HS AffPair #-}
{-# COMPILE AGDA2HS withAffPair #-}

{-
  ============================================================================
  SECTION I.A. REFLECTION-ONLY AFFINE FOOTPRINT
  ============================================================================

  ReflectionAudit emits one per-clause binder-usage profile. Its scan enforces
  the affine bound; these markers are retained only in the erased certificate.
-}

data Occur : Set where
  ■ : Occur
  □ : Occur


{-
  ============================================================================
  SECTION II. PHILOX4X32-10

  Pure Agda specification of Random123 Philox4x32-10. Each 32-bit lane is
  carried by Agda2HS-supported Word; the lane invariant is maintained by
  word32. mulhilo, the bumped round keys, and the lane XOR run on native
  Num/Integral Word class arithmetic -- a 32x32 product is exact in the
  64-bit Word multiply, so the kernel carries no Integer intermediate.
  Everything remains defined in Agda, without foreign Haskell helpers.
  The 128-bit counter is addressed directly; RandomGen.split is not involved.
  ============================================================================
-}

-- Lane wrapping and lane reading go through the trusted Integral and
-- Num class methods only; the plain base-library converters they replace
-- have no Haskell counterparts.
-- Random123 Philox4x32 constants, narrowed from Integer literals through
-- the trusted Num.fromInteger bridge (same audit discipline as the Word
-- bit layer: bare Word literals would elaborate through the unaudited
-- iNumberWord dictionary): PHILOX_M4x32 for lane c0 and lane c2, the two
-- key-bump words, and the 2^32 lane mask.
word32LaneMask : Word
word32LaneMask = fromInteger 4294967296

philoxMultiplierC0 : Word
philoxMultiplierC0 = fromInteger 3528531795

philoxMultiplierC2 : Word
philoxMultiplierC2 = fromInteger 3449720151

philoxKeyBump0 : Word
philoxKeyBump0 = fromInteger 2654435769

philoxKeyBump1 : Word
philoxKeyBump1 = fromInteger 3144134277

word32 : Word -> Word
word32 value = mod value word32LaneMask

-- Nat counter lanes cross the same trusted Integral.toInteger and
-- Num.fromInteger bridge, then wrap once into their 32-bit lane.
natToWord32 : Nat -> Word
natToWord32 value = word32 (fromInteger (toInteger value))


-- Counter-lane pair indexing is arithmetic on Nat, not a bitwise primitive.
word32Half : Nat -> Nat
word32Half value = div value 2

word32Odd : Nat -> Bool
word32Odd value = mod value 2 == 1

{-# COMPILE AGDA2HS word32Half #-}
{-# COMPILE AGDA2HS word32Odd #-}

xorWord32 : Word -> Word -> Word
xorWord32 = wordBitwise BitXorOp 32

philoxMulHiLo32 : Word -> Word -> Word × Word
philoxMulHiLo32 left right =
  case divMod (left * right) word32LaneMask of λ where
    (high , low) → (word32 high , word32 low)

philoxRound32 :
  Word -> Word -> Int ->
  Word × (Word × (Word × Word)) ->
  Word × (Word × (Word × Word))
philoxRound32 key0 key1 round (c0 , (c1 , (c2 , c3))) =
  split2 dupInt round (\ round0 round1 ->
    let roundKey0 = word32 (key0 + intToWord64Bits round0 * philoxKeyBump0)
        roundKey1 = word32 (key1 + intToWord64Bits round1 * philoxKeyBump1)
    in case philoxMulHiLo32 c0 philoxMultiplierC0 of λ where
      (hi0 , lo0) →
        case philoxMulHiLo32 c2 philoxMultiplierC2 of λ where
          (hi1 , lo1) →
            (xorWord32 (xorWord32 hi1 c1) roundKey0 ,
             (lo1 ,
               (xorWord32 (xorWord32 hi0 c3) roundKey1 , lo0))))

-- Philox4x32-10 has a fixed ten-round schedule; compose rounds directly.
philoxRounds10 :
  Word -> Word -> Word × (Word × (Word × Word)) ->
  Word × (Word × (Word × Word))
philoxRounds10 key0 key1 counter =
  philoxRound32 key0 key1 9
    (philoxRound32 key0 key1 8
      (philoxRound32 key0 key1 7
        (philoxRound32 key0 key1 6
          (philoxRound32 key0 key1 5
            (philoxRound32 key0 key1 4
              (philoxRound32 key0 key1 3
                (philoxRound32 key0 key1 2
                  (philoxRound32 key0 key1 1
                    (philoxRound32 key0 key1 0 counter)))))))))

philox4x32Core :
  Word -> Word -> Word -> Word -> Word -> Word ->
  Word × (Word × (Word × Word))
philox4x32Core key0 key1 c0 c1 c2 c3 =
  philoxRounds10
    (word32 key0)
    (word32 key1)
    (word32 c0 ,
      (word32 c1 ,
        (word32 c2 , word32 c3)))

{-# COMPILE AGDA2HS word32 #-}
{-# COMPILE AGDA2HS natToWord32 #-}
{-# COMPILE AGDA2HS philoxMultiplierC0 #-}
{-# COMPILE AGDA2HS philoxMultiplierC2 #-}
{-# COMPILE AGDA2HS philoxKeyBump0 #-}
{-# COMPILE AGDA2HS philoxKeyBump1 #-}
{-# COMPILE AGDA2HS word32LaneMask #-}
{-# COMPILE AGDA2HS xorWord32 #-}
{-# COMPILE AGDA2HS philoxMulHiLo32 #-}
{-# COMPILE AGDA2HS philoxRound32 #-}
{-# COMPILE AGDA2HS philoxRounds10 #-}
{-# COMPILE AGDA2HS philox4x32Core #-}

intToWord32 : Int -> Word
intToWord32 value = word32 (intToWord64Bits value)

{-# COMPILE AGDA2HS intToWord32 #-}

philoxWord32ToInt : Word -> Int
philoxWord32ToInt value = word64BitsToInt value

philoxWordsToInt :
  Word × (Word × (Word × Word)) ->
  Int × (Int × (Int × Int))
philoxWordsToInt (w0 , (w1 , (w2 , w3))) =
  (philoxWord32ToInt w0 ,
    (philoxWord32ToInt w1 ,
      (philoxWord32ToInt w2 , philoxWord32ToInt w3)))

philox4x32Ten :
  Int -> Int -> Nat -> Nat -> Nat -> Nat ->
  Int × (Int × (Int × Int))
philox4x32Ten key0 key1 c0 c1 c2 c3 =
  philoxWordsToInt
    (philox4x32Core
      (intToWord32 key0) (intToWord32 key1)
      (natToWord32 c0) (natToWord32 c1)
      (natToWord32 c2) (natToWord32 c3))

{-# COMPILE AGDA2HS philoxWord32ToInt #-}
{-# COMPILE AGDA2HS philoxWordsToInt #-}
{-# COMPILE AGDA2HS philox4x32Ten #-}

{-
  ============================================================================
  SECTION III. CENTRALIZED LEARNER HYPERPARAMETERS

  Six Q28.36 scalar settings live in one record and travel together through
  learner transitions. Parameter-exploration scale is fixed by
  parameterPerturbationScale, not stored as a trainable hyperparameter.
  ============================================================================
-}

record Hyper : Set where
  no-eta-equality; pattern
  constructor MkHyper
  field
    gamma actorLambda criticLambda tau learningRate l2Decay : Int
open Hyper public

withHyper :
  ∀ {a : Set} -> Hyper ->
  (Int -> Int -> Int -> Int -> Int -> Int -> a) -> a
withHyper (MkHyper gm actorDecay criticDecay temperature lr wd) k =
  k gm actorDecay criticDecay temperature lr wd

{-# COMPILE AGDA2HS Hyper #-}
{-# COMPILE AGDA2HS withHyper #-}


{-
  ============================================================================
  SECTION IV. RNN LEARNER + DIRECT REVERSE-TIME DIFFERENTIATION
  ============================================================================
-}

{-
  Machine Int is used for signed keys/seeds. Nat carries nonnegative counters,
  lengths and action indices. Continuous model quantities use Q28.36 Prelude Int.
  Every transcendental kernel remains Q28.36 Int; Integer is used only for
  wide intermediates and endpoint-safe narrowing.
-}

{-
  The first Philox lane is uniform on [0,1); its centered form is uniform
  on [-1,1). Conversion to Int is exact for all 32-bit lane values.
  Q28.36 maps each 32-bit Philox lane to raw fixed-point by multiplying
  its 32-bit uniform-grid coordinate by 16: w/2^32 has raw 16w, and the
  centered coordinate 2w/2^32 - 1 has raw 16(2w - 2^32).
-}
natToFixed : Nat -> Int
natToFixed value =
  Haskell.Prelude.fromInteger (toInteger value) * fixedOne
{-# COMPILE AGDA2HS natToFixed #-}

philoxWord32UnitFixed : Word -> Int
philoxWord32UnitFixed value =
  word64BitsToInt value * 16

philoxWord32CenteredFixed : Word -> Int
philoxWord32CenteredFixed value =
  word64BitsToInt value * 32 - fixedOne

antitheticCenteredFixed : Int -> Int
antitheticCenteredFixed value = (fixedZero - value) - 32

philoxFirstWord : Word × (Word × (Word × Word)) -> Word
philoxFirstWord (first , _) = first

philoxSecondWord : Word × (Word × (Word × Word)) -> Word
philoxSecondWord (_ , (second , _)) = second

philoxThirdWord : Word × (Word × (Word × Word)) -> Word
philoxThirdWord (_ , (_ , (third , _))) = third

philoxFourthWord : Word × (Word × (Word × Word)) -> Word
philoxFourthWord (_ , (_ , (_ , fourth))) = fourth

{-# COMPILE AGDA2HS philoxThirdWord #-}
{-# COMPILE AGDA2HS philoxFourthWord #-}

philoxFirstUnit :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int
philoxFirstUnit key0 key1 episode stepIndex site block =
  philoxWord32UnitFixed
    (philoxFirstWord
      (philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (natToWord32 episode) (natToWord32 stepIndex)
        (natToWord32 site) (natToWord32 block)))

philoxFirstCentered :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int
philoxFirstCentered key0 key1 episode stepIndex site block =
  philoxWord32CenteredFixed
    (philoxFirstWord
      (philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (natToWord32 episode) (natToWord32 stepIndex)
        (natToWord32 site) (natToWord32 block)))


{-# COMPILE AGDA2HS philoxWord32UnitFixed #-}
{-# COMPILE AGDA2HS philoxWord32CenteredFixed #-}
{-# COMPILE AGDA2HS antitheticCenteredFixed #-}
{-# COMPILE AGDA2HS philoxFirstWord #-}
{-# COMPILE AGDA2HS philoxSecondWord #-}
{-# COMPILE AGDA2HS philoxFirstUnit #-}
{-# COMPILE AGDA2HS philoxFirstCentered #-}








-- List summation is a local structural recursion: delegating to the native
-- Foldable.sum pulls the whole Foldable/Monoid class-dictionary chain into
-- the ReflectionAudit closure (it would have to be trusted leaf-by-leaf);
-- three lines of own code keep the audit's closure learner-local.
listSumFixed : List Int -> Int
listSumFixed []           = 0
listSumFixed (value ∷ values) = value + listSumFixed values

-- Convert the Natural cursor once; machine Int decrement is total (it wraps
-- only past 2^63 steps, far beyond every list traversed here).
listAtFixedFrom : Int -> Int -> List Int -> Int
listAtFixedFrom _ fallback [] = fallback
listAtFixedFrom index fallback (value ∷ values) =
  if index == 0 then value
  else listAtFixedFrom (index - 1) fallback values

listAtFixed : Nat -> Int -> List Int -> Int
listAtFixed index fallback values =
  listAtFixedFrom (Haskell.Prelude.fromInteger (toInteger index)) fallback values

{-# COMPILE AGDA2HS listSumFixed #-}
{-# COMPILE AGDA2HS listAtFixedFrom #-}
{-# COMPILE AGDA2HS listAtFixed #-}


record ParamState : Set where
  no-eta-equality; pattern
  constructor MkParam
  field
    pWeight pActorTrace pCriticTrace : Int
    pPerturbable : Bool
open ParamState public

withParam :
  ∀ {a : Set} -> ParamState -> (Int -> Int -> Int -> Bool -> a) -> a
withParam (MkParam w actorTrace criticTrace perturbable) k =
  k w actorTrace criticTrace perturbable

paramAtFrom : Int -> List ParamState -> ParamState
paramAtFrom _ [] = MkParam fixedZero fixedZero fixedZero False
paramAtFrom index (parameter ∷ parameters) =
  if index == 0 then parameter else paramAtFrom (index - 1) parameters

paramAt : Nat -> List ParamState -> ParamState
paramAt index parameters =
  paramAtFrom (Haskell.Prelude.fromInteger (toInteger index)) parameters

{-# COMPILE AGDA2HS ParamState #-}
{-# COMPILE AGDA2HS withParam #-}
{-# COMPILE AGDA2HS paramAtFrom #-}
{-# COMPILE AGDA2HS paramAt #-}

dupParamStates : List ParamState -> (List ParamState × List ParamState)
dupParamStates parameters = parameters , parameters

@0 dupParamStatesSpec :
  ∀ parameters -> dupParamStates parameters ≡ (parameters , parameters)
dupParamStatesSpec parameters = refl

{-# COMPILE AGDA2HS dupParamStates #-}

record NetworkShape : Set where
  no-eta-equality; pattern
  constructor MkNetworkShape
  field
    observationDim hiddenDim recurrentLayers actionCount : Nat
open NetworkShape public

withNetworkShape :
  ∀ {a : Set} -> NetworkShape ->
  (Nat -> Nat -> Nat -> Nat -> a) -> a
withNetworkShape (MkNetworkShape observation hiddenWidth layers actions) k =
  k observation hiddenWidth layers actions

{-# COMPILE AGDA2HS NetworkShape #-}
{-# COMPILE AGDA2HS withNetworkShape #-}

defaultHiddenDim : Nat
defaultHiddenDim = 64

defaultNetworkShape : Nat -> Nat -> Nat -> NetworkShape
defaultNetworkShape observation layers actions =
  MkNetworkShape observation defaultHiddenDim layers actions

{-# COMPILE AGDA2HS defaultHiddenDim #-}
{-# COMPILE AGDA2HS defaultNetworkShape #-}

networkObservationDim : NetworkShape -> Nat
networkObservationDim = observationDim

networkHiddenDim : NetworkShape -> Nat
networkHiddenDim = hiddenDim

networkRecurrentLayers : NetworkShape -> Nat
networkRecurrentLayers = recurrentLayers

networkActionCount : NetworkShape -> Nat
networkActionCount = actionCount

networkShapeValid : NetworkShape -> Bool
networkShapeValid shape =
  withNetworkShape shape (λ observation hiddenWidth layers actions ->
    1 <= observation && 1 <= hiddenWidth &&
    1 <= layers && 1 <= actions)


fixedL2AlignedLength : List Int -> List Int -> Nat
fixedL2AlignedLength [] _ = 0
fixedL2AlignedLength (_ ∷ _) [] = 0
fixedL2AlignedLength (_ ∷ weights) (_ ∷ steps) =
  suc (fixedL2AlignedLength weights steps)

fixedL2WeightsWithStep :
  Int -> Int -> List Int -> List Int -> List Int
fixedL2WeightsWithStep _ _ [] _ = []
fixedL2WeightsWithStep _ _ (_ ∷ _) [] = []
fixedL2WeightsWithStep learningRate l2Decay
  (weight ∷ weights) (step ∷ steps) =
  fixedL2WeightUpdateWithStep learningRate l2Decay step weight ∷
  fixedL2WeightsWithStep learningRate l2Decay weights steps

@0 fixedL2SucCong : ∀ {left right : Nat} ->
  left ≡ right -> suc left ≡ suc right
fixedL2SucCong refl = refl

@0 fixedL2WeightsBishop :
  (learningRate l2Decay : Int) ->
  (weights steps : List Int) ->
  lengthNat (fixedL2WeightsWithStep learningRate l2Decay weights steps) ≡
  fixedL2AlignedLength weights steps
fixedL2WeightsBishop _ _ [] _ = refl
fixedL2WeightsBishop _ _ (_ ∷ _) [] = refl
fixedL2WeightsBishop learningRate l2Decay (_ ∷ weights) (_ ∷ steps) =
  fixedL2SucCong
    (fixedL2WeightsBishop learningRate l2Decay weights steps)

{-# COMPILE AGDA2HS fixedL2AlignedLength #-}
{-# COMPILE AGDA2HS fixedL2WeightsWithStep #-}

-- List replication uses the minimal Nat-native bridge, without Int conversion.


listZerosFixed : Nat -> List Int
listZerosFixed count = replicateNatRuntime count fixedZero

{-# COMPILE AGDA2HS listZerosFixed #-}

networkSumNat : List Nat -> Nat
networkSumNat []           = 0
networkSumNat (value ∷ values) = value + networkSumNat values


networkPufferMinimalShape : NetworkShape -> Bool
networkPufferMinimalShape shape = networkObservationDim shape == 66

networkEncoderSlots : NetworkShape -> Nat
networkEncoderSlots shape =
  if networkPufferMinimalShape shape
  then 96 + 16 * networkHiddenDim shape
  else networkObservationDim shape * networkHiddenDim shape

networkDecoderSlots : NetworkShape -> Nat
networkDecoderSlots shape =
  networkHiddenDim shape * (2 * networkActionCount shape)

networkGruLayerSlots : NetworkShape -> Nat
networkGruLayerSlots shape =
  3 * networkHiddenDim shape * networkHiddenDim shape

networkMatrixSlots : NetworkShape -> List Nat
networkMatrixSlots shape =
  if networkPufferMinimalShape shape
  then
    96 ∷ (16 * networkHiddenDim shape) ∷
    networkDecoderSlots shape ∷
    replicateNatRuntime (networkRecurrentLayers shape)
      (networkGruLayerSlots shape)
  else
    networkEncoderSlots shape ∷
    networkDecoderSlots shape ∷
    replicateNatRuntime (networkRecurrentLayers shape)
      (networkGruLayerSlots shape)

{-
  SparseInit keeps one retained connection in each logical block:
  encoder matrices, actor output rows, critic action-value rows, and each candidate,
  update-gate and highway block. Splitting the decoder mask ensures a sparse
  actor and critic output rows keep independent sparse masks; parameter
  exploration later selects encoder, actor and recurrent blocks only.
-}
networkMaskSlots : NetworkShape -> List Nat
networkMaskSlots shape =
  if networkPufferMinimalShape shape
  then
    96 ∷ (16 * networkHiddenDim shape) ∷
    (networkHiddenDim shape * networkActionCount shape) ∷
    (networkHiddenDim shape * networkActionCount shape) ∷
    replicateNatRuntime (3 * networkRecurrentLayers shape)
      (networkHiddenDim shape * networkHiddenDim shape)
  else
    networkEncoderSlots shape ∷
    (networkHiddenDim shape * networkActionCount shape) ∷
    (networkHiddenDim shape * networkActionCount shape) ∷
    replicateNatRuntime (3 * networkRecurrentLayers shape)
      (networkHiddenDim shape * networkHiddenDim shape)

networkMatrixFanIns : NetworkShape -> List Nat
networkMatrixFanIns shape =
  if networkPufferMinimalShape shape
  then
    6 ∷ 16 ∷ networkHiddenDim shape ∷
    replicateNatRuntime (networkRecurrentLayers shape)
      (networkHiddenDim shape)
  else
    networkObservationDim shape ∷
    networkHiddenDim shape ∷
    replicateNatRuntime (networkRecurrentLayers shape)
      (networkHiddenDim shape)

networkWeightCount : NetworkShape -> Nat
networkWeightCount shape = networkSumNat (networkMatrixSlots shape)

networkParameterPerturbationMask : NetworkShape -> List Bool
networkParameterPerturbationMask shape =
  let encoderSlots = networkEncoderSlots shape
      actorSlots = networkHiddenDim shape * networkActionCount shape
      criticSlots = actorSlots
      recurrentSlots =
        networkRecurrentLayers shape * networkGruLayerSlots shape
  in _++_
       (replicateNatRuntime encoderSlots True)
       (_++_
         (replicateNatRuntime actorSlots True)
         (_++_
           (replicateNatRuntime criticSlots False)
           (replicateNatRuntime recurrentSlots True)))

-- Pointwise mask intersection uses Haskell.Prelude.zipWith over _&&_.
intersectMaskBits : List Bool -> List Bool -> List Bool
intersectMaskBits = Haskell.Prelude.zipWith _&&_

networkDecoderOffset : NetworkShape -> Nat
networkDecoderOffset = networkEncoderSlots

networkRecurrentOffset : NetworkShape -> Nat -> Nat
networkRecurrentOffset shape layer =
  networkEncoderSlots shape + networkDecoderSlots shape +
  layer * networkGruLayerSlots shape

{-# COMPILE AGDA2HS networkObservationDim #-}
{-# COMPILE AGDA2HS networkPufferMinimalShape #-}
{-# COMPILE AGDA2HS networkHiddenDim #-}
{-# COMPILE AGDA2HS networkRecurrentLayers #-}
{-# COMPILE AGDA2HS networkActionCount #-}
{-# COMPILE AGDA2HS networkShapeValid #-}
{-# COMPILE AGDA2HS networkSumNat #-}
{-# COMPILE AGDA2HS networkEncoderSlots #-}
{-# COMPILE AGDA2HS networkDecoderSlots #-}
{-# COMPILE AGDA2HS networkGruLayerSlots #-}
{-# COMPILE AGDA2HS networkMatrixSlots #-}
{-# COMPILE AGDA2HS networkMaskSlots #-}
{-# COMPILE AGDA2HS networkMatrixFanIns #-}
{-# COMPILE AGDA2HS networkWeightCount #-}
{-# COMPILE AGDA2HS networkParameterPerturbationMask #-}
{-# COMPILE AGDA2HS intersectMaskBits #-}
{-# COMPILE AGDA2HS networkDecoderOffset #-}
{-# COMPILE AGDA2HS networkRecurrentOffset #-}

data MinGruFrame : Set where
  MkMinGruFrame : List Int -> List Int -> MinGruFrame

{-# COMPILE AGDA2HS MinGruFrame #-}

lastMinGruFramePerturbation : List MinGruFrame -> List Int
lastMinGruFramePerturbation [] = []
lastMinGruFramePerturbation (MkMinGruFrame _ perturbation ∷ []) =
  perturbation
lastMinGruFramePerturbation (_ ∷ frames) =
  lastMinGruFramePerturbation frames

{-# COMPILE AGDA2HS lastMinGruFramePerturbation #-}

data Model : Set where
  MkModel :
    NetworkShape -> List ParamState -> List MinGruFrame ->
    Bool -> Nat -> Model

{-# COMPILE AGDA2HS Model #-}

modelAction : Model -> Nat
modelAction (MkModel _ _ _ _ action) = action

{-# COMPILE AGDA2HS modelAction #-}

data ModelStepResult : Set where
  ModelStepReady : Model -> ModelStepResult
  ModelStepObservationSizeMismatch : Nat -> Nat -> ModelStepResult

{-# COMPILE AGDA2HS ModelStepResult #-}

sigmoidAff : Int -> Int
sigmoidAff x =
  let z = fixedExp (fixedZero - (abs x))
      denominator = fixedOne + z
  in if x < fixedZero then fixedDiv z denominator
     else fixedDiv fixedOne denominator

sigmoidSlopeAff : Int -> Int
sigmoidSlopeAff x =
  let probability = sigmoidAff x
  in fixedMul probability (fixedOne - probability)

pufferCandidateAff : Int -> Int
pufferCandidateAff x =
  if x < fixedZero then sigmoidAff x else x + (fixedRatio 1 2)


{-
  Kelly's canonical full-Kelly log-wealth utility. The admissible domain is
  1 + fR > 0. No clipping or finite bankruptcy sentinel is applied.
-}
kellyGrossWealth : Int -> Int -> Int
kellyGrossWealth fraction simpleReturn = fixedOne + (fixedMul fraction simpleReturn)

kellyReturnAdmissible : Int -> Int -> Bool
kellyReturnAdmissible fraction simpleReturn =
  kellyGrossWealth fraction simpleReturn > fixedZero

kellyLogGrowth : Int -> Int -> Int
kellyLogGrowth fraction simpleReturn =
  fixedLog1pInteger (fixedMul fraction simpleReturn)

{-# COMPILE AGDA2HS sigmoidAff #-}
{-# COMPILE AGDA2HS sigmoidSlopeAff #-}
{-# COMPILE AGDA2HS pufferCandidateAff #-}
{-# COMPILE AGDA2HS kellyGrossWealth #-}
{-# COMPILE AGDA2HS kellyReturnAdmissible #-}
{-# COMPILE AGDA2HS kellyLogGrowth #-}

{-
  Marsaglia's polar method. Each Philox4x32 block supplies two
  candidate pairs. A 32-block bound preserves the previous 64-candidate cap.
-}
normalPolarTry : Int -> Int -> Bool × (Int × Int)
normalPolarTry u v =
  let radius = (fixedMul u u) + (fixedMul v v)
  in if radius <= fixedZero then
       (False , (fixedZero , fixedZero))
     else if fixedOne <= radius then
       (False , (fixedZero , fixedZero))
     else
       let radialScale =
             fixedMul (fixedRatio 2 1)
               (fixedZero - (fixedLog radius))
           factor = fixedSqrtRatio radialScale radius
       in (True , (fixedMul u factor , fixedMul v factor))

normalPolarAttemptFromRange :
  Int → Int → Nat → Nat → Nat → Nat → Nat →
  ∀ {@0 count : Nat} → NatRangeStream count → Int × Int
normalPolarAttemptFromRange
  key0 key1 episode stepIndex site baseBlock block NatRangeDone =
  fixedZero , fixedZero
normalPolarAttemptFromRange
  key0 key1 episode stepIndex site baseBlock block
  (NatRangeYield remaining) =
  let words = philox4x32Core
        (intToWord32 key0) (intToWord32 key1)
        (natToWord32 episode) (natToWord32 stepIndex)
        (natToWord32 site) (natToWord32 (baseBlock + block))
      (firstAccepted , firstValue) =
        normalPolarTry
          (philoxWord32CenteredFixed (philoxFirstWord words))
          (philoxWord32CenteredFixed (philoxSecondWord words))
      (secondAccepted , secondValue) =
        normalPolarTry
          (philoxWord32CenteredFixed (philoxThirdWord words))
          (philoxWord32CenteredFixed (philoxFourthWord words))
  in if firstAccepted then firstValue
     else if secondAccepted then secondValue
     else normalPolarAttemptFromRange key0 key1 episode stepIndex site
            baseBlock (suc block) (remaining .force)

normalPolarAttemptFrom :
  Int → Int → Nat → Nat → Nat → Nat → Nat → Nat → Int × Int
normalPolarAttemptFrom key0 key1 episode stepIndex site baseBlock block count =
  normalPolarAttemptFromRange key0 key1 episode stepIndex site baseBlock block
    (rangeStreamFromList (rangeList count))

normalPolarAttempt :
  Nat → Int → Int → Nat → Nat → Nat → Nat → Nat → Int × Int
normalPolarAttempt fuel key0 key1 episode stepIndex site baseBlock block =
  normalPolarAttemptFrom key0 key1 episode stepIndex site baseBlock block fuel

{-# COMPILE AGDA2HS normalPolarTry #-}
{-# COMPILE AGDA2HS normalPolarAttemptFromRange #-}
{-# COMPILE AGDA2HS normalPolarAttemptFrom #-}
{-# COMPILE AGDA2HS normalPolarAttempt #-}

normalMarsagliaPolarPair :
  Int -> Int -> Nat -> Nat -> Nat -> Nat -> Int × Int
normalMarsagliaPolarPair key0 key1 episode stepIndex site pairIndex =
  normalPolarAttempt 32 key0 key1 episode stepIndex site
    (pairIndex * 32) 0

{-# COMPILE AGDA2HS normalMarsagliaPolarPair #-}

{-
  One independent standard-normal variate per parameter is produced by the
  Marsaglia polar sampler. Adjacent coordinates share the two outputs of one
  accepted pair; they are otherwise independently addressed by Philox.
-}
normalPairValue : Bool -> (Int × Int) -> Int
normalPairValue useSecond (first , second) =
  if useSecond then second else first

{-# COMPILE AGDA2HS normalPairValue #-}

normalValuesFromRange :
  Int → Int → Nat → Nat → Nat → Nat →
  ∀ {@0 count : Nat} → NatRangeStream count → List Int
normalValuesFromRange
  key0 key1 episode stepIndex site index NatRangeDone = []
normalValuesFromRange
  key0 key1 episode stepIndex site index (NatRangeYield remaining) =
  normalPairValue (word32Odd index)
    (normalMarsagliaPolarPair key0 key1 episode stepIndex site
      (word32Half index)) ∷
  normalValuesFromRange key0 key1 episode stepIndex site
    (suc index) (remaining .force)

normalValues :
  Int → Int → Nat → Nat → Nat → Nat → Nat → List Int
normalValues key0 key1 episode stepIndex site index count =
  normalValuesFromRange key0 key1 episode stepIndex site index
    (rangeStreamFromList (rangeList count))

parameterPerturbationScale : Int
parameterPerturbationScale = fixedRatio 1 500

parameterPerturbationValue : Bool -> Int -> Int
parameterPerturbationValue negative epsilon =
  let scaled = fixedMul parameterPerturbationScale epsilon
  in if negative then fixedZero - scaled else scaled

parameterPerturbationValues : Bool -> List Int -> List Int
parameterPerturbationValues _ [] = []
parameterPerturbationValues negative (epsilon ∷ epsilons) =
  parameterPerturbationValue negative epsilon ∷
  parameterPerturbationValues negative epsilons

parameterNoiseSegment :
  Int -> Int -> Nat -> Nat -> Bool -> Nat -> Nat -> List Int
parameterNoiseSegment key0 key1 episodePair site negative start count =
  parameterPerturbationValues negative
    (normalValues key0 key1 episodePair zero site start count)

{-
  The decoder is [A actor rows, A critic rows]. Perturb encoder, actor and
  recurrent parameters. Keep the complete critic slice exactly zero; for
  A=14 this includes the first critic head W_dec[14]. The episode counter is
  paired as (2k, 2k+1): both share epsilon_k and receive opposite signs.
-}
modelPerturbationVector :
  Int -> Int -> Nat -> Nat -> NetworkShape -> List Int
modelPerturbationVector key0 key1 episode site shape =
  let episodePair = word32Half episode
      negative = word32Odd episode
      encoderSlots = networkEncoderSlots shape
      actorSlots = networkHiddenDim shape * networkActionCount shape
      criticSlots = actorSlots
      recurrentOffset = encoderSlots + networkDecoderSlots shape
      recurrentSlots =
        networkRecurrentLayers shape * networkGruLayerSlots shape
  in _++_
       (parameterNoiseSegment key0 key1 episodePair site negative
         zero encoderSlots)
       (_++_
         (parameterNoiseSegment key0 key1 episodePair site negative
           encoderSlots actorSlots)
         (_++_
           (replicateNatRuntime criticSlots fixedZero)
           (parameterNoiseSegment key0 key1 episodePair site negative
             recurrentOffset recurrentSlots)))

{-# COMPILE AGDA2HS parameterPerturbationScale #-}
{-# COMPILE AGDA2HS parameterPerturbationValue #-}
{-# COMPILE AGDA2HS parameterPerturbationValues #-}
{-# COMPILE AGDA2HS parameterNoiseSegment #-}
{-# COMPILE AGDA2HS modelPerturbationVector #-}

episodePerturbationForHistory :
  Int -> Int -> Nat -> Nat -> NetworkShape -> List MinGruFrame -> List Int
episodePerturbationForHistory key0 key1 episode site shape [] =
  modelPerturbationVector key0 key1 episode site shape
episodePerturbationForHistory _ _ _ _ _ history =
  lastMinGruFramePerturbation history

{-# COMPILE AGDA2HS episodePerturbationForHistory #-}



{-# COMPILE AGDA2HS normalValuesFromRange #-}
{-# COMPILE AGDA2HS normalValues #-}



{-
  Decoupled-weight-decay SGD ascent:
    w_(t+1) = (1 - lr * lambda) * w_t + lr * delta * (e_actor + e_critic).
  No momentum state, sign projection, true-online correction, or adaptive
  preconditioner is used.
-}
sgdDecoupledWeightDecayStream :
  Int -> Int -> List ParamState -> List Int -> List ParamState
sgdDecoupledWeightDecayStream _ _ [] _ = []
sgdDecoupledWeightDecayStream _ _ (_ ∷ _) [] = []
sgdDecoupledWeightDecayStream learningRate l2Decay
  (p ∷ ps) (gradient ∷ gradients) =
  withParam p (λ weight actorTrace criticTrace perturbable →
    let weightNext =
          fixedL2WeightAscentWithStep learningRate l2Decay gradient weight
    in MkParam weightNext actorTrace criticTrace perturbable ∷
       sgdDecoupledWeightDecayStream learningRate l2Decay ps gradients)

{-# COMPILE AGDA2HS sgdDecoupledWeightDecayStream #-}

{-
  Puffer-style reverse scan. The forward pass stores each layer's input,
  previous carry and three affine projections. The backward pass traverses
  frames and layers in reverse, accumulating base-parameter cotangents
  directly. No expression syntax or dynamically built worklist.
-}

data PufferEntityCache : Set where
  MkPufferEntityCache : List Int -> List Int -> List Int -> PufferEntityCache

{-# COMPILE AGDA2HS PufferEntityCache #-}

data EncoderCache : Set where
  GenericEncoderCache : List Int -> EncoderCache
  PufferEncoderCache : List PufferEntityCache -> List Nat -> EncoderCache

{-# COMPILE AGDA2HS EncoderCache #-}

data MinGruLayerCache : Set where
  MkMinGruLayerCache :
    Nat -> List Int -> List Int -> List Int -> MinGruLayerCache

{-# COMPILE AGDA2HS MinGruLayerCache #-}

data MinGruFrameCache : Set where
  MkMinGruFrameCache :
    MinGruFrame -> EncoderCache -> List MinGruLayerCache ->
    MinGruFrameCache

{-# COMPILE AGDA2HS MinGruFrameCache #-}

paramWeights : List ParamState -> List Int
paramWeights [] = []
paramWeights (parameter ∷ parameters) =
  withParam parameter (λ weight _ _ _ ->
    weight ∷ paramWeights parameters)

{-# COMPILE AGDA2HS paramWeights #-}

modelSelectedWeights : Model -> List Int
modelSelectedWeights (MkModel _ params _ _ _) = paramWeights params

{-# COMPILE AGDA2HS modelSelectedWeights #-}

linearWeight : List ParamState -> List Int -> Nat -> Int
linearWeight params perturbation index =
  withParam (paramAt index params) (λ weight _ _ perturbable ->
    weight + (if perturbable
       then listAtFixed index fixedZero perturbation
       else fixedZero))

{-# COMPILE AGDA2HS linearWeight #-}

linearRowFrom :
  List ParamState -> List Int -> Nat -> Nat -> Nat -> Nat ->
  List Int -> Int -> Int
linearRowFrom _ _ _ _ _ _ [] total = total
linearRowFrom params noise offset inputWidth outputRow inputIndex
  (value ∷ values) total =
  let weightIndex = offset + outputRow * inputWidth + inputIndex
      weight = linearWeight params noise weightIndex
  in linearRowFrom params noise offset inputWidth outputRow
       (suc inputIndex) values
       (total + (fixedMul weight value))

linearRow :
  List ParamState -> List Int -> Nat -> Nat -> Nat ->
  List Int -> Int
linearRow params noise offset inputWidth outputRow input =
  linearRowFrom params noise offset inputWidth outputRow zero input fixedZero

linearVectorFromRange :
  List ParamState → List Int → Nat → Nat → Nat →
  ∀ {@0 count : Nat} → NatRangeStream count → List Int → List Int
linearVectorFromRange params noise offset inputWidth outputRow
  NatRangeDone input = []
linearVectorFromRange params noise offset inputWidth outputRow
  (NatRangeYield remaining) input =
  linearRow params noise offset inputWidth outputRow input ∷
  linearVectorFromRange params noise offset inputWidth (suc outputRow)
    (remaining .force) input

linearVectorFrom :
  List ParamState → List Int → Nat → Nat → Nat → Nat →
  List Int → List Int
linearVectorFrom params noise offset inputWidth outputRow count input =
  linearVectorFromRange params noise offset inputWidth outputRow
    (rangeStreamFromList (rangeList count)) input

{-# COMPILE AGDA2HS linearRowFrom #-}
{-# COMPILE AGDA2HS linearRow #-}
{-# COMPILE AGDA2HS linearVectorFromRange #-}
{-# COMPILE AGDA2HS linearVectorFrom #-}
linearVector :
  List ParamState -> List Int -> Nat -> Nat -> Nat ->
  List Int -> List Int
linearVector params noise offset inputWidth outputWidth input =
  linearVectorFrom params noise offset inputWidth zero outputWidth input

{-# COMPILE AGDA2HS linearVector #-}

reluAff : Int -> Int
reluAff value = if fixedZero < value then value else fixedZero

reluSlopeAff : Int -> Int
reluSlopeAff value = if fixedZero < value then fixedOne else fixedZero

pufferCandidateSlope : Int -> Int
pufferCandidateSlope value =
  if value < fixedZero then sigmoidSlopeAff value else fixedOne

{-# COMPILE AGDA2HS reluAff #-}
{-# COMPILE AGDA2HS reluSlopeAff #-}
{-# COMPILE AGDA2HS pufferCandidateSlope #-}

reluVector : List Int -> List Int
reluVector [] = []
reluVector (value ∷ values) = reluAff value ∷ reluVector values

reluBackward : List Int -> List Int -> List Int
reluBackward [] _ = []
reluBackward _ [] = []
reluBackward (value ∷ values) (gradient ∷ gradients) =
  fixedMul gradient (reluSlopeAff value) ∷
  reluBackward values gradients

{-# COMPILE AGDA2HS reluVector #-}
{-# COMPILE AGDA2HS reluBackward #-}

addIntVectors : List Int -> List Int -> List Int
addIntVectors [] _ = []
addIntVectors _ [] = []
addIntVectors (left ∷ lefts) (right ∷ rights) =
  left + right ∷ addIntVectors lefts rights

addAtFixedFromRange :
  ∀ {@0 count : Nat} →
  NatRangeStream count → Int → List Int → List Int
addAtFixedFromRange _ _ [] = []
addAtFixedFromRange NatRangeDone amount (value ∷ values) =
  value + amount ∷ values
addAtFixedFromRange (NatRangeYield remaining) amount (value ∷ values) =
  value ∷ addAtFixedFromRange (remaining .force) amount values

addAtFixedFrom : Nat → Int → List Int → List Int
addAtFixedFrom index amount values =
  addAtFixedFromRange (rangeStreamFromList (rangeList index)) amount values

addAtFixed : Nat → Int → List Int → List Int
addAtFixed = addAtFixedFrom

linearBackwardInputs :
  List ParamState -> List Int -> Nat -> Nat -> Nat -> Nat ->
  List Int -> Int -> List Int -> List Int ->
  List Int × List Int
linearBackwardInputs _ _ _ _ _ _ [] _ inputGradient parameterGradient =
  inputGradient , parameterGradient
linearBackwardInputs params noise offset inputWidth outputRow inputIndex
  (value ∷ values) outputGradient inputGradient parameterGradient =
  let weightIndex = offset + outputRow * inputWidth + inputIndex
      weight = linearWeight params noise weightIndex
      weightGradient = fixedMul outputGradient value
      inputContribution = fixedMul outputGradient weight
      nextInputGradient =
        addAtFixed inputIndex inputContribution inputGradient
      nextParameterGradient =
        addAtFixed weightIndex weightGradient parameterGradient
  in linearBackwardInputs params noise offset inputWidth outputRow
       (suc inputIndex) values outputGradient
       nextInputGradient nextParameterGradient

linearBackwardRows :
  List ParamState -> List Int -> Nat -> Nat -> Nat -> List Int ->
  List Int -> List Int -> List Int ->
  List Int × List Int
linearBackwardRows _ _ _ _ _ _ [] inputGradient parameterGradient =
  inputGradient , parameterGradient
linearBackwardRows params noise offset inputWidth outputRow input
  (outputGradient ∷ outputGradients) inputGradient parameterGradient =
  case linearBackwardInputs params noise offset inputWidth outputRow zero
      input outputGradient inputGradient parameterGradient of λ where
    (nextInputGradient , nextParameterGradient) →
      linearBackwardRows params noise offset inputWidth (suc outputRow)
        input outputGradients nextInputGradient nextParameterGradient

linearBackward :
  List ParamState -> List Int -> Nat -> Nat -> Nat ->
  List Int -> List Int -> List Int -> List Int ->
  List Int × List Int
linearBackward params noise offset inputWidth firstRow input
  outputGradients inputGradient parameterGradient =
  linearBackwardRows params noise offset inputWidth firstRow input
    outputGradients inputGradient parameterGradient

{-# COMPILE AGDA2HS addAtFixedFromRange #-}
{-# COMPILE AGDA2HS addAtFixedFrom #-}
{-# COMPILE AGDA2HS addIntVectors #-}
{-# COMPILE AGDA2HS addAtFixed #-}
{-# COMPILE AGDA2HS linearBackwardInputs #-}
{-# COMPILE AGDA2HS linearBackwardRows #-}
{-# COMPILE AGDA2HS linearBackward #-}

splitAtNatAffineRange :
  ∀ {@0 count : Nat} →
  NatRangeStream count → List Int → List Int × List Int
splitAtNatAffineRange NatRangeDone values = [] , values
splitAtNatAffineRange (NatRangeYield remaining) [] = [] , []
splitAtNatAffineRange (NatRangeYield remaining) (value ∷ values) =
  case splitAtNatAffineRange (remaining .force) values of λ where
    (front , back) → (value ∷ front , back)

splitAtNatAffineFrom : Nat → List Int → List Int × List Int
splitAtNatAffineFrom width values =
  splitAtNatAffineRange (rangeStreamFromList (rangeList width)) values

splitAtNatAffine : Nat → List Int → List Int × List Int
splitAtNatAffine = splitAtNatAffineFrom

{-# COMPILE AGDA2HS splitAtNatAffineRange #-}
{-# COMPILE AGDA2HS splitAtNatAffineFrom #-}
{-# COMPILE AGDA2HS splitAtNatAffine #-}

splitTriple : Nat -> List Int -> List Int × (List Int × List Int)
splitTriple width values =
  case splitAtNatAffine width values of λ where
    (candidates , rest) →
      case splitAtNatAffine width rest of λ where
        (gates , highways) →
          (candidates , (gates , highways))

{-# COMPILE AGDA2HS splitTriple #-}

pufferEntityInputsFrom :
  Int -> Int -> List Int -> List (List Int)
pufferEntityInputsFrom self0 self1
  (point0 ∷ point1 ∷ point2 ∷ point3 ∷ points) =
  split2 dupInt self0 (λ entitySelf0 restSelf0 ->
    split2 dupInt self1 (λ entitySelf1 restSelf1 ->
      (entitySelf0 ∷ entitySelf1 ∷ point0 ∷ point1 ∷
        point2 ∷ point3 ∷ []) ∷
      pufferEntityInputsFrom restSelf0 restSelf1 points))
pufferEntityInputsFrom _ _ _ = []

pufferEntityInputs : List Int -> List (List Int)
pufferEntityInputs (self0 ∷ self1 ∷ points) =
  pufferEntityInputsFrom self0 self1 points
pufferEntityInputs _ = []

pufferEntityCache :
  List ParamState -> List Int -> Nat -> List Int -> PufferEntityCache
pufferEntityCache params noise hiddenWidth input =
  let hiddenValues = reluVector (linearVector params noise zero 6 16 input)
      output = linearVector params noise 96 16 hiddenWidth hiddenValues
  in MkPufferEntityCache input hiddenValues output

pufferEntityCaches :
  List ParamState -> List Int -> Nat -> List (List Int) ->
  List PufferEntityCache
pufferEntityCaches _ _ _ [] = []
pufferEntityCaches params noise hiddenWidth (input ∷ inputs) =
  pufferEntityCache params noise hiddenWidth input ∷
  pufferEntityCaches params noise hiddenWidth inputs

pufferPoolSelect : Int -> Nat -> Int -> Nat -> Int × Nat
pufferPoolSelect best bestIndex candidate candidateIndex =
  if best < candidate then candidate , candidateIndex
  else best , bestIndex

poolFeatureFrom :
  Nat -> List PufferEntityCache -> Nat -> Int -> Nat -> Int × Nat
poolFeatureFrom _ [] _ best bestIndex = best , bestIndex
poolFeatureFrom feature
  (MkPufferEntityCache _ _ output ∷ entities)
  index best bestIndex =
  case pufferPoolSelect best bestIndex
      (listAtFixed feature fixedZero output) index of λ where
    (nextBest , nextBestIndex) →
      poolFeatureFrom feature entities (suc index) nextBest nextBestIndex

poolFeature : Nat -> List PufferEntityCache -> Int × Nat
poolFeature _ [] = fixedZero , zero
poolFeature feature
  (MkPufferEntityCache _ _ firstOutput ∷ entities) =
  poolFeatureFrom feature entities (suc zero)
    (listAtFixed feature fixedZero firstOutput) zero

poolFeaturesFromRange :
  Nat → ∀ {@0 count : Nat} →
  NatRangeStream count → List PufferEntityCache → List Int × List Nat
poolFeaturesFromRange feature NatRangeDone entities = [] , []
poolFeaturesFromRange feature (NatRangeYield remaining) entities =
  case poolFeature feature entities of λ where
    (value , winner) →
      case poolFeaturesFromRange (suc feature) (remaining .force) entities of λ where
        (values , winners) →
          (value ∷ values , winner ∷ winners)

poolFeaturesFrom :
  Nat → Nat → List PufferEntityCache → List Int × List Nat
poolFeaturesFrom feature count entities =
  poolFeaturesFromRange feature (rangeStreamFromList (rangeList count)) entities

pufferMinimalEncoder :
  List ParamState -> List Int -> List Int -> Nat -> List Int
pufferMinimalEncoder params noise observation hiddenWidth =
  let entities = pufferEntityCaches params noise hiddenWidth
        (pufferEntityInputs observation)
  in fst (poolFeaturesFrom zero hiddenWidth entities)

pufferEncoderForward :
  List ParamState -> NetworkShape -> List Int -> List Int ->
  List Int × EncoderCache
pufferEncoderForward params shape noise observation =
  let entities = pufferEntityCaches params noise
        (networkHiddenDim shape) (pufferEntityInputs observation)
  in case poolFeaturesFrom zero (networkHiddenDim shape) entities of λ where
    (output , winners) → (output , PufferEncoderCache entities winners)

encoderForward :
  List ParamState -> NetworkShape -> List Int -> List Int ->
  List Int × EncoderCache
encoderForward params shape noise observation =
  if networkPufferMinimalShape shape
  then pufferEncoderForward params shape noise observation
  else
    (linearVector params noise zero
       (networkObservationDim shape) (networkHiddenDim shape) observation ,
     GenericEncoderCache observation)

poolEntityGradientFrom :
  Nat -> Nat -> List Nat -> List Int -> List Int
poolEntityGradientFrom _ _ [] _ = []
poolEntityGradientFrom entityIndex feature
  (winner ∷ winners) outputGradient =
  (if winner == entityIndex
   then listAtFixed feature fixedZero outputGradient
   else fixedZero) ∷
  poolEntityGradientFrom entityIndex (suc feature) winners outputGradient

poolEntityGradient :
  Nat -> List Nat -> List Int -> List Int
poolEntityGradient entityIndex winners outputGradient =
  poolEntityGradientFrom entityIndex zero winners outputGradient

pufferEntityBackward :
  List ParamState -> List Int -> Nat -> List Nat -> List Int ->
  PufferEntityCache -> List Int -> List Int
pufferEntityBackward params noise entityIndex winners outputGradient
  (MkPufferEntityCache input hiddenValues _) parameterGradient =
  case linearBackward params noise 96 16 zero hiddenValues
      (poolEntityGradient entityIndex winners outputGradient)
      (listZerosFixed (lengthNat hiddenValues)) parameterGradient of λ where
    (hiddenGradient , secondGradient) →
      let reluGradient = reluBackward hiddenValues hiddenGradient
      in snd
        (linearBackward params noise zero 6 zero input reluGradient
          (listZerosFixed (lengthNat input)) secondGradient)

pufferEntitiesBackward :
  List ParamState -> List Int -> Nat -> List Nat -> List Int ->
  List PufferEntityCache -> List Int -> List Int
pufferEntitiesBackward _ _ _ _ _ [] parameterGradient = parameterGradient
pufferEntitiesBackward params noise entityIndex winners outputGradient
  (entity ∷ entities) parameterGradient =
  pufferEntitiesBackward params noise (suc entityIndex) winners
    outputGradient entities
    (pufferEntityBackward params noise entityIndex winners outputGradient
      entity parameterGradient)

encoderBackward :
  List ParamState -> NetworkShape -> List Int -> EncoderCache ->
  List Int -> List Int -> List Int
encoderBackward params shape noise (GenericEncoderCache observation)
  outputGradient parameterGradient =
  snd
    (linearBackward params noise zero (networkObservationDim shape) zero
      observation outputGradient
      (listZerosFixed (lengthNat observation)) parameterGradient)
encoderBackward params _ noise
  (PufferEncoderCache entities winners) outputGradient parameterGradient =
  pufferEntitiesBackward params noise zero winners outputGradient entities
    parameterGradient

basisCotangentFromRange :
  Nat → ∀ {@0 count : Nat} →
  NatRangeStream count → Nat → List Int
basisCotangentFromRange _ NatRangeDone _ = []
basisCotangentFromRange index (NatRangeYield remaining) selected =
  (if index == selected then fixedOne else fixedZero) ∷
  basisCotangentFromRange (suc index) (remaining .force) selected

basisCotangentFromIndices : Nat → Nat → Nat → List Int
basisCotangentFromIndices index width selected =
  basisCotangentFromRange index (rangeStreamFromList (rangeList width)) selected

basisCotangentFrom : Nat → Nat → Nat → List Int
basisCotangentFrom = basisCotangentFromIndices

{-# COMPILE AGDA2HS basisCotangentFromRange #-}
{-# COMPILE AGDA2HS basisCotangentFromIndices #-}
{-# COMPILE AGDA2HS basisCotangentFrom #-}

basisCotangent : Nat -> Nat -> List Int
basisCotangent width selected =
  basisCotangentFrom zero width selected

pufferEncoderCotangents :
  List ParamState -> List Int -> List Int -> Nat -> Nat -> List Int
pufferEncoderCotangents params noise observation hiddenWidth feature =
  let shape = MkNetworkShape 66 hiddenWidth zero zero
  in case encoderForward params shape noise observation of λ where
    (_ , cache) →
      encoderBackward params shape noise cache
        (basisCotangent hiddenWidth feature)
        (listZerosFixed (lengthNat params))

{-# COMPILE AGDA2HS pufferEntityInputsFrom #-}
{-# COMPILE AGDA2HS pufferEntityInputs #-}
{-# COMPILE AGDA2HS pufferEntityCache #-}
{-# COMPILE AGDA2HS pufferEntityCaches #-}
{-# COMPILE AGDA2HS pufferPoolSelect #-}
{-# COMPILE AGDA2HS poolFeatureFrom #-}
{-# COMPILE AGDA2HS poolFeature #-}
{-# COMPILE AGDA2HS poolFeaturesFromRange #-}
{-# COMPILE AGDA2HS poolFeaturesFrom #-}
{-# COMPILE AGDA2HS pufferMinimalEncoder #-}
{-# COMPILE AGDA2HS pufferEncoderForward #-}
{-# COMPILE AGDA2HS encoderForward #-}
{-# COMPILE AGDA2HS poolEntityGradientFrom #-}
{-# COMPILE AGDA2HS poolEntityGradient #-}
{-# COMPILE AGDA2HS pufferEntityBackward #-}
{-# COMPILE AGDA2HS pufferEntitiesBackward #-}
{-# COMPILE AGDA2HS encoderBackward #-}
{-# COMPILE AGDA2HS basisCotangent #-}
{-# COMPILE AGDA2HS pufferEncoderCotangents #-}

minGruForwardUnits :
  List Int -> List Int -> List Int -> List Int -> List Int ->
  List Int × List Int
minGruForwardUnits
  (previous ∷ previousStates) (input ∷ inputs)
  (candidatePre ∷ candidatePres) (gatePre ∷ gatePres)
  (highwayPre ∷ highwayPres) =
  let candidate = pufferCandidateAff candidatePre
      gate = sigmoidAff gatePre
  in split2 dupInt (sigmoidAff highwayPre)
       (λ highwayForState highwayForInput →
         split2 dupInt
           (previous + (fixedMul gate (candidate - previous)))
           (λ nextForOutput nextForState →
             let output =
                   (fixedMul highwayForState nextForOutput) + (fixedMul (fixedOne - highwayForInput) input)
             in withPair
                  (minGruForwardUnits previousStates inputs candidatePres
                    gatePres highwayPres)
                  (λ nextStates outputs →
                    (nextForState ∷ nextStates , output ∷ outputs))))
minGruForwardUnits _ _ _ _ _ = [] , []

{-# COMPILE AGDA2HS minGruForwardUnits #-}

minGruLayerForward :
  List ParamState -> NetworkShape -> List Int -> Nat ->
  List Int -> List Int ->
  List Int × (List Int × MinGruLayerCache)
minGruLayerForward params shape noise layer previous input =
  let hiddenWidth = networkHiddenDim shape
      projection =
        linearVector params noise (networkRecurrentOffset shape layer)
          hiddenWidth (3 * hiddenWidth) input
      (candidates , (gates , highways)) =
        splitTriple hiddenWidth projection
      (nextStates , output) =
        minGruForwardUnits previous input candidates gates highways
  in (nextStates ,
      (output , MkMinGruLayerCache layer input previous projection))

minGruLayersForward :
  List ParamState -> NetworkShape -> List Int -> Nat ->
  List (List Int) -> List Int ->
  List (List Int) × (List MinGruLayerCache × List Int)
minGruLayersForward _ _ _ _ [] input = [] , ([] , input)
minGruLayersForward params shape noise layer
  (previous ∷ previousStates) input =
  let (nextState , (output , cache)) =
        minGruLayerForward params shape noise layer previous input
      (nextStates , (caches , finalOutput)) =
        minGruLayersForward params shape noise (suc layer)
          previousStates output
  in (nextState ∷ nextStates , (cache ∷ caches , finalOutput))

{-# COMPILE AGDA2HS minGruLayerForward #-}
{-# COMPILE AGDA2HS minGruLayersForward #-}
minGruInitialStates : NetworkShape -> List (List Int)
minGruInitialStates shape =
  replicateNatRuntime (networkRecurrentLayers shape)
    (listZerosFixed (networkHiddenDim shape))

{-# COMPILE AGDA2HS minGruInitialStates #-}

minGruFrameForwardAfterLayers :
  List Int -> List Int -> EncoderCache ->
  List (List Int) × (List MinGruLayerCache × List Int) ->
  List (List Int) × (MinGruFrameCache × List Int)
minGruFrameForwardAfterLayers observation noise encoderCache
  (nextStates , (layerCaches , output)) =
  (nextStates ,
   (MkMinGruFrameCache (MkMinGruFrame observation noise)
     encoderCache layerCaches , output))

{-# COMPILE AGDA2HS minGruFrameForwardAfterLayers #-}

minGruFrameForwardAfterEncoder :
  List ParamState -> NetworkShape -> List (List Int) ->
  List Int -> List Int -> (List Int × EncoderCache) ->
  List (List Int) × (MinGruFrameCache × List Int)
minGruFrameForwardAfterEncoder params shape previousStates observation noise
  (encoded , encoderCache) =
  minGruFrameForwardAfterLayers observation noise encoderCache
    (minGruLayersForward params shape noise zero previousStates encoded)

{-# COMPILE AGDA2HS minGruFrameForwardAfterEncoder #-}

minGruFrameForward :
  List ParamState -> NetworkShape -> List (List Int) -> MinGruFrame ->
  List (List Int) × (MinGruFrameCache × List Int)
minGruFrameForward params shape previousStates
  (MkMinGruFrame observation noise) =
  minGruFrameForwardAfterEncoder params shape previousStates observation noise
    (encoderForward params shape noise observation)

{-# COMPILE AGDA2HS minGruFrameForward #-}


prependMinGruCache :
  MinGruFrameCache ->
  List (List Int) × (List MinGruFrameCache × List Int) ->
  List (List Int) × (List MinGruFrameCache × List Int)
prependMinGruCache cache (states , (caches , output)) =
  states , (cache ∷ caches , output)

{-# COMPILE AGDA2HS prependMinGruCache #-}

minGruSequenceFromAfter :
  List ParamState -> NetworkShape -> List MinGruFrame ->
  List (List Int) × (MinGruFrameCache × List Int) ->
  List (List Int) × (List MinGruFrameCache × List Int)
minGruSequenceFromAfter params shape []
  (nextStates , (cache , output)) =
  nextStates , (cache ∷ [] , output)
minGruSequenceFromAfter params shape (frame ∷ frames)
  (nextStates , (cache , _)) =
  prependMinGruCache cache
    (minGruSequenceFromAfter params shape frames
      (minGruFrameForward params shape nextStates frame))

{-# COMPILE AGDA2HS minGruSequenceFromAfter #-}

minGruSequenceFrom :
  List ParamState -> NetworkShape -> List (List Int) ->
  List MinGruFrame ->
  List (List Int) × (List MinGruFrameCache × List Int)
minGruSequenceFrom _ _ states [] = states , ([] , [])
minGruSequenceFrom params shape states (frame ∷ frames) =
  minGruSequenceFromAfter params shape frames
    (minGruFrameForward params shape states frame)

{-# COMPILE AGDA2HS minGruSequenceFrom #-}
splitLastMinGruFrame :
  List MinGruFrame -> List MinGruFrame × MinGruFrame
splitLastMinGruFrame [] = [] , MkMinGruFrame [] []
splitLastMinGruFrame (frame ∷ []) = [] , frame
splitLastMinGruFrame (frame ∷ frames) =
  case splitLastMinGruFrame frames of λ where
    (prefix , lastFrame) → (frame ∷ prefix , lastFrame)

-- List reversal uses Haskell.Prelude.reverse.

minGruDecodeActionsRange :
  List ParamState → NetworkShape → List Int → List Int → Nat →
  ∀ {@0 count : Nat} → NatRangeStream count → List Int
minGruDecodeActionsRange params shape noise output action NatRangeDone = []
minGruDecodeActionsRange params shape noise output action
  (NatRangeYield remaining) =
  linearRow params noise (networkDecoderOffset shape)
    (networkHiddenDim shape) action output ∷
  minGruDecodeActionsRange params shape noise output
    (suc action) (remaining .force)

minGruDecodeActions :
  List ParamState → NetworkShape → List Int → List Int →
  Nat → Nat → List Int
minGruDecodeActions params shape noise output action count =
  minGruDecodeActionsRange params shape noise output action
    (rangeStreamFromList (rangeList count))

minGruSequenceQValues :
  List ParamState -> NetworkShape -> List MinGruFrame ->
  Nat -> Nat -> List Int
minGruSequenceQValues params shape frames firstAction actionCount =
  case minGruSequenceFrom params shape (minGruInitialStates shape) frames of λ where
    (_ , (_ , output)) →
      case splitLastMinGruFrame frames of λ where
        (_ , MkMinGruFrame _ noise) →
          minGruDecodeActions params shape noise output firstAction actionCount

minGruSequenceActorScores :
  List ParamState -> NetworkShape -> List MinGruFrame -> List Int
minGruSequenceActorScores params shape frames =
  minGruSequenceQValues params shape frames zero (networkActionCount shape)

minGruSequenceActionValues :
  List ParamState -> NetworkShape -> List MinGruFrame -> List Int
minGruSequenceActionValues params shape frames =
  minGruSequenceQValues params shape frames
    (networkActionCount shape) (networkActionCount shape)

minGruSequenceQValue :
  List ParamState -> NetworkShape -> List MinGruFrame -> Nat -> Int
minGruSequenceQValue params shape frames action =
  listAtFixed action fixedZero (minGruSequenceActorScores params shape frames)

minGruCellBackwardUnit :
  Int -> Int -> Int -> Int -> Int -> Int -> Int ->
  Int × (Int × (Int × (Int × Int)))
minGruCellBackwardUnit previous input candidatePre gatePre highwayPre
  stateGradient outputGradient =
  split2 dupInt candidatePre (λ candidateValueInput candidateSlopeInput →
  split2 dupInt gatePre (λ gateValueInput gateSlopeInput →
  split2 dupInt highwayPre (λ highwayValueInput highwaySlopeInput →
  split2 dupInt previous (λ previousForState previousForGate →
  split2 dupInt previousForState (λ previousForStateAdd previousForStateSub →
  split2 dupInt candidateValueInput (λ candidateForState candidateForGate →
  split2 dupInt (pufferCandidateSlope candidateSlopeInput)
    (λ candidateSlope _ →
  split2 dupInt (sigmoidAff gateValueInput)
    (λ gateForState gateRest →
  split2 dupInt gateRest (λ gateForPrevious gateForCandidate →
  split2 dupInt (sigmoidSlopeAff gateSlopeInput)
    (λ gateSlope _ →
  split2 dupInt (sigmoidAff highwayValueInput)
    (λ highwayForState highwayForInput →
  split2 dupInt (sigmoidSlopeAff highwaySlopeInput)
    (λ highwaySlope _ →
  split2 dupInt outputGradient (λ outputForState outputRest →
  split2 dupInt outputRest (λ outputForInput outputForHighway →
    let candidate = pufferCandidateAff candidateForState
        nextState =
          previousForStateAdd + (fixedMul gateForState
              (candidate - previousForStateSub))
        totalStateGradient =
          stateGradient + (fixedMul outputForState highwayForState)
        inputGradient =
          fixedMul outputForInput
            (fixedOne - highwayForInput)
        highwayGradient =
          fixedMul outputForHighway
            (fixedMul (nextState - input) highwaySlope)
    in split2 dupInt totalStateGradient
         (λ totalForCandidate totalRest →
           split2 dupInt totalRest
             (λ totalForGate totalForPrevious →
               ( fixedMul totalForPrevious
                   (fixedOne - gateForPrevious)
               , ( inputGradient
                 , ( fixedMul totalForCandidate
                       (fixedMul gateForCandidate candidateSlope)
                   , ( fixedMul totalForGate
                         (fixedMul
                           (candidateForGate - previousForGate)
                           gateSlope)
                     , highwayGradient )
                   )
                 )
               ))
  )))))))))))))))

minGruCellBackwardUnits :
  List Int -> List Int -> List Int -> List Int -> List Int ->
  List Int -> List Int ->
  List Int × (List Int × (List Int × (List Int × List Int)))
minGruCellBackwardUnits [] _ _ _ _ [] [] =
  [] , ([] , ([] , ([] , [])))
minGruCellBackwardUnits
  (previous ∷ previousStates) (input ∷ inputs)
  (candidatePre ∷ candidatePres) (gatePre ∷ gatePres)
  (highwayPre ∷ highwayPres)
  (stateGradient ∷ stateGradients)
  (outputGradient ∷ outputGradients) =
  let (previousGradient ,
       (inputGradient ,
        (candidateGradient , (gateGradient , highwayGradient)))) =
        minGruCellBackwardUnit previous input candidatePre gatePre highwayPre
          stateGradient outputGradient
      (previousGradients ,
       (inputGradients ,
        (candidateGradients , (gateGradients , highwayGradients)))) =
        minGruCellBackwardUnits previousStates inputs candidatePres gatePres
          highwayPres stateGradients outputGradients
  in ( previousGradient ∷ previousGradients
     , ( inputGradient ∷ inputGradients
       , ( candidateGradient ∷ candidateGradients
         , ( gateGradient ∷ gateGradients
           , highwayGradient ∷ highwayGradients )
         )
       )
     )

minGruCellBackwardUnits _ _ _ _ _ _ _ =
  [] , ([] , ([] , ([] , [])))

minGruLayerBackward :
  List ParamState -> NetworkShape -> List Int -> MinGruLayerCache ->
  List Int -> List Int -> List Int ->
  List Int × (List Int × List Int)
minGruLayerBackward params shape noise
  (MkMinGruLayerCache layer input previous projection)
  stateGradient outputGradient parameterGradient =
  let (candidates , (gates , highways)) =
        splitTriple (networkHiddenDim shape) projection
      (previousGradient ,
       (inputGradient ,
        (candidateGradient , (gateGradient , highwayGradient)))) =
        minGruCellBackwardUnits previous input candidates gates highways
          stateGradient outputGradient
      projectionGradient =
        _++_ candidateGradient
          (_++_ gateGradient highwayGradient)
      (combinedInputGradient , nextParameterGradient) =
        linearBackward params noise
          (networkRecurrentOffset shape layer)
          (networkHiddenDim shape) zero input projectionGradient
          inputGradient parameterGradient
  in (previousGradient ,
      (combinedInputGradient , nextParameterGradient))

minGruBackwardLayersAfterRecursive :
  List Int -> List (List Int) × (List Int × List Int) ->
  List (List Int) × (List Int × List Int)
minGruBackwardLayersAfterRecursive previousStateGradient
  (previousStateGradients , (encoderGradient , finalParameterGradient)) =
  (previousStateGradient ∷ previousStateGradients ,
    (encoderGradient , finalParameterGradient))

minGruBackwardLayersFrom :
  List ParamState -> NetworkShape -> List Int ->
  List MinGruLayerCache -> List (List Int) -> List Int -> List Int ->
  List (List Int) × (List Int × List Int)
minGruBackwardLayersFrom _ _ _ [] [] outputGradient parameterGradient =
  [] , (outputGradient , parameterGradient)
minGruBackwardLayersFrom params shape noise
  (cache ∷ caches) (stateGradient ∷ stateGradients)
  outputGradient parameterGradient =
  let (previousStateGradient , (inputGradient , nextParameterGradient)) =
        minGruLayerBackward params shape noise cache stateGradient
          outputGradient parameterGradient
      recursiveResult =
        minGruBackwardLayersFrom params shape noise caches stateGradients
          inputGradient nextParameterGradient
  in minGruBackwardLayersAfterRecursive previousStateGradient recursiveResult

minGruBackwardLayersFrom _ _ _ _ _ outputGradient parameterGradient =
  [] , (outputGradient , parameterGradient)

minGruBackwardLayers :
  List ParamState -> NetworkShape -> List Int ->
  List MinGruLayerCache -> List (List Int) -> List Int -> List Int ->
  List (List Int) × (List Int × List Int)
minGruBackwardLayers params shape noise layerCaches stateGradients
  outputGradient parameterGradient =
  case minGruBackwardLayersFrom params shape noise
      (Haskell.Prelude.reverse layerCaches)
      (Haskell.Prelude.reverse stateGradients)
      outputGradient parameterGradient of λ where
    (reversedPreviousStateGradients ,
     (encoderGradient , finalParameterGradient)) →
      (Haskell.Prelude.reverse reversedPreviousStateGradients ,
       (encoderGradient , finalParameterGradient))

minGruFrameBackwardAfterLayers :
  List ParamState -> NetworkShape -> List Int -> EncoderCache ->
  List (List Int) × (List Int × List Int) -> List (List Int) × List Int
minGruFrameBackwardAfterLayers params shape noise encoderCache
  (previousStateGradients , (encoderGradient , nextParameterGradient)) =
  previousStateGradients ,
    encoderBackward params shape noise encoderCache encoderGradient
      nextParameterGradient

minGruFrameBackwardAfterFrame :
  List ParamState -> NetworkShape -> MinGruFrame -> EncoderCache ->
  List MinGruLayerCache -> List (List Int) -> List Int -> List Int ->
  List (List Int) × List Int
minGruFrameBackwardAfterFrame params shape (MkMinGruFrame _ noise)
  encoderCache layerCaches stateGradients outputGradient parameterGradient =
  minGruFrameBackwardAfterLayers params shape noise encoderCache
    (minGruBackwardLayers params shape noise layerCaches stateGradients
      outputGradient parameterGradient)

minGruFrameBackward :
  List ParamState -> NetworkShape -> MinGruFrameCache ->
  List (List Int) -> List Int -> List Int ->
  List (List Int) × List Int
minGruFrameBackward params shape
  (MkMinGruFrameCache frame encoderCache layerCaches)
  stateGradients outputGradient parameterGradient =
  minGruFrameBackwardAfterFrame params shape frame encoderCache
    layerCaches stateGradients outputGradient parameterGradient

minGruBackwardFramesFrom :
  List ParamState -> NetworkShape -> List MinGruFrameCache ->
  List (List Int) -> List Int -> List Int ->
  List (List Int) × List Int
minGruBackwardFramesFrom _ _ [] stateGradients _ parameterGradient =
  stateGradients , parameterGradient
minGruBackwardFramesFrom params shape (cache ∷ caches)
  stateGradients outputGradient parameterGradient =
  case minGruFrameBackward params shape cache stateGradients outputGradient
      parameterGradient of λ where
    (previousStateGradients , nextParameterGradient) →
      minGruBackwardFramesFrom params shape caches previousStateGradients
        (listZerosFixed (networkHiddenDim shape)) nextParameterGradient

minGruBackwardFrames :
  List ParamState -> NetworkShape -> List MinGruFrameCache ->
  List Int -> List Int -> List Int
minGruBackwardFrames params shape frameCaches outputGradient parameterGradient =
  snd
    (minGruBackwardFramesFrom params shape
      (Haskell.Prelude.reverse frameCaches)
      (minGruInitialStates shape) outputGradient parameterGradient)

minGruSequenceCotangentsAfterDecoder :
  List ParamState -> NetworkShape -> List MinGruFrameCache ->
  List Int × List Int -> List Int
minGruSequenceCotangentsAfterDecoder params shape frameCaches
  (outputGradient , decoderParameterGradient) =
  minGruBackwardFrames params shape frameCaches outputGradient
    decoderParameterGradient

minGruSequenceCotangentsAfterLastFrame :
  List ParamState -> NetworkShape -> List MinGruFrameCache -> List Int ->
  List Int -> List MinGruFrame × MinGruFrame -> List Int
minGruSequenceCotangentsAfterLastFrame params shape frameCaches output
  outputGradient (_ , MkMinGruFrame _ noise) =
  minGruSequenceCotangentsAfterDecoder params shape frameCaches
    (linearBackward params noise (networkDecoderOffset shape)
      (networkHiddenDim shape) zero output outputGradient
      (listZerosFixed (networkHiddenDim shape))
      (listZerosFixed (lengthNat params)))

minGruSequenceCotangentsAfterForward :
  List ParamState -> NetworkShape -> List MinGruFrame -> List Int ->
  List (List Int) × (List MinGruFrameCache × List Int) -> List Int
minGruSequenceCotangentsAfterForward params shape frames outputGradient
  (_ , (frameCaches , output)) =
  minGruSequenceCotangentsAfterLastFrame params shape frameCaches output
    outputGradient (splitLastMinGruFrame frames)

minGruSequenceCotangents :
  List ParamState -> NetworkShape -> List MinGruFrame -> List Int -> List Int
minGruSequenceCotangents params shape frames outputGradient =
  minGruSequenceCotangentsAfterForward params shape frames outputGradient
    (minGruSequenceFrom params shape (minGruInitialStates shape) frames)

{-# COMPILE AGDA2HS splitLastMinGruFrame #-}
{-# COMPILE AGDA2HS minGruDecodeActionsRange #-}
{-# COMPILE AGDA2HS minGruDecodeActions #-}
{-# COMPILE AGDA2HS minGruSequenceQValue #-}
{-# COMPILE AGDA2HS minGruSequenceQValues #-}
{-# COMPILE AGDA2HS minGruSequenceActorScores #-}
{-# COMPILE AGDA2HS minGruSequenceActionValues #-}
{-# COMPILE AGDA2HS minGruCellBackwardUnit #-}
{-# COMPILE AGDA2HS minGruCellBackwardUnits #-}
{-# COMPILE AGDA2HS minGruLayerBackward #-}
{-# COMPILE AGDA2HS minGruBackwardLayersAfterRecursive #-}
{-# COMPILE AGDA2HS minGruBackwardLayersFrom #-}
{-# COMPILE AGDA2HS minGruBackwardLayers #-}
{-# COMPILE AGDA2HS minGruFrameBackwardAfterLayers #-}
{-# COMPILE AGDA2HS minGruFrameBackwardAfterFrame #-}
{-# COMPILE AGDA2HS minGruFrameBackward #-}
{-# COMPILE AGDA2HS minGruBackwardFramesFrom #-}
{-# COMPILE AGDA2HS minGruBackwardFrames #-}
{-# COMPILE AGDA2HS minGruSequenceCotangentsAfterDecoder #-}
{-# COMPILE AGDA2HS minGruSequenceCotangentsAfterLastFrame #-}
{-# COMPILE AGDA2HS minGruSequenceCotangentsAfterForward #-}
{-# COMPILE AGDA2HS minGruSequenceCotangents #-}

data PolicyAction : Set where
  MkPolicyAction : Nat -> Int -> Int -> PolicyAction

{-# COMPILE AGDA2HS PolicyAction #-}

withPolicyAction :
  ∀ {a : Set} -> PolicyAction -> (Nat -> Int -> Int -> a) -> a
withPolicyAction (MkPolicyAction action score probability) k =
  k action score probability

{-# COMPILE AGDA2HS withPolicyAction #-}

scalePolicyProbabilities : Int -> List Int -> List Int
scalePolicyProbabilities total ps = map (λ p → fixedDiv p total) ps

addPolicyResidual : Int -> List Int -> List Int
addPolicyResidual _ [] = []
addPolicyResidual residual (p ∷ ps) =
  if p > fixedZero then p + residual ∷ ps
  else p ∷ addPolicyResidual residual ps

{-# COMPILE AGDA2HS scalePolicyProbabilities #-}
{-# COMPILE AGDA2HS addPolicyResidual #-}

normalizePolicyProbs : List Int -> List Int
normalizePolicyProbs [] = []
normalizePolicyProbs (first ∷ rest) =
  let raw = first ∷ rest
      total = first + (listSumFixed rest)
  in if total <= fixedZero
     then fixedOne ∷ listZerosFixed (lengthNat rest)
     else
       let scaled = scalePolicyProbabilities total raw
           residual = fixedOne - (listSumFixed scaled)
       in addPolicyResidual residual scaled

{-# COMPILE AGDA2HS normalizePolicyProbs #-}



insertDescFixed : Int -> List Int -> List Int
insertDescFixed value [] = value ∷ []
insertDescFixed value (first ∷ rest) =
  if value > first
  then value ∷ first ∷ rest
  else first ∷ insertDescFixed value rest

sortDescFixed : List Int -> List Int
sortDescFixed [] = []
sortDescFixed (value ∷ values) =
  insertDescFixed value (sortDescFixed values)

sparseThresholdDesc : Int -> Nat -> List Int -> Int
sparseThresholdDesc total support [] =
  if 1 <= support
  then fixedDiv (total - fixedOne) (natToFixed support)
  else fixedZero
sparseThresholdDesc total support (value ∷ values) =
  let candidate =
        fixedDiv ((total + value) - fixedOne)
          (natToFixed (suc support))
  in if value > candidate
     then sparseThresholdDesc (total + value) (suc support) values
     else if 1 <= support
          then fixedDiv (total - fixedOne) (natToFixed support)
          else fixedZero

sparseRawProbs : Int -> List Int -> List Int
sparseRawProbs threshold values =
  map (λ value → max fixedZero (value - threshold)) values

sparsemaxProbsAff : List Int -> List Int
sparsemaxProbsAff [] = []
sparsemaxProbsAff scores =
  let threshold = sparseThresholdDesc fixedZero 0 (sortDescFixed scores)
  in normalizePolicyProbs (sparseRawProbs threshold scores)

{-# COMPILE AGDA2HS insertDescFixed #-}
{-# COMPILE AGDA2HS sortDescFixed #-}
{-# COMPILE AGDA2HS sparseThresholdDesc #-}
{-# COMPILE AGDA2HS sparseRawProbs #-}
{-# COMPILE AGDA2HS sparsemaxProbsAff #-}

-- Barto actor policy: sparsemax over preferences divided by temperature.
scalePolicyScores : Int -> List Int -> List Int
scalePolicyScores temperature scores =
  map (λ score → fixedDiv score temperature) scores

{-# COMPILE AGDA2HS scalePolicyScores #-}

sparsemaxPolicyAff : Int -> List Int -> List Int
sparsemaxPolicyAff _ [] = []
sparsemaxPolicyAff temperature scores =
  if temperature <= fixedZero
  then sparsemaxProbsAff scores
  else sparsemaxProbsAff (scalePolicyScores temperature scores)

{-# COMPILE AGDA2HS sparsemaxPolicyAff #-}

samplePolicyGo :
  List Int -> List Int -> Nat -> Int -> Int ->
  Int -> Int -> PolicyAction
samplePolicyGo [] [] action _ _ lastScore lastProb =
  MkPolicyAction action lastScore lastProb
samplePolicyGo (score ∷ scores) (prob ∷ probs)
  action uniform cumulative lastScore lastProb =
  let nextCumulative = cumulative + prob
  in if uniform < nextCumulative
     then MkPolicyAction action score prob
     else samplePolicyGo scores probs (action + 1)
            uniform nextCumulative score prob
samplePolicyGo _ _ action _ _ lastScore lastProb =
  MkPolicyAction action lastScore lastProb

{-# COMPILE AGDA2HS samplePolicyGo #-}

samplePolicyAff : Int -> List Int -> List Int -> PolicyAction
samplePolicyAff uniform scores probabilities =
  samplePolicyGo scores probabilities 0 uniform
    fixedZero fixedZero fixedZero

{-# COMPILE AGDA2HS samplePolicyAff #-}

probabilitySquares : List Int -> Int
probabilitySquares [] = fixedZero
probabilitySquares (probability ∷ probabilities) =
  (fixedMul probability probability) + (probabilitySquares probabilities)

{-# COMPILE AGDA2HS probabilitySquares #-}

-- Tsallis-2 regularized state value:
--   V_α(s) = max_p <p,Q(s,.)> + α (1 - ||p||²)
--   p*     = sparsemax(Q(s,.) / (2 α)).
-- α = 1/20 is rounded onto the Q28.36 grid by truncating division; 2α is
-- then defined as exactly 2 · α in raw units, so the value regularizer and
-- the sparsemax score scale stay integer-consistent (0.05 and 0.1 are not
-- dyadic and are never exactly representable in Q28.36).
tsallis2Alpha : Int
tsallis2Alpha = fixedRatio 1 20

tsallis2DoubleAlpha : Int
tsallis2DoubleAlpha = tsallis2Alpha + tsallis2Alpha

tsallis2SoftProbabilities : List Int -> List Int
tsallis2SoftProbabilities [] = []
tsallis2SoftProbabilities actionValues =
  sparsemaxProbsAff
    (scaleTsallis2Scores tsallis2DoubleAlpha actionValues)
  where
    scaleTsallis2Scores : Int -> List Int -> List Int
    scaleTsallis2Scores _ [] = []
    scaleTsallis2Scores denominator (value ∷ values) =
      fixedDiv value denominator ∷ scaleTsallis2Scores denominator values

tsallis2Entropy : List Int -> Int
tsallis2Entropy probabilities =
  fixedOne - (probabilitySquares probabilities)

tsallis2ExpectedValue : List Int -> List Int -> Int
tsallis2ExpectedValue [] _ = fixedZero
tsallis2ExpectedValue _ [] = fixedZero
tsallis2ExpectedValue (probability ∷ probabilities)
  (actionValue ∷ actionValues) =
  (fixedMul probability actionValue) + (tsallis2ExpectedValue probabilities actionValues)

tsallis2SoftValue : List Int -> Int
tsallis2SoftValue actionValues =
  let probabilities = tsallis2SoftProbabilities actionValues
  in (tsallis2ExpectedValue probabilities actionValues) + (fixedMul tsallis2Alpha (tsallis2Entropy probabilities))

-- Envelope theorem: the Q-gradient of the optimized soft value is p*.
tsallis2SoftCotangent : List Int -> List Int
tsallis2SoftCotangent = tsallis2SoftProbabilities

{-# COMPILE AGDA2HS tsallis2Alpha #-}
{-# COMPILE AGDA2HS tsallis2DoubleAlpha #-}
{-# COMPILE AGDA2HS tsallis2SoftProbabilities #-}
{-# COMPILE AGDA2HS tsallis2Entropy #-}
{-# COMPILE AGDA2HS tsallis2ExpectedValue #-}
{-# COMPILE AGDA2HS tsallis2SoftValue #-}
{-# COMPILE AGDA2HS tsallis2SoftCotangent #-}

-- Barto score-function actor gradient for the sparsemax policy.
-- Piecewise derivative of log(sparsemax(z / temperature)).
-- On support S, p_i = z_i / temperature - threshold and
-- d log p_a / dz_j = (1[a=j] - 1/|S|) / (temperature * p_a)
-- for j in S, with zero derivative outside S.
positiveSupportCount : List Int -> Nat
positiveSupportCount [] = zero
positiveSupportCount (probability ∷ probabilities) =
  if probability > fixedZero
  then suc (positiveSupportCount probabilities)
  else positiveSupportCount probabilities

{-# COMPILE AGDA2HS positiveSupportCount #-}
-- trunc(centered * 2^72 / (temperature * selectedProbability)), saturated
-- to the Int range, over native Word wide arithmetic (no Integer).
sparsemaxLogGradientCoordinate :
  Int -> Nat -> Nat -> Int -> Nat -> Int -> Int
sparsemaxLogGradientCoordinate temperature support selected
  selectedProbability index probability =
  if temperature <= fixedZero ||
     selectedProbability <= fixedZero ||
     probability <= fixedZero ||
     (1 <= support) == False
  then fixedZero
  else if saturated
       then (if centered < 0 then fixedMinInt else fixedMaxInt)
       else word64BitsToInt
              (if centered < 0 then word64Zero - quotient else quotient)
  where
    reciprocalSupport : Int
    reciprocalSupport = fixedDiv fixedOne (natToFixed support)
    centered : Int
    centered = (if selected == index then fixedOne else fixedZero) - reciprocalSupport
    centeredMagnitude : Word
    centeredMagnitude = wordMagnitude centered
    wideDenominator : Word × Word
    wideDenominator = wordMulWide (wordMagnitude temperature)
                             (wordMagnitude selectedProbability)
    denominatorHigh : Word
    denominatorHigh = Haskell.Prelude.fst wideDenominator
    denominatorLow : Word
    denominatorLow = Haskell.Prelude.snd wideDenominator
    -- |centered * 2^72| / 2^63 = |centered| * 2^9 reaches the denominator.
    saturated : Bool
    saturated = denominatorHigh == word64Zero
             && not (shiftLWord64 centeredMagnitude 9 < denominatorLow)
    -- |centered * 2^72| = |centered| * 2^8 * 2^64.
    quotient : Word
    quotient =
      if denominatorHigh == word64Zero
      then wordDiv128By64 (shiftLWord64 centeredMagnitude 8) word64Zero
                          denominatorLow
      else wordDiv128By128 (shiftLWord64 centeredMagnitude 8) word64Zero
                           denominatorHigh denominatorLow

{-# COMPILE AGDA2HS sparsemaxLogGradientCoordinate #-}

sparsemaxLogGradientFrom :
  Int -> Nat -> Nat -> Int -> Nat -> List Int -> List Int
sparsemaxLogGradientFrom _ _ _ _ _ [] = []
sparsemaxLogGradientFrom temperature support selected selectedProbability index
  (probability ∷ probabilities) =
  sparsemaxLogGradientCoordinate temperature support selected
    selectedProbability index probability ∷
  sparsemaxLogGradientFrom temperature support selected selectedProbability
    (suc index) probabilities

{-# COMPILE AGDA2HS sparsemaxLogGradientFrom #-}

policyLogGradient : Int -> Nat -> Nat -> List Int -> List Int
policyLogGradient temperature selected criticActionCount probabilities =
  let support = positiveSupportCount probabilities
      selectedProbability = listAtFixed selected fixedZero probabilities
      actorGradient =
        sparsemaxLogGradientFrom temperature support selected
          selectedProbability zero probabilities
  in _++_ actorGradient (listZerosFixed criticActionCount)

{-# COMPILE AGDA2HS policyLogGradient #-}

initialParamStates : List Bool -> List Int -> List ParamState
initialParamStates [] [] = []
initialParamStates (perturbable ∷ perturbables) (weight ∷ weights) =
  MkParam weight fixedZero fixedZero perturbable ∷
  initialParamStates perturbables weights
initialParamStates _ _ = []




{-# COMPILE AGDA2HS initialParamStates #-}

-- SparseInit needs only the native Euclidean quotient/remainder pair.
divMod20 : Nat -> Nat × Nat
divMod20 n = divMod n 20

{-# COMPILE AGDA2HS divMod20 #-}

data SparseMask : Set where
  SparseMaskNil : SparseMask
  SparseMaskDrop : SparseMask -> SparseMask
  SparseMaskKeep : SparseMask -> SparseMask

{-# COMPILE AGDA2HS SparseMask #-}

sparseMaskBits : SparseMask -> List Bool
sparseMaskBits SparseMaskNil = []
sparseMaskBits (SparseMaskDrop mask) = False ∷ sparseMaskBits mask
sparseMaskBits (SparseMaskKeep mask) = True ∷ sparseMaskBits mask

{-# COMPILE AGDA2HS sparseMaskBits #-}

sparseMaskSlots : SparseMask -> Nat
sparseMaskSlots SparseMaskNil = zero
sparseMaskSlots (SparseMaskDrop mask) = suc (sparseMaskSlots mask)
sparseMaskSlots (SparseMaskKeep mask) = suc (sparseMaskSlots mask)

{-# COMPILE AGDA2HS sparseMaskSlots #-}

sparseMaskRetained : SparseMask -> Nat
sparseMaskRetained SparseMaskNil = zero
sparseMaskRetained (SparseMaskDrop mask) = sparseMaskRetained mask
sparseMaskRetained (SparseMaskKeep mask) = suc (sparseMaskRetained mask)

{-# COMPILE AGDA2HS sparseMaskRetained #-}

@0 sparseMaskBitCount : List Bool -> Nat
sparseMaskBitCount [] = zero
sparseMaskBitCount (False ∷ bits) = sparseMaskBitCount bits
sparseMaskBitCount (True ∷ bits) = suc (sparseMaskBitCount bits)

@0 sparseMaskLength :
  (mask : SparseMask) ->
  lengthNat (sparseMaskBits mask) ≡ sparseMaskSlots mask
sparseMaskLength SparseMaskNil = refl
sparseMaskLength (SparseMaskDrop mask)
  rewrite sparseMaskLength mask = refl
sparseMaskLength (SparseMaskKeep mask)
  rewrite sparseMaskLength mask = refl

@0 sparseMaskCardinality :
  (mask : SparseMask) ->
  sparseMaskBitCount (sparseMaskBits mask) ≡ sparseMaskRetained mask
sparseMaskCardinality SparseMaskNil = refl
sparseMaskCardinality (SparseMaskDrop mask) = sparseMaskCardinality mask
sparseMaskCardinality (SparseMaskKeep mask)
  rewrite sparseMaskCardinality mask = refl

data SparseMaskResult : Set where
  SparseMaskReady : SparseMask -> SparseMaskResult
  SparseMaskUnavailable : SparseMaskResult

{-# COMPILE AGDA2HS SparseMaskResult #-}

sparseMaskDropResult : SparseMaskResult -> SparseMaskResult
sparseMaskDropResult (SparseMaskReady mask) =
  SparseMaskReady (SparseMaskDrop mask)
sparseMaskDropResult SparseMaskUnavailable = SparseMaskUnavailable

sparseMaskKeepResult : SparseMaskResult -> SparseMaskResult
sparseMaskKeepResult (SparseMaskReady mask) =
  SparseMaskReady (SparseMaskKeep mask)
sparseMaskKeepResult SparseMaskUnavailable = SparseMaskUnavailable

{-# COMPILE AGDA2HS sparseMaskDropResult #-}
{-# COMPILE AGDA2HS sparseMaskKeepResult #-}

intToFixed : Int -> Int
intToFixed value = value * fixedOne

{-# COMPILE AGDA2HS intToFixed #-}

sparseMaskKeepNextInt :
  Int -> Nat -> Nat -> Int -> Int -> Bool
sparseMaskKeepNextInt seed layer index slots selected =
  split2 dupInt seed (λ seedForCounter seedForKey →
    let randomUnit =
          philoxFirstUnit seedForCounter (seedForKey + 2654435769)
            layer zero zero index
        threshold =
          fixedDiv (intToFixed selected) (intToFixed slots)
    in randomUnit < threshold)

sparseMaskKeepNext : Int -> Nat -> Nat -> Nat -> Nat -> Bool
sparseMaskKeepNext seed layer index slots selected =
  sparseMaskKeepNextInt seed layer index
    (Haskell.Prelude.fromInteger (toInteger slots))
    (Haskell.Prelude.fromInteger (toInteger selected))

{-# COMPILE AGDA2HS sparseMaskKeepNextInt #-}
{-# COMPILE AGDA2HS sparseMaskKeepNext #-}


sparseMaskWrapResult : Bool -> SparseMaskResult -> SparseMaskResult
sparseMaskWrapResult True result = sparseMaskKeepResult result
sparseMaskWrapResult False result = sparseMaskDropResult result
{-# COMPILE AGDA2HS sparseMaskWrapResult #-}

sparseMaskBuildRange :
  Int → Nat → Nat →
  ∀ {@0 slotCount : Nat} → NatRangeStream slotCount →
  Nat → Int → Int → SparseMaskResult
sparseMaskBuildRange seed layer index NatRangeDone
  selectedRemaining _ _ =
  if selectedRemaining == zero
  then SparseMaskReady SparseMaskNil
  else SparseMaskUnavailable
sparseMaskBuildRange seed layer index
  (NatRangeYield slotsTail) selectedRemaining slotsCount selectedCount =
  if selectedRemaining == zero
  then sparseMaskDropResult
    (sparseMaskBuildRange seed layer (suc index) (slotsTail .force)
       zero (slotsCount - 1) selectedCount)
  else
    let slotsRest = slotsTail .force
    in if sparseMaskKeepNextInt seed layer index slotsCount selectedCount
       then sparseMaskWrapResult True
         (sparseMaskBuildRange seed layer (suc index) slotsRest
            selectedRemaining (slotsCount - 1) (selectedCount - 1))
       else sparseMaskWrapResult False
         (sparseMaskBuildRange seed layer (suc index) slotsRest
            (suc selectedRemaining) (slotsCount - 1) selectedCount)

sparseMaskBuild :
  Int → Nat → Nat → Nat → Nat → SparseMaskResult
sparseMaskBuild seed layer index slots selectedCount =
  sparseMaskBuildRange seed layer index
    (rangeStreamFromList (rangeList slots)) selectedCount
    (Haskell.Prelude.fromInteger (toInteger slots))
    (Haskell.Prelude.fromInteger (toInteger selectedCount))

{-# COMPILE AGDA2HS sparseMaskBuildRange #-}
{-# COMPILE AGDA2HS sparseMaskBuild #-}

networkMaskBudgetsFrom : List Nat -> List (Nat × Nat)
networkMaskBudgetsFrom [] = []
networkMaskBudgetsFrom (slots ∷ rest) =
  let floorRetained = fst (divMod20 slots)
      retained = max 1 floorRetained
  in (slots , retained) ∷ networkMaskBudgetsFrom rest

networkMaskBudgets : NetworkShape -> List (Nat × Nat)
networkMaskBudgets shape = networkMaskBudgetsFrom (networkMaskSlots shape)

networkBudgetRetainedCount : List (Nat × Nat) -> Nat
networkBudgetRetainedCount [] = zero
networkBudgetRetainedCount ((_ , retained) ∷ rest) =
  retained + networkBudgetRetainedCount rest

data SparseNetworkMask : Set where
  MkSparseNetworkMask : List SparseMask -> SparseNetworkMask

{-# COMPILE AGDA2HS SparseNetworkMask #-}

data SparseNetworkMaskResult : Set where
  SparseNetworkMaskReady : SparseNetworkMask -> SparseNetworkMaskResult
  SparseNetworkMaskUnavailable : SparseNetworkMaskResult

{-# COMPILE AGDA2HS SparseNetworkMaskResult #-}

sparseNetworkMaskContinue :
  SparseMaskResult -> SparseNetworkMaskResult -> SparseNetworkMaskResult
sparseNetworkMaskContinue (SparseMaskReady mask)
  (SparseNetworkMaskReady (MkSparseNetworkMask masks)) =
  SparseNetworkMaskReady (MkSparseNetworkMask (mask ∷ masks))
sparseNetworkMaskContinue _ _ = SparseNetworkMaskUnavailable

sparseNetworkMaskBuildFrom :
  Int -> Nat -> List (Nat × Nat) -> SparseNetworkMaskResult
sparseNetworkMaskBuildFrom _ _ [] =
  SparseNetworkMaskReady (MkSparseNetworkMask [])
sparseNetworkMaskBuildFrom seed layer ((slots , retained) ∷ groups) =
  sparseNetworkMaskContinue
    (sparseMaskBuild seed layer zero slots retained)
    (sparseNetworkMaskBuildFrom seed (suc layer) groups)

sparseNetworkMaskBuild : Int -> NetworkShape -> SparseNetworkMaskResult
sparseNetworkMaskBuild seed shape =
  sparseNetworkMaskBuildFrom seed zero (networkMaskBudgets shape)

sparseNetworkMaskBits : SparseNetworkMask -> List Bool
sparseNetworkMaskBits (MkSparseNetworkMask []) = []
sparseNetworkMaskBits (MkSparseNetworkMask (mask ∷ masks)) =
  _++_ (sparseMaskBits mask)
    (sparseNetworkMaskBits (MkSparseNetworkMask masks))

sparseNetworkSlotsFrom : List SparseMask -> Nat
sparseNetworkSlotsFrom [] = zero
sparseNetworkSlotsFrom (mask ∷ masks) =
  sparseMaskSlots mask + sparseNetworkSlotsFrom masks

sparseNetworkSlots : SparseNetworkMask -> Nat
sparseNetworkSlots (MkSparseNetworkMask masks) =
  sparseNetworkSlotsFrom masks

sparseNetworkRetainedFrom : List SparseMask -> Nat
sparseNetworkRetainedFrom [] = zero
sparseNetworkRetainedFrom (mask ∷ masks) =
  sparseMaskRetained mask + sparseNetworkRetainedFrom masks

sparseNetworkRetainedCount : SparseNetworkMask -> Nat
sparseNetworkRetainedCount (MkSparseNetworkMask masks) =
  sparseNetworkRetainedFrom masks

sparseNetworkWeightBits : SparseNetworkMask -> List Bool
sparseNetworkWeightBits = sparseNetworkMaskBits

sparseNetworkParameterBits : SparseNetworkMask -> List Bool
sparseNetworkParameterBits = sparseNetworkMaskBits

{-# COMPILE AGDA2HS networkMaskBudgetsFrom #-}
{-# COMPILE AGDA2HS networkMaskBudgets #-}
{-# COMPILE AGDA2HS networkBudgetRetainedCount #-}
{-# COMPILE AGDA2HS sparseNetworkMaskContinue #-}
{-# COMPILE AGDA2HS sparseNetworkMaskBuildFrom #-}
{-# COMPILE AGDA2HS sparseNetworkMaskBuild #-}
{-# COMPILE AGDA2HS sparseNetworkMaskBits #-}
{-# COMPILE AGDA2HS sparseNetworkSlotsFrom #-}
{-# COMPILE AGDA2HS sparseNetworkSlots #-}
{-# COMPILE AGDA2HS sparseNetworkRetainedFrom #-}
{-# COMPILE AGDA2HS sparseNetworkRetainedCount #-}
{-# COMPILE AGDA2HS sparseNetworkWeightBits #-}
{-# COMPILE AGDA2HS sparseNetworkParameterBits #-}

applySparseMask : List Bool -> List Int -> List Int
applySparseMask [] [] = []
applySparseMask (True ∷ masks) (weight ∷ weights) =
  weight ∷ applySparseMask masks weights
applySparseMask (False ∷ masks) (_ ∷ weights) =
  fixedZero ∷ applySparseMask masks weights
applySparseMask _ _ = []

{-# COMPILE AGDA2HS applySparseMask #-}

-- LeCun-uniform initialization is evaluated in native Int arithmetic.
uniformInitValue : Int -> Nat -> Nat -> Int
uniformInitValue seed index fanIn =
  split2 dupInt seed (λ seedForCounter seedForKey →
    split2 dupNat fanIn (λ fanInForTest fanInForScale →
      let centered =
            philoxFirstCentered seedForCounter
              (seedForKey + 2654435769) zero zero 701 index
          safeFanIn =
            if 1 <= fanInForTest then fanInForScale else 1
          scale =
            fixedSqrt (fixedDiv (fixedRatio 3 1) (natToFixed safeFanIn))
      in fixedMul centered scale))

matrixMeanValuesFromRange :
  ∀ {@0 count : Nat} →
  NatRangeStream count → AffPair Int (AffPair Nat Nat) → List Int
matrixMeanValuesFromRange NatRangeDone _ = []
matrixMeanValuesFromRange (NatRangeYield remaining)
  (MkAffPair seed (MkAffPair index fanIn)) =
  split2 dupInt seed (λ seedForValue seedForNext →
    split2 dupNat index (λ indexForValue indexForNext →
      split2 dupNat fanIn (λ fanInForValue fanInForNext →
        uniformInitValue seedForValue indexForValue fanInForValue ∷
        matrixMeanValuesFromRange (remaining .force)
          (MkAffPair seedForNext
            (MkAffPair (suc indexForNext) fanInForNext)))))

matrixMeanValuesFromIndices :
  Nat → AffPair Int (AffPair Nat Nat) → List Int
matrixMeanValuesFromIndices count state =
  matrixMeanValuesFromRange (rangeStreamFromList (rangeList count)) state

matrixMeanValuesFrom :
  Int → Nat → Nat → Nat → List Int
matrixMeanValuesFrom seed index fanIn count =
  matrixMeanValuesFromIndices count
    (MkAffPair seed (MkAffPair index fanIn))

{-# COMPILE AGDA2HS matrixMeanValuesFrom #-}

{-# COMPILE AGDA2HS matrixMeanValuesFromRange #-}
{-# COMPILE AGDA2HS matrixMeanValuesFromIndices #-}

networkMeanValuesFrom :
  Int -> Nat -> List Nat -> List Nat -> List Int
networkMeanValuesFrom _ _ [] [] = []
networkMeanValuesFrom seed index (slots ∷ slotGroups) (fanIn ∷ fanIns) =
  split2 dupInt seed (λ seedForMatrix seedForRest →
    split2 dupNat index (λ indexForMatrix indexForRest →
      split2 dupNat slots (λ slotsForMatrix slotsForRest →
        _++_
          (matrixMeanValuesFrom seedForMatrix indexForMatrix
            fanIn slotsForMatrix)
          (networkMeanValuesFrom seedForRest
            (indexForRest + slotsForRest) slotGroups fanIns))))
networkMeanValuesFrom _ _ _ _ = []

{-# COMPILE AGDA2HS networkMeanValuesFrom #-}

networkMeanValues : Int -> NetworkShape -> List Int
networkMeanValues seed shape =
  networkMeanValuesFrom seed zero
    (networkMatrixSlots shape) (networkMatrixFanIns shape)

{-# COMPILE AGDA2HS networkMeanValues #-}

data SparseInitResult : Set where
  SparseInitReady : Model -> SparseInitResult
  SparseInitInvalidShape : SparseInitResult
  SparseInitMaskUnavailable : Nat -> Nat -> SparseInitResult

{-# COMPILE AGDA2HS SparseInitResult #-}

finishSparseInit :
  NetworkShape -> Hyper -> Int -> (total retained : Nat) ->
  SparseNetworkMaskResult -> SparseInitResult
finishSparseInit _ _ _ total retained SparseNetworkMaskUnavailable =
  SparseInitMaskUnavailable total retained
finishSparseInit shape h seed total retained
  (SparseNetworkMaskReady mask) =
  if sparseNetworkSlots mask == total
  then
    (if sparseNetworkRetainedCount mask == retained
     then
       (let meanMask = sparseNetworkParameterBits mask
            perturbableMask =
              intersectMaskBits meanMask
                (networkParameterPerturbationMask shape)
            means = applySparseMask meanMask (networkMeanValues seed shape)
            params = initialParamStates perturbableMask means
        in SparseInitReady
             (MkModel shape params [] False 0))
     else SparseInitMaskUnavailable total retained)
  else SparseInitMaskUnavailable total retained

{-# COMPILE AGDA2HS finishSparseInit #-}

initModel : NetworkShape -> Hyper -> Int -> SparseInitResult
initModel shape h seed =
  if networkShapeValid shape
  then finishSparseInit shape h seed
         (networkWeightCount shape)
         (networkBudgetRetainedCount (networkMaskBudgets shape))
         (sparseNetworkMaskBuild seed shape)
  else SparseInitInvalidShape

{-# COMPILE AGDA2HS initModel #-}

{-# COMPILE AGDA2HS uniformInitValue #-}

bartoActorCriticDirection : Int -> List ParamState -> List Int
bartoActorCriticDirection _ [] = []
bartoActorCriticDirection delta (parameter ∷ parameters) =
  withParam parameter (λ _ actorTrace criticTrace _ →
    fixedMul delta (actorTrace + criticTrace) ∷
    bartoActorCriticDirection delta parameters)

{-# COMPILE AGDA2HS bartoActorCriticDirection #-}

clearActorCriticTraces : List ParamState -> List ParamState
clearActorCriticTraces [] = []
clearActorCriticTraces (parameter ∷ parameters) =
  withParam parameter (λ weight _ _ perturbable →
    MkParam weight fixedZero fixedZero perturbable ∷
      clearActorCriticTraces parameters)

{-# COMPILE AGDA2HS clearActorCriticTraces #-}

{-
  Policy action sampling retains its antithetic Philox uniform. This stream
  belongs to the policy, not to the deterministic optimizer.
-}
antitheticUnitFixed : Int -> Int
antitheticUnitFixed raw = (fixedOne - 16) - raw

{-# COMPILE AGDA2HS antitheticUnitFixed #-}

uniformForPolicy : Int -> Int -> Nat -> Nat -> Nat -> Int
uniformForPolicy key0 key1 episode stepIndex site =
  antitheticUnitFixed
    (philoxFirstUnit key0 key1 episode stepIndex (site + 99) 0)

{-# COMPILE AGDA2HS uniformForPolicy #-}

{-
  True-online Dutch traces for the incremental actor-critic step. The
  classic accumulating (Barto) trace e <- yl*e + g is corrected by the
  Dutch term -yl*(g . e)*g, computed from the global inner products
  g . e over the whole parameter vector. One affine pass packs each
  parameter with its two gradient components while accumulating the
  inner products; a second pass applies the global correction, so every
  gradient, trace and parameter is consumed exactly once. The parameter
  update keeps the decoupled-weight-decay direction: the value-side
  true-online correction a*(v_old(s) - v_new(s))*g is exact only for a
  linear critic, and the minGRU soft critic is nonlinear.
-}
dutchTraceBuild :
  Int -> Int -> List ParamState -> List Int -> List Int ->
  List (ParamState × (Int × Int)) × (Int × Int)
dutchTraceBuild actorGammaLambda criticGammaLambda [] _ _ =
  [] , (fixedZero , fixedZero)
dutchTraceBuild _ _ (_ ∷ _) [] _ =
  [] , (fixedZero , fixedZero)
dutchTraceBuild _ _ (_ ∷ _) (_ ∷ _) [] =
  [] , (fixedZero , fixedZero)
dutchTraceBuild actorGammaLambda criticGammaLambda
  (parameter ∷ parameters)
  (actorGrad ∷ actorGrads) (criticGrad ∷ criticGrads) =
  withParam parameter (λ weight actorTrace criticTrace perturbable →
    split2 dupInt actorTrace (λ actorTraceForTrace actorTraceForDot →
      split2 dupInt criticTrace (λ criticTraceForTrace criticTraceForDot →
        withPair
          (dutchTraceBuild actorGammaLambda criticGammaLambda
             parameters actorGrads criticGrads)
          (λ packed dots →
            withPair dots (λ actorDotRest criticDotRest →
              ( ( MkParam weight
                  ((fixedMul actorGammaLambda actorTraceForTrace) + actorGrad)
                  ((fixedMul criticGammaLambda criticTraceForTrace) + criticGrad)
                  perturbable
                , (actorGrad , criticGrad)
                ) ∷ packed
              , ( actorDotRest + (fixedMul actorGrad actorTraceForDot)
                , criticDotRest + (fixedMul criticGrad criticTraceForDot)
                ) ))))))

dutchTraceApply :
  Int -> Int -> Int -> Int ->
  List (ParamState × (Int × Int)) -> List ParamState
dutchTraceApply _ _ _ _ [] = []
dutchTraceApply actorGammaLambda criticGammaLambda actorDot criticDot
  ((parameter , (actorGrad , criticGrad)) ∷ packed) =
  withParam parameter (λ weight actorTrace criticTrace perturbable →
    MkParam weight
      (actorTrace - (fixedMul actorGammaLambda (fixedMul actorDot actorGrad)))
      (criticTrace - (fixedMul criticGammaLambda (fixedMul criticDot criticGrad)))
      perturbable
      ∷ dutchTraceApply actorGammaLambda criticGammaLambda
          actorDot criticDot packed)

{-# COMPILE AGDA2HS dutchTraceBuild #-}
{-# COMPILE AGDA2HS dutchTraceApply #-}

updateBartoActorCriticTransition :
  Hyper -> Int -> Int -> Int ->
  List Int -> List Int -> List ParamState -> List ParamState
updateBartoActorCriticTransition h reward currentSoftValue nextSoftValue
  actorGradient criticGradient parameters =
  withHyper h
    (λ gamma actorLambda criticLambda _ learningRate l2Decay →
      split2 dupInt gamma (λ gammaForDelta gammaForTrace →
        split2 dupInt gammaForTrace (λ gammaForActor gammaForCritic →
          let delta =
                (reward + (fixedMul gammaForDelta nextSoftValue)) - currentSoftValue
              actorGammaLambda = fixedMul gammaForActor actorLambda
              criticGammaLambda = fixedMul gammaForCritic criticLambda
          in split2 dupInt actorGammaLambda
               (λ actorGammaLambdaForBuild actorGammaLambdaForApply →
                 split2 dupInt criticGammaLambda
                   (λ criticGammaLambdaForBuild criticGammaLambdaForApply →
                     withPair
                       (dutchTraceBuild actorGammaLambdaForBuild
                          criticGammaLambdaForBuild
                          parameters actorGradient criticGradient)
                       (λ packed dots →
                         withPair dots (λ actorDot criticDot →
                           split2 dupParamStates
                             (dutchTraceApply actorGammaLambdaForApply
                                criticGammaLambdaForApply
                                actorDot criticDot packed)
                             (λ tracesForDirection tracesForUpdate →
                               sgdDecoupledWeightDecayStream learningRate l2Decay
                                 tracesForUpdate
                                 (bartoActorCriticDirection delta tracesForDirection)))))))))

{-# COMPILE AGDA2HS updateBartoActorCriticTransition #-}

stepModelTerminal :
  Hyper -> Model -> Int -> ModelStepResult
stepModelTerminal h
  (MkModel shape params history True previousAction) reward =
  let actionCount = networkActionCount shape
      actorScores = minGruSequenceActorScores params shape history
      actorProbabilities =
        sparsemaxPolicyAff (withHyper h (λ _ _ _ tau _ _ → tau)) actorScores
      criticActionValues = minGruSequenceActionValues params shape history
      currentSoftValue = tsallis2SoftValue criticActionValues
      actorGradient =
        minGruSequenceCotangents params shape history
          (policyLogGradient
            (withHyper h (λ _ _ _ tau _ _ → tau))
            previousAction actionCount actorProbabilities)
      criticGradient =
        minGruSequenceCotangents params shape history
          (_++_ (listZerosFixed actionCount)
            (tsallis2SoftCotangent criticActionValues))
      paramsUpdated =
        updateBartoActorCriticTransition h reward currentSoftValue fixedZero
          actorGradient criticGradient params
  in ModelStepReady
       (MkModel shape (clearActorCriticTraces paramsUpdated) [] False 0)
stepModelTerminal _
  (MkModel shape params _ False _) _ =
  ModelStepReady
    (MkModel shape (clearActorCriticTraces params) [] False 0)

{-# COMPILE AGDA2HS stepModelTerminal #-}

updatePendingActorCritic :
  Hyper -> Int -> NetworkShape -> List ParamState -> List MinGruFrame ->
  Nat -> Int -> List ParamState
updatePendingActorCritic h reward shape params history previousAction nextSoftValue =
  let actionCount = networkActionCount shape
      actorScores = minGruSequenceActorScores params shape history
      actorProbabilities =
        sparsemaxPolicyAff (withHyper h (λ _ _ _ tau _ _ → tau)) actorScores
      criticActionValues = minGruSequenceActionValues params shape history
      currentSoftValue = tsallis2SoftValue criticActionValues
      actorGradient =
        minGruSequenceCotangents params shape history
          (policyLogGradient
            (withHyper h (λ _ _ _ tau _ _ → tau))
            previousAction actionCount actorProbabilities)
      criticGradient =
        minGruSequenceCotangents params shape history
          (_++_ (listZerosFixed actionCount)
            (tsallis2SoftCotangent criticActionValues))
  in updateBartoActorCriticTransition h reward currentSoftValue nextSoftValue
       actorGradient criticGradient params

{-# COMPILE AGDA2HS updatePendingActorCritic #-}

stepModelNonterminalAfterHyper :
  Hyper -> Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  NetworkShape -> List ParamState -> List MinGruFrame ->
  Bool -> Nat -> ModelStepResult
stepModelNonterminalAfterHyper h key0 key1 episode stepIndex noiseSite
  observation reward shape params history hasPending previousAction =
  let perturbation =
        episodePerturbationForHistory key0 key1 episode noiseSite shape history
      frame = MkMinGruFrame observation perturbation
      historyNow = _++_ history (frame ∷ [])
      nextSoftValue =
        tsallis2SoftValue
          (minGruSequenceActionValues params shape historyNow)
      paramsNext =
        if hasPending
        then updatePendingActorCritic h reward shape params history
               previousAction nextSoftValue
        else params
      scores = minGruSequenceActorScores paramsNext shape historyNow
      probabilities =
        sparsemaxPolicyAff
          (withHyper h (λ _ _ _ tau _ _ → tau)) scores
      uniform = uniformForPolicy key0 key1 episode stepIndex noiseSite
      sampled = samplePolicyAff uniform scores probabilities
  in withPolicyAction sampled (λ action _ _ →
       ModelStepReady
         (MkModel shape paramsNext historyNow True action))

{-# COMPILE AGDA2HS stepModelNonterminalAfterHyper #-}

stepModelNonterminalAfterModel :
  Hyper -> Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  NetworkShape -> List ParamState -> List MinGruFrame ->
  Bool -> Nat -> ModelStepResult
stepModelNonterminalAfterModel h key0 key1 episode stepIndex noiseSite
  observation reward shape params history hasPending previousAction =
  stepModelNonterminalAfterHyper h key0 key1 episode stepIndex noiseSite
    observation reward shape params history hasPending previousAction

{-# COMPILE AGDA2HS stepModelNonterminalAfterModel #-}

stepModelNonterminal :
  Hyper -> Model -> Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int -> ModelStepResult
stepModelNonterminal h
  (MkModel shape params history hasPending previousAction)
  key0 key1 episode stepIndex noiseSite observation reward =
  let expected = networkObservationDim shape
      actual = lengthNat observation
  in if actual == expected then
       stepModelNonterminalAfterModel h key0 key1 episode stepIndex
         noiseSite observation reward shape params history
         hasPending previousAction
     else ModelStepObservationSizeMismatch expected actual

{-# COMPILE AGDA2HS stepModelNonterminal #-}



stepModelRaw :
  Hyper -> Model ->
  Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  Bool -> ModelStepResult
stepModelRaw h model key0 key1 episode stepIndex noiseSite
  observation reward True =
  stepModelTerminal h model reward
stepModelRaw h model key0 key1 episode stepIndex noiseSite
  observation reward False =
  stepModelNonterminal h model key0 key1 episode stepIndex noiseSite
    observation reward

{-# COMPILE AGDA2HS stepModelRaw #-}


stepModelConnected :
  Hyper ->
  Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  Bool -> Model -> ModelStepResult
stepModelConnected h key0 key1 episode stepIndex noiseSite
  observation reward terminal model =
  stepModelRaw h model key0 key1 episode stepIndex noiseSite
    observation reward terminal

stepModelConnectedCRN :
  Hyper ->
  Int -> Int -> Nat -> Nat -> Nat ->
  List Int -> Int ->
  Bool -> Model -> ModelStepResult
stepModelConnectedCRN = stepModelConnected

{-# COMPILE AGDA2HS stepModelConnected #-}

{-# COMPILE AGDA2HS stepModelConnectedCRN #-}

record BendManifest : Set where
  no-eta-equality
  constructor mkBendManifest
  field
    runtimeRoots : List Name
    reusableDataTypes : List Name
    cotangentRoots : List Name
    trustedPrimitives : List Name
    trustedInstances : List Name
    trustedUniverses : List Name
    erasedConstraints : List Name
    copyPolicy : List (Name × Name)

open BendManifest public

record BendFunctionCertificate : Set where
  no-eta-equality
  constructor mkBendFunctionCertificate
  field
    @0 certifiedFunction : Name
    -- One erased per-clause binder-usage profile from the reflected scan.
    @0 certifiedClauseUses : List (List Occur)

record BendCertificate : Set where
  no-eta-equality
  constructor mkBendCertificate
  field
    @0 certifiedRoots : List BendFunctionCertificate
    @0 certifiedRuntimeClosure : List Name
    @0 certifiedCotangentClosure : List Name


learnerBendManifest : BendManifest
learnerBendManifest = record
  { runtimeRoots =
      quote initModel
      ∷ quote stepModelConnectedCRN
      ∷ quote modelAction
      ∷ quote modelSelectedWeights
      ∷ []
  ; reusableDataTypes =
      -- Immutable Data values are reusable; type parameters must also be Data.
      quote Int
      ∷ quote Bool
      ∷ quote Integer
      ∷ quote Nat
      ∷ quote Word
      ∷ quote NatRangeStream
      ∷ quote BitOperation
      ∷ quote ⊤
      ∷ quote ⊥
      ∷ quote List
      ∷ quote _×_
      ∷ quote AffPair
      ∷ quote Hyper
      ∷ quote NetworkShape
      ∷ quote ParamState
      ∷ quote Model
      ∷ quote ModelStepResult
      ∷ quote MinGruFrame
      ∷ quote PolicyAction
      ∷ quote SparseMask
      ∷ quote SparseMaskResult
      ∷ quote SparseNetworkMask
      ∷ quote SparseNetworkMaskResult
      ∷ quote SparseInitResult
      ∷ quote PufferEntityCache
      ∷ quote EncoderCache
      ∷ quote MinGruLayerCache
      ∷ quote MinGruFrameCache
      ∷ []
  ; cotangentRoots =
      quote minGruSequenceCotangents
      ∷ quote pufferEncoderCotangents
      ∷ []
  ; trustedPrimitives =
      quote Haskell.Prelude.Num._+_
      ∷ quote Haskell.Prelude.Num._-_
      ∷ quote Haskell.Prelude.Num._*_
      ∷ quote Haskell.Prelude.Eq._==_
      ∷ quote Haskell.Prelude.Ord._<_
      ∷ quote Haskell.Prelude.Ord._>_
      ∷ quote Haskell.Prelude.Ord._<=_
       ∷ quote Haskell.Prelude.Integral.quot
       ∷ quote Haskell.Prelude.Integral.div
       ∷ quote Haskell.Prelude.Integral.mod
       ∷ quote Haskell.Prelude.Integral.divMod
       ∷ quote Haskell.Prelude.Integral.toInteger
       ∷ quote if_then_else_
       ∷ quote Haskell.Prelude.Number.fromNat
      ∷ quote Haskell.Prelude.Num.fromInteger
       -- Philox retains the local native-word xor adapter.
      ∷ quote xorWord32
      -- Agda2HS's sized Thunk is an unboxed coinductive runtime primitive.
      ∷ quote Haskell.Prim.Thunk.Thunk
      ∷ quote Haskell.Prim.Thunk.delay
      ∷ quote Haskell.Prim.Thunk.force
      -- Haskell operations with supported runtime mappings.
      ∷ quote Haskell.Prelude.zipWith
      ∷ quote Haskell.Prelude.reverse
      ∷ quote map
      ∷ quote _++_
      -- The upstream replicateNat has no v1.5 COMPILE mapping. This local
      -- bridge preserves its standard small-data list-replication boundary.
      ∷ quote replicateNatRuntime
      -- predNat is Agda2HS' primitive Nat predecessor operation.
      ∷ quote Haskell.Extra.Nat.predNat
      ∷ []

  ; trustedInstances =
      -- Existing Haskell class interfaces and their native dictionaries;
      -- these are compiler-managed constraints, not learner runtime records.
      quote Num
      ∷ quote Eq
      ∷ quote Ord
      ∷ quote Ordering
      ∷ quote Foldable
      ∷ quote Functor
      ∷ quote Applicative
      ∷ quote Monad
      ∷ quote Semigroup
      ∷ quote Monoid
      ∷ quote DefaultFoldable
      ∷ quote DefaultFunctor
      ∷ quote MonadFail
      ∷ quote Haskell.Prelude.iNumNat
      ∷ quote Haskell.Prelude.iNumberNat
      ∷ quote Haskell.Prelude.iIntegralNat
      ∷ quote Haskell.Prelude.iNumberInteger
      ∷ quote Haskell.Prelude.iEqInteger
      ∷ quote Haskell.Prelude.iEqNat
      ∷ quote Haskell.Prelude.iEqBool
      ∷ quote Haskell.Prelude.iOrdNat
      ∷ quote Haskell.Prelude.iNumInt
      ∷ quote Haskell.Prelude.iNumberInt
      ∷ quote Haskell.Prelude.iEqInt
      ∷ quote Haskell.Prelude.iOrdInt
       ∷ quote Haskell.Prelude.iIntegralInt
       ∷ quote Haskell.Prelude.iIntegralInteger
       ∷ quote Haskell.Prelude.iNumInteger
       ∷ quote Haskell.Prelude.iOrdInteger
       ∷ quote Haskell.Prelude.iIntegralWord
       ∷ quote Haskell.Prelude.iNumWord
       -- Native Word equality/order dictionaries (2027-01-02): trusted
       -- exactly like iEqInt/iOrdInt so the Word kernels compare Word
       -- against Word instead of detouring through Integer.
       ∷ quote Haskell.Prelude.iEqWord
       ∷ quote Haskell.Prelude.iOrdWord
       ∷ []

  ; trustedUniverses =
      quote Agda.Primitive.lzero
      ∷ quote Agda.Primitive.lsuc
      ∷ quote Agda.Primitive._⊔_
      ∷ []
  ; erasedConstraints =
      quote IsTrue
      ∷ []
  ; copyPolicy =
      (quote split2 , quote dupInt)
      ∷ (quote split2 , quote dupInteger)
      ∷ (quote split2 , quote dupNat)
      ∷ (quote split2 , quote dupBool)
      ∷ (quote split2 , quote dupParamStates)
      ∷ []
  }
{-
  ============================================================================
  SECTION I.B. METAPROGRAMMING CLOSURE
  Reflection's quoted runtime registry follows declarations it certifies; this
  is the closing block of the single metatheory + metaprogramming section.
  ============================================================================
-}

module ReflectionAudit where


  infixl 1 _>>=TC_ _>>TC_

  _>>=TC_ : ∀ {a b : Set} -> TC a -> (a -> TC b) -> TC b
  _>>=TC_ = bindTC

  _>>TC_ : ∀ {a b : Set} -> TC a -> TC b -> TC b
  m >>TC n = m >>=TC (\ _ -> n)

  nameMember : Name -> List Name -> Bool
  nameMember needle = any (primQNameEquality needle)

  removeName : Name -> List Name -> List Name
  removeName needle = filter (not ∘ primQNameEquality needle)

  isMetaTerm : Term -> Bool
  isMetaTerm (meta _ _) = True
  isMetaTerm unknown = True
  isMetaTerm _ = False

  {-
    Atkey-QTT usage frontier as a two-level DATAKIND, in the polarity-datakind
    style of Trebor-Huang/agda-linear's ±/𝕋 (a datakind is a datatype used
    only at the kind level, like ± there and Occur here):

      small -- contractable datakind: contraction allowed (Atkey usage ω).
              Small data may be duplicated freely; the runtime duplicators
              (dupInt & co) and the copy-boundary split2 remain the only
              sanctioned duplication sites.
      big   -- affine (Atkey usage 1): at most one runtime use per clause
              binder. A binder whose domain crosses the Type frontier is
              Big; metas and unknown lambdas are conservatively Big.

    Erased/type-level binders are Atkey usage 0 regardless of size. The
    enforcement below is AST Reflection only: every certificate field is
    erased (@0 / quantity-0), and the compile-time walk leaves no runtime
    trace in the generated Haskell.
  -}
  data TypeSize : Set where
    small big : TypeSize

  sizeIsSmall : TypeSize -> Bool
  sizeIsSmall small = True
  sizeIsSmall big = False

  -- The QTT usage join on the datakind: the meet of two sizes.
  sizeOf : TypeSize -> TypeSize -> TypeSize
  sizeOf big _ = big
  sizeOf _ big = big
  sizeOf small small = small


  isQuantityRuntime : Quantity -> Bool
  isQuantityRuntime quantity-0 = False
  isQuantityRuntime quantity-ω = True

  isSortOrLevel : Term -> Bool
  isSortOrLevel (agda-sort _) = True
  isSortOrLevel (def nm es) =
    primQNameEquality nm (quote Agda.Primitive.Level) ||
    nameMember nm (trustedUniverses learnerBendManifest)
  isSortOrLevel _ = False

  isErasedArgInfo : ArgInfo -> Bool
  isErasedArgInfo (arg-info _ (modality Refl.irrelevant _)) = True
  isErasedArgInfo (arg-info _ (modality relevant q)) =
    not (isQuantityRuntime q)

  isErasedDomain : Arg Refl.Type -> Bool
  isErasedDomain (arg info _) = isErasedArgInfo info

  isRuntimeArg : ArgInfo -> Bool
  isRuntimeArg (arg-info _ (modality relevant quantity-ω)) = True
  isRuntimeArg _ = False

  isVisibleArg : ArgInfo -> Bool
  isVisibleArg (arg-info visible _)   = True
  isVisibleArg (arg-info hidden _)    = False
  isVisibleArg (arg-info instance′ _) = False

  -- A type-free syntax tree is reusable only when each named type head
  -- belongs to the closed Data/runtime-interface manifest.
  isAllowedSmallTypeHead : Name -> Bool
  isAllowedSmallTypeHead nm =
    nameMember nm (reusableDataTypes learnerBendManifest) ||
    nameMember nm (trustedPrimitives learnerBendManifest) ||
    nameMember nm (trustedInstances learnerBendManifest) ||
    nameMember nm (trustedUniverses learnerBendManifest) ||
    primQNameEquality nm (quote Agda.Primitive.Level)

  {-
    One hereditary occurrence scan defines the small/big frontier. Every
    Set/Type sort is the same frontier, independent of universe index and
    binder quantity. Prop and PropLit remain in the erased proof layer.
    A variable is large exactly when its binder domain crossed that frontier.
  -}
  typeSortContainsType : Refl.Sort -> Bool
  typeSortContainsType (Refl.set _) = True
  typeSortContainsType (Refl.lit _) = True
  typeSortContainsType (Refl.inf _) = True
  typeSortContainsType (Refl.prop _) = False
  typeSortContainsType (Refl.propLit _) = False
  typeSortContainsType _ = True

  mutual
    typeContainsTypeIn : List Nat -> Term -> Bool
    typeContainsTypeIn largeVars (var index args) =
      elem index largeVars ||
      typeContainsTypeArgsIn largeVars args
    typeContainsTypeIn largeVars (def nm args) =
      not (isAllowedSmallTypeHead nm) ||
      (if primQNameEquality nm (quote Haskell.Prim.Thunk.Thunk)
        then typeContainsThunkArgs largeVars args
        else typeContainsTypeArgsIn largeVars args)
    typeContainsTypeIn largeVars (con _ args) =
      typeContainsTypeArgsIn largeVars args
    typeContainsTypeIn largeVars
      (Refl.pi (arg _ dom) (Refl.abs _ cod)) =
        let domainBig = typeContainsTypeIn largeVars dom
            large′ =
              if domainBig then zero ∷ map suc largeVars
              else map suc largeVars
        in domainBig || typeContainsTypeIn large′ cod
    -- Reflection omits Term.lam's binder domain. Outside the pinned
    -- Thunk-family exception below, its unknown domain is conservatively Big.
    typeContainsTypeIn _ (lam _ _) = True
    typeContainsTypeIn _ (pat-lam _ _) = True
    typeContainsTypeIn _ (agda-sort sort) =
      typeSortContainsType sort
    typeContainsTypeIn _ (lit _) = False
    typeContainsTypeIn _ (meta _ _) = True
    typeContainsTypeIn _ unknown = True

    typeContainsTypeArgsIn : List Nat -> List (Arg Term) -> Bool
    typeContainsThunkArgs : List Nat -> List (Arg Term) -> Bool
    typeContainsTypeArgsIn _ [] = False
    typeContainsTypeArgsIn largeVars (arg _ term ∷ args) =
      typeContainsTypeIn largeVars term ||
      typeContainsTypeArgsIn largeVars args

    -- Pinned Haskell.Prim.Thunk.Thunk has family parameter
    -- (a : @0 Size → Type ℓ). Reflection omits its known-erased Size domain.
    -- Scope this Small-binder interpretation to that exact trusted type head.
    typeContainsThunkArgs _ [] = False
    typeContainsThunkArgs largeVars
      (arg info (lam _ (Refl.abs _ body)) ∷ args) =
        if isErasedArgInfo info
          then typeContainsThunkArgs largeVars args
          else typeContainsTypeIn (map suc largeVars) body ||
               typeContainsThunkArgs largeVars args
    typeContainsThunkArgs largeVars (arg info term ∷ args) =
      if isErasedArgInfo info
        then typeContainsThunkArgs largeVars args
        else typeContainsTypeIn largeVars term ||
             typeContainsThunkArgs largeVars args

  typeSizeIn : List Nat -> Term -> TypeSize
  typeSizeIn largeVars ty =
    if typeContainsTypeIn largeVars ty then big else small

  typeSize : Term -> TypeSize
  typeSize ty = typeSizeIn [] ty

  isCopyableDataTypeIn : List Nat -> Term -> Bool
  isCopyableDataTypeIn largeVars ty =
    sizeIsSmall (typeSizeIn largeVars ty)

  isCopyableDataType : Term -> Bool
  isCopyableDataType ty = sizeIsSmall (typeSize ty)

  isCopyableDataTypeArgs : List (Arg Term) -> Bool
  isCopyableDataTypeArgs args =
    not (typeContainsTypeArgsIn [] args)

  -- Non-visible runtime argument slots whose reflected term is still a
  -- meta are compiler-managed dictionary/implicit positions (Atkey usage
  -- 0: class instances are elaborated away and leave no runtime trace in
  -- the generated Haskell). Visible metas stay hard rejects.

  isSmallIndexArgument : List Nat -> Term -> Bool
  isSmallIndexArgument valueParams (var index []) =
    elem index valueParams
  isSmallIndexArgument _ _ = False

  isUniverseLevelTerm : Term -> Bool
  isUniverseLevelTerm (def nm _) =
    nameMember nm (trustedUniverses learnerBendManifest)
  isUniverseLevelTerm _ = False

  copyableTelDomainsAcc :
    List Nat ->
    Refl.Telescope -> List Bool
  copyableTelDomainsAcc _ [] = []
  copyableTelDomainsAcc largeVars (record { fst = _ ; snd = arg _ dom } ∷ tel) =
    let small = isCopyableDataTypeIn largeVars dom
        large′ =
          if small then map suc largeVars
          else zero ∷ map suc largeVars
    in small ∷ copyableTelDomainsAcc large′ tel

  copyableTelDomains :
    Refl.Telescope -> List Bool
  copyableTelDomains tel = Haskell.Prelude.reverse (copyableTelDomainsAcc [] tel)

  shiftNIdxs : Nat -> List Nat -> List Nat
  shiftNIdxs zero xs = xs
  shiftNIdxs (suc n) xs = shiftNIdxs n (map suc xs)


  incAt : Nat -> List Nat -> List Nat
  incAt zero    []       = suc zero ∷ []
  incAt zero    (c ∷ cs) = suc c ∷ cs
  incAt (suc n) []       = zero ∷ incAt n []
  incAt (suc n) (c ∷ cs) = c ∷ incAt n cs

  vecAdd : List Nat -> List Nat -> List Nat
  vecAdd []       ys       = ys
  vecAdd (x ∷ xs) []       = x ∷ xs
  vecAdd (x ∷ xs) (y ∷ ys) = x + y ∷ vecAdd xs ys

  vecMax : List Nat -> List Nat -> List Nat
  vecMax []       ys       = ys
  vecMax (x ∷ xs) []       = x ∷ xs
  vecMax (x ∷ xs) (y ∷ ys) = max x y ∷ vecMax xs ys

  allZeroCounts : List Nat -> Bool
  allZeroCounts = all (λ count -> count == zero)

  collectErasedIdxs : Nat -> Refl.Telescope -> List Nat
  collectErasedIdxs _ [] = []
  collectErasedIdxs idx (record { fst = _ ; snd = dom } ∷ ts) =
    if isErasedDomain dom
      then idx ∷ collectErasedIdxs (suc idx) ts
      else collectErasedIdxs (suc idx) ts

  -- Type and universe binders are not runtime data, even when quantity ω.
  collectTypeIdxs : Nat -> Refl.Telescope -> List Nat
  collectTypeIdxs _ [] = []
  collectTypeIdxs idx (record { fst = _ ; snd = arg _ dom } ∷ ts) =
    if isSortOrLevel dom
      then idx ∷ collectTypeIdxs (suc idx) ts
      else collectTypeIdxs (suc idx) ts

  popLam0 : (List Nat × Bool) -> (List Nat × Bool)
  popLam0 ([]      , ok) = ([] , ok)
  popLam0 (c0 ∷ cs , ok) = (cs , ok && c0 <= suc zero)

  peelTel :
    Refl.Telescope ->
    List Bool -> List Nat -> (List Occur × (Bool × List Nat))
  peelTel [] [] bcs = ([] , (True , bcs))
  peelTel [] (_ ∷ _) bcs = ([] , (False , bcs))
  peelTel (_ ∷ tel) [] _ = ([] , (False , []))
  peelTel (_ ∷ tel) (_ ∷ flags) [] with peelTel tel flags []
  ... | (occs , (ok , remCs)) = (□ ∷ occs , (ok , remCs))
  peelTel (record { fst = _ ; snd = arg info dom } ∷ tel) (copyable ∷ flags) (c ∷ cs)
    with peelTel tel flags cs
  ... | (occs , (okRest , remCs)) with isErasedDomain (arg info dom)
  ...   | True  = (□ ∷ occs , (okRest && c == zero , remCs))
  ...   | False with copyable
  ...     | True  = (□ ∷ occs , (okRest , remCs))
  ...     | False =
        ((if c == suc zero then ■ else □) ∷ occs ,
         (okRest && c <= suc zero , remCs))

  isPrimitiveCopyBoundary : Name -> Bool
  isPrimitiveCopyBoundary fn = any (primQNameEquality fn ∘ fst) (copyPolicy learnerBendManifest)

  isRawDup : Name -> Bool
  isRawDup nm = any (primQNameEquality nm ∘ snd) (copyPolicy learnerBendManifest)

  trustedPrimitive : Name -> Bool
  trustedPrimitive nm = nameMember nm (trustedPrimitives learnerBendManifest)

  isUniverseTypeName : Name -> Bool
  isUniverseTypeName nm = primQNameEquality nm (quote Agda.Primitive.Level)

  trustedInstance : Name -> Bool
  trustedInstance nm = nameMember nm (trustedInstances learnerBendManifest)

  trustedUniverse : Name -> Bool
  trustedUniverse nm = nameMember nm (trustedUniverses learnerBendManifest)

  {-
    Universe constructors occur in reflected type applications, not as
    live runtime values. Their heads are restricted by trustedUniverses.
  -}
  @0 lzeroIsUniverseLevel :
    isUniverseLevelTerm (def (quote Agda.Primitive.lzero) []) ≡ True
  lzeroIsUniverseLevel = refl

  isAgda2HsErasedConstraint : Name -> Bool
  isAgda2HsErasedConstraint nm = nameMember nm (erasedConstraints learnerBendManifest)


  isLeafAllowed : List Name -> Name -> Name -> Bool
  isLeafAllowed adapters _ fn =
    trustedPrimitive fn ||
    trustedInstance fn ||
    trustedUniverse fn ||
    isUniverseTypeName fn ||
    (isRawDup fn && nameMember fn adapters)

  @0 levelUniverseIsAnAuditLeaf :
    isLeafAllowed [] (quote Agda.Primitive.Level) (quote Agda.Primitive.Level) ≡ True
  levelUniverseIsAnAuditLeaf = refl

  @0 existingEqClassIsAnAuditLeaf :
    isLeafAllowed [] (quote Eq) (quote Eq) ≡ True
  existingEqClassIsAnAuditLeaf = refl

  @0 existingOrdClassIsAnAuditLeaf :
    isLeafAllowed [] (quote Ord) (quote Ord) ≡ True
  existingOrdClassIsAnAuditLeaf = refl

  mutual
    auditPattern : List Name -> Refl.Pattern -> Bool
    auditPattern wl (Refl.con _ ps) =
      auditPatterns wl ps
    auditPattern _ (Refl.var _)    = True
    auditPattern _ (Refl.lit _)    = True
    auditPattern _ (Refl.dot _)    = False
    auditPattern _ (Refl.proj _)   = False
    auditPattern _ (Refl.absurd _) = False

    -- Erased arguments include inaccessible indices of indexed runtime
    -- containers (for example NatRangeStream's finite length). They carry
    -- no runtime occurrence, so only runtime argument patterns are audited.
    auditPatterns : List Name -> List (Arg Refl.Pattern) -> Bool
    auditPatterns _ [] = True
    auditPatterns wl (arg info p ∷ ps) with isRuntimeArg info
    ... | False = auditPatterns wl ps
    ... | True = auditPattern wl p && auditPatterns wl ps

    isTypeLevelArg : List Nat -> List Nat -> Term -> Bool
    isTypeLevelArg erasedIdxs typeIdxs (var k []) =
      elem k erasedIdxs || elem k typeIdxs
    isTypeLevelArg _ _ (agda-sort _) = True
    isTypeLevelArg erasedIdxs typeIdxs (Refl.pi (arg info d) (Refl.abs _ c)) =
      isTypeLevelArg erasedIdxs typeIdxs d &&
      isTypeLevelArg
        (if isErasedDomain (arg info d) then zero ∷ map suc erasedIdxs else map suc erasedIdxs)
        (if isSortOrLevel d then zero ∷ map suc typeIdxs else map suc typeIdxs)
        c
    isTypeLevelArg erasedIdxs typeIdxs (def _ es) =
      allTypeLevelArgs erasedIdxs typeIdxs es
    isTypeLevelArg _ _ _ = False

    allTypeLevelArgs : List Nat -> List Nat -> List (Arg Term) -> Bool
    allTypeLevelArgs _ _ [] = True
    allTypeLevelArgs erasedIdxs typeIdxs (arg _ t ∷ es) =
      isTypeLevelArg erasedIdxs typeIdxs t &&
      allTypeLevelArgs erasedIdxs typeIdxs es

    auditTermVec : List Name -> List Nat -> List Nat -> Bool -> Term -> (List Nat × Bool)
    auditTermVec wl erasedIdxs typeIdxs _ (var x es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs typeIdxs False es
      in ((if elem x erasedIdxs then ec else incAt x ec) , ok)
    auditTermVec wl erasedIdxs typeIdxs _ (con _ es) =
      auditElimsVec wl erasedIdxs typeIdxs False es
    auditTermVec wl erasedIdxs typeIdxs allowDup (def f es) =
      if isPrimitiveCopyBoundary f
        then auditCopyPairSpine wl erasedIdxs typeIdxs es
        else if isRawDup f then ([] , False)
        else auditElimsVec wl erasedIdxs typeIdxs False es
    auditTermVec wl erasedIdxs typeIdxs _ (lam _ (Refl.abs _ body)) =
      popLam0 (auditTermVec wl (map suc erasedIdxs) (map suc typeIdxs) False body)
    auditTermVec _ _ _ _ (pat-lam [] _) = ([] , False)
    auditTermVec wl erasedIdxs typeIdxs _ (pat-lam (c ∷ cs) es) =
      let (ec , eok) = auditElimsVec wl erasedIdxs typeIdxs False es
          (cc , cok) = auditClausesVec wl erasedIdxs typeIdxs False (c ∷ cs)
      in (vecAdd ec cc , eok && cok)
    auditTermVec _ _ _ _ (lit _)       = ([] , True)
    auditTermVec _ _ _ _ (meta _ _)    = ([] , False)
    auditTermVec _ _ _ _ unknown       = ([] , False)
    auditTermVec _ _ _ _ (Refl.pi _ _)  = ([] , False)
    auditTermVec _ _ _ _ (agda-sort _) = ([] , False)

    auditCopyPairSpine : List Name -> List Nat -> List Nat -> List (Arg Term) -> (List Nat × Bool)
    auditCopyPairSpine _ _ _ [] = ([] , False)
    auditCopyPairSpine wl erasedIdxs typeIdxs (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditCopyPairSpine wl erasedIdxs typeIdxs es
    ... | True with isVisibleArg info
    ...   | False =
      if isTypeLevelArg erasedIdxs typeIdxs term
        then auditCopyPairSpine wl erasedIdxs typeIdxs es
        else ([] , False)
    ...   | True =
      let (c1 , ok1) = auditCopyArgument wl erasedIdxs typeIdxs term
          (c2 , ok2) = auditElimsVec wl erasedIdxs typeIdxs False es
      in (vecAdd c1 c2 , ok1 && ok2)

    auditCopyArgument : List Name -> List Nat -> List Nat -> Term -> (List Nat × Bool)
    auditCopyArgument wl erasedIdxs typeIdxs (def f es) =
      let (ec , ok) = auditElimsVec wl erasedIdxs typeIdxs False es
      in (ec , ok && nameMember f wl && isRawDup f)
    auditCopyArgument _ _ _ _ = ([] , False)

    auditElimsVec : List Name -> List Nat -> List Nat -> Bool -> List (Arg Term) -> (List Nat × Bool)
    auditElimsVec _ _ _ _ [] = ([] , True)
    auditElimsVec wl erasedIdxs typeIdxs allowDup (arg info t ∷ es) with isRuntimeArg info
    ... | False = auditElimsVec wl erasedIdxs typeIdxs allowDup es
    ... | True  =
      if (not (isVisibleArg info)) &&
         (isMetaTerm t || isTypeLevelArg erasedIdxs typeIdxs t)
        then auditElimsVec wl erasedIdxs typeIdxs allowDup es
        else (let (c1 , ok1) = auditTermVec wl erasedIdxs typeIdxs allowDup t
                  (c2 , ok2) = auditElimsVec wl erasedIdxs typeIdxs allowDup es
              in (vecAdd c1 c2 , ok1 && ok2))

    auditClausesVec : List Name -> List Nat -> List Nat -> Bool -> List Clause -> (List Nat × Bool)
    auditClausesVec _ _ _ _ [] = ([] , True)
    auditClausesVec _ _ _ _ (absurd-clause _ _ ∷ _) = ([] , False)
    auditClausesVec wl outerErased outerTypeIdxs allowDup (clause tel ps body ∷ cs) =
      let pok                    = auditPatterns wl ps
          revTel                 = Haskell.Prelude.reverse tel
          innerErased            = _++_ (collectErasedIdxs zero revTel) (shiftNIdxs (lengthNat tel) outerErased)
          innerTypeIdxs          = _++_ (collectTypeIdxs zero revTel) (shiftNIdxs (lengthNat tel) outerTypeIdxs)
          (bcs , bok)            = auditTermVec wl innerErased innerTypeIdxs allowDup body
          copyFlags              = copyableTelDomains tel
          (_ , (inOk , outerCs)) = peelTel revTel copyFlags bcs
          (ccs , cok)            = auditClausesVec wl outerErased outerTypeIdxs allowDup cs
      in (vecMax outerCs ccs , pok && bok && inOk && cok)

  mutual
    -- Structural audit without the lambda binder-count check. Used only to
    -- distinguish nested affine-use failures from malformed reflected terms.
    auditTermShape : List Name -> List Nat -> List Nat -> Term -> Bool
    auditTermShape wl erasedIdxs typeIdxs (var _ es) =
      auditElimsShape wl erasedIdxs typeIdxs es
    auditTermShape wl erasedIdxs typeIdxs (con _ es) =
      auditElimsShape wl erasedIdxs typeIdxs es
    auditTermShape wl erasedIdxs typeIdxs (def f es) =
      if isPrimitiveCopyBoundary f
        then auditCopyPairShape wl erasedIdxs typeIdxs es
        else if isRawDup f then False
        else auditElimsShape wl erasedIdxs typeIdxs es
    auditTermShape wl erasedIdxs typeIdxs (lam _ (Refl.abs _ body)) =
      auditTermShape wl (map suc erasedIdxs) (map suc typeIdxs) body
    auditTermShape _ _ _ (pat-lam [] _) = False
    auditTermShape wl erasedIdxs typeIdxs (pat-lam (c ∷ cs) es) =
      auditElimsShape wl erasedIdxs typeIdxs es &&
      auditClausesShape wl erasedIdxs typeIdxs (c ∷ cs)
    auditTermShape _ _ _ (lit _) = True
    auditTermShape _ _ _ (meta _ _) = False
    auditTermShape _ _ _ unknown = False
    auditTermShape _ _ _ (Refl.pi _ _) = False
    auditTermShape _ _ _ (agda-sort _) = False

    auditElimsShape : List Name -> List Nat -> List Nat -> List (Arg Term) -> Bool
    auditElimsShape _ _ _ [] = True
    auditElimsShape wl erasedIdxs typeIdxs (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditElimsShape wl erasedIdxs typeIdxs es
    ... | True =
      if (not (isVisibleArg info)) &&
         (isMetaTerm term || isTypeLevelArg erasedIdxs typeIdxs term)
        then auditElimsShape wl erasedIdxs typeIdxs es
        else auditTermShape wl erasedIdxs typeIdxs term &&
             auditElimsShape wl erasedIdxs typeIdxs es

    {-
      Structural copy-boundary check. Unlike auditCopyPairSpine, this does not
      run affine binder counts inside the continuation; auditTermVec owns that.
    -}
    auditCopyPairShape : List Name -> List Nat -> List Nat -> List (Arg Term) -> Bool
    auditCopyPairShape _ _ _ [] = False
    auditCopyPairShape wl erasedIdxs typeIdxs (arg info term ∷ es) with isRuntimeArg info
    ... | False = auditCopyPairShape wl erasedIdxs typeIdxs es
    ... | True with isVisibleArg info
    ...   | False =
      isTypeLevelArg erasedIdxs typeIdxs term &&
      auditCopyPairShape wl erasedIdxs typeIdxs es
    ...   | True =
      auditCopyArgumentShape wl erasedIdxs typeIdxs term &&
      auditElimsShape wl erasedIdxs typeIdxs es

    auditCopyArgumentShape : List Name -> List Nat -> List Nat -> Term -> Bool
    auditCopyArgumentShape wl erasedIdxs typeIdxs (def adapter args) =
      nameMember adapter wl && isRawDup adapter &&
      auditElimsShape wl erasedIdxs typeIdxs args
    auditCopyArgumentShape _ _ _ _ = False

    auditClausesShape : List Name -> List Nat -> List Nat -> List Clause -> Bool
    auditClausesShape _ _ _ [] = True
    auditClausesShape _ _ _ (absurd-clause _ _ ∷ _) = False
    auditClausesShape wl outerErased outerTypeIdxs (clause tel ps body ∷ cs) =
      auditPatterns wl ps &&
      let revTel = Haskell.Prelude.reverse tel
          innerErased =
            _++_ (collectErasedIdxs zero revTel)
              (shiftNIdxs (lengthNat tel) outerErased)
          innerTypeIdxs =
            _++_ (collectTypeIdxs zero revTel)
              (shiftNIdxs (lengthNat tel) outerTypeIdxs)
      in auditTermShape wl innerErased innerTypeIdxs body &&
         auditClausesShape wl outerErased outerTypeIdxs cs

    {-
      Return the first rejected global head when the structural walk fails.
      This is diagnostic only: acceptance remains governed by auditTermShape.
    -}
    auditTermShapeBadHeads : List Name -> List Nat -> List Nat -> Term -> List Name
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (var _ es) =
      auditTermShapeBadElims wl erasedIdxs typeIdxs es
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (con _ es) =
      auditTermShapeBadElims wl erasedIdxs typeIdxs es
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (def f es) =
      if isPrimitiveCopyBoundary f
        then auditCopyShapeBadHeads wl erasedIdxs typeIdxs f es
        else if isRawDup f
          then f ∷ auditTermShapeBadElims wl erasedIdxs typeIdxs es
          else auditTermShapeBadElims wl erasedIdxs typeIdxs es
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (lam _ (Refl.abs _ body)) =
      auditTermShapeBadHeads wl (map suc erasedIdxs) (map suc typeIdxs) body
    auditTermShapeBadHeads _ _ _ (pat-lam [] _) = []
    auditTermShapeBadHeads wl erasedIdxs typeIdxs (pat-lam (c ∷ cs) es) =
      _++_ (auditTermShapeBadElims wl erasedIdxs typeIdxs es)
        (auditTermShapeBadClauses wl erasedIdxs typeIdxs (c ∷ cs))
    auditTermShapeBadHeads _ _ _ (lit _) = []
    auditTermShapeBadHeads _ _ _ (meta _ _) = []
    auditTermShapeBadHeads _ _ _ unknown = []
    auditTermShapeBadHeads _ _ _ (Refl.pi _ _) = []
    auditTermShapeBadHeads _ _ _ (agda-sort _) = []
    auditCopyShapeBadHeads :
      List Name -> List Nat -> List Nat -> Name -> List (Arg Term) -> List Name
    auditCopyShapeBadHeads wl erasedIdxs typeIdxs f es =
      let (_ , ok) = auditCopyPairSpine wl erasedIdxs typeIdxs es
          badTail = auditCopySpineBadHeads wl erasedIdxs typeIdxs f es
      in if ok
           then badTail
           else firstBadOrSelf f badTail

    auditCopySpineBadHeads :
      List Name -> List Nat -> List Nat -> Name -> List (Arg Term) -> List Name
    auditCopySpineBadHeads _ _ _ f [] = f ∷ []
    auditCopySpineBadHeads wl erasedIdxs typeIdxs f (arg info term ∷ es)
      with isRuntimeArg info
    ... | False = auditCopySpineBadHeads wl erasedIdxs typeIdxs f es
    ... | True with isVisibleArg info
    ...   | False =
      if isTypeLevelArg erasedIdxs typeIdxs term
        then auditCopySpineBadHeads wl erasedIdxs typeIdxs f es
        else f ∷ []
    ...   | True =
      _++_ (auditCopyAdapterBadHeads wl erasedIdxs typeIdxs term)
        (auditTermShapeBadElims wl erasedIdxs typeIdxs es)

    auditCopyAdapterBadHeads : List Name -> List Nat -> List Nat -> Term -> List Name
    auditCopyAdapterBadHeads wl erasedIdxs typeIdxs (def adapter args) =
      let (_ , ok) = auditElimsVec wl erasedIdxs typeIdxs False args
      in if ok && nameMember adapter wl && isRawDup adapter
           then []
           else adapter ∷ []
    auditCopyAdapterBadHeads _ _ _ _ = []

    firstBadOrSelf : Name -> List Name -> List Name
    firstBadOrSelf f [] = f ∷ []
    firstBadOrSelf _ bad = bad

    auditTermShapeBadElims : List Name -> List Nat -> List Nat -> List (Arg Term) -> List Name
    auditTermShapeBadElims _ _ _ [] = []
    auditTermShapeBadElims wl erasedIdxs typeIdxs (arg info term ∷ es) =
      if isRuntimeArg info
        then _++_ (auditTermShapeBadHeads wl erasedIdxs typeIdxs term)
             (auditTermShapeBadElims wl erasedIdxs typeIdxs es)
        else auditTermShapeBadElims wl erasedIdxs typeIdxs es

    auditTermShapeBadClauses : List Name -> List Nat -> List Nat -> List Clause -> List Name
    auditTermShapeBadClauses _ _ _ [] = []
    auditTermShapeBadClauses _ _ _ (absurd-clause _ _ ∷ _) = []
    auditTermShapeBadClauses wl outerErased outerTypeIdxs (clause tel _ body ∷ cs) =
      let revTel = Haskell.Prelude.reverse tel
          innerErased =
            _++_ (collectErasedIdxs zero revTel)
              (shiftNIdxs (lengthNat tel) outerErased)
          innerTypeIdxs =
            _++_ (collectTypeIdxs zero revTel)
              (shiftNIdxs (lengthNat tel) outerTypeIdxs)
      in _++_ (auditTermShapeBadHeads wl innerErased innerTypeIdxs body)
         (auditTermShapeBadClauses wl outerErased outerTypeIdxs cs)

    -- Pattern-only traversal, so an inner pat-lam rejection is reported
    -- separately from ordinary body/reference failure.
    patternAuditTerm : List Name -> Term -> Bool
    patternAuditTerm wl (var _ es) = patternAuditElims wl es
    patternAuditTerm wl (con _ es) = patternAuditElims wl es
    patternAuditTerm wl (def _ es) = patternAuditElims wl es
    patternAuditTerm wl (lam _ (Refl.abs _ body)) =
      patternAuditTerm wl body
    patternAuditTerm _ (pat-lam [] _) = False
    patternAuditTerm wl (pat-lam (c ∷ cs) es) =
      patternAuditElims wl es && patternAuditClauses wl (c ∷ cs)
    patternAuditTerm _ (lit _) = True
    patternAuditTerm _ (meta _ _) = True
    patternAuditTerm _ unknown = True
    patternAuditTerm _ (Refl.pi _ _) = True
    patternAuditTerm _ (agda-sort _) = True

    patternAuditElims : List Name -> List (Arg Term) -> Bool
    patternAuditElims _ [] = True
    patternAuditElims wl (arg info term ∷ es) with isRuntimeArg info
    ... | False = patternAuditElims wl es
    ... | True = patternAuditTerm wl term && patternAuditElims wl es

    patternAuditClauses : List Name -> List Clause -> Bool
    patternAuditClauses _ [] = True
    patternAuditClauses _ (absurd-clause _ _ ∷ _) = False
    patternAuditClauses wl (clause _ ps body ∷ cs) =
      auditPatterns wl ps &&
      patternAuditTerm wl body &&
      patternAuditClauses wl cs


  auditClauseBody : List Name -> Bool -> Refl.Telescope -> List (Arg Refl.Pattern) -> Term -> (List Occur × Bool)
  auditClauseBody wl allowDup tel ps body =
    let pok                    = auditPatterns wl ps
        revTel                 = Haskell.Prelude.reverse tel
        erasedIdxs             = collectErasedIdxs zero revTel
        typeIdxs               = collectTypeIdxs zero revTel
        (bcs , bok)            = auditTermVec wl erasedIdxs typeIdxs allowDup body
        copyFlags              = copyableTelDomains tel
        (occs , (inOk , remCs)) = peelTel revTel copyFlags bcs
    in (Haskell.Prelude.reverse occs , pok && bok && inOk && allZeroCounts remCs)

  -- Diagnostic bit code for the first clause of a rejected function:
  -- 1 = patterns, 2 = body walk, 4 = binder consumption, 8 = remaining
  -- counts. Used only to annotate the compile-time rejection message.
  diagFirstClause : List Name -> Bool -> List Clause -> Nat
  diagFirstClause _ _ [] = zero
  diagFirstClause wl allowDup (clause tel ps body ∷ _) =
    let pok                    = auditPatterns wl ps
        revTel                 = Haskell.Prelude.reverse tel
        erasedIdxs             = collectErasedIdxs zero revTel
        typeIdxs               = collectTypeIdxs zero revTel
        (bcs , bok)            = auditTermVec wl erasedIdxs typeIdxs allowDup body
        copyFlags              = copyableTelDomains tel
        (_    , (inOk , remCs)) = peelTel revTel copyFlags bcs
        remOK                  = allZeroCounts remCs
    in (if pok then zero else 1)
       + (if bok then zero else 2)
       + (if inOk then zero else 4)
       + (if remOK then zero else 8)
  diagFirstClause _ _ (absurd-clause _ _ ∷ _) = zero

  firstClauseBody : List Clause -> Term
  firstClauseBody [] = lit (nat zero)
  firstClauseBody (clause _ _ body ∷ _) = body
  firstClauseBody (absurd-clause _ _ ∷ _) = lit (nat zero)

  -- After the first clause, the tail fold accepts its empty base case.
  -- Each clause keeps its own telescope-local profile; constructors may
  -- bind different numbers of variables.
  auditTopClausesTail :
    List Name -> Bool -> List Clause -> (List (List Occur) × Bool)
  auditTopClausesTail _ _ [] = ([] , True)
  auditTopClausesTail _ _ (absurd-clause _ _ ∷ _) = ([] , False)
  auditTopClausesTail wl allowDup (clause tel ps body ∷ cs) =
    let (uses , ok1) = auditClauseBody wl allowDup tel ps body
        (rest , okR) = auditTopClausesTail wl allowDup cs
    in (uses ∷ rest , ok1 && okR)

  -- Reject a function with no clauses, while accepting the empty tail
  -- after its final clause.
  auditTopClauses : List Name -> Bool -> List Clause -> (List (List Occur) × Bool)
  auditTopClauses _ _ [] = ([] , False)
  auditTopClauses _ _ (absurd-clause _ _ ∷ _) = ([] , False)
  auditTopClauses wl allowDup (clause tel ps body ∷ cs) =
    let (uses , ok1) = auditClauseBody wl allowDup tel ps body
        (rest , okR) = auditTopClausesTail wl allowDup cs
    in (uses ∷ rest , ok1 && okR)

  mutual
    refsTermAcc : Term -> List Name -> List Name
    refsTermAcc (var _ es) rest = refsElimsAcc es rest
    refsTermAcc (con c es) rest = c ∷ refsElimsAcc es rest
    refsTermAcc (def f es) rest = f ∷ refsElimsAcc es rest
    refsTermAcc (lam _ (Refl.abs _ body)) rest = refsTermAcc body rest
    refsTermAcc (pat-lam cs es) rest =
      refsElimsAcc es (refsClausesAcc cs rest)
    refsTermAcc (meta _ es) rest = refsElimsAcc es rest
    refsTermAcc _ rest = rest

    refsElimsAcc : List (Arg Term) -> List Name -> List Name
    refsElimsAcc [] rest = rest
    refsElimsAcc (arg info term ∷ es) rest =
      if isRuntimeArg info
        then refsTermAcc term (refsElimsAcc es rest)
        else refsElimsAcc es rest

    refsPatAcc : Refl.Pattern -> List Name -> List Name
    refsPatAcc (Refl.con c ps) rest = c ∷ refsPatsAcc ps rest
    refsPatAcc (Refl.dot t) rest = refsTermAcc t rest
    refsPatAcc (Refl.proj f) rest = f ∷ rest
    refsPatAcc _ rest = rest

    refsPatsAcc : List (Arg Refl.Pattern) -> List Name -> List Name
    refsPatsAcc [] rest = rest
    refsPatsAcc (arg _ p ∷ ps) rest = refsPatAcc p (refsPatsAcc ps rest)

    refsClausesAcc : List Clause -> List Name -> List Name
    refsClausesAcc [] rest = rest
    refsClausesAcc (absurd-clause _ ps ∷ cs) rest =
      refsPatsAcc ps (refsClausesAcc cs rest)
    refsClausesAcc (clause _ ps body ∷ cs) rest =
      refsPatsAcc ps (refsTermAcc body (refsClausesAcc cs rest))

  refsClauses : List Clause -> List Name
  refsClauses clauses = refsClausesAcc clauses []

  @0 intCopyAdapterAccepted :
    auditCopyArgument (quote dupInt ∷ []) [] [] (def (quote dupInt) []) ≡ ([] , True)
  intCopyAdapterAccepted = refl

  @0 integerCopyAdapterAccepted :
    auditCopyArgument (quote dupInteger ∷ []) [] [] (def (quote dupInteger) []) ≡ ([] , True)
  integerCopyAdapterAccepted = refl

  @0 natCopyAdapterAccepted :
    auditCopyArgument (quote dupNat ∷ []) [] [] (def (quote dupNat) []) ≡ ([] , True)
  natCopyAdapterAccepted = refl

  @0 boolCopyAdapterAccepted :
    auditCopyArgument (quote dupBool ∷ []) [] [] (def (quote dupBool) []) ≡ ([] , True)
  boolCopyAdapterAccepted = refl

  @0 unapprovedCopyAdapterRejected :
    auditCopyArgument (quote dupNat ∷ []) [] [] (def (quote dupInt) []) ≡ ([] , False)
  unapprovedCopyAdapterRejected = refl

  @0 rawCopyOutsideSplit2Rejected :
    auditTermVec (quote dupInt ∷ []) [] [] False (def (quote dupInt) []) ≡ ([] , False)
  rawCopyOutsideSplit2Rejected = refl

  @0 erasedVariableUseConsumesNoRuntimeQuantity :
    auditTermVec (quote dupInt ∷ []) (zero ∷ []) [] False (var zero []) ≡ ([] , True)
  erasedVariableUseConsumesNoRuntimeQuantity = refl

  @0 hiddenSetParameterIsATypeIndex :
    collectTypeIdxs zero
      (record { fst = Refl.primShowQName (quote Nat) ; snd =
        arg (arg-info hidden (modality relevant quantity-ω))
          (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) []))) } ∷ [])
      ≡ zero ∷ []
  hiddenSetParameterIsATypeIndex = refl

  @0 hiddenTypeArgumentConsumesNoRuntimeQuantity :
    auditElimsVec [] [] (zero ∷ []) False
      (arg (arg-info hidden (modality relevant quantity-ω))
        (var zero []) ∷ [])
      ≡ ([] , True)
  hiddenTypeArgumentConsumesNoRuntimeQuantity = refl

  @0 visibleUseOfTypeParameterRemainsComputational :
    auditTermVec [] [] (zero ∷ []) False (var zero [])
      ≡ (suc zero ∷ [] , True)
  visibleUseOfTypeParameterRemainsComputational = refl



  mutual
    noOccIn : Name -> Term -> Bool
    noOccIn d (var _ es) = noOccInArgs d es
    noOccIn d (con c es) = not (primQNameEquality d c) && noOccInArgs d es
    noOccIn d (def f es) = not (primQNameEquality d f) && noOccInArgs d es
    noOccIn d (lam _ (Refl.abs _ b)) = noOccIn d b
    noOccIn d (Refl.pi (arg _ a) (Refl.abs _ b)) = noOccIn d a && noOccIn d b
    noOccIn _ (lit _) = True
    noOccIn _ (agda-sort _) = True
    noOccIn _ _ = False

    noOccInArgs : Name -> List (Arg Term) -> Bool
    noOccInArgs _ [] = True
    noOccInArgs d (arg info t ∷ es) =
      if isRuntimeArg info then noOccIn d t && noOccInArgs d es else noOccInArgs d es

    posField : Name -> Term -> Bool
    posField d (Refl.pi (arg info dom) (Refl.abs _ cod)) =
      if isErasedDomain (arg info dom)
        then posField d cod
        else noOccIn d dom && posField d cod
    posField _ t = auditValType t

    auditStrictlyPositive : Name -> Refl.Type -> Bool
    auditStrictlyPositive d (Refl.pi (arg info dom) (Refl.abs _ cod)) =
      if isErasedDomain (arg info dom)
        then auditStrictlyPositive d cod
        else posField d dom && auditStrictlyPositive d cod
    auditStrictlyPositive _ t = auditValType t

    auditValType : Term -> Bool
    auditValType (var _ es) = auditValTypeArgs es
    auditValType (def _ es) = auditValTypeArgs es
    auditValType (con _ es) = auditValTypeArgs es
    -- Thunk is indexed by a size-indexed type family; inspect its body rather
    -- than rejecting the lambda as an opaque runtime value.
    auditValType (lam _ (Refl.abs _ body)) = auditValType body
    auditValType (lit _)    = True
    auditValType (agda-sort _) = True
    auditValType (Refl.pi (arg info d) (Refl.abs _ c)) with isErasedDomain (arg info d)
    ... | True  = auditValType c
    ... | False = auditValType d && auditValType c
    auditValType _ = False

    auditValTypeArgs : List (Arg Term) -> Bool
    auditValTypeArgs [] = True
    auditValTypeArgs (arg info t ∷ es) =
      if isRuntimeArg info && not (isUniverseLevelTerm t)
        then auditValType t && auditValTypeArgs es
        else auditValTypeArgs es

    isLevelTypeDomain : Term -> Bool
    isLevelTypeDomain (def nm []) = primQNameEquality nm (quote Agda.Primitive.Level)
    isLevelTypeDomain _ = False

    isDataTypeParameterDomain : Term -> Bool
    isDataTypeParameterDomain = isSortOrLevel

    isCopyableDataFieldType :
      Name -> List Nat -> List Nat -> List Nat -> Term -> Bool
    isCopyableDataFieldType _ _ _ _ ty =
      not (typeContainsTypeIn [] ty)

    {-
      Each runtime field is checked by the same hereditary Type-occurrence scan.
      Generic parameters are conditional in the datatype declaration; each
      instantiated use is checked again in its actual binder context.
    -}
    auditCopyableDataFields :
      Name -> Nat -> List Nat -> List Nat -> Refl.Type -> Bool
    auditCopyableDataFields owner (suc parameters) typeParams levelParams
      (Refl.pi (arg _ dom) (Refl.abs _ cod)) =
        if isLevelTypeDomain dom
          then auditCopyableDataFields owner (suc parameters)
            (map suc typeParams) (zero ∷ map suc levelParams) cod
        else if isDataTypeParameterDomain dom
          then auditCopyableDataFields owner parameters
            (zero ∷ map suc typeParams) (map suc levelParams) cod
        else auditCopyableDataFields owner parameters
          (map suc typeParams) (map suc levelParams) cod
    auditCopyableDataFields owner zero typeParams levelParams
      (Refl.pi (arg info dom) (Refl.abs _ cod)) =
        if isRuntimeArg info
          then isCopyableDataFieldType owner typeParams levelParams [] dom &&
               auditCopyableDataFields owner zero
                 (map suc typeParams) (map suc levelParams) cod
          else auditCopyableDataFields owner zero
            (map suc typeParams) (map suc levelParams) cod
    auditCopyableDataFields _ _ _ _ _ = True

    refsValTypeAcc : Term -> List Name -> List Name
    refsValTypeAcc (var _ es) rest = refsTypeArgsAcc es rest
    refsValTypeAcc (def d es) rest = d ∷ refsTypeArgsAcc es rest
    refsValTypeAcc (con c es) rest = c ∷ refsTypeArgsAcc es rest
    refsValTypeAcc (Refl.pi (arg info d) (Refl.abs _ c)) rest
      with isErasedDomain (arg info d)
    ... | True  = refsValTypeAcc c rest
    ... | False = refsValTypeAcc d (refsValTypeAcc c rest)
    refsValTypeAcc _ rest = rest

    refsTypeArgsAcc : List (Arg Term) -> List Name -> List Name
    refsTypeArgsAcc [] rest = rest
    refsTypeArgsAcc (arg info t ∷ es) rest =
      if isRuntimeArg info
        then refsValTypeAcc t (refsTypeArgsAcc es rest)
        else refsTypeArgsAcc es rest

    refsPolTypeAcc : Refl.Type -> List Name -> List Name
    refsPolTypeAcc (Refl.pi (arg info d) (Refl.abs _ c)) rest
      with isErasedDomain (arg info d)
    ... | True  = refsPolTypeAcc c rest
    ... | False = refsValTypeAcc d (refsPolTypeAcc c rest)
    refsPolTypeAcc (var _ es) rest = refsTypeArgsAcc es rest
    refsPolTypeAcc (def d es) rest = d ∷ refsTypeArgsAcc es rest
    refsPolTypeAcc (con c es) rest = c ∷ refsTypeArgsAcc es rest
    refsPolTypeAcc _ rest = rest

    refsPolType : Refl.Type -> List Name
    refsPolType ty = refsPolTypeAcc ty []

  @0 networkShapeIsReusableData :
    typeSize (def (quote NetworkShape) []) ≡ small
  networkShapeIsReusableData = refl

  @0 hyperIsReusableData :
    typeSize (def (quote Hyper) []) ≡ small
  hyperIsReusableData = refl

  @0 intIsReusableData :
    typeSize (def (quote Int) []) ≡ small
  intIsReusableData = refl

  @0 wordIsReusableData :
    typeSize (def (quote Word) []) ≡ small
  wordIsReusableData = refl

  @0 boolFnToTypeSizeIsBig :
    typeSize
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Bool) []))
        (Refl.abs (Refl.primShowQName (quote Int))
          (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) []))))) ≡ big
  boolFnToTypeSizeIsBig = refl

  -- Regression for the networkShapeValid class of rejections: 'unknown'
  -- placeholders in non-visible (instance/hidden) compiler-managed slots
  -- carry no runtime trace and must be skipped, not audited.
  @0 unknownInInstanceSlotIsSkipped :
    auditElimsVec [] [] [] False
      (arg (arg-info instance′ (modality relevant quantity-ω))
        unknown ∷ []) ≡ ([] , True)
  unknownInInstanceSlotIsSkipped = refl

  @0 thunkWithErasedSizeIndexIsCopyable :
    isCopyableDataType
      (def (quote Haskell.Prim.Thunk.Thunk)
        (arg (arg-info hidden (modality relevant quantity-ω))
          (def (quote Agda.Primitive.lzero) []) ∷
         arg (arg-info visible (modality relevant quantity-ω))
          (lam visible
            (Refl.abs (Refl.primShowQName (quote Nat))
              (def (quote NatRangeStream)
                (arg (arg-info visible (modality relevant quantity-0))
                  (var (suc zero) []) ∷ [])))) ∷
         arg (arg-info visible (modality relevant quantity-0))
          (def (quote ∞) []) ∷ [])) ≡ True
  thunkWithErasedSizeIndexIsCopyable = refl


  @0 emptyIsReusableData :
    isCopyableDataType (def (quote ⊥) []) ≡ True
  emptyIsReusableData = refl

  @0 listOfIntsIsReusableData :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (def (quote Int) []) ∷ [])) ≡ True
  listOfIntsIsReusableData = refl

  @0 listOfParamStatesIsReusableData :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (def (quote ParamState) []) ∷ [])) ≡ True
  listOfParamStatesIsReusableData = refl

  @0 listOfUnlistedConstraintIsNotReusable :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (def (quote IsTrue) []) ∷ [])) ≡ False
  listOfUnlistedConstraintIsNotReusable = refl

  @0 listOfSmallFunctionsIsReusableData :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (Refl.pi
            (arg (arg-info visible (modality relevant quantity-ω))
              (def (quote Int) []))
            (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Bool) []))) ∷ [])) ≡ True
  listOfSmallFunctionsIsReusableData = refl

  @0 smallFunctionValuedFieldIsData :
    isCopyableDataFieldType (quote Int) [] [] []
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Int) []))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Bool) []))) ≡ True
  smallFunctionValuedFieldIsData = refl

  @0 higherOrderSmallPiIsReusable :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Int) []))
        (Refl.abs (Refl.primShowQName (quote Int))
          (Refl.pi
            (arg (arg-info visible (modality relevant quantity-ω))
              (def (quote Bool) []))
            (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Integer) []))))) ≡ True
  higherOrderSmallPiIsReusable = refl

  @0 IntFunctionToBoolIsSmall :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Int) []))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Bool) []))) ≡ True
  IntFunctionToBoolIsSmall = refl

  @0 BoolFunctionToTypeIsBig :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Bool) []))
        (Refl.abs (Refl.primShowQName (quote Int))
          (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) []))))) ≡ False
  BoolFunctionToTypeIsBig = refl

  @0 lambdaFamilyUsingUnknownBinderIsBig :
    isCopyableDataType
      (lam visible
        (Refl.abs (Refl.primShowQName (quote Int)) (var zero []))) ≡ False
  lambdaFamilyUsingUnknownBinderIsBig = refl

  @0 unusedUnknownLambdaDomainIsStillBig :
    isCopyableDataType
      (lam visible
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Nat) []))) ≡ False
  unusedUnknownLambdaDomainIsStillBig = refl

  @0 UniverseDomainMakesDependentFunctionBig :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) []))))
        (Refl.abs (Refl.primShowQName (quote Int))
          (Refl.pi
            (arg (arg-info visible (modality relevant quantity-ω))
              (var zero []))
            (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Bool) []))))) ≡ False
  UniverseDomainMakesDependentFunctionBig = refl

  @0 relevantUniverseDomainIsNotErased :
    isErasedDomain
      (arg (arg-info visible (modality relevant quantity-ω))
        (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) [])))) ≡ False
  relevantUniverseDomainIsNotErased = refl

  @0 erasedUniverseDomainIsErased :
    isErasedDomain
      (arg (arg-info visible (modality relevant quantity-0))
        (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) [])))) ≡ True
  erasedUniverseDomainIsErased = refl

  @0 irrelevantUniverseDomainIsErased :
    isErasedDomain
      (arg (arg-info visible (modality Refl.irrelevant quantity-ω))
        (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) [])))) ≡ True
  irrelevantUniverseDomainIsErased = refl

  @0 universePiRemainsAffine :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) []))))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Int) []))) ≡ False
  universePiRemainsAffine = refl

  @0 dependentSmallPiIndexIsReusable :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Nat) []))
        (Refl.abs (Refl.primShowQName (quote Int))
          (def (quote NatRangeStream)
            (arg (arg-info visible (modality relevant quantity-0))
              (var zero []) ∷ [])))) ≡ True
  dependentSmallPiIndexIsReusable = refl

  @0 successorDependentSmallPiIndexIsReusable :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (def (quote Nat) []))
        (Refl.abs (Refl.primShowQName (quote Int))
          (def (quote NatRangeStream)
            (arg (arg-info visible (modality relevant quantity-0))
              (con (quote suc)
                (arg (arg-info visible (modality relevant quantity-ω))
                  (var zero []) ∷ [])) ∷ [])))) ≡ True
  successorDependentSmallPiIndexIsReusable = refl
  @0 erasedUniversePiStillMentionsType :
    isCopyableDataType
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-0))
          (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) []))))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Int) []))) ≡ False
  erasedUniversePiStillMentionsType = refl

  @0 SetTypeParameterMakesDependentElementBig :
    copyableTelDomains
      ( record { fst = Refl.primShowQName (quote Nat) ; snd =
          arg (arg-info visible (modality relevant quantity-ω))
            (agda-sort (Refl.set (def (quote Agda.Primitive.lzero) []))) }
      ∷ record { fst = Refl.primShowQName (quote Int) ; snd =
          arg (arg-info visible (modality relevant quantity-ω))
            (var zero []) }
      ∷ []) ≡ False ∷ False ∷ []
  SetTypeParameterMakesDependentElementBig = refl

  @0 LargerSetTypeUsesSameOccurrenceBoundary :
    copyableTelDomains
      ( record { fst = Refl.primShowQName (quote Nat) ; snd =
          arg (arg-info visible (modality relevant quantity-ω))
            (agda-sort
              (Refl.set
                (def (quote Agda.Primitive.lsuc)
                  (arg (arg-info visible (modality relevant quantity-ω))
                    (def (quote Agda.Primitive.lzero) []) ∷ [])))) }
      ∷ record { fst = Refl.primShowQName (quote Int) ; snd =
          arg (arg-info visible (modality relevant quantity-ω))
            (var zero []) }
      ∷ []) ≡ False ∷ False ∷ []
  LargerSetTypeUsesSameOccurrenceBoundary = refl

  @0 typeValuesAreNotReusableData :
    isCopyableDataType
      (def (quote List)
        (arg (arg-info hidden (modality relevant quantity-0))
          (agda-sort (Refl.lit zero)) ∷ [])) ≡ False
  typeValuesAreNotReusableData = refl

  @0 typeValuedRuntimeFieldIsNotData :
    auditCopyableDataFields (quote Int) zero [] []
      (Refl.pi
        (arg (arg-info visible (modality relevant quantity-ω))
          (agda-sort (Refl.lit zero)))
        (Refl.abs (Refl.primShowQName (quote Int)) (def (quote Int) []))) ≡ False
  typeValuedRuntimeFieldIsNotData = refl

  isTypeUniverseSort : Refl.Sort -> Bool
  isTypeUniverseSort (Refl.set _) = True
  isTypeUniverseSort (Refl.lit _) = True
  isTypeUniverseSort (Refl.inf _) = True
  isTypeUniverseSort _ = False

  isTypeUniverseTerm : Term -> Bool
  isTypeUniverseTerm (agda-sort sort) = isTypeUniverseSort sort
  isTypeUniverseTerm _ = False

  isDataTypeSig : Refl.Type -> Bool
  isDataTypeSig (Refl.pi (arg _ dom) (Refl.abs _ cod)) =
    auditValType dom && isDataTypeSig cod
  isDataTypeSig (agda-sort sort) = isTypeUniverseSort sort
  isDataTypeSig _ = False

  typeParameterCount : Refl.Type -> Nat
  typeParameterCount (Refl.pi (arg _ dom) (Refl.abs _ cod)) with isLevelTypeDomain dom
  ... | True  = typeParameterCount cod
  ... | False = suc (typeParameterCount cod)
  typeParameterCount _ = zero

  validateDeclaredConstructor : Name -> Name -> TC ⊤
  validateDeclaredConstructor owner ctor =
    getDefinition owner
      >>=TC \ definition -> checkOwner definition
    where
      checkOwner : Definition -> TC ⊤
      checkOwner (data-type _ constructors) =
        if nameMember ctor constructors
          then returnTC tt
          else typeError
            (Refl.nameErr ctor ∷ [])
      checkOwner (record-type recordCtor _) =
        if primQNameEquality ctor recordCtor
          then returnTC tt
          else typeError
            (Refl.nameErr ctor ∷ [])
      checkOwner _ =
        typeError
          (Refl.nameErr owner ∷ [])

  validateCopyableDataConstructors : Name -> Nat -> List Name -> TC ⊤
  validateCopyableDataConstructors _ _ [] = returnTC tt
  validateCopyableDataConstructors owner parameters (ctor ∷ ctors) =
    getType ctor
      >>=TC \ ty ->
        if auditStrictlyPositive owner ty &&
           auditCopyableDataFields owner parameters [] [] ty
          then validateCopyableDataConstructors owner parameters ctors
          else typeError (Refl.nameErr ctor ∷ [])

  validateCopyableDataType : Name -> TC ⊤
  validateCopyableDataType fn =
    getDefinition fn
      >>=TC \ definition -> caseDefinition definition
    where
      caseDefinition : Definition -> TC ⊤
      caseDefinition (data-type parameters cs) =
        getType fn
          >>=TC \ ty ->
            if isDataTypeSig ty
              then validateCopyableDataConstructors fn parameters cs
              else typeError (Refl.nameErr fn ∷ [])
      caseDefinition (record-type ctor _) =
        getType fn
          >>=TC \ ty ->
            if isDataTypeSig ty
              then validateCopyableDataConstructors fn (typeParameterCount ty) (ctor ∷ [])
              else typeError (Refl.nameErr fn ∷ [])
      caseDefinition axiom =
        getType fn
          >>=TC \ ty ->
            if nameMember fn (reusableDataTypes learnerBendManifest) && isTypeUniverseTerm ty
              then returnTC tt
              else typeError (Refl.nameErr fn ∷ [])
      caseDefinition prim-fun =
        getType fn
          >>=TC \ ty ->
            if nameMember fn (reusableDataTypes learnerBendManifest) && isTypeUniverseTerm ty
              then returnTC tt
              else typeError (Refl.nameErr fn ∷ [])
      caseDefinition (function _) =
        typeError (Refl.nameErr fn ∷ [])
      caseDefinition (data-cons _ _) =
        typeError (Refl.nameErr fn ∷ [])

  isTypeHead : Name -> Term -> Bool
  isTypeHead expected (def actual []) = primQNameEquality expected actual
  isTypeHead _ _ = False

  isWordConversionType : Refl.Type -> Bool
  isWordConversionType
    (Refl.pi (arg _ domain) (Refl.abs _ codomain)) =
      (isTypeHead (quote Word) domain && isTypeHead (quote Nat) codomain) ||
      (isTypeHead (quote Nat) domain && isTypeHead (quote Word) codomain)
  isWordConversionType _ = False

  auditPolType : Refl.Type -> Bool
  auditPolType (Refl.pi (arg info d) (Refl.abs _ c)) with isErasedDomain (arg info d)
  ... | True  = auditPolType c
  ... | False = auditValType d && auditPolType c
  auditPolType (var _ es) = auditValTypeArgs es
  auditPolType (def _ es) = auditValTypeArgs es
  auditPolType (con _ es) = auditValTypeArgs es
  auditPolType (lit _)    = True
  auditPolType _          = False

  {-
    A completed helper may be shared; only references into the active path
    constitute a mutual-recursion back edge.
  -}
  -- Reset the TC state after each audited node: the walk is a pure
  -- query/fail metaprogram (nothing needs to persist), and resetting per
  -- node is what keeps a several-hundred-node closure walk flat on a
  -- 4 GB box (the DFS version's committed state grew linearly and
  -- OOM'd before the closure finished).
  commitNode :
    TC (List (List Occur) × List Name) ->
    TC (List (List Occur) × List Name)
  commitNode m =
    runSpeculative
      (m >>=TC \ r -> returnTC (record { fst = r ; snd = False }))

  auditSingleFn : List Name -> Name -> TC (List (List Occur) × List Name)
  auditSingleFn wl fn =
    getDefinition fn >>=TC caseDef
    where
      caseFunction : Definition -> TC (List (List Occur) × List Name)
      caseFunction (function clauses) =
        getType fn >>=TC \ ty ->
          let (occs , affineOK) = auditTopClauses wl (isPrimitiveCopyBoundary fn) clauses
              refs = _++_ (refsClauses clauses) (refsPolType ty)
              polOK = auditPolType ty
          in if not polOK then
               typeError (Refl.nameErr fn ∷ [])
             else if not affineOK then
               (quoteTC (firstClauseBody clauses) >>=TC \ qb ->
                 typeError (Refl.nameErr fn ∷
                   Refl.termErr (lit (nat (diagFirstClause wl (isPrimitiveCopyBoundary fn) clauses))) ∷
                   Refl.termErr qb ∷
                   map Refl.nameErr
                     (auditTermShapeBadClauses wl [] [] clauses)))
             else returnTC (occs , refs)
      caseFunction _ = typeError (Refl.nameErr fn ∷ [])

      caseDef : Definition -> TC (List (List Occur) × List Name)
      caseDef definition@(function _) =
        caseFunction definition
        -- (2026-12-31) withReconstructed dropped; the re-fetch of
        -- getDefinition here was redundant (the outer auditSingleFn fetch
        -- already holds it) and doubled the retained big-term state of
        -- the closure walk.  The networkShapeValid rejection is fixed by
        -- the unknown/meta skip in non-visible argument slots; the walk
        -- itself remains memory-bound on a 4 GB box.
      caseDef (data-type _ cs) =
        if isAgda2HsErasedConstraint fn
          then returnTC ([] , cs)
          else if nameMember fn (reusableDataTypes learnerBendManifest) ||
                  trustedInstance fn
            then validateCopyableDataType fn >>TC returnTC ([] , cs)
            else typeError (Refl.nameErr fn ∷ [])
      caseDef (record-type c _) =
        if nameMember fn (reusableDataTypes learnerBendManifest)
          then validateCopyableDataType fn >>TC returnTC ([] , c ∷ [])
          else typeError (Refl.nameErr fn ∷ [])
      caseDef (data-cons d _) =
        if nameMember d (reusableDataTypes learnerBendManifest) ||
           isAgda2HsErasedConstraint d || trustedInstance d
          then
            (validateDeclaredConstructor d fn >>TC
              (getType fn >>=TC \ ty ->
                -- Class-dictionary constructors (trusted instances) are
                -- compiler-managed dictionaries: their field telescopes
                -- carry Type-valued proof fields and unquoted implicit
                -- slots, so they are leaves here rather than learner data
                -- constructors subject to the strict-positivity walk.
                if trustedInstance d || auditStrictlyPositive d ty
                  then returnTC ([] , removeName d (refsPolType ty))
                  else typeError (Refl.nameErr fn ∷ [])))
          else typeError (Refl.nameErr d ∷ [])
      caseDef axiom =
        if trustedInstance fn
          then returnTC ([] , [])
          else getType fn >>=TC \ ty ->
            if (nameMember fn (reusableDataTypes learnerBendManifest) || isUniverseTypeName fn) && isTypeUniverseTerm ty
              then returnTC ([] , [])
              else typeError (Refl.nameErr fn ∷ [])
      caseDef prim-fun =
        if trustedPrimitive fn
          then returnTC ([] , [])
          else getType fn >>=TC \ ty ->
            if isWordConversionType ty ||
               ((nameMember fn (reusableDataTypes learnerBendManifest) ||
                 isUniverseTypeName fn) && isTypeUniverseTerm ty)
              then returnTC ([] , [])
              else typeError (Refl.nameErr fn ∷ [])

  {-
    Worklist closure walk (2026-12-31 refactor). The previous DFS
    (auditClosure/auditRefs) nested fuel-deep TC continuations, and the
    retained per-level state OOM'd the 4 GB box before the full runtime
    closure could finish. This flat queue walk audits exactly one node per
    step: each step's continuation is small, so the walk's memory is the
    seen set plus the queue, and the transitive closure is covered in the
    same way. The BFS relaxation is deliberate: references to
    already-completed helpers are accepted for every node (the DFS only
    allowed them outside its active path), which does not weaken the
    per-function affine certificates -- mutual-recursion back edges now
    simply audit both endpoints once instead of rejecting the edge.
  -}
  collectRootUses :
    List Name -> List Name ->
    TC (List BendFunctionCertificate × List Name)
  collectRootUses _ [] = returnTC ([] , [])
  collectRootUses wl (fn ∷ roots) =
    commitNode (auditSingleFn wl fn) >>=TC \ (uses , refs) ->
      collectRootUses wl roots >>=TC \ (rest , queue) ->
        returnTC
          ( mkBendFunctionCertificate fn uses ∷ rest
          , _++_ refs queue
          )

  auditWorklist : Nat -> List Name -> List Name -> List Name -> TC (List Name)
  auditWorklist fuel _ seen [] = returnTC seen
  auditWorklist fuel wl seen (fn ∷ queue) =
    if nameMember fn seen
      then auditWorklist fuel wl seen queue
    else if isLeafAllowed wl fn fn
      then auditWorklist fuel wl (fn ∷ seen) queue
    else auditNode fuel wl seen fn queue
    where
      auditNode : Nat -> List Name -> List Name -> Name -> List Name -> TC (List Name)
      auditNode zero _ seen _ [] = returnTC seen
      auditNode zero _ _ _ (_ ∷ _) =
        typeError (Refl.nameErr (quote learnerBendManifest) ∷ [])
      auditNode (suc fuel) wl seen fn queue =
        commitNode (auditSingleFn wl fn) >>=TC \ (_ , refs) ->
          auditWorklist fuel wl (fn ∷ seen) (_++_ refs queue)

  buildBendCertificate : Name -> TC ⊤
  buildBendCertificate certificateName =
    collectRootUses (map snd (copyPolicy learnerBendManifest)) (runtimeRoots learnerBendManifest) >>=TC \ (rootCertificates , rootRefs) ->
      auditWorklist 4096 (map snd (copyPolicy learnerBendManifest)) (runtimeRoots learnerBendManifest) rootRefs >>=TC \ closure ->
      auditWorklist 4096 (map snd (copyPolicy learnerBendManifest)) [] (cotangentRoots learnerBendManifest) >>=TC \ cotangentClosure ->
      quoteTC rootCertificates >>=TC \ qRoots ->
      quoteTC closure >>=TC \ qClosure ->
      quoteTC cotangentClosure >>=TC \ qCotangentClosure ->
        defineFun certificateName
          (clause [] []
            (con (quote mkBendCertificate)
              (arg (arg-info visible (modality relevant quantity-0)) qRoots ∷
               arg (arg-info visible (modality relevant quantity-0)) qClosure ∷
               arg (arg-info visible (modality relevant quantity-0)) qCotangentClosure ∷ []))
           ∷ [])


open ReflectionAudit public

@0 learnerBendCertificate : BendCertificate
unquoteDef learnerBendCertificate = buildBendCertificate learnerBendCertificate
