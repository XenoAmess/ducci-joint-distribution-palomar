module
public import CountChecks
public import LargeExample
@[expose] public section

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.OrbitSupport Ducci.Trace Ducci.LargeExample Function Finset

section Tracing
variable {m n i h e d : ℕ} [NeZero m] [NeZero n] {x : Word m n}

omit [NeZero m] [NeZero n] in
/-- Verification and scope, a return after the prescribed time. -/
theorem traceCumulativeIff (pair : HasPair x i e) (pos : 0 < d) :
    step^[h+d] x = step^[h] x ↔ i ≤ h ∧ e ∣ d :=
  Ducci.Trace.cumulative_iff pair pos

/-- Verification and scope, sum over earlier heights and divisor periods. -/
theorem traceCumulativeEq (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    cumulative m n h d = ∑ i ∈ range (h+1), ∑ e ∈ d.divisors, jointCount m n i e :=
  Ducci.Trace.cumulative_eq m n h d hd

/-- Verification and scope, separating a single height. -/
theorem traceLayerEq (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    difference m n h d = ∑ e ∈ d.divisors, jointCount m n h e :=
  Ducci.Trace.layer_eq m n h d hd

/-- Verification and scope, subtraction of proper divisor counts. -/
theorem traceInversion (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    jointCount m n h d = difference m n h d -
      ∑ e ∈ d.divisors.erase d, jointCount m n h e :=
  Ducci.Trace.inversion m n h d hd

/-- Verification and scope, sizes of the general and dyadic test families. -/
theorem traceSystemsTotal :
    systems.length = 139 ∧ (systems.map (fun u => u.1^u.2)).sum = 949307 ∧
    dyadic.length = 9 ∧ (dyadic.map (fun u => (2^u.1)^(3*2^u.2))).sum = 307848 :=
  Ducci.Trace.systems_total

/-- Verification and scope, numbers of labelled starts from the word spaces. -/
theorem traceStartsTotal :
    (systems.map (fun u => Nat.card (Word u.1 u.2))).sum = 949307 ∧
    (dyadic.map (fun u => Nat.card (Word (2^u.1) (3*2^u.2)))).sum = 307848 :=
  Ducci.Trace.starts_total

/-- Verification and scope, number of power tests and precision pairs. -/
theorem tracePowerTests :
    ((([2,3,5,7,11].flatMap powers).map Prod.snd).sum = 525) ∧ 525*6 = 3150 :=
  Ducci.Trace.power_tests

/-- Verification and scope, divisor counts for coprime factors. -/
theorem traceProductCount {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).divisors.card = a.divisors.card * b.divisors.card :=
  Ducci.Trace.product_count h ha hb

/-- Verification and scope, divisor count of a prime power. -/
theorem tracePowerCount (p k : ℕ) (hp : p.Prime) : (p^k).divisors.card = k+1 :=
  Ducci.Trace.power_count p k hp

/-- Verification and scope, divisor counts for the six direct tables. -/
theorem traceSixSizes :
    (6:ℕ).divisors.card = 4 ∧ (60:ℕ).divisors.card = 12 ∧
    (10368:ℕ).divisors.card = 40 ∧ (10800:ℕ).divisors.card = 60 ∧
    (486:ℕ).divisors.card = 12 ∧ (1193556:ℕ).divisors.card = 48 :=
  Ducci.Trace.six_sizes

/-- Verification and scope, combined size of the direct tables. -/
theorem traceDirectCells :
    ((2+2)*(6:ℕ).divisors.card + (3+2)*(60:ℕ).divisors.card +
     (14+2)*(10368:ℕ).divisors.card + (9+2)*(10800:ℕ).divisors.card +
     (27+2)*(486:ℕ).divisors.card + (4+2)*(1193556:ℕ).divisors.card) = 2012 :=
  Ducci.Trace.direct_cells

end Tracing

section Field
variable {K : Type} [Field K]

/-- Verification and scope, finding a root outside two smaller root sets. -/
theorem countLargeAway {n a b : ℕ} (z : Roots K n) (ha : 0 < a) (hb : 0 < b) (lt : a+b < n) :
    ∃ x : K, x^n = 1 ∧ x^a ≠ 1 ∧ x^b ≠ 1 :=
  Ducci.LargeExample.away z ha hb lt

/-- Verification and scope, a Frobenius identity for translated roots. -/
theorem countLargeRelation {x : K} {p r : ℕ} (hp : p.Prime) (hz : (p:K) = 0)
    (hx : x^(r+2) = 1) (ne : x ≠ -1) (i : ℕ) (hi : r+1 = p^i) :
    (1+x)^r * x = 1 :=
  Ducci.LargeExample.relation hp hz hx ne i hi

/-- Verification and scope, relating orders before and after translation. -/
theorem countLargePeriodLink {x y : K} {r : ℕ} (eq : y^r*x = 1) (k : ℕ) :
    y^(r*k) = 1 ↔ x^k = 1 :=
  Ducci.LargeExample.period_link eq k

/-- Verification and scope, ruling out a square equal to one. -/
theorem countLargeSquareNe {x : K} (ne : x ≠ -1) (n : x ≠ 1) : x^2 ≠ 1 :=
  Ducci.LargeExample.square_ne ne n

section Three
variable [CharP K 3]

/-- Verification and scope, order of two in characteristic three. -/
theorem countLargeOrderTwo : orderOf (1+(1:K)) = 2 :=
  Ducci.LargeExample.order_two (K := K)

/-- Verification and scope, possible orders from tenth roots. -/
theorem countLargeThreeUpper {x : K} (hx : x^10 = 1) (ne : x ≠ -1) :
    orderOf (1+x) ∈ ({2,10,20,40,80} : Finset ℕ) :=
  Ducci.LargeExample.three_upper hx ne

/-- Verification and scope, an order of eighty in characteristic three. -/
theorem countLargeThreeEighty (z : Roots K 10) :
    ∃ x : K, x^10 = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = 80 :=
  Ducci.LargeExample.three_eighty z

end Three

section Five
variable [CharP K 5]

/-- Verification and scope, order of two in characteristic five. -/
theorem countLargeOrderFour : orderOf (1+(1:K)) = 4 :=
  Ducci.LargeExample.order_four (K := K)

/-- Verification and scope, possible orders from sixth roots. -/
theorem countLargeFiveUpper {x : K} (hx : x^6 = 1) (ne : x ≠ -1) :
    orderOf (1+x) ∈ ({4,6,12,24} : Finset ℕ) :=
  Ducci.LargeExample.five_upper hx ne

/-- Verification and scope, an order of six in characteristic five. -/
theorem countLargeFiveSix (z : Roots K 6) :
    ∃ x : K, x^6 = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = 6 :=
  Ducci.LargeExample.five_six z

end Five
end Field

/-- Verification and scope, prime factors of 5400. -/
theorem countLargePrimes : (5400:ℕ).primeFactors = {2,3,5} :=
  Ducci.LargeExample.primes

/-- Verification and scope, exact valuation with a prime-free cofactor. -/
theorem countLargeExponent {p r a n : ℕ} (hp : p.Prime) (eq : n = p^a*r)
    (nr : ¬ p ∣ r) (pos : r ≠ 0) : n.factorization p = a :=
  Ducci.LargeExample.exponent hp eq nr pos

/-- Verification and scope, valuations of length thirty. -/
theorem countLargeLength :
    (30:ℕ).factorization 2 = 1 ∧ (30:ℕ).factorization 3 = 1 ∧
      (30:ℕ).factorization 5 = 1 :=
  Ducci.LargeExample.length

/-- Verification and scope, precisions in modulus 5400. -/
theorem countLargePrecisions :
    (5400:ℕ).factorization 2 = 3 ∧ (5400:ℕ).factorization 3 = 3 ∧
      (5400:ℕ).factorization 5 = 2 :=
  Ducci.LargeExample.precisions

/-- Verification and scope, maximum height bound at modulus 5400. -/
theorem countLargeHeight : fullHeight 5400 30 = 9 :=
  Ducci.LargeExample.height

section OrbitData
open OddReturn
variable {n p a B : ℕ} (F : Setup p a n B)

/-- Verification and scope, coprimality of a translated order. -/
theorem traceBaseCoprime (u : F.Pt) : Nat.Coprime (orderOf (F.Y u)) p :=
  Ducci.OrbitSupport.Setup.base_coprime F u

/-- Verification and scope, positive finite depths. -/
theorem traceDepthPos (u : F.Pt) (k : ℕ) (eq : depth F.S F.Z F.W u.val = some k) : 0 < k :=
  Ducci.OrbitSupport.Setup.depth_pos F u k eq

def traceParam (u : F.Pt) : SupportOrbit := by
  classical
  exact {
    p := p
    prime := F.hp
    a := a
    precision := F.ha
    s := F.s
    size := 1
    nonempty := by decide
    base := orderOf (F.Y u)
    primeTo := traceBaseCoprime F u
    depth := if p = 2 then some 1 else depth F.S F.Z F.W u.val
    positive := by
      intro k hk
      split at hk
      · exact (Option.some.inj hk) ▸ Nat.one_pos
      · exact traceDepthPos F u k hk
    binaryDepth := fun e => ite_eq_left e
    cubic := decide (p = 2 ∧ F.X u ^ 2 + F.X u + 1 = 0)
    cubicPrime := fun h => (of_decide_eq_true h).1
    rational := decide (p ≠ 2 ∧ F.X u = F.X u ^ p)
    rationalOdd := fun h => (of_decide_eq_true h).1 }

def traceData (q : F.Orbits) : SupportOrbit :=
  { traceParam F q.out with
    size := Nat.card {u // F.orbit u = q}
    nonempty := Nat.card_pos_iff.mpr ⟨⟨⟨q.out, q.out_eq⟩⟩, inferInstance⟩ }

end OrbitData

def traceRecord {m n : ℕ} (T : Tables m n) (i : T.Index) : SupportOrbit := traceData (T i.1) i.2

def traceOffers {p a B : ℕ} (F : Setup p a 30 B) (d : ℕ) : Prop :=
  ∃ o : F.Orbits, (traceData F o).allowed d

section Orbit
variable {p a B : ℕ} (F : Setup p a 30 B)

/-- Verification and scope, orbit cutoffs at spatial valuation one. -/
theorem countLargeSizes (h : (30:ℕ).factorization p = 1) :
    F.b = 30/p ∧ ∀ o : F.Orbits, (traceData F o).cutoff = a :=
  Ducci.LargeExample.sizes F h

/-- Verification and scope, translated spatial roots and the orbit bases. -/
theorem countLargeBases (k : ℕ) :
    (∃ o : F.Orbits, (traceData F o).base = k) ↔
      ∃ x : F.S.R 1, x^F.b = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = k :=
  Ducci.LargeExample.bases F k

/-- Verification and scope, local periods obtained by multiplication by a prime power. -/
theorem countLargeOfferMul {k j : ℕ} (h : (30:ℕ).factorization p = 1)
    (base : ∃ x : F.S.R 1, x^F.b = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = k)
    (le : j ≤ a) : traceOffers F (k*p^j) :=
  Ducci.LargeExample.offer_mul F h base le

/-- Verification and scope, the three possible binary base orders. -/
theorem countLargeBaseTwo (F : Setup 2 a 30 B) (k : ℕ) :
    (∃ x : F.S.R 1, x^F.b = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = k) ↔
      k ∈ ({3,5,15} : Finset ℕ) :=
  Ducci.LargeExample.base_two F k

end Orbit

section Tables
variable (T : Tables 5400 30)

/-- Verification and scope, upper set for every orbit contribution. -/
theorem countLargeAllowedUpper (i : T.Index) (d : ℕ) (h : (traceRecord T i).allowed d) : d ∈ upper :=
  Ducci.LargeExample.allowed_upper T i d h

/-- Verification and scope, realization of the eleven generators. -/
theorem countLargeRealizable (k : ℕ) (h : k ∈ generators) :
    ∃ i : T.Index, (traceRecord T i).allowed k :=
  Ducci.LargeExample.realizable T k h

end Tables

/-- Verification and scope, the displayed partition of the sixty divisor candidates. -/
theorem countLargePartition : (10800:ℕ).divisors = present ∪ missing :=
  Ducci.LargeExample.partition

/-- Verification and scope, generation of every period by least common multiples. -/
theorem countLargeSeedTest : ∀ d ∈ present, 0 < d ∧ joinBelow generators d = d :=
  Ducci.LargeExample.seed_test

/-- Verification and scope, exclusion of the fourteen missing divisors. -/
theorem countLargeExcludeTest : ∀ d ∈ missing, ¬ d ∣ joinBelow upper d :=
  Ducci.LargeExample.exclude_test

/-- Verification and scope, divisibility of every local upper bound. -/
theorem countLargeCommonBound : ∀ k ∈ upper, k ∣ 10800 :=
  Ducci.LargeExample.common_bound

/-- Verification and scope, exact list of periods of words modulo 5400. -/
theorem countLargePeriods (d : ℕ) : (∃ x : Word 5400 30, ExactPeriod x d) ↔ d ∈ present :=
  Ducci.LargeExample.periods d

/-- Verification and scope, all positive cells at length thirty. -/
theorem countLargeSupport (h d : ℕ) :
    0 < jointCount 5400 30 h d ↔ h ≤ 9 ∧ d ∈ present :=
  Ducci.LargeExample.support h d

/-- Verification and scope, the operator identity after nine steps. -/
theorem countLargePower : (step : Word 5400 30 → Word 5400 30)^[9+10800] = step^[9] :=
  Ducci.LargeExample.power

/-- Verification and scope, exactly forty-six periods among sixty divisors. -/
theorem countLargeCounts :
    (Nat.divisors 10800).card = 60 ∧
      Nat.card {d : ℕ // d ∣ 10800 ∧ ∃ x : Word 5400 30, ExactPeriod x d} = 46 ∧
      Nat.card {d : ℕ // ∃ x : Word 5400 30, ExactPeriod x d} = 46 :=
  Ducci.LargeExample.counts


/-- Each tuple gives modulus, length, maximum height and common period. -/
abbrev TestSize := ℕ × ℕ × ℕ × ℕ

def tracedCases : List TestSize :=
  [(1,1,0,1), (1,2,0,1), (1,3,0,1), (1,4,0,1), (1,5,0,1),
   (1,6,0,1), (1,7,0,1), (1,8,0,1), (1,9,0,1), (1,10,0,1),
   (2,1,1,1), (2,2,2,1), (2,3,1,3), (2,4,4,1), (2,5,1,15),
   (2,6,2,6), (2,7,1,7), (2,8,8,1), (2,9,1,63), (2,10,2,30),
   (3,1,0,2), (3,2,1,2), (3,3,0,6), (3,4,1,8), (3,5,0,40),
   (3,6,3,6), (3,7,0,182), (3,8,1,8), (3,9,0,18), (3,10,1,80),
   (4,1,2,1), (4,2,3,1), (4,3,2,6), (4,4,6,1), (4,5,2,30),
   (4,6,3,12), (4,7,2,14), (4,8,12,1), (5,1,0,4), (5,2,1,4),
   (5,3,0,12), (5,4,1,4), (5,5,0,20), (5,6,1,24), (5,7,0,868),
   (6,1,1,2), (6,2,2,2), (6,3,1,6), (6,4,4,8), (6,5,1,120),
   (6,6,3,6), (7,1,0,3), (7,2,1,3), (7,3,0,6), (7,4,1,24),
   (7,5,0,240), (8,1,3,1), (8,2,4,1), (8,3,3,6), (8,4,8,1),
   (8,5,3,60), (9,1,0,6), (9,2,1,6), (9,3,0,18), (9,4,1,24),
   (9,5,0,120), (10,1,1,4), (10,2,2,4), (10,3,1,12), (10,4,4,4),
   (11,1,0,10), (11,2,1,10), (11,3,0,30), (11,4,1,40), (12,1,2,2),
   (12,2,3,2), (12,3,2,6), (12,4,6,8), (13,1,0,12), (13,2,1,12),
   (13,3,0,12), (13,4,1,12), (14,1,1,3), (14,2,2,3), (14,3,1,6),
   (14,4,4,24), (15,1,0,4), (15,2,1,4), (15,3,0,12), (15,4,1,8),
   (16,1,4,1), (16,2,5,1), (16,3,4,6), (16,4,10,1), (17,1,0,8),
   (17,2,1,8), (17,3,0,24), (18,1,1,6), (18,2,2,6), (18,3,1,18),
   (19,1,0,18), (19,2,1,18), (19,3,0,18), (20,1,2,4), (20,2,3,4),
   (20,3,2,12), (21,1,0,6), (21,2,1,6), (21,3,0,6), (25,1,0,20),
   (25,2,1,20), (25,3,0,60), (27,1,0,18), (27,2,1,18), (27,3,0,54),
   (28,1,2,3), (28,2,3,3), (28,3,2,6), (30,1,1,4), (30,2,2,4),
   (30,3,1,12), (35,1,0,12), (35,2,1,12), (35,3,0,12), (36,1,2,6),
   (36,2,3,6), (36,3,2,18), (45,1,0,12), (45,2,1,12), (49,1,0,21),
   (49,2,1,21), (63,1,0,6), (63,2,1,6), (72,1,3,6), (72,2,4,6),
   (81,1,0,54), (81,2,1,54), (105,1,0,12), (105,2,1,12)]

/-- The six independent tables, with the bounds used to enumerate cells. -/
def directCases : List TestSize :=
  [(12,3,2,6),
   (8,15,3,60),
   (5184,12,14,10368),
   (5400,30,9,10800),
   (81,18,27,486),
   (20892021712,3,4,1193556)]

/-- The standard basis word at the origin. -/
def pulse (m n : ℕ) : Word m n := fun i => if i = 0 then 1 else 0

def exactLimits (r : TestSize) : Prop :=
  let (m,n,H,L) := r
  0 < m ∧ 0 < n ∧ HasPair (pulse m n) H L ∧
    ∀ x : Word m n, ∀ h d, HasPair x h d → h ≤ H ∧ d ∣ L

/-- The tracing experiment includes periods through 32 as well as divisors. -/
def trialPeriods (L : ℕ) : List ℕ :=
  ((List.range (max L 32)).map (· + 1)).filter (fun j => j ≤ 32 ∨ j ∣ L)

def directSize (r : TestSize) : ℕ := (r.2.2.1+2)*r.2.2.2.divisors.card

/-- Verification and scope, powers of the map from the orbit of one basis word. -/
theorem tracePulseExpansion {m n : ℕ} [NeZero n] (x : Word m n) (k : ℕ) (j : ZMod n) :
    step^[k] x j = ∑ i, x i * step^[k] (pulse m n) (j-i) := by
  induction k generalizing j with
  | zero => simp [pulse, sub_eq_zero, mul_ite]
  | succ k ih =>
    simp only [iterate_succ_apply', step, mul_add, sum_add_distrib]
    rw [ih j,ih (j+1)]
    simp only [add_sub_right_comm j (1 : ZMod n)]

private def runStep (m : ℕ) (xs : List ℕ) : List ℕ := List.zipWith (fun x y => (x+y)%m) xs (xs.rotate 1)

private def testRow (m n k : ℕ) := (runStep m)^[k] ((List.range n).map (fun i => if i = 0 then 1%m else 0))

private def testSchedule (m n h d : ℕ) : Bool :=
  0 < m && 0 < n && 0 < d &&
  testRow m n (h+d) == testRow m n h &&
  (h == 0 || testRow m n (h-1+d) != testRow m n (h-1)) &&
  (List.range d).all (fun j => !(0 < j && j ∣ d && testRow m n (h+j) == testRow m n h))

private def encode {m n : ℕ} (x : Word m n) :=
  (List.range n).map (fun i : ℕ => (x (i : ZMod n)).val)

private theorem encode_inj {m n : ℕ} [NeZero m] [NeZero n] :
    Injective (encode (m := m) (n := n)) := by
  intro x y eq
  funext i
  apply ZMod.val_injective
  have e := congrArg (fun v : List ℕ => v[i.val]?) eq
  simpa [encode, List.getElem?_eq_getElem, i.val_lt] using e

private theorem encode_step {m n : ℕ} [NeZero m] [NeZero n] (x : Word m n) :
    encode (step x) = runStep m (encode x) := by
  apply List.ext_getElem (by simp [runStep, encode])
  intro i hi h
  have lt : i < n := by simpa [encode] using hi
  simp only [runStep, List.getElem_zipWith, List.getElem_rotate, encode, List.getElem_map,
    List.getElem_range, List.length_map, List.length_range, step, ZMod.val_add]
  rw [show (↑((i+1)%n) : ZMod n) = i+1 by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val, Nat.cast_add,Nat.cast_one]]

private theorem encode_pulse (m n : ℕ) [NeZero m] [NeZero n] (k : ℕ) :
    encode (step^[k] (pulse m n)) = testRow m n k := by
  have sem : Semiconj (encode (m:=m) (n:=n)) step (runStep m) := encode_step
  rw [sem.iterate_right k, testRow]
  congr 1
  unfold encode
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have eq : (i : ZMod n) = 0 ↔ i = 0 := by
    rw [← ZMod.val_eq_zero, ZMod.val_natCast_of_lt lt]
  by_cases h : i = 0 <;> simp [pulse,eq,h,ZMod.val_one_eq_one_mod]

private theorem test_sound (m n h d : ℕ) (ok : testSchedule m n h d) :
    exactLimits (m,n,h,d) := by
  simp only [testSchedule, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    Bool.or_eq_true,bne_iff_ne,List.all_eq_true,List.mem_range,Bool.not_eq_true',
    ← Bool.not_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hm,hn⟩,hd⟩,ret⟩,early⟩,small⟩ := ok
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  have same : step^[h+d] (pulse m n) = step^[h] (pulse m n) :=
    encode_inj (by rw [encode_pulse,encode_pulse,ret])
  obtain ⟨⟨i,e⟩,pair,_⟩ := hasPair_existsUnique m n (pulse m n)
  change HasPair (pulse m n) i e at pair
  obtain ⟨le,dv⟩ := (cumulative_iff pair hd).mp same
  have ih : i = h := by
    by_contra ne
    have f := (cumulative_iff (h := h-1) pair hd).mpr ⟨by omega,dv⟩
    have eq := congrArg encode f
    rw [encode_pulse,encode_pulse] at eq
    exact (early.resolve_left (by omega)) eq
  subst i
  have ed : e = d := by
    by_contra ne
    have lt : e < d := lt_of_le_of_ne (Nat.le_of_dvd hd dv) ne
    have f := (cumulative_iff (h := h) pair pair.1).mpr ⟨le_rfl,dvd_refl _⟩
    have eq := congrArg encode f
    rw [encode_pulse,encode_pulse] at eq
    exact small e lt ⟨⟨pair.1,dv⟩,eq⟩
  subst e
  refine ⟨hm,hn,pair,?_⟩
  intro x u v hx
  apply (cumulative_iff hx hd).mp
  funext j
  rw [tracePulseExpansion,tracePulseExpansion,same]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2800000 in
/-- Verification and scope, exact extremal height and period in all 139 systems. -/
theorem traceAllLimits :
    ∀ r ∈ tracedCases, exactLimits r := by
  have e : (tracedCases.all fun r => testSchedule r.1 r.2.1 r.2.2.1 r.2.2.2) = true :=
    by decide +kernel
  exact fun r h => test_sound _ _ _ _ (List.all_eq_true.mp e r h)

/-- Verification and scope, the trial periods have no repetitions. -/
theorem traceTrialPeriods {L : ℕ} (h : 0 < L) :
    (trialPeriods L).Nodup ∧
    ∀ d, d ∈ trialPeriods L ↔ 0 < d ∧ (d ≤ 32 ∨ d ∣ L) := by
  constructor
  · exact (List.nodup_range.map (fun a b e => Nat.succ.inj e)).filter _
  intro d
  simp only [trialPeriods,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,_,rfl⟩,e⟩
    exact ⟨Nat.succ_pos _,e⟩
  · rintro ⟨pos,e⟩
    refine ⟨⟨d-1,?_,by omega⟩,e⟩
    rcases e with le | dv
    · omega
    · have := Nat.le_of_dvd h dv
      omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- Verification and scope, the 139 system rows and their distinct period and cell counts. -/
theorem traceCellSchedule :
    tracedCases.map (fun r => (r.1,r.2.1)) = systems ∧
    systems.Nodup ∧ dyadic.Nodup ∧
    (tracedCases.map (fun r => (trialPeriods r.2.2.2).length)).sum = 4477 ∧
    (tracedCases.map (fun r => (r.2.2.1+2) * (trialPeriods r.2.2.2).length)).sum = 15589 := by
  decide +kernel

/-- Verification and scope, the six parameter sets and the number of cells in each. -/
theorem traceDirectSizes :
    directCases.length = 6 ∧
    directCases.map directSize = [16,60,640,660,348,288] ∧
    (directCases.map directSize).sum = 2012 := by
  have general (v : ℕ → ℕ) (a : v 6 = 4) (b : v 60 = 12) (c : v 10368 = 40)
      (d : v 10800 = 60) (e : v 486 = 12) (f : v 1193556 = 48) :
      let sz := fun r : TestSize => (r.2.2.1+2)*v r.2.2.2
      directCases.length = 6 ∧ directCases.map sz = [16,60,640,660,348,288] ∧
      (directCases.map sz).sum = 2012 := by
    intro sz
    have val : directCases.map sz = [16,60,640,660,348,288] := by
      simp only [directCases, List.map_cons, List.map_nil, sz, a,b,c,d,e,f]
    exact ⟨rfl,val,by rw [val]; rfl⟩
  obtain ⟨a,b,c,d,e,f⟩ := traceSixSizes
  exact general (fun L => L.divisors.card) a b c d e f

/-- Verification and scope, the exact common return law of every traced system. -/
theorem traceReturnIff {m n H L : ℕ} (r : (m,n,H,L) ∈ tracedCases) (h d : ℕ) (hd : 0 < d) :
    (step : Word m n → Word m n)^[h+d] = step^[h] ↔ H ≤ h ∧ L ∣ d := by
  obtain ⟨hm,hn,pair,all⟩ := traceAllLimits _ r
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  constructor
  · intro eq
    exact (cumulative_iff pair hd).mp (congrFun eq _)
  · rintro ⟨le,dv⟩
    funext x
    obtain ⟨⟨i,e⟩,hx,_⟩ := hasPair_existsUnique m n x
    obtain ⟨hi,he⟩ := all x i e hx
    exact (cumulative_iff hx hd).mpr ⟨hi.trans le,he.trans dv⟩

/-- Verification and scope, return counts for the dyadic cases and every odd multiplier. -/
theorem traceDyadicReturns (a s r u : ℕ) (hu : Odd u) :
    fixedCount (2^a) (3*2^s) (3*2^r*u) =
      2^(if r = 0 then 2*min a (s+1)
         else 2*a + ∑ j ∈ range (min s r), 2^(j+1) * min a (s+r+1-2*(j+1))) := by
  exact Ducci.F_cube a s r hu

/-- Verification and scope, the nine input tables with twelve layers and six odd multipliers. -/
theorem traceDyadicSize :
    dyadic.length * (List.range 12).length * ([1,3,5,7,11,105] : List ℕ).length = 648 ∧
    ∀ u ∈ ([1,3,5,7,11,105] : List ℕ), Odd u := by
  refine ⟨by rw [traceSystemsTotal.2.2.1]; rfl, ?_⟩
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Nat.odd_iff.mpr rfl

/-- Verification and scope, sharp height and period of the operator at modulus 5400. -/
theorem countLargeReturnIff (h d : ℕ) (hd : 0 < d) :
    (step : Word 5400 30 → Word 5400 30)^[h+d] = step^[h] ↔ 9 ≤ h ∧ 10800 ∣ d := by
  have pos : 0 < jointCount 5400 30 9 10800 := (countLargeSupport _ _).mpr ⟨le_rfl,by decide⟩
  obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp pos).1
  constructor
  · exact fun e => (cumulative_iff hx hd).mp (congrFun e x)
  · intro eq
    funext y
    obtain ⟨⟨a,b⟩,hy,_⟩ := hasPair_existsUnique 5400 30 y
    change HasPair y a b at hy
    have e := (cumulative_iff (h:=9) hy (by decide : 0 < 10800)).mp (congrFun countLargePower y)
    exact (cumulative_iff hy hd).mpr ⟨e.1.trans eq.1,e.2.trans eq.2⟩

/-- Verification and scope, the exact number of positive cells among the 660 positions. -/
theorem countLargeCellTotals :
    let cells := range 11 ×ˢ (10800:ℕ).divisors
    cells.card = 660 ∧
    ∃ active : Finset (ℕ × ℕ), active ⊆ cells ∧ active.card = 460 ∧
      ∀ h d, (h,d) ∈ active ↔ 0 < jointCount 5400 30 h d := by
  intro cells
  have n : present.card = 46 := by decide
  refine ⟨?_, range 10 ×ˢ present, ?_, ?_, ?_⟩
  · rw [show cells = range 11 ×ˢ (10800:ℕ).divisors from rfl,card_product,card_range,
      countLargeCounts.1]
  · rintro ⟨h,d⟩ e
    obtain ⟨a,b⟩ := mem_product.mp e
    apply mem_product.mpr
    refine ⟨mem_range.mpr (lt_trans (mem_range.mp a) (by decide : 10 < 11)),?_⟩
    rw [countLargePartition]
    exact mem_union_left _ b
  · rw [card_product,card_range,n]
  · intro h d
    rw [countLargeSupport, mem_product, mem_range, Nat.lt_succ_iff]

end
end DucciClaims
