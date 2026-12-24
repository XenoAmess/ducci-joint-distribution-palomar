module

public import SupportCases

@[expose] public section

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.OrbitSupport Function Finset

section Roots
variable {m n p b t a B d : ℕ}

/-- Corollary 8.3, divisibility after removing prime powers. -/
theorem orbitFreePart (hp : p.Prime) (hd : 0 < d) (dv : d ∣ B) :
    primePartFree d p ∣ primePartFree B p :=
  Ducci.OrbitSupport.free_part_dvd hp hd dv

/-- Corollary 8.3, one splitting tower for a finite set of orders. -/
theorem orbitSplitMany (hp : p.Prime) (l : Finset ℕ)
    (good : ∀ i ∈ l, 0 < i ∧ Nat.Coprime i p) :
    ∃ S : Tower p, ∀ i ∈ l, Nonempty (Roots (S.R 1) i) :=
  Ducci.OrbitSupport.split_many hp l good

/-- Corollary 8.3, bound on a Frobenius period. -/
theorem orbitTamePower {K : Type} [Field K] (hp : p.Prime) (hz : (p:K) = 0)
    [NeZero b] (hb : Nat.Coprime b p) (x : K) (hx : x^b = 1) (hy : 1+x ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ b ∧ (1+x)^(p^k-1) = 1 :=
  Ducci.OrbitSupport.tame_power hp hz hb x hx hy

/-- Corollary 8.3, a simultaneous multiple of all translated orders. -/
theorem orbitCoverage {K : Type} [Field K] (hp : p.Prime) (hz : (p:K) = 0)
    [NeZero b] (hb : Nat.Coprime b p) (x : K) (hx : x^b = 1) (hy : 1+x ≠ 0)
    (bn : b ≤ n) (pm : p ≤ m) :
    (1+x)^(primePartFree (bound m n) p) = 1 :=
  Ducci.OrbitSupport.covers_all hp hz hb x hx hy bn pm

/-- Corollary 8.3, existence of a complete splitting system. -/
theorem orbitSetupExists [NeZero m] [NeZero n] (h : p ∈ m.primeFactors) :
    Nonempty (Setup p (m.factorization p) n (bound m n)) :=
  Ducci.OrbitSupport.setup_exists h

def supportTables (m n : ℕ) [NeZero m] [NeZero n] : Tables m n :=
  fun q => Classical.choice (orbitSetupExists q.property)

/-- Corollary 8.3, binary count as a sum over residue pairs. -/
theorem orbitBinaryPoints {S : Tower 2} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b 2) (ht : Nat.Coprime t 2) (z : Roots (S.R 1) b)
    (w : Roots (S.R 1) t) (s r a : ℕ) :
    fixedCount (2^a) (b*2^s) (t*2^r) =
      2^(∑ u ∈ OddReturn.pairs z w, truncMass a (localEntries 2 s r
        (by classical exact if 0 < r ∧ z.val u.1 ^ 2 + z.val u.1 + 1 = 0
          then none else some 1))) :=
  Ducci.OrbitSupport.binary_per_root (S := S) hb ht z w s r a

section Points
open OddReturn
variable (F : Setup p a n B)

/-- Corollary 8.3, relation between spatial and time roots. -/
theorem orbitPointRelation (u : F.Pt) : F.Y u = 1 + F.X u :=
  Ducci.OrbitSupport.Setup.relation F u

/-- Corollary 8.3, spatial valuation. -/
theorem orbitSpatialValuation : n.factorization p = F.s :=
  Ducci.OrbitSupport.Setup.spatial_valuation F

/-- Corollary 8.3, prime-free spatial order. -/
theorem orbitSpatialOrder : primePartFree n p = F.b :=
  Ducci.OrbitSupport.Setup.spatial_order F

/-- Corollary 8.3, order greater than one. -/
theorem orbitBaseNontrivial (u : F.Pt) : 1 < orderOf (F.Y u) :=
  Ducci.OrbitSupport.Setup.base_gt F u

/-- Corollary 8.3, divisibility of the translated order. -/
theorem orbitBaseDivides (u : F.Pt) : orderOf (F.Y u) ∣ F.t :=
  Ducci.OrbitSupport.Setup.base_dvd F u

/-- Corollary 8.3, coprimality of the translated order. -/
theorem orbitBaseCoprime (u : F.Pt) : Nat.Coprime (orderOf (F.Y u)) p :=
  Ducci.OrbitSupport.Setup.base_coprime F u

/-- Corollary 8.3, positivity of finite depths. -/
theorem orbitDepthPositive (u : F.Pt) (k : ℕ) (eq : depth F.S F.Z F.W u.val = some k) : 0 < k :=
  Ducci.OrbitSupport.Setup.depth_pos F u k eq

/-- Corollary 8.3, one time coordinate per retained index. -/
theorem orbitSpatialBijection :
    Bijective (fun u : F.Pt => (⟨u.val.1, show 1 + (F.Z 1).val u.val.1 ≠ 0 from by
      let _ := F.S.field.toField
      rw [← show F.Y u = 1 + (F.Z 1).val u.val.1 from orbitPointRelation F u]
      exact root_ne (F.W 1) _⟩ : {i // 1 + (F.Z 1).val i ≠ 0})) :=
  Ducci.OrbitSupport.Setup.spatial_bijection F

/-- Corollary 8.3, all spatial roots except minus one. -/
theorem orbitSpatialRoots :
    Bijective (fun u : F.Pt => (⟨F.X u, (F.Z 1).pow_eq_one u.val.1,
      show F.X u ≠ -1 from by
        let _ := F.S.field.toField
        intro h
        have e := orbitPointRelation F u
        rw [h, add_neg_cancel] at e
        exact root_ne (F.W 1) _ e⟩ : {x : F.S.R 1 // x ^ F.b = 1 ∧ x ≠ -1})) :=
  Ducci.OrbitSupport.Setup.spatial_roots F

def supportParam (u : F.Pt) : SupportOrbit := by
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
    primeTo := orbitBaseCoprime F u
    depth := if p = 2 then some 1 else depth F.S F.Z F.W u.val
    positive := by
      intro k hk
      split at hk
      · exact (Option.some.inj hk) ▸ Nat.one_pos
      · exact orbitDepthPositive F u k hk
    binaryDepth := fun e => ite_eq_left e
    cubic := decide (p = 2 ∧ F.X u ^ 2 + F.X u + 1 = 0)
    cubicPrime := fun h => (of_decide_eq_true h).1
    rational := decide (p ≠ 2 ∧ F.X u = F.X u ^ p)
    rationalOdd := fun h => (of_decide_eq_true h).1 }

def supportData (q : F.Orbits) : SupportOrbit :=
  { supportParam F q.out with
    size := Nat.card {u // F.orbit u = q}
    nonempty := Nat.card_pos_iff.mpr ⟨⟨⟨q.out, q.out_eq⟩⟩, inferInstance⟩ }

/-- Corollary 8.3, mass for an odd prime. -/
theorem orbitOddPoint (u : F.Pt) (odd : p ≠ 2) (r : ℕ) :
    (supportParam F u).mass r = localMass F.S F.Z F.W F.s r a u.val :=
  Ducci.OrbitSupport.Setup.odd_param F u odd r

section Restriction
variable {k : ℕ} [NeZero k] (V : ∀ i, Roots (F.S.R i) k)
  (cv : ∀ i j, F.S.π i ((V (i+1)).val j) = (V i).val j)

include cv in
/-- Corollary 8.3, restriction to the return order. -/
theorem orbitTestCount (dk : k ∣ F.t) (r : ℕ) :
    fixedCount (p^a) n (k*p^r) =
      ∏ v ∈ pairs (F.Z 1) (V 1), p^F.testMass V r v :=
  Ducci.OrbitSupport.Setup.test_count F V cv dk r

omit [NeZero k] in
include cv in
/-- Corollary 8.3, preservation of local masses. -/
theorem orbitTestMass (dk : k ∣ F.t) (r : ℕ) (u : F.Pt) (v : Charts F.b k)
    (hv : v ∈ pairs (F.Z 1) (V 1)) (eq : u.val.1 = v.1) :
    F.testMass V r v = (supportParam F u).mass r :=
  Ducci.OrbitSupport.Setup.restrict_mass F V cv dk r u v hv eq

include cv in
/-- Corollary 8.3, product over the selected spatial roots. -/
theorem orbitTestProduct (dk : k ∣ F.t) (r : ℕ) :
    fixedCount (p^a) n (k*p^r) =
      ∏ u : F.Pt, if orderOf (F.Y u) ∣ k then p^(supportParam F u).mass r else 1 :=
  Ducci.OrbitSupport.Setup.restricted_product F V cv dk r

end Restriction

/-- Corollary 8.3, fixed counts from the common grid. -/
theorem orbitPointProduct (hd : 0 < d) (dv : d ∣ B) :
    fixedCount (p^a) n d = ∏ u : F.Pt, (supportParam F u).weight d :=
  Ducci.OrbitSupport.Setup.fixed_product F hd dv

/-- Corollary 8.3, Frobenius on the spatial coordinate. -/
theorem orbitAdjacent (u v : F.Pt) :
    adjacent F.S F.Z F.W u v ↔ F.X u ^ p = F.X v :=
  Ducci.OrbitSupport.Setup.adjacent_iff F u v

/-- Corollary 8.3, unique Frobenius successor. -/
theorem orbitUniqueSuccessor (u : F.Pt) : ∃! v, adjacent F.S F.Z F.W u v :=
  Ducci.OrbitSupport.Setup.exists_adjacent F u

/-- Corollary 8.3, equality of support records. -/
theorem orbitRecordExt {x y : SupportOrbit} (hp : x.p = y.p) (ha : x.a = y.a)
    (hs : x.s = y.s) (hsz : x.size = y.size) (hb : x.base = y.base)
    (hd : x.depth = y.depth) (hc : x.cubic = y.cubic) (hr : x.rational = y.rational) :
    x = y :=
  Ducci.OrbitSupport.Setup.parameters_ext hp ha hs hsz hb hd hc hr

/-- Corollary 8.3, invariance under Frobenius. -/
theorem orbitConjugate {u v : F.Pt} (h : adjacent F.S F.Z F.W u v) :
    supportParam F u = supportParam F v :=
  Ducci.OrbitSupport.Setup.conjugate_param F h

/-- Corollary 8.3, invariance on each orbit. -/
theorem orbitRecordConstant {u v : F.Pt} (h : F.orbit u = F.orbit v) :
    supportParam F u = supportParam F v :=
  Ducci.OrbitSupport.Setup.orbit_param F h

/-- Corollary 8.3, orders, cubic flag and odd depth tests. -/
theorem orbitData (u : F.Pt) :
    let o := supportData F (F.orbit u)
    o.base = orderOf (1+F.X u) ∧ 1 < o.base ∧
    (o.cubic = true ↔ p = 2 ∧ orderOf (F.X u) = 3) ∧
    (p ≠ 2 → ∀ i, (F.W i).val u.val.2 = 1 + (F.Z i).val u.val.1 ↔
      i ≤ o.depth.getD i) :=
  Ducci.OrbitSupport.Setup.data_spec F u

/-- Corollary 8.3, one factor per orbit weighted by cardinality. -/
theorem orbitPrimeCount (hd : 0 < d) (dv : d ∣ B) :
    fixedCount (p^a) n d = ∏ q : F.Orbits, (supportData F q).weight d :=
  Ducci.OrbitSupport.Setup.orbit_counts F hd dv

end Points

section Tables
variable (T : Tables m n)

def supportRecord (i : Tables.Index T) : SupportOrbit := supportData (T i.1) i.2

def supportOccurs (d : ℕ) : Prop :=
  ∃ f : Tables.Index T → ℕ, (∀ i, (supportRecord T i).allowed (f i)) ∧ univ.lcm f = d

/-- Corollary 8.3, product on divisors of the common bound. -/
theorem orbitBoundCounts [NeZero m] (dv : d ∣ bound m n) :
    OrbitCounts univ (supportRecord T) m n d :=
  Ducci.OrbitSupport.Tables.counts_on_bound T dv

/-- Corollary 8.3, bound for each permitted value. -/
theorem orbitAllowedDivides [NeZero m] (q : ↥m.primeFactors) (o : (T q).Orbits)
    (hd : (supportData (T q) o).allowed d) : d ∣ bound m n :=
  Ducci.OrbitSupport.Tables.allowed_dvd T q o hd

/-- Corollary 8.3, bound for each least common multiple. -/
theorem orbitLcmDivides [NeZero m] (h : supportOccurs T d) : d ∣ bound m n :=
  Ducci.OrbitSupport.Tables.occurs_dvd T h

/-- Corollary 8.3, bound for every actual period. -/
theorem orbitPeriodDivides [NeZero m] [NeZero n] (h : ∃ x : Word m n, ExactPeriod x d) :
    d ∣ bound m n :=
  Ducci.OrbitSupport.Tables.period_dvd h

/-- Corollary 8.3, product at every positive time. -/
theorem orbitAllCounts [NeZero m] [NeZero n] (hd : 0 < d) :
    OrbitCounts univ (supportRecord T) m n d :=
  Ducci.OrbitSupport.Tables.counts T hd

/-- Corollary 8.3, period criterion for every choice of towers. -/
theorem orbitAnyPeriod [NeZero m] [NeZero n] (d : ℕ) :
    (∃ x : Word m n, ExactPeriod x d) ↔ supportOccurs T d :=
  Ducci.OrbitSupport.Tables.period_iff T d

/-- Corollary 8.3, joint criterion for every choice of towers. -/
theorem orbitAnyJoint [NeZero m] [NeZero n] (h d : ℕ) :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧ supportOccurs T d :=
  Ducci.OrbitSupport.Tables.joint_iff T h d

end Tables
end Roots

/-- Corollary 8.3, exact period criterion without external data. -/
theorem periodOrbitComplete (m n d : ℕ) [NeZero m] [NeZero n] :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∃ f : Tables.Index (supportTables m n) → ℕ,
        (∀ i, let o := supportRecord (supportTables m n) i
              f i = 1 ∨ ∃ j ≤ o.cutoff, f i = o.base * o.p^j) ∧
        univ.lcm f = d :=
  Ducci.period_orbit_complete m n d

/-- Corollary 8.3, joint support without external data. -/
theorem jointOrbitComplete (m n h d : ℕ) [NeZero m] [NeZero n] :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧
      ∃ f : Tables.Index (supportTables m n) → ℕ,
        (∀ i, let o := supportRecord (supportTables m n) i
              f i = 1 ∨ ∃ j ≤ o.cutoff, f i = o.base * o.p^j) ∧
        univ.lcm f = d :=
  Ducci.joint_orbit_complete m n h d

section Rows
open OddReturn
variable (o : SupportOrbit)

/-- Corollary 8.3, shift of the terminal contribution. -/
theorem orbitTerminal (u a : ℕ) (c : Option ℕ) :
    term u a c = min a (u+c.getD a) :=
  Ducci.OrbitSupport.Rows.term_eq u a c

/-- Corollary 8.3, nonrational rows. -/
theorem orbitSimpleRows (r : ℕ) (irr : o.rational = false) :
    o.mass r = (o.p-1) * weight o.p (o.s+r) o.a 1 (min o.s r) + o.terminal r :=
  Ducci.OrbitSupport.Rows.rows_simple o r irr

/-- Corollary 8.3, rational rows. -/
theorem orbitRationalRows (r : ℕ) (rat : o.rational = true) :
    o.mass r = (o.p-2)*weight o.p (o.s+r) o.a 1 (min o.s r) +
      (∑ i ∈ range (min o.s r), o.p^i * o.upper r i) + o.terminal r :=
  Ducci.OrbitSupport.Rows.rows_rational o r rat

/-- Corollary 8.3, odd contribution with the ternary exception. -/
theorem orbitOddRows (odd : o.p ≠ 2) (r : ℕ) (three : o.p = 3 → o.rational → o.depth = some 1) :
    o.mass r = mass o.p o.s r o.a o.depth (o.rational = true) :=
  Ducci.OrbitSupport.Rows.odd_mass o odd r three

/-- Corollary 8.3, binary contribution with the cubic exception. -/
theorem orbitBinaryRows (two : o.p = 2) (r : ℕ) :
    o.mass r = truncMass o.a (localEntries 2 o.s r
      (if 0 < r ∧ o.cubic = true then none else some 1)) :=
  Ducci.OrbitSupport.Rows.binary_mass o two r

end Rows

section Example
open SupportCases
section Field
variable {K : Type} [Field K]

/-- Example after Corollary 8.3, translation is an involution. -/
theorem fifteenInvolution (h2 : (2:K) = 0) (x : K) : 1 + (1 + x) = x :=
  Ducci.SupportCases.translate_twice h2 x

/-- Example after Corollary 8.3, translation preserves the retained roots. -/
theorem fifteenTranslate (h2 : (2:K) = 0) {x : K} (hx : x^15 = 1) (hne : x ≠ 1) :
    (1+x)^15 = 1 ∧ 1+x ≠ 1 :=
  Ducci.SupportCases.translate h2 hx hne

/-- Example after Corollary 8.3, translation preserves order three. -/
theorem fifteenCubicTranslation (h2 : (2:K) = 0) (x : K) :
    orderOf x = 3 ↔ orderOf (1+x) = 3 :=
  Ducci.SupportCases.cubic_translate h2 x

/-- Example after Corollary 8.3, existence of an element of order fifteen. -/
theorem fifteenGenerator (z : Roots K 15) : ∃ x : K, orderOf x = 15 :=
  Ducci.SupportCases.primitive z

/-- Example after Corollary 8.3, the three nontrivial orders. -/
theorem fifteenOrders (z : Roots K 15) (e : ℕ) :
    (∃ x : K, x^15 = 1 ∧ x ≠ 1 ∧ orderOf x = e) ↔ e ∈ ({3,5,15} : Finset ℕ) :=
  Ducci.SupportCases.root_orders z e

/-- Example after Corollary 8.3, fourteen residue pairs. -/
theorem fifteenFourteen (h2 : (2:K) = 0) (z w : Roots K 15) :
    (zeroGrid (BinaryReturn.symbol K) z w).card = 14 :=
  Ducci.SupportCases.fourteen h2 z w

/-- Example after Corollary 8.3, exactly two cubic pairs. -/
theorem fifteenTwoCubic (h2 : (2:K) = 0) (z w : Roots K 15) :
    Nat.card {u : Charts 15 15 // u ∈ zeroGrid (BinaryReturn.symbol K) z w ∧
      (z.val u.1)^2 + z.val u.1 + 1 = 0} = 2 :=
  Ducci.SupportCases.two_cubic h2 z w

end Field

/-- Example after Corollary 8.3, degree of the binary gcd. -/
theorem fifteenShared : BinaryReturn.M 15 15 = 14 :=
  Ducci.SupportCases.shared

/-- Example after Corollary 8.3, fixed counts at times fifteen and thirty. -/
theorem fifteenCounts : fixedCount 8 15 15 = 2^14 ∧ fixedCount 8 15 30 = 2^30 :=
  Ducci.SupportCases.fixed

/-- Example after Corollary 8.3, Smith list at time thirty. -/
theorem fifteenSmith :
    LinearDiagonal.Presentation 2
      ([some 0] ++ List.replicate 12 (some 2) ++ [none,none])
      (fun a (x : Word (2^a) 15) => step^[30] x - x) :=
  Ducci.SupportCases.smith

section Orbits
variable {a B : ℕ} (F : Setup 2 a 15 B)

/-- Example after Corollary 8.3, odd spatial order. -/
theorem fifteenOddLength : F.s = 0 ∧ F.b = 15 :=
  Ducci.SupportCases.odd_length F

/-- Example after Corollary 8.3, orders attained on the orbits. -/
theorem fifteenBases (e : ℕ) :
    (∃ o : F.Orbits, (supportData F o).base = e) ↔ e ∈ ({3,5,15} : Finset ℕ) :=
  Ducci.SupportCases.base_orders F e

/-- Example after Corollary 8.3, cutoff for each orbit. -/
theorem fifteenCutoff (ha : a = 3) (o : F.Orbits) :
    (supportData F o).cutoff = if (supportData F o).base = 3 then 1 else 2 :=
  Ducci.SupportCases.cutoff F ha o

end Orbits

/-- Example after Corollary 8.3, prime divisors of eight. -/
theorem fifteenPrime : (8:ℕ).primeFactors = {2} :=
  Ducci.SupportCases.factors

/-- Example after Corollary 8.3, precision of the binary modulus. -/
theorem fifteenPrecision : (8:ℕ).factorization 2 = 3 :=
  Ducci.SupportCases.precision

/-- Example after Corollary 8.3, union of the allowed local sets. -/
theorem fifteenChoices (T : Tables 8 15) (d : ℕ) :
    (∃ i : T.Index, (supportRecord T i).allowed d) ↔ d ∈ SupportCases.values :=
  Ducci.SupportCases.orbit_choices T d

/-- Example after Corollary 8.3, complete list of nine periods. -/
theorem fifteenPeriods (d : ℕ) : (∃ x : Word 8 15, ExactPeriod x d) ↔
    d ∈ ({1,3,5,6,10,15,20,30,60} : Finset ℕ) :=
  Ducci.SupportCases.periods d

/-- Example after Corollary 8.3, sixty occurs and twelve does not. -/
theorem fifteenMissing :
    (∃ x : Word 8 15, ExactPeriod x 60) ∧ 12 ∣ (60:ℕ) ∧
      ¬∃ x : Word 8 15, ExactPeriod x 12 :=
  Ducci.SupportCases.missing

/-- Corollary 8.3, the ternary pair has order two and depth one. -/
theorem orbitTernary {a n B : ℕ} (F : Setup 3 a n B) (o : F.Orbits)
    (rat : (supportData F o).rational = true) :
    F.X o.out = 1 ∧ F.Y o.out = -1 ∧ (supportData F o).base = 2 ∧
      (supportData F o).depth = some 1 :=
  Ducci.SupportCases.ternary F o rat

/-- Example after Corollary 8.3, the cubic pair forms a single orbit. -/
theorem fifteenCubicOrbit {a B : ℕ} (F : Setup 2 a 15 B) (u v : F.Pt)
    (hx : orderOf (F.X u) = 3) (hy : orderOf (F.X v) = 3) :
    F.orbit u = F.orbit v :=
  Ducci.SupportCases.cubic_orbit F u v hx hy

end Example

section Growth
variable {d : ℕ} (o : SupportOrbit)

/-- Corollary 8.3, positive depth after truncation. -/
theorem supportDepth : 0 < o.depth.getD o.a :=
  Ducci.SupportOrbit.depth_pos o

/-- Corollary 8.3, positive coefficient in the lowest row. -/
theorem supportLowerCoefficient : 0 < o.p-1-o.delta :=
  Ducci.SupportOrbit.coeff_pos o

/-- Corollary 8.3, positive initial contribution. -/
theorem supportMassPositive (r : ℕ) : 0 < o.mass r :=
  Ducci.SupportOrbit.mass_pos o r

/-- Corollary 8.3, monotonicity of the contribution. -/
theorem supportMassMonotone : Monotone o.mass :=
  Ducci.SupportOrbit.mass_mono o

/-- Corollary 8.3, growth up to the spatial valuation. -/
theorem supportFirstGrowth {r : ℕ} (h : r < o.s) : o.mass r < o.mass (r+1) :=
  Ducci.SupportOrbit.first_growth o h

/-- Corollary 8.3, growth up to the cutoff. -/
theorem supportRegularGrowth {r : ℕ} (hs : 0 < o.s) (h : o.s ≤ r)
    (small : r < o.s+o.a-1) : o.mass r < o.mass (r+1) :=
  Ducci.SupportOrbit.regular_growth o hs h small

/-- Corollary 8.3, saturation at positive spatial valuation. -/
theorem supportSaturated {r : ℕ} (hs : 0 < o.s) (large : o.s+o.a-1 ≤ r) :
    o.mass r = o.mass (r+1) :=
  Ducci.SupportOrbit.saturated o hs large

/-- Corollary 8.3, cutoff at zero spatial valuation. -/
theorem supportBoundary (hs : o.s = 0) (r : ℕ) :
    o.mass r < o.mass (r+1) ↔ r < o.cutoff :=
  Ducci.SupportOrbit.boundary_growth o hs r

/-- Corollary 8.3, exact last index of growth. -/
theorem supportGrowth (r : ℕ) : o.mass r < o.mass (r+1) ↔ r < o.cutoff :=
  Ducci.SupportOrbit.growth o r

/-- Corollary 8.3, truncation at the cutoff. -/
theorem supportCapped (r : ℕ) : o.mass r = o.mass (min o.cutoff r) :=
  Ducci.SupportOrbit.mass_eq_cap o r

/-- Corollary 8.3, comparison of local contributions. -/
theorem supportCompare (r t : ℕ) : o.mass r ≤ o.mass t ↔ min o.cutoff r ≤ t :=
  Ducci.SupportOrbit.mass_le_iff o r t

/-- Corollary 8.3, the maximal permitted divisor is allowed. -/
theorem supportLevel (d : ℕ) : o.allowed (o.level d) :=
  Ducci.SupportOrbit.level_allowed o d

/-- Corollary 8.3, the maximal permitted value divides the time. -/
theorem supportLevelDivides (hd : 0 < d) : o.level d ∣ d :=
  Ducci.SupportOrbit.level_dvd o hd

/-- Corollary 8.3, maximality of the permitted divisor. -/
theorem supportGreatest (hd : 0 < d) {k : ℕ} (hk : o.allowed k) (dv : k ∣ d) : k ∣ o.level d :=
  Ducci.SupportOrbit.greatest o hd hk dv

/-- Corollary 8.3, factor comparison by divisibility. -/
theorem supportWeight {t : ℕ} (ht : 0 < t) : o.weight d ≤ o.weight t ↔ o.level d ∣ t :=
  Ducci.SupportOrbit.weight_le_iff o ht

end Growth

section Criteria
variable {m n p a d : ℕ}

/-- Corollary 8.3, reduction to one prime divisor. -/
theorem supportDivisor {k : ℕ} (hk : k ∣ d) (ne : k ≠ d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ k ∣ d/q :=
  Ducci.proper_divisor_test hk ne

/-- Corollary 8.3, strict growth detected by a labelled word. -/
theorem supportFixedGrowth [NeZero m] [NeZero n] {e : ℕ} (he : e ∣ d) :
    fixedCount m n e < fixedCount m n d ↔
      ∃ x : Word m n, IsPeriodicPt step d x ∧ ¬ IsPeriodicPt step e x :=
  Ducci.fixed_growth_iff he

/-- Corollary 8.3, strict comparisons at the prime divisors. -/
theorem supportPrimeTest [NeZero m] [NeZero n] (hd : 0 < d) :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d :=
  Ducci.period_prime_test hd

/-- Corollary 8.3, positive exact-period count. -/
theorem supportExact [NeZero m] [NeZero n] (d : ℕ) :
    0 < exactCount m n d ↔ 0 < d ∧
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d :=
  Ducci.exact_support d

/-- Corollary 8.3, strict kernel growth at a prime power. -/
theorem supportPrimeHeight [NeZero n] (hp : p.Prime) (ha : 0 < a) (h : ℕ) :
    kernelCount (p^a) n h < kernelCount (p^a) n (h+1) ↔ h < primeHeight p a n :=
  Ducci.kernel_prime_growth hp ha h

/-- Corollary 8.3, strict kernel growth at every modulus. -/
theorem supportHeight [NeZero m] [NeZero n] (h : ℕ) :
    kernelCount m n h < kernelCount m n (h+1) ↔ h < fullHeight m n :=
  Ducci.kernel_growth h

/-- Corollary 8.3, full interval of heights. -/
theorem supportAllHeights [NeZero m] [NeZero n] (h : ℕ) :
    0 < kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1)) ↔
      h ≤ fullHeight m n :=
  Ducci.height_support h

/-- Corollary 8.3, joint support by prime comparisons. -/
theorem supportJointPrimeTest (m n h d : ℕ) [NeZero m] [NeZero n] :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧ 0 < d ∧
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d :=
  Ducci.joint_prime_support m n h d

/-- Corollary 8.3, aggregate comparison by a least common multiple. -/
theorem supportWeightLcm {ι : Type*} {s : Finset ι} {O : ι → SupportOrbit}
    (counts : OrbitCounts s O m n d) (hd : 0 < d) {t : ℕ} (dv : t ∣ d) :
    fixedCount m n d ≤ fixedCount m n t ↔ s.lcm (fun i => (O i).level d) ∣ t :=
  Ducci.orbit_fixed_le counts hd dv

/-- Corollary 8.3, period criterion given local counts. -/
theorem supportPeriodFromCounts {ι : Type*} {s : Finset ι} {O : ι → SupportOrbit}
    [NeZero m] [NeZero n] (hd : 0 < d) (counts : OrbitCounts s O m n d) :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∃ f : ι → ℕ, (∀ i ∈ s, (O i).allowed (f i)) ∧ s.lcm f = d :=
  Ducci.period_orbit_support hd counts

/-- Corollary 8.3, joint support given local counts. -/
theorem supportJointFromCounts {ι : Type*} {s : Finset ι} {O : ι → SupportOrbit}
    [NeZero m] [NeZero n] (h : ℕ) (hd : 0 < d) (counts : OrbitCounts s O m n d) :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧
      ∃ f : ι → ℕ, (∀ i ∈ s, (O i).allowed (f i)) ∧ s.lcm f = d :=
  Ducci.joint_orbit_support h hd counts

end Criteria

end
end DucciClaims
