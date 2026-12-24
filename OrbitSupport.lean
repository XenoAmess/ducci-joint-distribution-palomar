module

public import Support
public import OddReturn

@[expose] public section

namespace Ducci

noncomputable section
open Function Finset Grid

/-! An orbit description from the actual labelled words. A common
multiple is used only to put the spatial roots, all return tests, and
their compatible lifts in the same finite tower for each prime. -/

namespace OrbitSupport

variable {m n p b t a s r B d : ℕ}

def primePartFree (n p : ℕ) := n / p^n.factorization p

def bound (m n : ℕ) := Nat.factorial (m^n + n*m)

theorem free_part_dvd (hp : p.Prime) (hd : 0 < d) (dv : d ∣ B) :
    primePartFree d p ∣ primePartFree B p := by
  have co := ((Nat.coprime_ordCompl hp hd.ne').symm).pow_right (B.factorization p)
  apply co.dvd_of_dvd_mul_left
  rw [primePartFree, Nat.ordProj_mul_ordCompl_eq_self]
  exact dvd_trans (Nat.ordCompl_dvd d p) dv

theorem split_many (hp : p.Prime) (l : Finset ℕ)
    (good : ∀ i ∈ l, 0 < i ∧ Nat.Coprime i p) :
    ∃ S : Tower p, ∀ i ∈ l, Nonempty (Roots (S.R 1) i) := by
  induction l using Finset.induction_on with
  | empty => exact ⟨Tower.prime hp, by simp⟩
  | @insert i l _ ih =>
    obtain ⟨pos, co⟩ := good i (mem_insert_self _ _)
    let _ : NeZero i := ⟨pos.ne'⟩
    obtain ⟨T, hT⟩ := ih (fun j hj => good j (mem_insert_of_mem hj))
    obtain ⟨S, φ, z⟩ := T.split_order hp co
    refine ⟨S, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact z
    obtain ⟨r⟩ := hT j hj
    exact ⟨r.map φ⟩

/-- The residue orbit of a b-th root has at most b distinct elements.
Every nonzero 1+x therefore has order dividing p^k-1 for some k ≤ b. -/
theorem tame_power {K : Type} [Field K] (hp : p.Prime) (hz : (p:K) = 0)
    [NeZero b] (hb : Nat.Coprime b p) (x : K) (hx : x^b = 1) (hy : 1+x ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ b ∧ (1+x)^(p^k-1) = 1 := by
  let σ := fun z : ZMod b => (p:ZMod b)*z
  have inj : Injective σ := fun _ _ eq => ((ZMod.isUnit_iff_coprime p b).mpr hb.symm).mul_right_inj.mp eq
  let k := minimalPeriod σ 1
  have pos : 0 < k := minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts _)
  have le : k ≤ b := by simpa only [ZMod.card] using (minimalPeriod_le_card (f := σ) (x := 1))
  have orbit (i : ℕ) : σ^[i] 1 = ((p^i : ℕ) : ZMod b) := by
    induction i with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply', ih, pow_succ', Nat.cast_mul]
  have eq : ((p^k : ℕ) : ZMod b) = 1 := (orbit k).symm.trans (isPeriodicPt_minimalPeriod σ _)
  have hpow : x^(p^k) = x := by
    rw [← Grid.Orbit.eval_pow hx, eq]
    simpa using Grid.Orbit.eval_pow hx 1
  have hsum (i : ℕ) : (1+x)^(p^i) = 1+x^(p^i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, prime_sum_power hp hz, one_pow, pow_mul]
  refine ⟨k, pos, le, ?_⟩
  apply mul_right_cancel₀ hy
  rw [← pow_succ, Nat.sub_add_cancel (pow_pos hp.pos _), hsum, hpow, one_mul]

theorem covers_all {K : Type} [Field K] (hp : p.Prime) (hz : (p:K) = 0)
    [NeZero b] (hb : Nat.Coprime b p) (x : K) (hx : x^b = 1) (hy : 1+x ≠ 0)
    (bn : b ≤ n) (pm : p ≤ m) :
    (1+x)^(primePartFree (bound m n) p) = 1 := by
  obtain ⟨k, pos, le, eq⟩ := tame_power hp hz hb x hx hy
  have dv : p^k-1 ∣ bound m n := by
    apply Nat.dvd_factorial (Nat.sub_pos_of_lt (Nat.one_lt_pow pos.ne' hp.one_lt))
    exact le_trans (Nat.sub_le _ _) (le_trans (Nat.pow_le_pow_right hp.pos (le.trans bn))
      ((Nat.pow_le_pow_left pm _).trans (Nat.le_add_right _ _)))
  have cop : Nat.Coprime (p^k-1) p := by
    apply Nat.Coprime.symm
    exact Nat.Coprime.of_dvd_left (dvd_pow_self p pos.ne')
      ((Nat.coprime_self_sub_right (pow_pos hp.pos k)).mpr (Nat.coprime_one_right _))
  apply orderOf_dvd_iff_pow_eq_one.mp
  refine dvd_trans (orderOf_dvd_of_pow_eq_one eq) ?_
  apply (cop.pow_right ((bound m n).factorization p)).dvd_of_dvd_mul_left
  rw [primePartFree, Nat.ordProj_mul_ordCompl_eq_self]
  exact dv

/-- A fixed finite splitting system for a prime. The time roots indexed
by t include the images 1+λ of every retained spatial root. -/
structure Setup (p a n B : ℕ) where
  hp : p.Prime
  ha : 0 < a
  b : ℕ
  s : ℕ
  t : ℕ
  bn : n = b*p^s
  tb : t = primePartFree B p
  [nb : NeZero b]
  [nt : NeZero t]
  hb : Nat.Coprime b p
  ht : Nat.Coprime t p
  S : Tower p
  Z : ∀ i, Roots (S.R i) b
  W : ∀ i, Roots (S.R i) t
  cz : ∀ i j, S.π i ((Z (i+1)).val j) = (Z i).val j
  cw : ∀ i j, S.π i ((W (i+1)).val j) = (W i).val j
  complete : ∀ i, 1 + (Z 1).val i ≠ 0 → (1+(Z 1).val i)^t = 1
  subroots : ∀ k, k ∣ t → Nonempty (Roots (S.R 1) k)

attribute [instance] Setup.nb Setup.nt

theorem setup_exists [NeZero m] [NeZero n] (h : p ∈ m.primeFactors) :
    Nonempty (Setup p (m.factorization p) n (bound m n)) := by
  obtain ⟨hp, dvd, _⟩ := Nat.mem_primeFactors.mp h
  let b := primePartFree n p
  let t := primePartFree (bound m n) p
  have bt : 0 < bound m n := Nat.factorial_pos _
  have bp : 0 < b := Nat.ordCompl_pos p (NeZero.ne n)
  have tp : 0 < t := Nat.ordCompl_pos p bt.ne'
  let _ : NeZero b := ⟨bp.ne'⟩
  let _ : NeZero t := ⟨tp.ne'⟩
  have hb : Nat.Coprime b p := (Nat.coprime_ordCompl hp (NeZero.ne n)).symm
  have ht : Nat.Coprime t p := (Nat.coprime_ordCompl hp bt.ne').symm
  have good : ∀ i ∈ insert b t.divisors, 0 < i ∧ Nat.Coprime i p := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨bp, hb⟩
    have dv := (Nat.mem_divisors.mp hi).1
    exact ⟨Nat.pos_of_dvd_of_pos dv tp, Nat.Coprime.of_dvd_left dv ht⟩
  obtain ⟨S, roots⟩ := split_many hp _ good
  have sub (k : ℕ) (dv : k ∣ t) := roots k (mem_insert_of_mem
    (Nat.mem_divisors.mpr ⟨dv, tp.ne'⟩))
  obtain ⟨z⟩ := roots b (mem_insert_self _ _)
  obtain ⟨w⟩ := sub t dvd_rfl
  obtain ⟨Z, _, cz⟩ := lift_roots (S.co.drop hp.pos) hp S.hf S.unit hb z
  obtain ⟨W, _, cw⟩ := lift_roots (S.co.drop hp.pos) hp S.hf S.unit ht w
  refine ⟨⟨hp, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h), b, n.factorization p,
    t, ?_, rfl, hb, ht, S, Z, W, cz, cw, ?_, sub⟩⟩
  · exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm.trans (Nat.mul_comm _ _)
  · let _ := S.field.toField
    intro i ne
    exact covers_all hp (S.residue_p_zero hp) hb _ ((Z 1).pow_eq_one i) ne
      (Nat.ordCompl_le n p) (Nat.le_of_dvd (NeZero.pos m) dvd)

/-! Match the multiplicities used to prove growth in Support.lean
with the actual per-root kernel formulas, including both exceptions. -/

namespace Rows

open OddReturn

variable (o : SupportOrbit)

theorem term_eq (u a : ℕ) (c : Option ℕ) :
    term u a c = min a (u+c.getD a) := by
  cases c <;> simp [term]
  omega

theorem rows_simple (r : ℕ) (irr : o.rational = false) :
    o.mass r = (o.p-1) * weight o.p (o.s+r) o.a 1 (min o.s r) + o.terminal r := by
  rw [SupportOrbit.mass, Nat.add_comm, weight, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [SupportOrbit.row, SupportOrbit.delta, irr, Bool.false_eq_true, ite_false,
    Nat.sub_zero, zero_mul, add_zero, SupportOrbit.lower]
  rw [show o.s+r-(2*i+1) = o.s+r+1-2*(i+1) by omega]
  ring

theorem rows_rational (r : ℕ) (rat : o.rational = true) :
    o.mass r = (o.p-2)*weight o.p (o.s+r) o.a 1 (min o.s r) +
      (∑ i ∈ range (min o.s r), o.p^i * o.upper r i) + o.terminal r := by
  rw [SupportOrbit.mass, Nat.add_comm, weight, Finset.mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [SupportOrbit.row, SupportOrbit.delta, rat, ite_true, one_mul, SupportOrbit.lower]
  rw [show o.s+r-(2*i+1) = o.s+r+1-2*(i+1) by omega, Nat.sub_sub]
  ring

theorem odd_mass (odd : o.p ≠ 2) (r : ℕ) (three : o.p = 3 → o.rational → o.depth = some 1) :
    o.mass r = mass o.p o.s r o.a o.depth (o.rational = true) := by
  classical
  have nc : o.cubic ≠ true := fun eq => odd (o.cubicPrime eq)
  cases rat : o.rational with
  | false =>
    rw [rows_simple o r rat, mass, ite_eq_right (by decide : ¬false = true),
      nrat_mass, term_eq]
    simp [SupportOrbit.terminal, nc, rat]
  | true =>
    rw [rows_rational o r rat, mass, ite_eq_left rfl]
    by_cases h : o.p = 3 ∧ 0 < min o.s r
    · have dep := three h.1 rat
      have eq := extraordinary_rat o.s r o.a h.2
      have extra :
          (∑ i ∈ range (min o.s r), o.p^i * o.upper r i) + min o.a (o.s+r) =
            weight o.p (o.s+r) o.a 2 (min o.s r) + o.a := by
        unfold weight
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.2.ne'
        rw [hk, sum_range_succ', sum_range_succ']
        have same : (∑ i ∈ range k, o.p^(i+1) * o.upper r (i+1)) =
            ∑ i ∈ range k, o.p^(i+1) * min o.a (o.s+r+2-2*(i+1+1)) := by
          refine sum_congr rfl fun i _ => ?_
          rw [SupportOrbit.upper, ite_eq_right (by simp),
            show o.s+r-2*(i+1) = o.s+r+2-2*(i+1+1) by omega]
        rw [same, SupportOrbit.upper, ite_eq_left ⟨h.1,rat,rfl⟩, pow_zero, one_mul,
          one_mul]
        omega
      have terminal : o.terminal r = o.a := by
        rw [SupportOrbit.terminal, ite_eq_left (Or.inr ⟨h.1,rat,(lt_min_iff.mp h.2)⟩)]
      rw [terminal, dep, h.1]
      rw [h.1] at extra
      simp only [term, Option.map_some, Option.getD_some] at eq
      omega
    · have upperEq : (∑ i ∈ range (min o.s r), o.p^i * o.upper r i) =
          weight o.p (o.s+r) o.a 2 (min o.s r) := by
        refine sum_congr rfl fun i hi => ?_
        have ne : o.p ≠ 3 := fun he => h ⟨he,lt_of_le_of_lt (Nat.zero_le i) (mem_range.mp hi)⟩
        rw [SupportOrbit.upper, ite_eq_right (by simp [ne]),
          show o.s+r-2*i = o.s+r+2-2*(i+1) by omega]
      rw [upperEq, ordinary_rat _ _ _ _ _ h, term_eq, SupportOrbit.terminal, ite_eq_right]
      exact fun he => he.elim (fun e => nc e.1)
        (fun e => h ⟨e.1, lt_min_iff.mpr e.2.2⟩)

theorem binary_mass (two : o.p = 2) (r : ℕ) :
    o.mass r = truncMass o.a (localEntries 2 o.s r
      (if 0 < r ∧ o.cubic = true then none else some 1)) := by
  have irr : o.rational = false := Bool.eq_false_iff.mpr fun h => o.rationalOdd h two
  rw [rows_simple o r irr, nrat_mass, two, SupportOrbit.terminal, two, o.binaryDepth two, term_eq]
  by_cases h : 0 < r ∧ o.cubic = true
  · rw [ite_eq_left h, ite_eq_left (Or.inl ⟨h.2,h.1⟩)]
    simp
  rw [ite_eq_right h, ite_eq_right]
  exact fun he => he.elim (fun e => h ⟨e.2,e.1⟩) (fun e => by omega)

end Rows

/-- Binary fixed counts, distributed over the individual roots. -/
theorem binary_per_root {S : Tower 2} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b 2) (ht : Nat.Coprime t 2) (z : Roots (S.R 1) b)
    (w : Roots (S.R 1) t) (s r a : ℕ) :
    fixedCount (2^a) (b*2^s) (t*2^r) =
      2^(∑ u ∈ OddReturn.pairs z w, truncMass a (localEntries 2 s r
        (by classical exact if 0 < r ∧ z.val u.1 ^ 2 + z.val u.1 + 1 = 0
          then none else some 1))) := by
  classical
  let _ := S.field.toField
  let D : Charts b t → Option ℕ := fun u =>
    if 0 < r ∧ z.val u.1 ^ 2 + z.val u.1 + 1 = 0 then none else some 1
  have h2 : (2 : S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_two
  have hm := BinaryReturn.grid_card z w h2
  have he := BinaryReturn.exceptional_card z w h2 r D (fun u _ => by simp [D])
  rw [(BinaryReturn.binary_profile S.co S.hf S.unit (Nat.coprime_two_right.mp hb)
    (Nat.coprime_two_right.mp ht) z w s r).2]
  exact congrArg (2^·) (BinaryReturn.aggregate a s r _ D
    (fun u _ => by unfold D; split <;> simp) hm he).symm

namespace Setup

open OddReturn

variable (F : Setup p a n B)

abbrev Pt := ↥(pairs (F.Z 1) (F.W 1))

def X (u : F.Pt) : F.S.R 1 := (F.Z 1).val u.val.1
def Y (u : F.Pt) : F.S.R 1 := (F.W 1).val u.val.2

theorem relation (u : F.Pt) : F.Y u = 1 + F.X u := by
  let _ := F.S.field.toField
  exact (OddReturn.pair_iff _ _ _).mp u.property

theorem spatial_valuation : n.factorization p = F.s := by
  refine (congrArg (fun j => j.factorization p) F.bn).trans ?_
  rw [Nat.factorization_mul (NeZero.ne F.b) (pow_pos F.hp.pos _).ne', add_apply,
    Nat.factorization_eq_zero_of_not_dvd (F.hp.coprime_iff_not_dvd.mp F.hb.symm),
    Nat.factorization_pow_self F.hp, zero_add]

theorem spatial_order : primePartFree n p = F.b := by
  rw [primePartFree, F.spatial_valuation]
  exact (congrArg (· / p^F.s) F.bn).trans (Nat.mul_div_cancel _ (pow_pos F.hp.pos _))

theorem base_gt (u : F.Pt) : 1 < orderOf (F.Y u) := by
  let _ := F.S.field.toField
  have hn : F.Y u ≠ 1 := by
    rw [F.relation u]
    exact fun h => root_ne (F.Z 1) _ (add_left_cancel (h.trans (add_zero _).symm))
  have pos := Nat.pos_of_dvd_of_pos
    (orderOf_dvd_of_pow_eq_one ((F.W 1).pow_eq_one u.val.2)) (NeZero.pos F.t)
  exact lt_of_le_of_ne pos (fun h => hn (orderOf_eq_one_iff.mp h.symm))

theorem base_dvd (u : F.Pt) : orderOf (F.Y u) ∣ F.t :=
  orderOf_dvd_of_pow_eq_one ((F.W 1).pow_eq_one u.val.2)

theorem base_coprime (u : F.Pt) : Nat.Coprime (orderOf (F.Y u)) p :=
  Nat.Coprime.of_dvd_left (F.base_dvd u) F.ht

theorem depth_pos (u : F.Pt) (k : ℕ) (eq : depth F.S F.Z F.W u.val = some k) : 0 < k := by
  have h := (depth_spec F.S F.Z F.W F.cz F.cw F.hp u.val 1).mp (F.relation u)
  rw [eq, Option.getD_some] at h
  exact h

/-- Each retained spatial root occurs exactly once in the common chart
set, paired with its image 1+λ. -/
theorem spatial_bijection :
    Bijective (fun u : F.Pt => (⟨u.val.1, show 1 + (F.Z 1).val u.val.1 ≠ 0 from by
      let _ := F.S.field.toField
      rw [← show F.Y u = 1 + (F.Z 1).val u.val.1 from F.relation u]
      exact root_ne (F.W 1) _⟩ : {i // 1 + (F.Z 1).val i ≠ 0})) := by
  let _ := F.S.field.toField
  constructor
  · intro u v eq
    exact Subtype.ext (proj_inj _ _ u.property v.property
      (congrArg (F.Z 1).val (congrArg Subtype.val eq)))
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := (F.S.complete (F.W 1) _).mp (F.complete i hi)
    exact ⟨⟨(i,j), (OddReturn.pair_iff _ _ _).mpr hj⟩, Subtype.ext rfl⟩

/-- This is the full set of spatial roots in the splitting field,
with precisely the singular root removed when present. -/
theorem spatial_roots :
    Bijective (fun u : F.Pt => (⟨F.X u, (F.Z 1).pow_eq_one u.val.1,
      show F.X u ≠ -1 from by
        let _ := F.S.field.toField
        intro h
        have e := F.relation u
        rw [h, add_neg_cancel] at e
        exact root_ne (F.W 1) _ e⟩ : {x : F.S.R 1 // x ^ F.b = 1 ∧ x ≠ -1})) := by
  let _ := F.S.field.toField
  constructor
  · exact fun u v eq => Subtype.ext
      (proj_inj _ _ u.property v.property (congrArg Subtype.val eq))
  · rintro ⟨x,hx,hn⟩
    obtain ⟨i,hi⟩ := (F.S.complete (F.Z 1) _).mp hx
    have ne : 1 + (F.Z 1).val i ≠ 0 := by rw [hi, add_comm]; exact mt eq_neg_of_add_eq_zero_left hn
    obtain ⟨u,hu⟩ := F.spatial_bijection.2 ⟨i,ne⟩
    exact ⟨u, Subtype.ext ((congrArg (F.Z 1).val (congrArg Subtype.val hu)).trans hi)⟩

/-- The unit weight is per root. Equal contributions from conjugate
roots will be combined when passing to the orbit quotient. -/
def param (u : F.Pt) : SupportOrbit := by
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
    primeTo := F.base_coprime u
    depth := if p = 2 then some 1 else depth F.S F.Z F.W u.val
    positive := by
      intro k hk
      split at hk
      · exact (Option.some.inj hk) ▸ Nat.one_pos
      · exact F.depth_pos u k hk
    binaryDepth := fun e => ite_eq_left e
    cubic := decide (p = 2 ∧ F.X u ^ 2 + F.X u + 1 = 0)
    cubicPrime := fun h => (of_decide_eq_true h).1
    rational := decide (p ≠ 2 ∧ F.X u = F.X u ^ p)
    rationalOdd := fun h => (of_decide_eq_true h).1 }

theorem odd_param (u : F.Pt) (odd : p ≠ 2) (r : ℕ) :
    (F.param u).mass r = localMass F.S F.Z F.W F.s r a u.val := by
  classical
  rw [Rows.odd_mass _ odd]
  · simp [param, odd, X, localMass, rational]
  · intro p3 fixed
    change p = 3 at p3
    subst p
    have fix : F.X u = F.X u ^ 3 := (of_decide_eq_true fixed).2
    change (if 3 = 2 then some 1 else depth F.S F.Z F.W u.val) = _
    rw [ite_eq_right (by decide : (3:ℕ) ≠ 2)]
    exact third_depth F.S F.Z F.W F.hb F.ht F.cz F.cw u.val u.property fix _
      (fun i => depth_spec F.S F.Z F.W F.cz F.cw F.hp u.val (i+1))

section Restriction

variable {k : ℕ} [NeZero k] (V : ∀ i, Roots (F.S.R i) k)
  (cv : ∀ i j, F.S.π i ((V (i+1)).val j) = (V i).val j)

/-- The mass at the actual prime-free part k of a return test. -/
def testMass (r : ℕ) (v : Charts F.b k) : ℕ := by
  classical
  exact if p = 2 then truncMass a (localEntries 2 F.s r
    (if 0 < r ∧ (F.Z 1).val v.1 ^ 2 + (F.Z 1).val v.1 + 1 = 0 then none else some 1))
  else localMass F.S F.Z V F.s r a v

include cv in
theorem test_count (dk : k ∣ F.t) (r : ℕ) :
    fixedCount (p^a) n (k*p^r) =
      ∏ v ∈ pairs (F.Z 1) (V 1), p^F.testMass V r v := by
  rw [prod_pow_eq_pow_sum]
  conv_lhs => rw [F.bn]
  have ck := Nat.Coprime.of_dvd_left dk F.ht
  by_cases hp : p = 2
  · subst p
    have count := binary_per_root (S := F.S) F.hb ck (F.Z 1) (V 1) F.s r a
    simpa only [testMass, ite_true] using count
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero F.ha.ne'
    have count := fixed_per_root F.S F.hp hp F.hb ck F.Z V F.cz cv F.s r i
    simpa only [testMass, ite_eq_right hp] using count

omit [NeZero k] in
include cv in
theorem restrict_mass (dk : k ∣ F.t) (r : ℕ) (u : F.Pt) (v : Charts F.b k)
    (hv : v ∈ pairs (F.Z 1) (V 1)) (eq : u.val.1 = v.1) :
    F.testMass V r v = (F.param u).mass r := by
  classical
  by_cases two : p = 2
  · rw [Rows.binary_mass _ two]
    simp [testMass, two, param, X, eq]
  rw [testMass, ite_eq_right two, F.odd_param u two]
  have res : (V 1).val v.2 = 1+(F.Z 1).val v.1 := by
    let _ := F.S.field.toField
    exact (OddReturn.pair_iff _ _ _).mp hv
  have lifts : (fun i => (V i).val v.2) = (fun i => (F.W i).val u.val.2) := by
    apply F.S.root_unique F.hp F.ht _ _ (fun i => cv i _) (fun i => F.cw i _)
    · intro i
      exact orderOf_dvd_iff_pow_eq_one.mp
        (dvd_trans (orderOf_dvd_of_pow_eq_one ((V i).pow_eq_one v.2)) dk)
    · exact fun i => (F.W i).pow_eq_one u.val.2
    · exact res.trans ((congrArg (fun j => 1+(F.Z 1).val j) eq.symm).trans (F.relation u).symm)
  have dep : depth F.S F.Z V v = depth F.S F.Z F.W u.val := by
    unfold depth
    congr 1
    funext i
    rw [← eq]
    exact congrArg (· - (1+(F.Z i).val u.val.1)) (congrFun lifts i)
  rw [localMass, localMass, dep, rational, rational, eq]

include cv in
theorem restricted_product (dk : k ∣ F.t) (r : ℕ) :
    fixedCount (p^a) n (k*p^r) =
      ∏ u : F.Pt, if orderOf (F.Y u) ∣ k then p^(F.param u).mass r else 1 := by
  classical
  let _ := F.S.field.toField
  rw [F.test_count V cv dk, ← prod_filter]
  have reach (v : Charts F.b k) (hv : v ∈ pairs (F.Z 1) (V 1)) :
      ∃ u : F.Pt, orderOf (F.Y u) ∣ k ∧ u.val.1 = v.1 := by
    have eq := (OddReturn.pair_iff _ _ _).mp hv
    have dv := orderOf_dvd_of_pow_eq_one ((V 1).pow_eq_one v.2)
    obtain ⟨j,hj⟩ := (F.S.complete (F.W 1) _).mp
      (orderOf_dvd_iff_pow_eq_one.mp (dvd_trans dv dk))
    let u : F.Pt := ⟨(v.1,j), (OddReturn.pair_iff _ _ _).mpr (hj.trans eq)⟩
    exact ⟨u, by rw [show F.Y u = (V 1).val v.2 from hj]; exact dv, rfl⟩
  choose incl valid index using reach
  refine Finset.prod_bij incl (fun v hv => mem_filter.mpr ⟨mem_univ _, valid v hv⟩)
    ?_ ?_ (fun v hv => congrArg (p^·) (F.restrict_mass V cv dk r _ _ hv (index v hv)))
  · intro v hv w hw he
    have ij : v.1 = w.1 := (index v hv).symm.trans ((congrArg
      (fun u : F.Pt => u.val.1) he).trans (index w hw))
    exact proj_inj _ _ hv hw (congrArg (F.Z 1).val ij)
  · intro u hu
    have dv := (mem_filter.mp hu).2
    obtain ⟨j,hj⟩ := (F.S.complete (V 1) _).mp (orderOf_dvd_iff_pow_eq_one.mp dv)
    let v : Charts F.b k := (u.val.1,j)
    have hv : v ∈ pairs (F.Z 1) (V 1) :=
      (OddReturn.pair_iff _ _ _).mpr (hj.trans (F.relation u))
    exact ⟨v, hv, Subtype.ext (proj_inj _ _ (incl v hv).property u.property
      (congrArg (F.Z 1).val (index v hv)))⟩

end Restriction

theorem fixed_product (hd : 0 < d) (dv : d ∣ B) :
    fixedCount (p^a) n d = ∏ u : F.Pt, (F.param u).weight d := by
  let k := primePartFree d p
  let r := d.factorization p
  have _ : NeZero k := ⟨(Nat.ordCompl_pos p hd.ne').ne'⟩
  have dk : k ∣ F.t := F.tb.symm ▸ free_part_dvd F.hp hd dv
  obtain ⟨w⟩ := F.subroots k dk
  obtain ⟨V, _, cv⟩ := lift_roots (F.S.co.drop F.hp.pos) F.hp F.S.hf F.S.unit
    (Nat.Coprime.of_dvd_left dk F.ht) w
  have eq : k*p^r = d := (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self d p)
  have count := F.restricted_product V cv dk r
  rw [eq] at count
  refine count.trans (prod_congr rfl fun u _ => ?_)
  have iff : orderOf (F.Y u) ∣ k ↔ orderOf (F.Y u) ∣ d := by
    rw [← eq]
    exact ⟨fun h => dvd_mul_of_dvd_left h _, (F.base_coprime u |>.pow_right r).dvd_of_dvd_mul_right⟩
  simp only [iff, SupportOrbit.weight, show (F.param u).size = 1 by rfl, one_mul]
  rfl

/-- The equivalence relation generated by simultaneous p-th powers.
The second coordinate is determined by the first, as verified above. -/
abbrev Orbits := Quotient (orbitRelation F.S F.Z F.W)

instance orbitFintype : Fintype F.Orbits := Fintype.ofFinite _

def orbit (u : F.Pt) : F.Orbits := Quotient.mk _ u

theorem adjacent_iff (u v : F.Pt) :
    adjacent F.S F.Z F.W u v ↔ F.X u ^ p = F.X v := by
  let _ := F.S.field.toField
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  change F.Y u ^ p = F.Y v
  rw [F.relation, F.relation, prime_sum_power F.hp (F.S.residue_p_zero F.hp), one_pow, h]

theorem exists_adjacent (u : F.Pt) : ∃! v, adjacent F.S F.Z F.W u v := by
  let _ := F.S.field.toField
  obtain ⟨i, hi⟩ := (F.S.complete (F.Z 1) (F.X u ^ p)).mp
    (by rw [← pow_mul, Nat.mul_comm, pow_mul, show F.X u ^ F.b = 1 from
      (F.Z 1).pow_eq_one u.val.1, one_pow])
  obtain ⟨j, hj⟩ := (F.S.complete (F.W 1) (F.Y u ^ p)).mp
    (by rw [← pow_mul, Nat.mul_comm, pow_mul, show F.Y u ^ F.t = 1 from
      (F.W 1).pow_eq_one u.val.2, one_pow])
  have hv : (i,j) ∈ pairs (F.Z 1) (F.W 1) := by
    rw [OddReturn.pair_iff]
    change (F.W 1).val j = 1 + (F.Z 1).val i
    rw [hi, hj, F.relation, prime_sum_power F.hp (F.S.residue_p_zero F.hp), one_pow]
  refine ⟨⟨(i,j), hv⟩, ⟨hi.symm,hj.symm⟩, ?_⟩
  exact fun w hw => Subtype.ext (proj_inj _ _ w.property hv (hw.1.symm.trans hi.symm))

theorem parameters_ext {x y : SupportOrbit} (hp : x.p = y.p) (ha : x.a = y.a)
    (hs : x.s = y.s) (hsz : x.size = y.size) (hb : x.base = y.base)
    (hd : x.depth = y.depth) (hc : x.cubic = y.cubic) (hr : x.rational = y.rational) :
    x = y := by
  cases x
  cases y
  simp only at hp ha hs hsz hb hd hc hr
  subst_vars
  rfl

theorem conjugate_param {u v : F.Pt} (h : adjacent F.S F.Z F.W u v) :
    F.param u = F.param v := by
  classical
  let _ := F.S.field.toField
  let _ : CharP (F.S.R 1) p :=
    (CharP.charP_iff_prime_eq_zero F.hp).mpr (F.S.residue_p_zero F.hp)
  let σ := Uniform.primeFrob (K := F.S.R 1) F.hp
  have fx : σ (F.X u) = F.X v := h.1
  have fy : σ (F.Y u) = F.Y v := h.2
  refine parameters_ext rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · change orderOf (F.Y u) = orderOf (F.Y v)
    apply orderOf_eq_orderOf_iff.mpr
    intro i
    rw [← σ.injective.eq_iff, map_pow, map_one, fy]
  · have same : depth F.S F.Z F.W u.val = depth F.S F.Z F.W v.val := by
      apply OddContact.depth_eq
      intro k
      rw [← depth_spec F.S F.Z F.W F.cz F.cw F.hp, ← depth_spec F.S F.Z F.W F.cz F.cw F.hp,
        ← F.S.conjugate F.hp F.hb F.Z F.cz h.1, ← F.S.conjugate F.hp F.ht F.W F.cw h.2]
      have e := F.S.signed_frobenius F.hp F.hb F.ht (a := k) 0 0
        (A (ZMod (p^(k+1)))).det _ _ ((F.Z (k+1)).pow_eq_one u.val.1)
        ((F.W (k+1)).pow_eq_one u.val.2)
      dsimp only at e
      rw [RingHom.map_det, map_A, det_A] at e
      simpa [signedValueZero, symbol, scalarTime_zero] using e
    simp only [param, same]
  · have same : F.X u ^ 2 + F.X u + 1 = 0 ↔ F.X v ^ 2 + F.X v + 1 = 0 := by
      rw [← σ.injective.eq_iff, map_add, map_add, map_pow, map_one, map_zero, fx]
    simp only [param, same]
  · have same : F.X u = F.X u ^ p ↔ F.X v = F.X v ^ p := by
      rw [← σ.injective.eq_iff, map_pow, fx]
    simp only [param, same]

theorem orbit_param {u v : F.Pt} (h : F.orbit u = F.orbit v) :
    F.param u = F.param v := by
  have e : Relation.EqvGen (adjacent F.S F.Z F.W) u v := Quotient.exact h
  clear h
  induction e with
  | rel _ _ he => exact F.conjugate_param he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- A single record per orbit, weighted by its actual cardinality. -/
def data (q : F.Orbits) : SupportOrbit :=
  { F.param q.out with
    size := Nat.card {u // F.orbit u = q}
    nonempty := Nat.card_pos_iff.mpr ⟨⟨⟨q.out, q.out_eq⟩⟩, inferInstance⟩ }

theorem data_spec (u : F.Pt) :
    let o := F.data (F.orbit u)
    o.base = orderOf (1+F.X u) ∧ 1 < o.base ∧
    (o.cubic = true ↔ p = 2 ∧ orderOf (F.X u) = 3) ∧
    (p ≠ 2 → ∀ i, (F.W i).val u.val.2 = 1 + (F.Z i).val u.val.1 ↔
      i ≤ o.depth.getD i) := by
  classical
  let _ := F.S.field.toField
  dsimp only [data]
  rw [F.orbit_param (show F.orbit (F.orbit u).out = F.orbit u from (F.orbit u).out_eq)]
  refine ⟨congrArg orderOf (F.relation u), F.base_gt u, ?_, ?_⟩
  · simp only [param, decide_eq_true_eq]
    apply and_congr_right
    intro hp
    have h2 : (2 : F.S.R 1) = 0 := by
      have eq := F.S.residue_p_zero F.hp
      simpa [hp] using eq
    refine ⟨fun h => (BinaryReturn.primitive_pair h2 (F.X u) h).1, fun he => ?_⟩
    have ne : F.X u - 1 ≠ 0 := sub_ne_zero.mpr fun h => by simp [h] at he
    have h : F.X u ^ 3 = 1 := he ▸ pow_orderOf_eq_one (F.X u)
    have eq : (F.X u - 1)*(F.X u ^ 2 + F.X u + 1) = 0 := by
      rw [show (F.X u - 1)*(F.X u ^ 2 + F.X u + 1) = F.X u ^ 3 - 1 by ring, h, sub_self]
    exact (mul_eq_zero.mp eq).resolve_left ne
  · intro odd i
    simp only [param, ite_eq_right odd]
    exact depth_spec F.S F.Z F.W F.cz F.cw F.hp _ _

theorem orbit_counts (hd : 0 < d) (dv : d ∣ B) :
    fixedCount (p^a) n d = ∏ q : F.Orbits, (F.data q).weight d := by
  classical
  rw [F.fixed_product hd dv, ← Fintype.prod_fiberwise F.orbit]
  apply prod_congr rfl
  intro q _
  let V := {u // F.orbit u = q}
  have same (u : V) (_ : u ∈ univ) :
      (F.param u.val).weight d = (F.param q.out).weight d := by
    rw [F.orbit_param (u.property.trans q.out_eq.symm)]
  rw [prod_congr rfl same, prod_const, card_univ, ← Nat.card_eq_fintype_card]
  let C := F.param q.out
  change C.weight d ^ Nat.card V =
    if C.base ∣ d then C.p^(Nat.card V * C.mass (d.factorization C.p)) else 1
  rw [SupportOrbit.weight, show C.size = 1 by rfl, one_mul]
  split
  · rw [← pow_mul, Nat.mul_comm]
  · rw [one_pow]

end Setup

/-- One splitting system per prime dividing m. -/
abbrev Tables (m n : ℕ) := ∀ q : ↥m.primeFactors,
  Setup q.val (m.factorization q.val) n (bound m n)

def tables (m n : ℕ) [NeZero m] [NeZero n] : Tables m n :=
  fun q => Classical.choice (setup_exists q.property)

namespace Tables

variable (T : Tables m n)

/-- Disjoint union of the genuine Frobenius orbit sets at the different primes. -/
abbrev Index := Σ q : ↥m.primeFactors, (T q).Orbits

def record (i : Index T) : SupportOrbit := (T i.1).data i.2

theorem counts_on_bound [NeZero m] (dv : d ∣ bound m n) :
    OrbitCounts univ (record T) m n d := by
  intro k hk
  have db := dvd_trans hk dv
  have pos := Nat.pos_of_dvd_of_pos db (Nat.factorial_pos _)
  rw [fixed_prime_factors, Fintype.prod_sigma,
    Finset.prod_subtype m.primeFactors (fun _ => Iff.rfl)]
  exact prod_congr rfl fun q _ => (T q).orbit_counts pos db

theorem allowed_dvd [NeZero m] (q : ↥m.primeFactors) (o : (T q).Orbits)
    (hd : ((T q).data o).allowed d) : d ∣ bound m n := by
  let F := T q
  let p := q.val
  let a := m.factorization p
  have tame : orderOf (F.Y o.out) ∣ bound m n := by
    have dv := F.base_dvd o.out
    have dT : F.t ∣ bound m n := by
      rw [F.tb]
      exact Nat.ordCompl_dvd _ _
    exact dvd_trans dv dT
  rcases hd with rfl | ⟨j,hj,rfl⟩
  · exact one_dvd _
  have cap : (F.data o).cutoff ≤ F.s + a := by
    rw [SupportOrbit.cutoff]
    change (if F.s = 0 then
      if p = 2 then if (F.data o).cubic then min 1 (a-1) else a-1
      else a - (F.data o).depth.getD a else F.s+a-1) ≤ _
    split_ifs <;> omega
  have small : p^j ≤ n*m := by
    have hn : p^F.s ≤ n := by
      calc
        _ ≤ F.b * p^F.s := Nat.le_mul_of_pos_left _ (NeZero.pos F.b)
        _ = n := F.bn.symm
    have hm : p^a ≤ m := Nat.le_of_dvd (NeZero.pos m) (Nat.ordProj_dvd m p)
    apply le_trans (Nat.pow_le_pow_right F.hp.pos (le_trans hj cap))
    rw [pow_add]
    exact Nat.mul_le_mul hn hm
  exact ((F.base_coprime o.out).pow_right j).mul_dvd_of_dvd_of_dvd tame
    (Nat.dvd_factorial (pow_pos F.hp.pos _) (small.trans (Nat.le_add_left _ _)))

/-- Choosing once on every orbit, including the option to take one. -/
def Occurs (d : ℕ) : Prop :=
  ∃ f : Index T → ℕ, (∀ i, (record T i).allowed (f i)) ∧ univ.lcm f = d

theorem occurs_dvd [NeZero m] (h : Occurs T d) : d ∣ bound m n := by
  obtain ⟨f, hf, rfl⟩ := h
  exact Finset.lcm_dvd fun i _ => allowed_dvd T i.1 i.2 (hf i)

theorem period_dvd [NeZero m] [NeZero n] (h : ∃ x : Word m n, ExactPeriod x d) :
    d ∣ bound m n := by
  obtain ⟨x, hd, eq⟩ := h
  have hcard : Fintype.card (Word m n) = m^n := by
    rw [← Nat.card_eq_fintype_card, Word, Nat.card_fun, Nat.card_zmod, Nat.card_zmod]
  have le := minimalPeriod_le_card (f := step) (x := x)
  rw [hcard, eq] at le
  exact Nat.dvd_factorial hd (le.trans (Nat.le_add_right _ _))

/-- Restricting the time to its gcd with the common multiple preserves
the fixed set and every local weight. Thus the same orbit table gives
the product formula at all positive times. -/
theorem counts [NeZero m] [NeZero n] (hd : 0 < d) :
    OrbitCounts univ (record T) m n d := by
  intro k hk
  have pos := Nat.pos_of_dvd_of_pos hk hd
  let g := k.gcd (bound m n)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pos
  have gd : g ∣ k := Nat.gcd_dvd_left _ _
  have fixed : (fun x : Word m n => IsPeriodicPt step k x) =
      (fun x : Word m n => IsPeriodicPt step g x) := by
    funext x
    apply propext
    rw [isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_iff_minimalPeriod_dvd]
    exact ⟨fun h => Nat.dvd_gcd h (period_dvd ⟨x, Nat.pos_of_dvd_of_pos h pos, rfl⟩),
      fun h => dvd_trans h gd⟩
  have eq : fixedCount m n k = fixedCount m n g := by
    unfold fixedCount
    rw [fixed]
  rw [eq, counts_on_bound T (d := bound m n) dvd_rfl g (Nat.gcd_dvd_right _ _)]
  apply prod_congr rfl
  intro i _
  let o := record T i
  apply le_antisymm
  · exact (o.weight_le_iff pos).mpr (dvd_trans (o.level_dvd gp) gd)
  · exact (o.weight_le_iff gp).mpr (Nat.dvd_gcd (o.level_dvd pos)
      (allowed_dvd T i.1 i.2 (o.level_allowed k)))

/-- The orbit rule is independent of the specific splitting systems.
It includes periods outside the size of the state space, and time zero. -/
theorem period_iff [NeZero m] [NeZero n] (d : ℕ) :
    (∃ x : Word m n, ExactPeriod x d) ↔ Occurs T d := by
  by_cases hd : 0 < d
  · simpa only [Occurs, mem_univ, forall_const] using period_orbit_support hd (counts T hd)
  have dv : ¬ d ∣ bound m n := fun h => hd (Nat.pos_of_dvd_of_pos h (Nat.factorial_pos _))
  exact iff_of_false (mt period_dvd dv) (mt (occurs_dvd T) dv)

theorem joint_iff [NeZero m] [NeZero n] (h d : ℕ) :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧ Occurs T d := by
  rw [← period_iff T, joint_prime_support]
  apply and_congr_right
  intro _
  constructor
  · exact fun ⟨hd, test⟩ => (period_prime_test hd).mpr test
  · rintro ⟨x, hx⟩
    exact ⟨hx.1, (period_prime_test hx.1).mp ⟨x, hx⟩⟩

end Tables

end OrbitSupport

open OrbitSupport

/-- Corollary 8.3, on the original labelled Ducci words. Each index
is an orbit of retained roots at one of the prime divisors of m. No
external root data, local counts, or existence assumptions are needed. -/
theorem joint_orbit_complete (m n h d : ℕ) [NeZero m] [NeZero n] :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧
      ∃ f : Tables.Index (tables m n) → ℕ,
        (∀ i, let o := Tables.record (tables m n) i
              f i = 1 ∨ ∃ j ≤ o.cutoff, f i = o.base * o.p^j) ∧
        univ.lcm f = d :=
  Tables.joint_iff (tables m n) h d

theorem period_orbit_complete (m n d : ℕ) [NeZero m] [NeZero n] :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∃ f : Tables.Index (tables m n) → ℕ,
        (∀ i, let o := Tables.record (tables m n) i
              f i = 1 ∨ ∃ j ≤ o.cutoff, f i = o.base * o.p^j) ∧
        univ.lcm f = d :=
  Tables.period_iff (tables m n) d

end
end Ducci
