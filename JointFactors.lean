module

public import OrbitSupport
public import Totals

@[expose] public section

namespace Ducci
noncomputable section

open Finset Function Grid

namespace JointFactors

variable {n p b d : ℕ}

/-- Choose a compatible Smith diagonal of the short return operator.
Its definition is independent of any fixed point counts. -/
def shortDiagonal (p b t : ℕ) : List (Option ℕ) :=
  Classical.epsilon (fun xs => LinearDiagonal.Presentation p xs
    (fun a (x : Word (p^a) b) => step^[t] x - x))

theorem short_spec [NeZero b] (hp : p.Prime) (t : ℕ) :
    LinearDiagonal.Presentation p (shortDiagonal p b t)
      (fun a (x : Word (p^a) b) => step^[t] x - x) := by
  obtain ⟨xs,_,diag⟩ := additive_linear_smith_tower hp
    (fun a => BinaryReturn.returnAction p a b t) (fun a => BinaryReturn.return_reduce p a b t)
  exact Classical.epsilon_spec (p := fun ys => LinearDiagonal.Presentation p ys
    (fun a (x : Word (p^a) b) => step^[t] x - x)) ⟨xs,diag⟩

/-- Keep every positive entry, including infinity. -/
def base (p b t : ℕ) : List (Option ℕ) :=
  (shortDiagonal p b t).filter (· != some 0)

theorem base_spec [NeZero b] (hp : p.Prime) (t : ℕ) :
    OddReturn.IsBase p b t (base p b t) :=
  OddReturn.base_of_smith hp (short_spec hp t)

theorem short_base (hp : p.Prime) (hn : 0 < n) (d : ℕ) :
    let b := n / p^n.factorization p
    let t := d / p^d.factorization p
    OddReturn.IsBase p b t (base p b t) := by
  let _ : NeZero (n / p^n.factorization p) := ⟨(Nat.ordCompl_pos p hn.ne').ne'⟩
  exact base_spec hp _

/-- The two explicit return lists of Section 5. A finite entry zero
is a unit and an infinite entry is represented by none. -/
def smithRows (p n d : ℕ) : List (Option ℕ) :=
  let s := n.factorization p
  let r := d.factorization p
  let b := n / p^s
  let t := d / p^r
  if p = 2 then BinaryReturn.entries b t s r
  else if hp : p.Prime then
    OddReturn.entries p b t s r (OddReturn.M hp b t) (OddReturn.R hp b t) (base p b t)
  else []

/-- Changing the presentation of the short base does not change the
multiset used for the full two-variable formula. -/
theorem odd_rows_perm (hp : p.Prime) (odd : p ≠ 2) (hn : 0 < n)
    {C : List (Option ℕ)}
    (hc : OddReturn.IsBase p (n / p^n.factorization p) (d / p^d.factorization p) C) :
    let s := n.factorization p
    let r := d.factorization p
    let b := n / p^s
    let t := d / p^r
    (smithRows p n d).Perm
      (OddReturn.entries p b t s r (OddReturn.M hp b t) (OddReturn.R hp b t) C) := by
  dsimp only [smithRows]
  rw [ite_eq_right odd, dite_eq_left hp]
  have h := short_base hp hn d
  exact OddReturn.entries_perm (OddReturn.IsBase.perm hp h hc) _ _ _ _ _ _ _

/-- A single integral diagonalization in the original labelled
coordinates gives the finite counts at every precision. -/
theorem integral_rows (hp : p.Prime) (hn : 0 < n) (hd : 0 < d) :
    let xs := smithRows p n d
    KernelProfile p 1 n (fun a => fixedCount (p^a) n d) xs ∧
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (BinaryReturn.integralStep^[d] x - x) i =
        limitEntry (Integral p) p (xs.get i) * u x i := by
  by_cases two : p = 2
  · subst p
    obtain ⟨len,diag,count⟩ := BinaryReturn.integral_binary_return hn hd
    exact ⟨⟨len, fun a => by
      simp only [smithRows, ite_true, one_mul, BinaryReturn.entry_mass]
      exact count a⟩,diag⟩
  · obtain ⟨_,all⟩ := OddReturn.integral_odd_return hp two hn hd
    dsimp only [smithRows]
    rw [ite_eq_right two, dite_eq_left hp]
    exact (all _ (short_base hp hn d)).2

theorem compatible_rows [NeZero n] (hp : p.Prime) (hd : 0 < d) :
    LinearDiagonal.Presentation p (smithRows p n d)
      (fun a (x : Word (p^a) n) => step^[d] x - x) :=
  BinaryReturn.return_smith_of_profile hp (integral_rows hp (NeZero.pos n) hd).1

def factors (p a n d : ℕ) : ℕ :=
  ((smithRows p n d).map fun v => p ^ min a (v.getD a)).prod

theorem product_mass (p a : ℕ) (xs : List (Option ℕ)) :
    (xs.map fun v => p ^ min a (v.getD a)).prod = p ^ truncMass a xs := by
  induction xs with
  | nil => simp [truncMass]
  | cons v vs ih =>
    rw [List.map_cons, List.prod_cons, ih, ← pow_add]
    rfl

theorem prime_returns (hp : p.Prime) (hn : 0 < n) (hd : 0 < d) (a : ℕ) :
    fixedCount (p^a) n d = factors p a n d := by
  rw [factors, product_mass]
  simpa only [one_mul] using (integral_rows hp hn hd).1.2 a

/-- Both products in the global counting formula, including m = 1. -/
theorem global_counts (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    fixedCount m n d = ∏ p ∈ m.primeFactors, factors p (m.factorization p) n d ∧
    kernelCount m n h = ∏ p ∈ m.primeFactors, p^tailExponent p (m.factorization p) n h := by
  refine ⟨?_,kernel_full m n h⟩
  rw [fixed_prime_factors]
  exact prod_congr rfl fun _ hp => prime_returns (Nat.prime_of_mem_primeFactors hp)
    (NeZero.pos n) hd _

theorem orbit_product (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (∏ p ∈ m.primeFactors, factors p (m.factorization p) n d) =
      ∏ i, (OrbitSupport.Tables.record (OrbitSupport.tables m n) i).weight d :=
  (global_counts m n 0 d hd).1.symm.trans
    (OrbitSupport.Tables.counts (OrbitSupport.tables m n) hd _ dvd_rfl)

theorem origin (m n : ℕ) : HasPair (0 : Word m n) 0 1 := by
  exact ⟨Nat.one_pos, (fixed_iff_zero _).mpr rfl, by simp, by intro e he h; omega⟩

end JointFactors

open JointFactors

/-- Joint counts of labelled starts, using only the prime-power tail
formula and the two explicit Smith lists inside divisor inversion. -/
theorem joint_from_smith_lists (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (jointCount m n h d : ℤ) =
      (↑((∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n h) -
        (if h = 0 then 0 else
          ∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n (h-1))) : ℤ) *
      ∑ e ∈ d.divisors, divisorMoebius (d/e) *
        (↑(∏ p ∈ m.primeFactors, factors p (m.factorization p) n e) : ℤ) := by
  rw [joint_from_prime_power_returns m n h d hd]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro e he
  have pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hd
  rw [← fixed_prime_factors, (global_counts m n h e pos).1]

namespace JointFactors

open BinaryReturn
variable {b t : ℕ}

theorem binary_root_mass (s r : ℕ) (c : Option ℕ) (hc : c = none ∨ c = some 1) :
    truncMass 1 (localEntries 2 s r c) = 2 ^ min s r := by
  rw [OddReturn.nrat_mass]
  have terminal : OddReturn.term (s+r) 1 c = 1 := by
    rcases hc with rfl | rfl <;> simp [OddReturn.term]
  have mid : OddReturn.weight 2 (s+r) 1 1 (min s r) =
      ∑ i ∈ range (min s r), 2 ^ i := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [min_eq_left (by omega : 1 ≤ s+r+1-2*(i+1)), mul_one]
  rw [terminal, mid, OddReturn.geometric Nat.two_pos]

/-- At precision one every retained root contributes the same number
of binary digits, including the two exceptional roots. -/
theorem binary_field (hb : Odd b) (ht : Odd t) (s r : ℕ) :
    fixedCount 2 (b*2^s) (t*2^r) = 2 ^ (M b t * 2^min s r) := by
  classical
  let _ : NeZero b := ⟨hb.pos.ne'⟩
  let _ : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨S,⟨z⟩,⟨w⟩⟩ := Tower.exists_grid Nat.prime_two hb.coprime_two_right ht.coprime_two_right
  let _ := S.field.toField
  have h2 : (2 : S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_two
  have hm : (OddReturn.pairs z w).card = M b t := grid_card z w h2
  have count := OrbitSupport.binary_per_root (S := S) hb.coprime_two_right ht.coprime_two_right
    z w s r 1
  refine count.trans (congrArg (2^·) ?_)
  rw [← hm, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun _ _ => binary_root_mass _ _ _ (by split <;> simp)

theorem binary_parts (n : ℕ) (hn : 0 < n) : ∃ b s, Odd b ∧ n = b * 2^s :=
  ⟨_, n.factorization 2, (Nat.coprime_ordCompl Nat.prime_two hn.ne').symm.odd_of_right,
    (Nat.ordProj_mul_ordCompl_eq_self n 2).symm.trans (Nat.mul_comm _ _)⟩

theorem double_both (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    fixedCount 2 (2*n) (2*d) = fixedCount 2 n d ^ 2 := by
  obtain ⟨b,s,hb,rfl⟩ := binary_parts n hn
  obtain ⟨t,r,ht,rfl⟩ := binary_parts d hd
  have dbl (k i : ℕ) : 2*(k*2^i) = k*2^(i+1) := by rw [pow_succ]; ring
  rw [dbl, dbl, binary_field hb ht, binary_field hb ht,
    show min (s+1) (r+1) = min s r + 1 by omega, pow_succ, ← Nat.mul_assoc, pow_mul]

theorem double_odd (n d : ℕ) (hn : 0 < n) (hd : Odd d) :
    fixedCount 2 (2*n) d = fixedCount 2 n d := by
  obtain ⟨b,s,hb,rfl⟩ := binary_parts n hn
  have h (j : ℕ) : fixedCount 2 (b*2^j) d = 2^M b d := by
    simpa using binary_field hb hd j 0
  rw [show 2*(b*2^s) = b*2^(s+1) by rw [pow_succ]; ring, h, h]

theorem double_odd_exact (n d : ℕ) (hn : 0 < n) (hd : Odd d) :
    exactCount 2 (2*n) d = exactCount 2 n d := by
  let _ : NeZero n := ⟨hn.ne'⟩
  apply (Nat.cast_injective (R := ℤ))
  rw [exact_from_moebius _ _ _ hd.pos, exact_from_moebius _ _ _ hd.pos]
  apply sum_congr rfl
  intro e he
  rw [double_odd _ _ hn (hd.of_dvd_nat (Nat.mem_divisors.mp he).1)]

theorem double_exact (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (exactCount 2 (2*n) d : ℤ) = ∑ e ∈ d.divisors, divisorMoebius (d/e) *
      (↑(if Odd e then fixedCount 2 n e else fixedCount 2 n (e/2)^2) : ℤ) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [exact_from_moebius _ _ _ hd]
  apply sum_congr rfl
  intro e he
  split
  · next odd => rw [double_odd _ _ hn odd]
  · next notOdd =>
      have even : Even e := Nat.not_odd_iff_even.mp notOdd
      have eq := Nat.mul_div_cancel' (even_iff_two_dvd.mp even)
      have pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 hd
      have dbl := double_both n (e/2) hn (by omega)
      rw [eq] at dbl
      rw [dbl]

/-- The formula indexed by ν in the paper. The quotient is floored
by natural-number division. -/
def individualEntries (p a s h : ℕ) : ℕ :=
  a + ∑ ν ∈ Icc 1 (min (h-1) (p^s-1)),
    let l := Nat.log p ν
    min a (s-l + (h-1-ν)/((p-1)*p^l))

def groupWidth (p j h : ℕ) := min ((p-1)*p^j) (h-p^j)

def groupValue (p a s h j : ℕ) :=
  min a (s-(j+1)) * groupWidth p j h +
    min (((p-1)*p^j)*(a-(s-(j+1)))) (h-p^j)

theorem individual_index (p a s h : ℕ) :
    individualLength p a s h = individualEntries p a s h := by
  unfold individualLength individualEntries
  apply congrArg (a + ·)
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (fun i _ => rfl)
  · intro i hi
    rw [mem_Icc]
    have := mem_range.mp hi
    omega
  · intro i _ j _ eq
    omega
  · intro i hi
    have := mem_Icc.mp hi
    exact ⟨i-1, mem_range.mpr (by omega), by omega⟩

theorem split_groups {p : ℕ} (hp : p.Prime) (s h : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (min (h-1) (p^s-1)), f i) =
    ∑ j ∈ range s, ∑ i ∈ range (groupWidth p j h), f (p^j-1+i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have pos : 0 < p^s := pow_pos hp.pos _
    have next : p^(s+1) = (p-1)*p^s + p^s := by
      rw [← Nat.succ_mul, show (p-1).succ = p by have := hp.pos; omega, pow_succ']
    have size : min (h-1) (p^(s+1)-1) = min (h-1) (p^s-1) + groupWidth p s h := by
      rw [next, groupWidth]
      omega
    rw [size, sum_range_add, ih, sum_range_succ]
    by_cases small : h ≤ p^s
    · simp [groupWidth, Nat.sub_eq_zero_of_le small]
    rw [min_eq_right (by omega : p^s-1 ≤ h-1)]

theorem grouped_floor {p : ℕ} (hp : p.Prime) (a s h : ℕ) :
    individualEntries p a s h = a + ∑ j ∈ range s, groupValue p a s h j := by
  rw [← individual_index, individualLength, split_groups hp]
  apply congrArg (a + ·)
  apply sum_congr rfl
  intro j hj
  rw [groupValue, Nat.mul_comm ((p-1)*p^j)]
  exact individual_group hp (mem_range.mp hj) a h

theorem lower_width {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (s : ℕ) :
    1 + ∑ j ∈ range s, groupWidth p j h = min h (p^s) := by
  have eq := split_groups hp s h (fun _ => 1)
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at eq
  rw [← eq]
  have : 0 < p^s := pow_pos hp.pos _
  omega

theorem grouped_increment {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (a s : ℕ) :
    individualEntries p (a+1) (s+1) h = individualEntries p a s h + min h (p^s) +
      min (((p-1)*p^s)*(a+1)) (h-p^s) := by
  have diff (j : ℕ) (hj : j ∈ range s) :
      groupValue p (a+1) (s+1) h j = groupValue p a s h j + groupWidth p j h := by
    have := mem_range.mp hj
    unfold groupValue
    rw [show min (a+1) (s+1-(j+1)) = min a (s-(j+1)) + 1 by omega,
      show a+1-(s+1-(j+1)) = a-(s-(j+1)) by omega, Nat.add_mul, one_mul]
    omega
  have top : groupValue p (a+1) (s+1) h s =
      min (((p-1)*p^s)*(a+1)) (h-p^s) := by simp [groupValue]
  rw [grouped_floor hp, grouped_floor hp, sum_range_succ, sum_congr rfl diff,
    sum_add_distrib, top, ← lower_width hp hh]
  omega

theorem floor_tail {p n h : ℕ} (hp : p.Prime) (even : Even n) (hh : 0 < h) (a : ℕ) :
    tailExponent p a n h = individualEntries p a (n.factorization p) h := by
  rw [← individual_index, individual_formula hp hh, power_length_expansion]
  simp only [tailExponent, ite_eq_right hh.ne', ite_eq_left even]

theorem floor_kernel {p n h : ℕ} [NeZero n] (hp : p.Prime) (even : Even n)
    (hh : 0 < h) (a : ℕ) :
    kernelCount (p^a) n h = p ^ individualEntries p a (n.factorization p) h := by
  rw [kernel_prime_closed hp, floor_tail hp even hh]

/-- Counting a residue class in a truncated interval. The first k
representatives are exactly those below kW. -/
theorem clipped_residue {W u i : ℕ} (hW : i < W) (hu : i < u) (k : ℕ) :
    ((range (min (k*W) u)).filter fun j => j % W = i).card =
      min k (1+(u-1-i)/W) := by
  have pos : 0 < W := by omega
  symm
  conv_lhs => rw [← card_range (min k _)]
  apply card_bij (fun j _ => j*W+i)
  · intro j hj
    have he := lt_min_iff.mp (mem_range.mp hj)
    have le := Nat.mul_le_mul_right W he.1
    rw [Nat.succ_mul] at le
    have le' := (Nat.le_div_iff_mul_le pos).mp (by omega : j ≤ (u-1-i)/W)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hW]
  · intro j _ l _ eq
    exact Nat.eq_of_mul_eq_mul_right pos (by omega)
  · intro j hj
    obtain ⟨lt, eq⟩ := mem_filter.mp hj
    have := mem_range.mp lt
    have e := Nat.mod_add_div j W
    rw [eq, Nat.mul_comm] at e
    refine ⟨j/W, mem_range.mpr (lt_min_iff.mpr ⟨?_,?_⟩), by omega⟩
    · by_contra! ge
      have := Nat.mul_le_mul_right W ge
      omega
    · have := (Nat.le_div_iff_mul_le pos).mpr (by omega : j / W * W ≤ u-1-i)
      omega

theorem residue_count {W u i : ℕ} (hW : i < W) (hu : i < u) :
    ((range u).filter fun j => j % W = i).card = 1+(u-1-i)/W := by
  have big : u ≤ u*W := Nat.le_mul_of_pos_right _ (by omega)
  have e := clipped_residue hW hu u
  rw [min_eq_right big, min_eq_right (by have := Nat.div_le_self (u-1-i) W; omega :
    1+(u-1-i)/W ≤ u)] at e
  exact e

theorem residue_term {p s j h i : ℕ} (hp : p.Prime) (hj : j+1 ≤ s)
    (hi : i < groupWidth p j h) :
    let w := p^j
    let W := (p-1)*w
    let ν := w+i
    let l := Nat.log p ν
    s-l + (h-1-ν)/((p-1)*p^l) = s-(j+1) +
      ((range (h-w)).filter fun k => k % W = i).card := by
  obtain ⟨hW,hu⟩ := lt_min_iff.mp hi
  have upper : p^j+i < p^(j+1) := by
    have e : p^(j+1) = (p-1)*p^j + p^j := by
      rw [← Nat.succ_mul, show (p-1).succ = p by have := hp.pos; omega, pow_succ']
    rw [e]
    omega
  have l := Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right (p^j) i) upper
  dsimp only
  rw [l, residue_count hW hu, show h-1-(p^j+i) = h-p^j-1-i by omega]
  omega

theorem residue_total {W : ℕ} (hw : 0 < W) (u k : ℕ) :
    (∑ i ∈ range (min W u),
      ((range (min (k*W) u)).filter fun j => j % W = i).card) = min (k*W) u := by
  conv_rhs => rw [← clipped_columns hw k u]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hW,hu⟩ := lt_min_iff.mp (mem_range.mp hi)
  exact clipped_residue hW hu k

theorem cycle_formula (m n d : ℕ) (hd : 0 < d) :
    d ∣ exactCount m n d ∧
      Nat.card (Set.range (fun x : {x : Word m n // ExactPeriod x d} =>
        periodicOrbit step x.val)) = exactCount m n d / d := by
  rw [exact_cycle_count]
  exact ⟨dvd_mul_right _ _, (Nat.mul_div_cancel_left _ hd).symm⟩

def mixedCount {b c : ℕ} (hc : Nat.Coprime b c) (n d e : ℕ) :=
  Nat.card {x : Word (b*c) n // ExactPeriod x (Nat.lcm d e) ∧
    ExactPeriod (wordCRT hc n x).1 d ∧ ExactPeriod (wordCRT hc n x).2 e}

theorem mixed_product {b c : ℕ} (hc : Nat.Coprime b c) (n d e : ℕ) :
    mixedCount hc n d e = exactCount b n d * exactCount c n e := by
  let A := {x : Word b n // ExactPeriod x d}
  let B := {x : Word c n // ExactPeriod x e}
  let C := {x : Word (b*c) n // ExactPeriod x (Nat.lcm d e) ∧
    ExactPeriod (wordCRT hc n x).1 d ∧ ExactPeriod (wordCRT hc n x).2 e}
  let f : C → A × B := fun x =>
    (⟨(wordCRT hc n x).1, x.property.2.1⟩, ⟨(wordCRT hc n x).2,x.property.2.2⟩)
  have bij : Bijective f := by
    constructor
    · intro x y eq
      apply Subtype.ext
      apply (wordCRT hc n).injective
      exact Prod.ext (congrArg (fun r => r.1.val) eq) (congrArg (fun r => r.2.val) eq)
    · rintro ⟨x,y⟩
      let z := (wordCRT hc n).symm (x.val,y.val)
      have eq : wordCRT hc n z = (x.val,y.val) := (wordCRT hc n).apply_symm_apply _
      have dx : ExactPeriod (wordCRT hc n z).1 d := by rw [eq]; exact x.property
      have dy : ExactPeriod (wordCRT hc n z).2 e := by rw [eq]; exact y.property
      exact ⟨⟨z, exactPeriod_crt hc dx dy, dx, dy⟩, Prod.ext (Subtype.ext (congrArg Prod.fst eq))
        (Subtype.ext (congrArg Prod.snd eq))⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).trans (Nat.card_prod A B)

/-- Six starts already come from pairing the periods two and three.
Of the 426 exact returns, 138 are missed by multiplying the two
least-period-six counts. -/
theorem mod_twelve_pairs :
    mixedCount (by decide : Nat.Coprime 3 4) 3 2 3 = 6 ∧
    exactCount 12 3 6 - mixedCount (by decide : Nat.Coprime 3 4) 3 6 6 = 138 := by
  have two := exact_from_fixed 3 3 2 (by decide)
  have three := exact_from_fixed 4 3 3 (by decide)
  have f := exact_from_fixed 3 3 1 (by decide)
  have g := exact_from_fixed 4 3 1 (by decide)
  rw [show (Nat.divisors 2).erase 2 = {1} by decide] at two
  rw [show (Nat.divisors 3).erase 3 = {1} by decide] at three
  simp [ternary_triple_returns.1] at f
  simp [mod_four_triple_returns.1] at g
  simp [ternary_triple_returns.2.1, f] at two
  simp [mod_four_triple_returns.2.2.1, g] at three
  rw [mixed_product, mixed_product, two, three, mod_twelve_exact_six.1, mod_twelve_exact_six.2.2.2]
  decide

end JointFactors

/-! Arithmetic complexity for one cell of the three-times-a-power-of-two
table. Inputs already include the odd part t and the valuation r.
We use natural numbers with truncated subtraction. The two sum loops
use a single index and need no table of input-dependent constants. -/

namespace CellCost

structure Inputs where
  a : ℕ
  s : ℕ
  h : ℕ
  t : ℕ
  r : ℕ

inductive Expr where
  | zero | one | two | three
  | a | s | h | t | r | index
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | cap (x y : Expr)
  | shift (x : Expr)
  | select (x y yes no : Expr)
  | loop (bound body : Expr)

namespace Expr

def eval (v : Inputs) (i : ℕ) : Expr → ℕ
  | zero => 0
  | one => 1
  | two => 2
  | three => 3
  | a => v.a
  | s => v.s
  | h => v.h
  | t => v.t
  | r => v.r
  | index => i
  | add x y => eval v i x + eval v i y
  | sub x y => eval v i x - eval v i y
  | mul x y => eval v i x * eval v i y
  | cap x y => min (eval v i x) (eval v i y)
  | shift x => 2 ^ eval v i x
  | select x y yes no => if eval v i x = eval v i y then eval v i yes else eval v i no
  | loop bound body => ∑ j ∈ range (eval v i bound), eval v j body

/-- Upper charge in integer operations. A minimum or selection uses
one comparison. Even both branches are charged. A loop pays for a
final test and three operations per pass for testing, incrementing
and accumulating, in addition to evaluating its body. -/
def work (v : Inputs) (i : ℕ) : Expr → ℕ
  | zero | one | two | three | a | s | h | t | r | index => 0
  | add x y | sub x y | mul x y | cap x y => work v i x + work v i y + 1
  | shift x => work v i x + 1
  | select x y yes no => work v i x + work v i y + work v i yes + work v i no + 1
  | loop bound body => work v i bound + 1 +
      ∑ j ∈ range (eval v i bound), (work v j body + 3)

def tail (x : Expr) : Expr :=
  select x zero one (select s zero (shift (cap a x))
    (shift (add (sub a s)
      (loop (cap a s) (cap x (mul (add one (sub a index)) (shift (sub (sub s one) index))))))))

def exponent (x : Expr) : Expr :=
  select x zero (mul two (cap a (add s one)))
    (add (mul two a)
      (loop (cap s x)
        (mul (shift (add index one))
          (cap a (sub (add (add s x) one) (mul two (add index one)))))))

def period : Expr := mul t (shift r)

def column : Expr :=
  select period one one
    (select period (mul three (shift r))
      (sub (shift (exponent r))
        (select r zero one (shift (exponent (sub r one))))) zero)

def cell : Expr :=
  mul (sub (tail h) (select h zero zero (tail (sub h one)))) column

theorem eval_tail (v : Inputs) (i : ℕ) :
    eval v i (tail h) = tailCount v.a v.s v.h ∧
    eval v i (tail (sub h one)) = tailCount v.a v.s (v.h-1) := by
  simp only [tail, eval, tailCount]
  exact ⟨rfl,rfl⟩

theorem eval_exponent (v : Inputs) (i : ℕ) :
    eval v i (exponent r) = cubeExponent v.a v.s v.r ∧
    eval v i (exponent (sub r one)) = cubeExponent v.a v.s (v.r-1) := by
  simp only [exponent, eval, cubeExponent]
  exact ⟨rfl,rfl⟩

theorem eval_column (v : Inputs) (i : ℕ) (odd : Odd v.t) :
    eval v i column = columnCount v.a v.s (v.t*2^v.r) := by
  have fact : (v.t*2^v.r).factorization 2 = v.r := by
    rw [Nat.factorization_mul odd.pos.ne' (Nat.two_pow_pos v.r).ne', add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp
        odd.coprime_two_right.symm), Nat.factorization_pow_self Nat.prime_two, zero_add]
  simp only [column, period, eval, (eval_exponent v i).1, (eval_exponent v i).2,
    columnCount, fact]

theorem eval_cell (v : Inputs) (odd : Odd v.t) :
    eval v 0 cell = jointCount (2^v.a) (3*2^v.s) v.h (v.t*2^v.r) := by
  simp only [cell, eval, (eval_tail v 0).1, (eval_tail v 0).2, eval_column v 0 odd]
  exact (joint_closed _ _ _ _).symm

theorem work_cell (v : Inputs) :
    work v 0 cell ≤ 100 * (v.s + 1) := by
  simp only [cell, column, period, exponent, tail, work, eval, sum_const, card_range,
    smul_eq_mul]
  omega

end Expr

/-- A fixed expression of at most 100(s+1) integer operations per
cell, given the odd part and valuation. No bound on bit cost is used. -/
theorem linear_cell (a s h d : ℕ) (hd : 0 < d) :
    let r := d.factorization 2
    let v : Inputs := ⟨a,s,h,d/2^r,r⟩
    Expr.eval v 0 Expr.cell = jointCount (2^a) (3*2^s) h d ∧
    Expr.work v 0 Expr.cell ≤ 100 * (s+1) := by
  let v : Inputs := ⟨a,s,h,d/2^d.factorization 2,d.factorization 2⟩
  have odd : Odd v.t := (Nat.coprime_ordCompl Nat.prime_two hd.ne').symm.odd_of_right
  have eq : v.t * 2^v.r = d := (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self d 2)
  exact ⟨(Expr.eval_cell v odd).trans (congrArg (jointCount (2^a) (3*2^s) h) eq),
    Expr.work_cell v⟩

end CellCost

end
end Ducci
