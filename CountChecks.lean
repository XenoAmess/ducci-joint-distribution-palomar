module
public import Totals

@[expose] public section
namespace Ducci.Trace
open Function Finset
noncomputable section
variable {m n i h e d : ℕ} [NeZero m] [NeZero n] {x : Word m n}

omit [NeZero m] [NeZero n] in
theorem cumulative_iff (pair : HasPair x i e) (pos : 0 < d) :
    step^[h+d] x = step^[h] x ↔ i ≤ h ∧ e ∣ d := by
  rw [Nat.add_comm,iterate_add_apply]
  constructor
  · intro ret
    have le : i ≤ h := le_of_not_gt fun bad => pair.2.2.1 h bad d pos ret
    refine ⟨le,?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_comm i k,iterate_add_apply] at ret
    let y := step^[i] x
    have hp : IsPeriodicPt step e y := pair.2.1
    have hd : IsPeriodicPt step d y := by
      apply (bijOn_periodicPts step).injOn.iterate (bijOn_periodicPts step).mapsTo k
        (mk_mem_periodicPts pair.1 (hp.apply_iterate d)) (mk_mem_periodicPts pair.1 hp)
      rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply]
      exact ret
    have pe := minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts pair.1 hp)
    have eq : e = minimalPeriod step y := le_antisymm
      (le_of_not_gt fun lt => pair.2.2.2 _ pe lt (isPeriodicPt_minimalPeriod _ _))
      (hp.minimalPeriod_le pair.1)
    rw [eq]
    exact hd.minimalPeriod_dvd
  · rintro ⟨le,u,rfl⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_comm i k,iterate_add_apply,Nat.mul_comm]
    exact (pair.2.1.apply_iterate k).const_mul u

def cumulative (m n h d : ℕ) : ℕ :=
  Nat.card {x : Word m n // step^[h+d] x = step^[h] x}

theorem cumulative_eq (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    cumulative m n h d = ∑ i ∈ range (h+1), ∑ e ∈ d.divisors, jointCount m n i e := by
  classical
  let S := (range (h+1)) ×ˢ d.divisors
  let X (q : S) := {x : Word m n // HasPair x q.val.1 q.val.2}
  let f : (Σ q, X q) → {x : Word m n // step^[h+d] x = step^[h] x} := fun ⟨q,y⟩ =>
    ⟨y.val,(cumulative_iff y.property hd).mpr
      ⟨Nat.le_of_lt_succ (mem_range.mp (mem_product.mp q.property).1),
      (Nat.mem_divisors.mp (mem_product.mp q.property).2).1⟩⟩
  have bij : Bijective f := by
    constructor
    · rintro ⟨q,x⟩ ⟨t,y⟩ eq
      have ex : x.val = y.val := congrArg Subtype.val eq
      have et : HasPair x.val t.val.1 t.val.2 := ex.symm ▸ y.property
      have e : q = t := Subtype.ext ((hasPair_existsUnique m n x.val).unique x.property et)
      subst t
      rw [show x = y from Subtype.ext ex]
    · rintro ⟨x,hx⟩
      obtain ⟨⟨i,e⟩,pair,_⟩ := hasPair_existsUnique m n x
      obtain ⟨le,dv⟩ := (cumulative_iff pair hd).mp hx
      have mem : (i,e) ∈ S := mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le le), Nat.mem_divisors.mpr ⟨dv,hd.ne'⟩⟩
      exact ⟨⟨⟨(i,e),mem⟩,⟨x,pair⟩⟩,rfl⟩
  unfold cumulative
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_sigma]
  exact (sum_subtype S (fun _ => Iff.rfl)
    (fun q => jointCount m n q.1 q.2)).symm.trans (sum_product _ _ _)

def difference (m n h d : ℕ) :=
  cumulative m n h d - if h = 0 then 0 else cumulative m n (h-1) d

theorem layer_eq (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    difference m n h d = ∑ e ∈ d.divisors, jointCount m n h e := by
  cases h with
  | zero => simp [difference,cumulative_eq m n _ _ hd]
  | succ h => simp only [difference,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,
      cumulative_eq m n _ _ hd,sum_range_succ,Nat.add_sub_cancel_left]

theorem inversion (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    jointCount m n h d = difference m n h d -
      ∑ e ∈ d.divisors.erase d, jointCount m n h e := by
  have mem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩
  rw [layer_eq m n h d hd,← add_sum_erase _ _ mem,Nat.add_sub_cancel]

def systems : List (ℕ × ℕ) :=
  (((List.range 21).map (·+1) ++ [25,27,28,30,35,36,45,49,63,72,81,105]).flatMap
    (fun m => (List.range 10).map fun k => (m,k+1))).filter fun u => u.1^u.2 ≤ 80000

def dyadic : List (ℕ × ℕ) :=
  [(1,0),(2,0),(3,0),(4,0),(5,0),(1,1),(2,1),(3,1),(1,2)]

theorem systems_total :
    systems.length = 139 ∧ (systems.map (fun u => u.1^u.2)).sum = 949307 ∧
    dyadic.length = 9 ∧ (dyadic.map (fun u => (2^u.1)^(3*2^u.2))).sum = 307848 := by
  decide +kernel

theorem starts_total :
    (systems.map (fun u => Nat.card (Word u.1 u.2))).sum = 949307 ∧
    (dyadic.map (fun u => Nat.card (Word (2^u.1) (3*2^u.2)))).sum = 307848 := by
  constructor
  · refine Eq.trans ?_ systems_total.2.1
    congr 1
    refine List.map_congr_left fun u hu => ?_
    have : ∀ z ∈ systems, z.2 ≠ 0 := by decide +kernel
    let _ : NeZero u.2 := ⟨this _ hu⟩
    exact word_card _ _
  · refine Eq.trans ?_ systems_total.2.2.2
    congr 1
    exact List.map_congr_left fun u _ => word_card _ _

def powers (p : ℕ) :=
  ((List.range 4).flatMap fun s =>
    ([1,2,3,4,6,8].filter (fun b => b*p^s ≤ 54 ∧ b%p ≠ 0)).map fun b =>
      let n := b*p^s
      let H := fun a => if n%2 ≠ 0 then (if p = 2 then a else 0)
        else if s = 0 then 1 else (1+a*(p-1))*p^(s-1)
      (n,([0,1,2] ++ ([1,2,3,4,5,6].flatMap fun a =>
        [H a-1,H a,H a+1])).eraseDups.length))

theorem power_tests :
    ((([2,3,5,7,11].flatMap powers).map Prod.snd).sum = 525) ∧ 525*6 = 3150 := by
  decide +kernel

theorem product_count {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [← card_product]
  symm
  refine card_bij (fun q _ => q.1 * q.2) ?_ ?_ ?_
  · intro q hq
    obtain ⟨u,v⟩ := mem_product.mp hq
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp u).1
      (Nat.mem_divisors.mp v).1,mul_ne_zero ha hb⟩
  · intro q hq r hr e
    obtain ⟨u,v⟩ := mem_product.mp hq
    obtain ⟨s,t⟩ := mem_product.mp hr
    have qu := (Nat.mem_divisors.mp u).1
    have qv := (Nat.mem_divisors.mp v).1
    have rs := (Nat.mem_divisors.mp s).1
    have rt := (Nat.mem_divisors.mp t).1
    have eq : q.1 = r.1 := Nat.dvd_antisymm
      (((h.of_dvd_left qu).of_dvd_right rt).dvd_of_dvd_mul_right (e ▸ dvd_mul_right q.1 q.2))
      (((h.of_dvd_left rs).of_dvd_right qv).dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right r.1 r.2))
    rw [eq] at e
    exact Prod.ext eq (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos rs (Nat.pos_of_ne_zero ha)) e)
  · intro y hy
    obtain ⟨u,v,hu,hv,e⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hy).1
    exact ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,ha⟩,Nat.mem_divisors.mpr ⟨hv,hb⟩⟩,e⟩

theorem power_count (p k : ℕ) (hp : p.Prime) : (p^k).divisors.card = k+1 := by
  rw [Nat.divisors_prime_pow hp,card_map,card_range]

theorem six_sizes :
    (6:ℕ).divisors.card = 4 ∧ (60:ℕ).divisors.card = 12 ∧
    (10368:ℕ).divisors.card = 40 ∧ (10800:ℕ).divisors.card = 60 ∧
    (486:ℕ).divisors.card = 12 ∧ (1193556:ℕ).divisors.card = 48 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (2^1*3^1 : ℕ).divisors.card = 4
    rw [product_count (a := 2^1) (b := 3^1) (by decide) (by decide) (by decide),
      power_count 2 1 (by decide),
      power_count 3 1 (by decide)]
  · change (2^2*3^1*5^1 : ℕ).divisors.card = 12
    rw [product_count (a := 2^2*3^1) (b := 5^1) (by decide) (by decide) (by decide),
      product_count (a := 2^2) (b := 3^1) (by decide) (by decide) (by decide),
      power_count 2 2 (by decide),
      power_count 3 1 (by decide),
      power_count 5 1 (by decide)]
  · change (2^7*3^4 : ℕ).divisors.card = 40
    rw [product_count (a := 2^7) (b := 3^4) (by decide) (by decide) (by decide),
      power_count 2 7 (by decide),
      power_count 3 4 (by decide)]
  · change (2^4*3^3*5^2 : ℕ).divisors.card = 60
    rw [product_count (a := 2^4*3^3) (b := 5^2) (by decide) (by decide) (by decide),
      product_count (a := 2^4) (b := 3^3) (by decide) (by decide) (by decide),
      power_count 2 4 (by decide),
      power_count 3 3 (by decide),
      power_count 5 2 (by decide)]
  · change (2^1*3^5 : ℕ).divisors.card = 12
    rw [product_count (a := 2^1) (b := 3^5) (by decide) (by decide) (by decide),
      power_count 2 1 (by decide),
      power_count 3 5 (by decide)]
  · change (2^2*3^1*7^1*13^1*1093^1 : ℕ).divisors.card = 48
    rw [product_count (a := 2^2*3^1*7^1*13^1) (b := 1093^1) (by decide) (by decide) (by decide),
      product_count (a := 2^2*3^1*7^1) (b := 13^1) (by decide) (by decide) (by decide),
      product_count (a := 2^2*3^1) (b := 7^1) (by decide) (by decide) (by decide),
      product_count (a := 2^2) (b := 3^1) (by decide) (by decide) (by decide),
      power_count 2 2 (by decide),
      power_count 3 1 (by decide),
      power_count 7 1 (by decide),
      power_count 13 1 (by decide),
      power_count 1093 1 (by decide +kernel)]

theorem direct_cells :
    ((2+2)*(6:ℕ).divisors.card + (3+2)*(60:ℕ).divisors.card +
     (14+2)*(10368:ℕ).divisors.card + (9+2)*(10800:ℕ).divisors.card +
     (27+2)*(486:ℕ).divisors.card + (4+2)*(1193556:ℕ).divisors.card) = 2012 := by
  obtain ⟨a,b,c,d,e,f⟩ := six_sizes
  rw [a,b,c,d,e,f]

end
end Ducci.Trace
