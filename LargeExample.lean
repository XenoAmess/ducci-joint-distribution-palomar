module

public import SupportCases
public import Totals
public import CoefficientLaw

@[expose] public section
namespace Ducci.LargeExample
noncomputable section
open Grid OrbitSupport Finset Function

/-! The period support at modulus 5400 and length 30. The finite checks use
only natural numbers. The local bounds are proved over the actual residue fields. -/

section Field
variable {K : Type} [Field K]

/-- A generator of the required order can be located without choosing a
particular splitting field. -/
theorem away {n a b : ℕ} (z : Roots K n) (ha : 0 < a) (hb : 0 < b) (lt : a+b < n) :
    ∃ x : K, x^n = 1 ∧ x^a ≠ 1 ∧ x^b ≠ 1 := by
  classical
  let R (k : ℕ) := Polynomial.nthRootsFinset k (1:K)
  have bound (k : ℕ) : (R k).card ≤ k :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots k _)
  by_contra bad
  have sub : univ.image z.val ⊆ R a ∪ R b := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    by_cases h : z.val i ^ a = 1
    · exact mem_union_left _ ((Polynomial.mem_nthRootsFinset ha _).mpr h)
    exact mem_union_right _ ((Polynomial.mem_nthRootsFinset hb _).mpr
      (by by_contra e; exact bad ⟨_,z.pow_eq_one i,h,e⟩))
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (bound a) (bound b)))
  rw [card_image_of_injective _ (BinaryReturn.root_injective z),card_univ,Fintype.card_fin] at le
  exact lt.not_ge le

/-- The p^i-th power sends x to its inverse when x has order dividing p^i+1. -/
theorem relation {x : K} {p r : ℕ} (hp : p.Prime) (hz : (p:K) = 0)
    (hx : x^(r+2) = 1) (ne : x ≠ -1) (i : ℕ) (hi : r+1 = p^i) :
    (1+x)^r * x = 1 := by
  have frob (j : ℕ) : (1+x)^(p^j) = 1+x^(p^j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,ih,prime_sum_power hp hz,one_pow,pow_mul]
  have h := frob i
  rw [← hi] at h
  have nz : 1+x ≠ 0 := fun e => ne (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e))
  apply mul_right_cancel₀ nz
  rw [mul_right_comm,← pow_succ,h,add_mul,one_mul,← pow_succ,hx,one_mul,add_comm]

theorem period_link {x y : K} {r : ℕ} (eq : y^r*x = 1) (k : ℕ) :
    y^(r*k) = 1 ↔ x^k = 1 := by
  have h := congrArg (fun u : K => u^k) eq
  change (y^r*x)^k = 1^k at h
  rw [mul_pow,← pow_mul,one_pow] at h
  constructor <;> intro e <;> simpa [e] using h

theorem square_ne {x : K} (ne : x ≠ -1) (n : x ≠ 1) : x^2 ≠ 1 := by
  intro h
  have e : (x-1)*(x+1) = 0 := by rw [show (x-1)*(x+1) = x^2-1 by ring,h,sub_self]
  exact ne (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr n)))

section Three
variable [CharP K 3]

theorem order_two : orderOf (1+(1:K)) = 2 := by
  have h : 1+(1:K) = -1 := by
    rw [← add_eq_zero_iff_eq_neg,show 1+(1:K)+1 = 3 by ring]
    simpa using CharP.cast_eq_zero K 3
  rw [h]
  apply orderOf_eq_prime (by simp)
  exact fun e => (ZMod.castHom_injective (n:=3) K).ne (by decide : -(1:ZMod 3) ≠ 1)
    (by rw [map_neg,map_one,e])

theorem three_upper {x : K} (hx : x^10 = 1) (ne : x ≠ -1) :
    orderOf (1+x) ∈ ({2,10,20,40,80} : Finset ℕ) := by
  by_cases n : x = 1
  · rw [n,order_two]; decide
  have eq := relation (r:=8) Nat.prime_three (CharP.cast_eq_zero K 3) hx ne 2 rfl
  have odd : (1+x)^5 ≠ 1 := by
    intro h
    let y := 1+x
    have t : y^8*x = 1 := eq
    have u : y^5 = 1 := h
    have ex : x = y^2 := by
      calc
        x = (y^5)^2*x := by rw [u,one_pow,one_mul]
        _ = y^2*(y^8*x) := by ring
        _ = y^2 := by rw [t,mul_one]
    have z : (y+1)^2 = 0 := by
      rw [show (y+1)^2 = y^2-y+1+3*y by ring,← ex,
        show (3:K) = 0 by simpa using CharP.cast_eq_zero K 3]
      unfold y
      ring
    have e := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero z)
    exact n (by rw [ex,e]; simp)
  have test : ∀ k ∈ Nat.divisors 80, ¬ k ∣ 16 → ¬ k ∣ 5 →
      k ∈ ({2,10,20,40,80} : Finset ℕ) := by decide
  exact test _ (Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one ((period_link eq 10).mpr hx),
    by decide⟩) (fun h => square_ne ne n ((period_link eq 2).mp
      (orderOf_dvd_iff_pow_eq_one.mp h))) (mt orderOf_dvd_iff_pow_eq_one.mp odd)

theorem three_eighty (z : Roots K 10) :
    ∃ x : K, x^10 = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = 80 := by
  obtain ⟨x,hx,h2,h5⟩ := away z (a:=2) (b:=5) (by decide) (by decide) (by decide)
  have ne : x ≠ -1 := by intro e; simp [e] at h2
  have eq := relation (r:=8) Nat.prime_three (CharP.cast_eq_zero K 3) hx ne 2 rfl
  have test : ∀ k ∈ Nat.divisors 80, ¬ k ∣ 16 → ¬ k ∣ 40 → k = 80 := by decide
  exact ⟨x,hx,ne,test _ (Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one
    ((period_link eq 10).mpr hx),by decide⟩)
    (fun h => h2 ((period_link eq 2).mp (orderOf_dvd_iff_pow_eq_one.mp h)))
    (fun h => h5 ((period_link eq 5).mp (orderOf_dvd_iff_pow_eq_one.mp h)))⟩
end Three

section Five
variable [CharP K 5]

theorem order_four : orderOf (1+(1:K)) = 4 := by
  refine Eq.trans (b:=orderOf (1+(1:ZMod 5))) ?_ ?_
  · apply orderOf_eq_orderOf_iff.mpr
    intro n
    have e := (ZMod.castHom_injective (n:=5) K).eq_iff (a := (1+(1:ZMod 5))^n) (b := 1)
    rwa [map_pow,map_add,map_one] at e
  · exact orderOf_eq_of_pow_and_pow_div_prime (by decide) (by
      intro p hp hd
      have e : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_mul.mp
        (show p ∣ 2*2 from hd) |>.elim id id)).resolve_left hp.ne_one
      subst p; decide)


theorem five_upper {x : K} (hx : x^6 = 1) (ne : x ≠ -1) :
    orderOf (1+x) ∈ ({4,6,12,24} : Finset ℕ) := by
  by_cases n : x = 1
  · rw [n,order_four]; decide
  have eq := relation (r:=4) Nat.prime_five (CharP.cast_eq_zero K 5) hx ne 1 rfl
  have odd : (1+x)^3 ≠ 1 := by
    intro h
    have h2 := (period_link eq 3).mp (by rw [show 4*3 = 3*4 by decide,pow_mul,h,one_pow])
    have e := congrArg (fun u : K => u^3) (CoefficientLaw.cube_identity h2 n).1
    change (1+x)^3 = (-x^2)^3 at e
    rw [h,show (-x^2)^3 = -(x^3)^2 by ring,h2,one_pow] at e
    exact (ZMod.castHom_injective (n:=5) K).ne (by decide : (1:ZMod 5) ≠ -1)
      (by rw [map_neg,map_one]; exact e)
  have test : ∀ k ∈ Nat.divisors 24, ¬ k ∣ 8 → ¬ k ∣ 3 →
      k ∈ ({4,6,12,24} : Finset ℕ) := by decide
  exact test _ (Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one ((period_link eq 6).mpr hx),
    by decide⟩) (fun h => square_ne ne n ((period_link eq 2).mp
      (orderOf_dvd_iff_pow_eq_one.mp h))) (mt orderOf_dvd_iff_pow_eq_one.mp odd)

theorem five_six (z : Roots K 6) :
    ∃ x : K, x^6 = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = 6 := by
  obtain ⟨u,hu,h2,_⟩ := away z (a:=2) (b:=3) (by decide) (by decide) (by decide)
  let x := u^2
  have cube : x^3 = 1 := by unfold x; rw [← pow_mul]; exact hu
  have hx : x^6 = 1 := by rw [show 6 = 3*2 by rfl,pow_mul,cube,one_pow]
  have ne : x ≠ -1 := by
    intro e
    rw [e,show (-(1:K))^3 = -1 by ring] at cube
    exact (ZMod.castHom_injective (n:=5) K).ne (by decide : -(1:ZMod 5) ≠ 1)
      (by rw [map_neg,map_one,cube])
  have subs : (1+x)^6 = 1 := by
    rw [(CoefficientLaw.cube_identity cube h2).1,show (-x^2)^6 = (x^3)^4 by ring,cube,one_pow]
  have test : ∀ k ∈ ({4,6,12,24} : Finset ℕ), k ∣ 6 → k = 6 := by decide
  exact ⟨x,hx,ne,test _ (five_upper hx ne) (orderOf_dvd_of_pow_eq_one subs)⟩

end Five
end Field

/-! The local cutoffs are 3,3,2 since each prime divides the length exactly once. -/

theorem primes : (5400:ℕ).primeFactors = {2,3,5} := by
  rw [show (5400:ℕ) = 2^3*(3^3*5^2) by rfl,Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_three,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_five]
  decide

theorem exponent {p r a n : ℕ} (hp : p.Prime) (eq : n = p^a*r)
    (nr : ¬ p ∣ r) (pos : r ≠ 0) : n.factorization p = a := by
  rw [eq,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) pos,add_apply,
    Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd nr,add_zero]

theorem length :
    (30:ℕ).factorization 2 = 1 ∧ (30:ℕ).factorization 3 = 1 ∧
      (30:ℕ).factorization 5 = 1 :=
  ⟨exponent (r:=15) Nat.prime_two rfl (by decide) (by decide),
   exponent (r:=10) Nat.prime_three rfl (by decide) (by decide),
   exponent (r:=6) Nat.prime_five rfl (by decide) (by decide)⟩

theorem precisions :
    (5400:ℕ).factorization 2 = 3 ∧ (5400:ℕ).factorization 3 = 3 ∧
      (5400:ℕ).factorization 5 = 2 :=
  ⟨exponent (r:=675) Nat.prime_two rfl (by decide) (by decide),
   exponent (r:=200) Nat.prime_three rfl (by decide) (by decide),
   exponent (r:=216) Nat.prime_five rfl (by decide) (by decide)⟩

theorem height : fullHeight 5400 30 = 9 := by
  rw [fullHeight,primes,sup_insert,sup_insert,sup_singleton]
  simp only [primeHeight,show Even 30 from ⟨15,rfl⟩,ite_true,
    length.1,length.2.1,length.2.2,precisions.1,precisions.2.1,precisions.2.2]
  decide

section Orbit
variable {p a B : ℕ} (F : Setup p a 30 B)

theorem sizes (h : (30:ℕ).factorization p = 1) :
    F.b = 30/p ∧ ∀ o : F.Orbits, (F.data o).cutoff = a := by
  have e := F.spatial_valuation.symm.trans h
  constructor
  · rw [← F.spatial_order,primePartFree,h,pow_one]
  · intro o
    rw [SupportOrbit.cutoff,show (F.data o).s = 1 from e,
      show (F.data o).a = a from rfl,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    omega

theorem bases (k : ℕ) :
    (∃ o : F.Orbits, (F.data o).base = k) ↔
      ∃ x : F.S.R 1, x^F.b = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = k := by
  constructor
  · rintro ⟨o,rfl⟩
    let u : F.Pt := o.out
    have e : F.orbit u = o := o.out_eq
    have h := (F.data_spec u).1
    rw [e] at h
    exact ⟨F.X u, (F.Z 1).pow_eq_one u.val.1,
      by intro eq
         have r := F.relation u
         rw [eq,add_neg_cancel] at r
         let _ := F.S.field.toField
         exact OddReturn.root_ne (F.W 1) _ r,
      h.symm⟩
  · rintro ⟨x,h,ne,rfl⟩
    obtain ⟨u,hu⟩ := F.spatial_roots.2 ⟨x,h,ne⟩
    have e : F.X u = x := congrArg Subtype.val hu
    exact ⟨F.orbit u,(F.data_spec u).1.trans (by rw [e])⟩

def offers (d : ℕ) : Prop := ∃ o : F.Orbits, (F.data o).allowed d

theorem offer_mul {k j : ℕ} (h : (30:ℕ).factorization p = 1)
    (base : ∃ x : F.S.R 1, x^F.b = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = k)
    (le : j ≤ a) : offers F (k*p^j) := by
  obtain ⟨o,rfl⟩ := (bases F k).mpr base
  exact ⟨o,Or.inr ⟨j,by rw [(sizes F h).2]; exact le,rfl⟩⟩

theorem base_two (F : Setup 2 a 30 B) (k : ℕ) :
    (∃ x : F.S.R 1, x^F.b = 1 ∧ x ≠ -1 ∧ orderOf (1+x) = k) ↔
      k ∈ ({3,5,15} : Finset ℕ) := by
  let _ := F.S.field.toField
  have h : (2:F.S.R 1) = 0 := by simpa using F.S.residue_p_zero Nat.prime_two
  have neg : (-1:F.S.R 1) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two,h])
  have b : F.b = 15 := (sizes F length.1).1
  let z : Roots (F.S.R 1) 15 := Eq.mp (congrArg (Roots (F.S.R 1)) b) (F.Z 1)
  rw [b,neg,← SupportCases.root_orders z]
  constructor
  · rintro ⟨x,hx,ne,rfl⟩
    exact ⟨_,(SupportCases.translate h hx ne).1,(SupportCases.translate h hx ne).2,rfl⟩
  · rintro ⟨x,hx,ne,rfl⟩
    exact ⟨_,(SupportCases.translate h hx ne).1,(SupportCases.translate h hx ne).2,
      by rw [SupportCases.translate_twice h]⟩

end Orbit

def upper : Finset ℕ := {1,2,3,4,5,6,10,12,15,18,20,24,30,40,54,60,80,90,100,120,150,180,240,270,360,540,600,720,1080,2160,300}
def generators : Finset ℕ := {2,3,4,5,18,24,40,54,80,100,150}
def present : Finset ℕ := {1,2,3,4,5,6,10,12,15,18,20,24,30,36,40,54,60,72,80,90,100,108,120,150,180,200,216,240,270,300,360,400,450,540,600,720,900,1080,1200,1350,1800,2160,2700,3600,5400,10800}
def missing : Finset ℕ := {8,9,16,25,27,45,48,50,75,135,144,225,432,675}

section Tables
variable (T : Tables 5400 30)

theorem allowed_upper (i : T.Index) (d : ℕ) (h : (T.record i).allowed d) : d ∈ upper := by
  rcases i with ⟨⟨p,hp⟩,o⟩
  have primes' := hp
  rw [primes] at primes'
  simp only [mem_insert,mem_singleton] at primes'
  let F : Setup p ((5400:ℕ).factorization p) 30 _ := T ⟨p,hp⟩
  change (F.data o).allowed d at h
  rcases h with rfl | ⟨j,hj,rfl⟩
  · decide
  obtain ⟨x,hx,ne,ord⟩ := (bases F _).mp ⟨o,rfl⟩
  let _ := F.S.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero F.hp).mpr (F.S.residue_p_zero F.hp)
  change (F.data o).base * p^j ∈ upper
  rw [← ord]
  rcases primes' with rfl | rfl | rfl
  · rw [(sizes F length.1).2,precisions.1] at hj
    have all : ∀ k ∈ ({3,5,15} : Finset ℕ), ∀ r ∈ range 4, k*2^r ∈ upper := by decide
    exact all _ ((base_two F _).mp ⟨x,hx,ne,rfl⟩) j (mem_range.mpr (by omega))
  · rw [(sizes F length.2.1).2,precisions.2.1] at hj
    rw [show F.b = 10 from (sizes F length.2.1).1] at hx
    have all : ∀ k ∈ ({2,10,20,40,80} : Finset ℕ), ∀ r ∈ range 4, k*3^r ∈ upper := by decide
    exact all _ (three_upper hx ne) j (mem_range.mpr (by omega))
  · rw [(sizes F length.2.2).2,precisions.2.2] at hj
    rw [show F.b = 6 from (sizes F length.2.2).1] at hx
    have all : ∀ k ∈ ({4,6,12,24} : Finset ℕ), ∀ r ∈ range 3, k*5^r ∈ upper := by decide
    exact all _ (five_upper hx ne) j (mem_range.mpr (by omega))

theorem realizable (k : ℕ) (h : k ∈ generators) :
    ∃ i : T.Index, (T.record i).allowed k := by
  let q₂ : ↥(5400:ℕ).primeFactors := ⟨2,by rw [primes]; decide⟩
  let q₃ : ↥(5400:ℕ).primeFactors := ⟨3,by rw [primes]; decide⟩
  let q₅ : ↥(5400:ℕ).primeFactors := ⟨5,by rw [primes]; decide⟩
  let F : Setup 2 ((5400:ℕ).factorization 2) 30 _ := T q₂
  let G : Setup 3 ((5400:ℕ).factorization 3) 30 _ := T q₃
  let H : Setup 5 ((5400:ℕ).factorization 5) 30 _ := T q₅
  have two (e j : ℕ) (x : e ∈ ({3,5,15}:Finset ℕ)) (le : j ≤ 3) :
      ∃ i : T.Index, (T.record i).allowed (e*2^j) := by
    obtain ⟨o,u⟩ := offer_mul F length.1 ((base_two F _).mpr x)
      (j:=j) (by rw [precisions.1]; exact le)
    exact ⟨⟨q₂,o⟩,u⟩
  have three (e j : ℕ) (x : e = 2 ∨ e = 80) (le : j ≤ 3) :
      ∃ i : T.Index, (T.record i).allowed (e*3^j) := by
    let _ := G.S.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (G.S.residue_p_zero Nat.prime_three)
    have b : G.b = 10 := (sizes G length.2.1).1
    have base : ∃ y : G.S.R 1, y^G.b = 1 ∧ y ≠ -1 ∧ orderOf (1+y) = e := by
      rw [b]
      rcases x with rfl|rfl
      · refine ⟨1,one_pow _,?_,order_two⟩
        intro v
        exact (ZMod.castHom_injective (n:=3) (G.S.R 1)).ne (by decide : (1:ZMod 3) ≠ -1)
          (by rw [map_neg,map_one]; exact v)
      exact three_eighty (Eq.mp (congrArg (Roots (G.S.R 1)) b) (G.Z 1))
    obtain ⟨o,u⟩ := offer_mul G length.2.1 base (j:=j) (by rw [precisions.2.1]; exact le)
    exact ⟨⟨q₃,o⟩,u⟩
  have five (e j : ℕ) (x : e = 4 ∨ e = 6) (le : j ≤ 2) :
      ∃ i : T.Index, (T.record i).allowed (e*5^j) := by
    let _ := H.S.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr (H.S.residue_p_zero Nat.prime_five)
    have b : H.b = 6 := (sizes H length.2.2).1
    have base : ∃ y : H.S.R 1, y^H.b = 1 ∧ y ≠ -1 ∧ orderOf (1+y) = e := by
      rw [b]
      rcases x with rfl|rfl
      · refine ⟨1,one_pow _,?_,order_four⟩
        intro v
        exact (ZMod.castHom_injective (n:=5) (H.S.R 1)).ne (by decide : (1:ZMod 5) ≠ -1)
          (by rw [map_neg,map_one]; exact v)
      exact five_six (Eq.mp (congrArg (Roots (H.S.R 1)) b) (H.Z 1))
    obtain ⟨o,u⟩ := offer_mul H length.2.2 base (j:=j) (by rw [precisions.2.2]; exact le)
    exact ⟨⟨q₅,o⟩,u⟩
  simp only [generators,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact three 2 0 (by decide) (by decide)
  · exact two 3 0 (by decide) (by decide)
  · exact five 4 0 (by decide) (by decide)
  · exact two 5 0 (by decide) (by decide)
  · exact three 2 2 (by decide) (by decide)
  · exact two 3 3 (by decide) (by decide)
  · exact two 5 3 (by decide) (by decide)
  · exact three 2 3 (by decide) (by decide)
  · exact three 80 0 (by decide) (by decide)
  · exact five 4 2 (by decide) (by decide)
  · exact five 6 2 (by decide) (by decide)
end Tables

/-! A finite certificate for lcm closure. Every permitted local value lies
in upper. For the reverse inclusion just eleven of them are needed. -/

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem partition : (10800:ℕ).divisors = present ∪ missing := by
  have check : ∀ a ∈ Nat.divisors 16, ∀ b ∈ Nat.divisors 27,
      ∀ c ∈ Nat.divisors 25, a*(b*c) ∈ present ∪ missing := by decide
  have back : ∀ d ∈ present ∪ missing, d ∣ 10800 := by decide
  ext d
  rw [Nat.mem_divisors]
  constructor
  · rintro ⟨h,_⟩
    obtain ⟨a,s,ha,hs,rfl⟩ := Nat.dvd_mul.mp (show d ∣ 16*(27*25) from h)
    obtain ⟨b,c,hb,hc,rfl⟩ := Nat.dvd_mul.mp hs
    exact check a (Nat.mem_divisors.mpr ⟨ha,by decide⟩)
      b (Nat.mem_divisors.mpr ⟨hb,by decide⟩) c (Nat.mem_divisors.mpr ⟨hc,by decide⟩)
  · exact fun h => ⟨back d h,by decide⟩

def joinBelow (s : Finset ℕ) (d : ℕ) := (s.filter (· ∣ d)).lcm id

set_option maxHeartbeats 900000 in
theorem seed_test : ∀ d ∈ present, 0 < d ∧ joinBelow generators d = d := by decide

set_option maxHeartbeats 900000 in
theorem exclude_test : ∀ d ∈ missing, ¬ d ∣ joinBelow upper d := by decide

theorem common_bound : ∀ k ∈ upper, k ∣ 10800 := by decide

theorem periods (d : ℕ) : (∃ x : Word 5400 30, ExactPeriod x d) ↔ d ∈ present := by
  classical
  let T := tables 5400 30
  rw [Tables.period_iff T d]
  constructor
  · rintro ⟨f,hf,rfl⟩
    have ok (i : T.Index) : f i ∈ upper := allowed_upper T i _ (hf i)
    have divides : univ.lcm f ∣ 10800 := Finset.lcm_dvd (fun i _ => common_bound _ (ok i))
    have mem := Nat.mem_divisors.mpr ⟨divides,by decide⟩
    rw [partition,mem_union] at mem
    refine mem.resolve_right fun missing' => exclude_test _ missing' ?_
    apply Finset.lcm_dvd
    intro i hi
    exact Finset.dvd_lcm (f:=id) (mem_filter.mpr ⟨ok i,Finset.dvd_lcm hi⟩)
  · intro h
    have pos := (seed_test d h).1
    let f : T.Index → ℕ := fun i => (T.record i).level d
    refine ⟨f,fun i => (T.record i).level_allowed d,Nat.dvd_antisymm
      (Finset.lcm_dvd fun i _ => (T.record i).level_dvd pos) ?_⟩
    refine dvd_trans (dvd_of_eq (seed_test d h).2.symm) ?_
    apply Finset.lcm_dvd
    intro k hk
    obtain ⟨a,b⟩ := mem_filter.mp hk
    obtain ⟨i,hi⟩ := realizable T k a
    exact dvd_trans ((T.record i).greatest pos hi b) (Finset.dvd_lcm (f:=f) (mem_univ i))

theorem support (h d : ℕ) :
    0 < jointCount 5400 30 h d ↔ h ≤ 9 ∧ d ∈ present := by
  let T := tables 5400 30
  rw [Tables.joint_iff T, height, ← Tables.period_iff T, periods]

theorem power : (step : Word 5400 30 → Word 5400 30)^[9+10800] = step^[9] := by
  funext x
  obtain ⟨⟨h,d⟩,hx,_⟩ := hasPair_existsUnique 5400 30 x
  change HasPair x h d at hx
  have pos : 0 < jointCount 5400 30 h d :=
    Nat.card_pos_iff.mpr ⟨⟨⟨x,hx⟩⟩,inferInstance⟩
  obtain ⟨le,mem⟩ := (support h d).mp pos
  have dv : d ∣ 10800 := (Nat.mem_divisors.mp
    (by rw [partition]; exact mem_union_left _ mem : d ∈ Nat.divisors 10800)).1
  have ret : IsPeriodicPt step 10800 (step^[9] x) := by
    have t := (hx.2.1.trans_dvd dv).apply_iterate (9-h)
    rwa [← iterate_add_apply,Nat.sub_add_cancel le] at t
  rw [Nat.add_comm 9 10800,iterate_add_apply]
  exact ret

set_option maxRecDepth 4096 in
theorem counts :
    (Nat.divisors 10800).card = 60 ∧
      Nat.card {d : ℕ // d ∣ 10800 ∧ ∃ x : Word 5400 30, ExactPeriod x d} = 46 ∧
      Nat.card {d : ℕ // ∃ x : Word 5400 30, ExactPeriod x d} = 46 := by
  have eq (d : ℕ) : d ∣ 10800 ∧ (∃ x : Word 5400 30, ExactPeriod x d) ↔ d ∈ present := by
    rw [periods]
    apply and_iff_right_of_imp
    intro h
    exact (Nat.mem_divisors.mp (by rw [partition]; exact mem_union_left _ h :
      d ∈ Nat.divisors 10800)).1
  rw [partition,Nat.card_congr (Equiv.subtypeEquivRight eq),
    Nat.card_congr (Equiv.subtypeEquivRight periods),Nat.card_eq_fintype_card,Fintype.card_coe]
  decide

end
end Ducci.LargeExample
