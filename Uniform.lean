module

public import Ducci
import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace Ducci

open Polynomial

namespace Uniform

noncomputable section

/-! Coordinate periods and simultaneous extrema for order tests. -/
section Orders
variable {K : Type*} [Field K] [DecidableEq K] (S : Finset K)

def hits (n d : ℕ) : ℕ :=
  (S.filter fun x => x ^ n = 1 ∧ (1+x) ^ d = 1).card

def spaceOrder := S.lcm orderOf

def timeOrder := S.lcm fun x => orderOf (1+x)

theorem hit_bound (n d : ℕ) : hits S n d ≤ S.card :=
  Finset.card_filter_le _ _

theorem maximum_iff (n d : ℕ) :
    hits S n d = S.card ↔ spaceOrder S ∣ n ∧ timeOrder S ∣ d := by
  simp only [hits, Finset.card_filter_eq_iff, spaceOrder, timeOrder, Finset.lcm_dvd_iff,
    orderOf_dvd_iff_pow_eq_one, forall_and]

theorem simultaneous {T : Finset K} (sub : S ⊆ T) :
    hits S (spaceOrder T) (timeOrder T) = S.card := by
  rw [maximum_iff]
  exact ⟨Finset.lcm_dvd_iff.mpr fun _ h => Finset.dvd_lcm (sub h),
    Finset.lcm_dvd_iff.mpr fun _ h => Finset.dvd_lcm (sub h)⟩

variable [Finite K]
omit [DecidableEq K] in
theorem periods_pos (valid : ∀ x ∈ S, x ≠ 0 ∧ 1+x ≠ 0) :
    0 < spaceOrder S ∧ 0 < timeOrder S := by
  have h : ∀ x : K, x ≠ 0 → 0 < orderOf x := fun _ hx =>
    orderOf_pos_iff.mpr (isOfFinOrder_iff_isUnit.mpr (isUnit_iff_ne_zero.mpr hx))
  exact ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x hx =>
    (h _ (valid x hx).1).ne'), Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x hx =>
    (h _ (valid x hx).2).ne')⟩

theorem space_period_iff (valid : ∀ x ∈ S, x ≠ 0 ∧ 1+x ≠ 0) (k : ℕ) :
    (∀ n d : ℕ, 0 < n → 0 < d → hits S (n+k) d = hits S n d) ↔ spaceOrder S ∣ k := by
  constructor
  · intro h
    obtain ⟨hp,hq⟩ := periods_pos S valid
    have he := (h _ _ hp hq).trans (simultaneous S (Finset.Subset.refl S))
    exact (Nat.dvd_add_right (dvd_refl _)).mp ((maximum_iff _ _ _).mp he).1
  · intro h n d _ _
    unfold hits
    congr 1
    apply Finset.filter_congr
    intro x hx
    have hk : x ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp (Finset.lcm_dvd_iff.mp h x hx)
    rw [pow_add, hk, mul_one]

theorem time_period_iff (valid : ∀ x ∈ S, x ≠ 0 ∧ 1+x ≠ 0) (k : ℕ) :
    (∀ n d : ℕ, 0 < n → 0 < d → hits S n (d+k) = hits S n d) ↔ timeOrder S ∣ k := by
  constructor
  · intro h
    obtain ⟨hp,hq⟩ := periods_pos S valid
    have he := (h _ _ hp hq).trans (simultaneous S (Finset.Subset.refl S))
    exact (Nat.dvd_add_right (dvd_refl _)).mp ((maximum_iff _ _ _).mp he).2
  · intro h n d _ _
    unfold hits
    congr 1
    apply Finset.filter_congr
    intro x hx
    have hk : (1+x)^k = 1 := orderOf_dvd_iff_pow_eq_one.mp (Finset.lcm_dvd_iff.mp h x hx)
    rw [pow_add, hk, mul_one]

end Orders

/-! Counting roots over a splitting field. Divide by neither shift order,
so both are allowed to be multiples of the characteristic. -/
section Gcd
variable {K F : Type*} [Field K] [Field F] (S : Finset K)

def simplePoly := ∏ x ∈ S, (X - Polynomial.C x)

theorem simple_monic : (simplePoly S).Monic := monic_prod_X_sub_C id S

theorem simple_roots : (simplePoly S).roots = S.val := roots_prod_X_sub_C S

theorem simple_degree : (simplePoly S).natDegree = S.card := by
  rw [simplePoly, natDegree_prod _ _ (fun x _ => (monic_X_sub_C x).ne_zero)]
  simp

theorem simple_dvd {T : Finset K} (sub : T ⊆ S) : simplePoly T ∣ simplePoly S := by
  classical
  exact Finset.prod_dvd_prod_of_subset T S _ sub

theorem divisor_roots {q : K[X]} (h : q ∣ simplePoly S) :
    q.roots.Nodup ∧ q.roots.card = q.natDegree := by
  have hS := (simple_monic S).ne_zero
  refine ⟨Multiset.nodup_of_le (roots.le_of_dvd hS h) (by rw [simple_roots]; exact S.nodup), ?_⟩
  obtain ⟨b,hb⟩ := h
  have e : (simplePoly S).roots.card = (simplePoly S).natDegree := by
    rw [simple_roots, simple_degree]; rfl
  rw [hb] at hS e
  rw [roots_mul hS, Multiset.card_add, natDegree_mul (left_ne_zero_of_mul hS)
    (right_ne_zero_of_mul hS)] at e
  have := card_roots' b
  have := card_roots' q
  omega

theorem simple_squarefree : Squarefree (simplePoly S) := by
  intro q hq
  have hn := (divisor_roots S hq).1
  have hne : q*q ≠ 0 := ne_zero_of_dvd_ne_zero (simple_monic S).ne_zero hq
  rw [roots_mul hne] at hn
  have z : q.roots = 0 := disjoint_self.mp (Multiset.nodup_add.mp hn).2.2
  have hd := (divisor_roots S ((dvd_mul_right q q).trans hq)).2
  rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree (left_ne_zero_of_mul hne), ← hd, z]
  simp

variable [DecidableEq F] [DecidableEq K]

def jointGcd (B : F[X]) (n d : ℕ) :=
  EuclideanDomain.gcd (EuclideanDomain.gcd B (X^n - 1)) ((1+X)^d - 1)

theorem gcd_degree {B : F[X]} (ι : F →+* K) (hB : B.map ι = simplePoly S) (n d : ℕ) :
    (jointGcd B n d).natDegree = hits S n d := by
  have hd : (jointGcd B n d).map ι ∣ simplePoly S := by
    rw [← hB]
    exact Polynomial.map_dvd ι ((EuclideanDomain.gcd_dvd_left _ _).trans
      (EuclideanDomain.gcd_dvd_left _ _))
  have hn := ne_zero_of_dvd_ne_zero (simple_monic S).ne_zero hd
  obtain ⟨nodup, card⟩ := divisor_roots S hd
  rw [← natDegree_map ι, ← card]
  unfold hits
  suffices e : ((jointGcd B n d).map ι).roots =
      (S.filter fun x => x ^ n = 1 ∧ (1+x) ^ d = 1).val by rw [e]; rfl
  apply le_antisymm
  all_goals
    rw [Multiset.le_iff_subset (by first | exact nodup | exact Finset.nodup _)]
    intro x
    have hb : B.eval₂ ι x = 0 ↔ x ∈ S := by
      rw [← eval_map, hB, ← IsRoot.def, ← mem_roots (simple_monic S).ne_zero, simple_roots]
      rfl
    rw [mem_roots hn, IsRoot.def, eval_map]
    simp only [jointGcd, root_gcd_iff_root_left_right,
      hb, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, eval₂_add, sub_eq_zero,
      Finset.mem_val, Finset.mem_filter, and_assoc, imp_self]

end Gcd

/-! The integer polynomial before and after reduction modulo p. -/
section Correction
variable {p : ℕ}

def correction (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, Polynomial.C ((p.choose i / p : ℕ) : ℤ) * X ^ i

def E (K : Type*) [CommRing K] (p : ℕ) : K[X] :=
  (correction p).map (Int.castRingHom K)

theorem coeff_correction (p k : ℕ) :
    (correction p).coeff k = if k < p then ((p.choose k / p : ℕ) : ℤ) else 0 := by
  simp [correction, coeff_X_pow]

theorem correction_identity (hp : p.Prime) :
    Polynomial.C (p : ℤ) * correction p = (1 + X)^p - 1 - X^p := by
  ext k
  rw [coeff_C_mul, coeff_correction, coeff_sub, coeff_sub, add_comm (1 : ℤ[X]),
    coeff_X_add_one_pow, coeff_X_pow, coeff_one]
  have hp1 := hp.one_lt
  by_cases hk : k = 0
  · subst k
    simp [hp.ne_zero.symm, Nat.div_eq_of_lt hp1]
  by_cases h : k < p
  · simp only [h, hk, h.ne, ite_true, ite_false, sub_zero]
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hp.dvd_choose_self hk h)]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with rfl|hlt
  · simp [hk]
  · simp [h, hk, hlt.ne', Nat.choose_eq_zero_of_lt hlt]

theorem derivative_correction (hp : p.Prime) :
    derivative (correction p) = (1 + X)^(p-1) - X^(p-1) := by
  have h := congrArg (derivative (R := ℤ)) (correction_identity hp)
  rw [derivative_C_mul, map_sub, map_sub, derivative_pow, derivative_X_pow,
    map_add, derivative_one, derivative_X, zero_add, sub_zero, mul_one, ← mul_sub] at h
  exact mul_left_cancel₀ (show Polynomial.C (p : ℤ) ≠ 0 by simp [hp.ne_zero]) h

variable (K : Type*) [CommRing K]

theorem derivative_E (hp : p.Prime) :
    derivative (E K p) = (1+X)^(p-1) - X^(p-1) := by
  simp [E, derivative_map, derivative_correction hp]

theorem E_eval (hp : p.Prime) (x : K) :
    (p : K) * (E K p).eval x = (1+x)^p - 1 - x^p := by
  have h := congrArg (fun f => (Polynomial.map (Int.castRingHom K) f).eval x)
    (correction_identity hp)
  simpa [E] using h

theorem E_map {R : Type*} [CommRing R] (p : ℕ) (f : K →+* R) :
    (E K p).map f = E R p := by
  rw [E, E, Polynomial.map_map]
  congr 1
  ext
  simp

theorem E_degree [Nontrivial K] (hp : p.Prime) :
    (E K p).Monic ∧ (E K p).natDegree = p-1 := by
  have hlow := hp.one_lt
  have le : (E K p).natDegree ≤ p-1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp [E, coeff_map, coeff_correction, show ¬ k < p by omega]
  have eh : (E K p).coeff (p-1) = 1 := by
    simp [E, coeff_map, coeff_correction, Nat.sub_lt hp.pos (show 0 < 1 by decide),
      Nat.choose_symm (show 1 ≤ p by omega), Nat.choose_one_right, Nat.div_self hp.pos]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ le eh,
    natDegree_eq_of_le_of_coeff_ne_zero le (eh ▸ one_ne_zero)⟩

theorem endpoints (hp : p.Prime) (odd : Odd p) :
    (E K p).IsRoot 0 ∧ (E K p).IsRoot (-1) := by
  have h : (correction p).eval 0 = 0 ∧ (correction p).eval (-1) = 0 := by
    have aux (x : ℤ) : (p:ℤ) * (correction p).eval x = (1+x)^p - 1 - x^p := by
      simpa using congrArg (eval x) (correction_identity hp)
    have hn : (p:ℤ) ≠ 0 := by simp [hp.ne_zero]
    exact ⟨(mul_eq_zero.mp ((aux 0).trans (by simp [hp.ne_zero]))).resolve_left hn,
      (mul_eq_zero.mp ((aux (-1)).trans (by simp [hp.ne_zero,odd.neg_one_pow]))).resolve_left hn⟩
  have aux (x : ℤ) (hx : (correction p).eval x = 0) :
      (E K p).IsRoot (Int.castRingHom K x) := by
    rw [IsRoot.def, E, eval_map, eval₂_at_apply, hx, _root_.map_zero]
  simpa using And.intro (aux _ h.1) (aux _ h.2)

end Correction

/-! Descent of the squarefree products to the prime field. -/
section Descent
variable {p : ℕ} {F K : Type*} [Field F] [Fintype F] [Field K]

theorem fermat (size : Fintype.card F = p) {a : F} (ha : a ≠ 0) :
    a ^ (p-1) = 1 := by
  have d := orderOf_dvd_natCard (Units.mk0 a ha)
  rw [← orderOf_units, Nat.card_units, Nat.card_eq_fintype_card, size] at d
  exact orderOf_dvd_iff_pow_eq_one.mp d

theorem prime_range (ι : F →+* K) (hp : p.Prime) (size : Fintype.card F = p)
    (x : K) (fixed : x^p = x) : ∃ y : F, ι y = x := by
  classical
  let g : K[X] := X^p - X
  have deg : g.natDegree = p := natDegree_X_pow_sub_X hp.one_lt
  have hn : g ≠ 0 := fun h => hp.ne_zero (by rw [← deg,h,natDegree_zero])
  have he : g.roots = (Finset.univ.image ι).val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ hn
    · intro y hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
      have hz : z^p = z := by
        by_cases h : z = 0
        · simp [h,hp.ne_zero]
        calc z^p = z^(p-1)*z := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
             _ = z := by rw [fermat size h,one_mul]
      simp [g, ← ι.map_pow, hz]
    · rw [deg, Finset.card_image_of_injective _ ι.injective, Finset.card_univ, size]
  have hm : x ∈ g.roots := (mem_roots hn).mpr (by simp [IsRoot.def,g,fixed])
  rw [he, Finset.mem_val, Finset.mem_image] at hm
  exact ⟨hm.choose,hm.choose_spec.2⟩

def primeFrob [CharP K p] (hp : p.Prime) : K →+* K where
  toFun x := x^p
  map_one' := one_pow _
  map_mul' := fun x y => mul_pow x y p
  map_zero' := zero_pow hp.ne_zero
  map_add' := prime_sum_power hp (CharP.cast_eq_zero K p)

theorem descend [CharP K p] (ι : F →+* K) (hp : p.Prime) (size : Fintype.card F = p)
    (S : Finset K) (stable : ∀ x ∈ S, x^p ∈ S) : ∃ B : F[X], B.map ι = simplePoly S := by
  classical
  let σ : K →+* K := primeFrob hp
  have perm : S.image σ = S := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr stable
    · rw [Finset.card_image_of_injective _ σ.injective]
  have fixed : (simplePoly S).map σ = simplePoly S := by
    conv_rhs => rw [← perm]
    simp only [simplePoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Finset.prod_image σ.injective.injOn]
  have h (i : ℕ) : ∃ y : F, ι y = (simplePoly S).coeff i := by
    apply prime_range ι hp size
    change σ _ = _
    rw [← coeff_map, fixed]
  let a (i : ℕ) := (h i).choose
  refine ⟨∑ i ∈ Finset.range ((simplePoly S).natDegree + 1), Polynomial.C (a i) * X ^ i, ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, a, (h _).choose_spec]
  exact (simplePoly S).as_sum_range_C_mul_X_pow.symm

end Descent

/-! Over a characteristic zero domain two translated roots of unity
force the third cyclotomic polynomial. Rational coordinates and finite
sums of squares avoid choosing an embedding into the complex numbers. -/
section Rigidity
variable {N : ℕ} {L : Type*} [Field L]

theorem orbit_sum (hn : 0 < N) {x : L} (hx : x ^ N = 1) (f : L → ℚ) :
    (∑ z ∈ nthRootsFinset N (1:L), f (x*z)) = ∑ z ∈ nthRootsFinset N (1:L), f z := by
  classical
  let S := nthRootsFinset N (1:L)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [hn.ne'] at hx
  have hi : Function.Injective (x * ·) := fun _ _ h => mul_left_cancel₀ hx0 h
  have perm : S.image (x * ·) = S := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.image_subset_iff]
      intro a ha
      rw [mem_nthRootsFinset hn] at ha ⊢
      rw [mul_pow,hx,ha,one_mul]
    · rw [Finset.card_image_of_injective _ hi]
  exact (Finset.sum_image (f := f) (s := S) hi.injOn).symm.trans (by rw [perm])

theorem rigidity_coordinate [Module ℚ L] (hn : 0 < N) {x y : L}
    (hx : x ^ N = 1) (hy : y ^ N = 1) (he : y = 1+x) (f : L →ₗ[ℚ] ℚ) :
    f (y^2) = f x := by
  let S := nthRootsFinset N (1:L)
  have cross : (∑ z ∈ S, f (x*z)*f (y^2*z)) = ∑ z ∈ S, f (y*z)^2 := by
    calc
      _ = ∑ z ∈ S, (f (x*z)*f (y*z) + f (x*z)*f (y*(x*z))) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [show y^2*z = y*z + y*(x*z) by rw [he]; ring, map_add, mul_add]
      _ = (∑ z ∈ S, f (x*z)*f (y*z)) + ∑ z ∈ S, f z * f (y*z) := by
        rw [Finset.sum_add_distrib]
        exact congrArg (_ + ·) (orbit_sum hn hx (fun z => f z * f (y*z)))
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        rw [← add_mul, ← map_add, show x*z + z = y*z by rw [he]; ring, sq]
  have h2 : (y^2)^N = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul,hy,one_pow]
  have zsum : (∑ z ∈ S, (f (x*z) - f (y^2*z))^2) = 0 := by
    simp only [sub_sq, mul_assoc (2:ℚ), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [cross, orbit_sum hn hx (fun z => f z ^ 2), orbit_sum hn h2 (fun z => f z ^ 2),
      orbit_sum hn hy (fun z => f z ^ 2)]
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zsum 1
    (one_mem_nthRootsFinset hn)
  rw [sq_eq_zero_iff, sub_eq_zero, mul_one, mul_one] at hz
  exact hz.symm

theorem torsion_translate {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    {x : O} {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hx : x^n = 1)
    (hy : (1+x)^d = 1) : x^2+x+1 = 0 := by
  let ι := algebraMap O (FractionRing O)
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  let _ : CharZero (FractionRing O) := ⟨by
    intro m k h
    exact Nat.cast_injective (R := O) (hi (by simpa using h))⟩
  have hx' : (ι x)^(n*d) = 1 := by rw [← ι.map_pow, pow_mul,hx,one_pow, ι.map_one]
  have hy' : (1 + ι x)^(n*d) = 1 := by
    rw [← ι.map_one, ← ι.map_add, ← ι.map_pow, Nat.mul_comm, pow_mul,hy,one_pow]
  let _ : Algebra ℚ (FractionRing O) := (Rat.castHom _).toAlgebra
  let b := Module.Free.chooseBasis ℚ (FractionRing O)
  have eq : (1+ι x)^2 = ι x := b.ext_elem fun i =>
    rigidity_coordinate (Nat.mul_pos hn hd) hx' hy' rfl (b.coord i)
  apply hi
  rw [ι.map_add,ι.map_add,ι.map_pow,ι.map_one,ι.map_zero]
  calc _ = (1+ι x)^2 - ι x := by ring
       _ = 0 := sub_eq_zero.mpr eq

end Rigidity

/-! Counting repeated roots. The coefficient p of the derivative has
already been cancelled in characteristic zero. -/
section Repeated
variable {p : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Field K] [DecidableEq K]

def validPoints (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  ((Finset.univ : Finset F).erase 0).erase (-1)

def rho (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) :=
  ((validPoints F).filter fun x => (E F p).eval x = 0).card

theorem valid_mem (x : F) : x ∈ validPoints F ↔ x ≠ 0 ∧ 1+x ≠ 0 := by
  simp [validPoints, add_comm (1:F), ← eq_neg_iff_add_eq_zero, and_comm]

theorem derivative_ne_zero (K : Type*) [Field K] (hp : p.Prime) :
    derivative (E K p) ≠ 0 := by
  intro h
  have hpos : p-1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hp.one_lt)
  have := congrArg (eval 0) h
  simp [derivative_E K hp,hpos] at this

theorem derivative_roots (ι : F →+* K) (hp : p.Prime) (size : Fintype.card F = p) :
    (derivative (E K p)).roots = ((validPoints F).image ι).val := by
  apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ (derivative_ne_zero K hp)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h0,h1⟩ := (valid_mem y).mp hy
    rw [derivative_E K hp, eval_sub, eval_pow, eval_pow, eval_add, eval_one, eval_X, ← ι.map_one,
      ← ι.map_add, ← ι.map_pow, ← ι.map_pow, fermat size h0, fermat size h1, sub_self]
  · apply (natDegree_derivative_le _).trans
    rw [(E_degree K hp).2, Finset.card_image_of_injective _ ι.injective, validPoints,
      Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, size]

theorem roots_and_double {g : K[X]} (hn : g ≠ 0) (hd : derivative g ≠ 0)
    (simpDeriv : (derivative g).roots.Nodup) :
    g.roots = g.roots.toFinset.val +
      ((derivative g).roots.toFinset.filter fun x => g.eval x = 0).val := by
  apply Multiset.ext.mpr
  intro a
  rw [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _),
    Multiset.count_eq_of_nodup (Finset.nodup _)]
  simp only [Finset.mem_val, Multiset.mem_toFinset, Finset.mem_filter, mem_roots hn,
    mem_roots hd, count_roots, ← IsRoot.def]
  have hm := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero g a hd
  have hl := Multiset.nodup_iff_count_le_one.mp simpDeriv a
  rw [count_roots] at hl
  have hdub := one_lt_rootMultiplicity_iff_isRoot (t := a) hn
  by_cases hr : g.IsRoot a
  · have hp := (rootMultiplicity_pos hn).mpr hr
    by_cases h : (derivative g).IsRoot a
    · have h2 := hdub.mpr ⟨hr,h⟩
      simp only [hr,h, and_self, ite_true]
      omega
    · have h2 : ¬ 1 < rootMultiplicity a g := fun h2 => h (hdub.mp h2).2
      simp only [hr,h, false_and, ite_true, ite_false]
      omega
  · simp only [hr, and_false, ite_false, zero_add, rootMultiplicity_eq_zero hr]

theorem E_card (ι : F →+* K) (hp : p.Prime) (size : Fintype.card F = p) :
    (E K p).roots.card = (E K p).roots.toFinset.card + rho F p := by
  have hder := derivative_roots ι hp size
  have hnodup : (derivative (E K p)).roots.Nodup := hder.symm ▸ Finset.nodup _
  have h := roots_and_double (E_degree K hp).1.ne_zero (derivative_ne_zero K hp) hnodup
  apply congrArg Multiset.card at h
  rw [Multiset.card_add, hder, Finset.val_toFinset, Finset.filter_image, Finset.card_val, Finset.card_val,
    Finset.card_image_of_injective _ ι.injective] at h
  rw [h]
  unfold rho
  congr 2
  apply Finset.filter_congr
  intro a _
  rw [← E_map F p ι, eval_map, eval₂_at_apply]
  exact map_eq_zero_iff ι ι.injective

end Repeated

/-! Integral calculations in an unramified coefficient ring with
residue field K. Only separation, reduction, the Teichmüller section,
and its Frobenius relation are required. -/
structure Unramified (p : ℕ) (K O : Type*) [Field K] [CommRing O] where
  red : O →+* K
  lift : K → O
  section_eq : ∀ x, red (lift x) = x
  kernel : ∀ u, red u = 0 ↔ (p : O) ∣ u
  separated : ∀ u, (∀ j : ℕ, (p : O)^j ∣ u) → u = 0
  σ : O ≃+* O
  frob : ∀ x, σ (lift x) = (lift x)^p

namespace Unramified
variable {K O : Type*} [Field K] [CommRing O] {p : ℕ} (A : Unramified p K O)

theorem power_gain {u v : O} {i : ℕ} (h : (p:O)^(i+1) ∣ u-v) :
    (p:O)^(i+2) ∣ u^p - v^p := by
  obtain ⟨w, hw⟩ := linear_difference (X^p) u v
  rw [eval_pow,eval_pow,eval_X,eval_X,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X] at hw
  rw [hw, pow_succ (p:O) (i+1)]
  exact mul_dvd_mul h (dvd_add (dvd_mul_right _ _)
    (dvd_mul_of_dvd_left ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h) w))

theorem frob_dvd (j : ℕ) (u : O) : (p:O)^j ∣ A.σ u ↔ (p:O)^j ∣ u := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨A.σ.symm z, ?_⟩
    apply A.σ.injective
    rw [h, A.σ.map_mul, A.σ.map_pow, _root_.map_natCast, A.σ.apply_symm_apply]
  · rintro ⟨z,rfl⟩
    rw [A.σ.map_mul, A.σ.map_pow, _root_.map_natCast]
    exact dvd_mul_right _ _

theorem unique_lift {u : O} (hu : A.σ u = u^p) : A.lift (A.red u) = u := by
  apply sub_eq_zero.mp
  apply A.separated
  intro j
  cases j with
  | zero => simp
  | succ j =>
    induction j with
    | zero =>
      rw [pow_one, ← A.kernel, A.red.map_sub, A.section_eq, sub_self]
    | succ j ih =>
      rw [← A.frob_dvd, A.σ.map_sub, A.frob, hu]
      exact power_gain ih

theorem lift_one : A.lift 1 = 1 := by
  simpa using A.unique_lift (u := 1) (by simp)

theorem lift_pow (x : K) (n : ℕ) : A.lift (x^n) = (A.lift x)^n := by
  have e : A.σ ((A.lift x)^n) = ((A.lift x)^n)^p := by
    rw [A.σ.map_pow,A.frob,← pow_mul,← pow_mul,Nat.mul_comm]
  simpa [A.section_eq] using A.unique_lift e

theorem lift_neg (odd : Odd p) (x : K) : A.lift (-x) = -(A.lift x) := by
  have e : A.σ (-(A.lift x)) = (-(A.lift x))^p := by
    rw [A.σ.map_neg,A.frob,odd.neg_pow]
  simpa [A.section_eq] using A.unique_lift e

def delta (x : K) : O := 1 + A.lift x - A.lift (1+x)

theorem delta_dvd (x : K) : (p:O) ∣ A.delta x := by
  rw [← A.kernel]
  simp [delta, A.section_eq]

theorem delta_frob [CharP K p] (hp : p.Prime) (x : K) :
    A.delta (x^p) = A.σ (A.delta x) := by
  have e := prime_sum_power hp (CharP.cast_eq_zero K p) 1 x
  rw [one_pow] at e
  simp [delta, ← e, A.lift_pow, A.frob]

theorem delta_identity (hp : p.Prime) (x : K) :
    A.σ (A.delta x) =
      ((1+A.lift x)^p - A.lift (1+x)^p) - (p:O) * (E O p).eval (A.lift x) := by
  rw [delta, A.σ.map_sub, A.σ.map_add, A.σ.map_one, A.frob, A.frob, E_eval O hp]
  ring

variable [IsDomain O] [CharZero O]

theorem threshold (hp : p.Prime) (x : K) (j : ℕ) :
    (p:O)^(j+1) ∣ A.delta x ↔ (p:O)^j ∣ (E O p).eval (A.lift x) := by
  induction j with
  | zero => simp [A.delta_dvd]
  | succ j ih =>
    have step (h : (p:O)^(j+1) ∣ A.delta x) :
        (p:O)^(j+2) ∣ A.delta x ↔ (p:O)^(j+1) ∣ (E O p).eval (A.lift x) := by
      rw [← A.frob_dvd, A.delta_identity hp, dvd_sub_right (power_gain h),
        pow_succ' (p:O) (j+1), mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)]
    constructor
    · intro h
      exact (step ((pow_dvd_pow _ (Nat.le_succ _)).trans h)).mp h
    · intro h
      exact (step (ih.mpr ((pow_dvd_pow _ (Nat.le_succ _)).trans h))).mpr h

theorem second (hp : p.Prime) (x : K) :
    (p:O)^2 ∣ A.delta x ↔ (E K p).eval x = 0 := by
  rw [A.threshold hp x 1, pow_one, ← A.kernel, ← eval₂_at_apply, ← eval_map,
    E_map, A.section_eq]

theorem cube_iff [Fintype K] [CharP K p] (large : 5 ≤ p) (odd : Odd p)
    {x : K} (hx : x ≠ 0) (hy : 1 + x ≠ 0) :
    A.delta x = 0 ↔ x^2 + x + 1 = 0 := by
  constructor
  · intro h
    have hl (z : K) (hz : z ≠ 0) : (A.lift z)^(Fintype.card K - 1) = 1 := by
      rw [← A.lift_pow, fermat rfl hz, A.lift_one]
    have pos := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K))
    have hy' := hl (1+x) hy
    rw [← sub_eq_zero.mp h] at hy'
    have hh := torsion_translate pos pos (hl x hx) hy'
    simpa [A.section_eq] using congrArg A.red hh
  · intro h
    have h1 : x ≠ 1 := by
      intro e
      have ht : (↑(3:ℕ) : K) = 0 := by rw [e] at h; simpa [show (3:K) = 1+1+1 by ring] using h
      have hd := (CharP.cast_eq_zero_iff K p _).mp ht
      have := Nat.le_of_dvd (show 0 < 3 by decide) hd
      omega
    have hz : A.lift x ≠ 1 := fun e => h1 (by rw [← A.section_eq x, e, A.red.map_one])
    have hc : x^3 = 1 := sub_eq_zero.mp (by
      rw [show x^3-1 = (x-1)*(x^2+x+1) by ring,h,mul_zero])
    have hz3 : A.lift x ^ 3 = 1 := by rw [← A.lift_pow,hc,A.lift_one]
    have hc' : A.lift x ^ 2 + A.lift x + 1 = 0 := by
      apply (mul_eq_zero.mp (show (A.lift x - 1) * (A.lift x ^ 2 + A.lift x + 1) = 0 by
        rw [show (A.lift x - 1) * (A.lift x ^ 2 + A.lift x + 1) = A.lift x ^ 3 - 1 by ring, hz3, sub_self])).resolve_left (sub_ne_zero.mpr hz)
    have e : 1+x = -(x^2) := eq_neg_of_add_eq_zero_left (by
      rw [show 1+x+x^2 = x^2+x+1 by ring,h])
    rw [delta,e,A.lift_neg odd,A.lift_pow,show 1+A.lift x - -(A.lift x^2) = A.lift x^2 + A.lift x + 1 by ring,hc']

end Unramified

/-! Finite depths at every threshold, including the empty layers. -/
namespace Unramified
open scoped Classical

variable {K O : Type*} [Field K] [Fintype K] [DecidableEq K] [CommRing O]
  {p : ℕ} (A : Unramified p K O)

def level (j : ℕ) : Finset K :=
  (validPoints K).filter fun x => A.delta x ≠ 0 ∧ (p:O)^j ∣ A.delta x

theorem mem_level (j : ℕ) (x : K) :
    x ∈ A.level j ↔ (x ≠ 0 ∧ 1+x ≠ 0) ∧ A.delta x ≠ 0 ∧ (p:O)^j ∣ A.delta x := by
  rw [level, Finset.mem_filter, valid_mem]

theorem level_valid (j : ℕ) : ∀ x ∈ A.level j, x ≠ 0 ∧ 1+x ≠ 0 :=
  fun x h => ((A.mem_level j x).mp h).1

theorem level_anti {i j : ℕ} (h : i ≤ j) : A.level j ⊆ A.level i := by
  intro x hx
  obtain ⟨hv,hn,hd⟩ := (A.mem_level j x).mp hx
  exact (A.mem_level i x).mpr ⟨hv,hn,(pow_dvd_pow _ h).trans hd⟩

theorem level_eventually : ∃ m, ∀ j ≥ m, A.level j = ∅ := by
  have h : ∀ x : K, ∃ m : ℕ, A.delta x ≠ 0 → ¬ (p:O)^m ∣ A.delta x := by
    intro x
    by_contra! contra
    exact (contra 0).1 (A.separated _ (fun m => (contra m).2))
  let f (x : K) := (h x).choose
  refine ⟨Finset.univ.sup f, ?_⟩
  intro j hj
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_,hn,hd⟩ := (A.mem_level j x).mp hx
  have hle : f x ≤ j := (Finset.le_sup (Finset.mem_univ x)).trans hj
  exact (h x).choose_spec hn ((pow_dvd_pow _ hle).trans hd)

theorem stable [CharP K p] (hp : p.Prime) (j : ℕ) (x : K) (hx : x ∈ A.level j) :
    x^p ∈ A.level j := by
  obtain ⟨⟨h0,h1⟩,hn,hd⟩ := (A.mem_level j x).mp hx
  have e := prime_sum_power hp (CharP.cast_eq_zero K p) 1 x
  rw [one_pow] at e
  rw [A.mem_level, A.delta_frob hp, A.frob_dvd, ← e]
  exact ⟨⟨pow_ne_zero _ h0,pow_ne_zero _ h1⟩, fun h => hn (A.σ.injective
    (h.trans A.σ.map_zero.symm)),hd⟩

variable [CharP K p] [IsDomain O] [CharZero O]

theorem level_two (hp : p.Prime) (large : 5 ≤ p) :
    A.level 2 = (((E K p).roots.toFinset.erase 0).erase (-1)).filter
      (fun x => x^2+x+1 ≠ 0) := by
  ext x
  rw [A.mem_level, A.second hp, Finset.mem_filter, Finset.mem_erase, Finset.mem_erase,
    Multiset.mem_toFinset, mem_roots (E_degree K hp).1.ne_zero, IsRoot.def]
  have he : x ≠ -1 ↔ 1+x ≠ 0 := by simp only [ne_eq, add_comm (1:K), ← eq_neg_iff_add_eq_zero]
  rw [he]
  constructor
  · rintro ⟨⟨hx,hy⟩,hn,hd⟩
    exact ⟨⟨hy,hx,hd⟩,fun hc => hn ((A.cube_iff large
      (hp.odd_of_ne_two (by omega)) hx hy).mpr hc)⟩
  · rintro ⟨⟨hy,hx,hd⟩,hn⟩
    exact ⟨⟨hx,hy⟩,fun hc => hn ((A.cube_iff large
      (hp.odd_of_ne_two (by omega)) hx hy).mp hc),hd⟩

theorem level_two_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ι : F →+* K) (hp : p.Prime) (large : 5 ≤ p) (size : Fintype.card F = p)
    (splitE : (E K p).roots.card = (E K p).natDegree)
    {w : K} (cube : w^2 + w + 1 = 0) :
    (A.level 2).card = p - 5 - rho F p := by
  let S := ((E K p).roots.toFinset.erase 0).erase (-1)
  have odd := hp.odd_of_ne_two (by omega)
  have hcube (x : K) (hx : x^2 + x + 1 = 0) : x ∈ S := by
    have h0 : x ≠ 0 := by rintro rfl; simp at hx
    have h1 : x ≠ -1 := by
      rintro rfl
      rw [show (-1:K)^2 + -1 + 1 = 1 by ring] at hx
      exact one_ne_zero hx
    have hδ := (A.cube_iff large odd h0 (by simp only [ne_eq, add_comm (1:K), ← eq_neg_iff_add_eq_zero]; exact h1)).mpr hx
    have hE := (A.second hp x).mp (hδ.symm ▸ dvd_zero _)
    exact Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, Multiset.mem_toFinset.mpr
      ((mem_roots (E_degree K hp).1.ne_zero).mpr hE)⟩⟩
  have w3 : w^3 = 1 := sub_eq_zero.mp (by
    rw [show w^3-1 = (w-1)*(w^2+w+1) by ring,cube,mul_zero])
  have cube' : (w^2)^2 + w^2 + 1 = 0 := by
    rw [show (w^2)^2 = w^3*w by ring,w3,one_mul,add_comm w,cube]
  have ne : w ≠ w^2 := by
    intro h
    have e : w = 1 := by
      calc w = w^2 := h
           _ = w*w := sq w
           _ = w^2*w := congrArg (· * w) h
           _ = 1 := by rw [← pow_succ]; exact w3
    have ht : (↑(3:ℕ) : K) = 0 := by rw [e] at cube; simpa [show (3:K) = 1+1+1 by ring] using cube
    have := Nat.le_of_dvd (show 0 < 3 by decide) ((CharP.cast_eq_zero_iff K p _).mp ht)
    omega
  have pair : S.filter (fun x => x^2+x+1 = 0) = {w,w^2} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_,hx⟩
      rw [← sub_eq_zero (a := x) (b := w), ← sub_eq_zero (a := x) (b := w^2), ← mul_eq_zero]
      rw [show (x-w)*(x-w^2) = (x^2+x+1) - x*(w^2+w+1) + (w^3-1) by ring,
        hx,cube,w3]
      ring
    · rintro (rfl|rfl)
      · exact ⟨hcube _ cube,cube⟩
      · exact ⟨hcube _ cube',cube'⟩
  have hcount := Finset.card_filter_add_card_filter_not (s := S) (fun x => x^2+x+1 = 0)
  rw [pair, Finset.card_pair ne] at hcount
  obtain ⟨h0,h1⟩ := endpoints K hp odd
  have hS : S.card = (E K p).roots.toFinset.card - 1 - 1 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero,
      Multiset.mem_toFinset.mpr ((mem_roots (E_degree K hp).1.ne_zero).mpr h1)⟩),
      Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr ((mem_roots (E_degree K hp).1.ne_zero).mpr h0))]
  rw [E_card ι hp size, (E_degree K hp).2] at splitE
  rw [A.level_two hp large]
  change (S.filter fun x => x^2+x+1 ≠ 0).card = _
  change 2 + (S.filter fun x => x^2+x+1 ≠ 0).card = S.card at hcount
  omega

end Unramified

/-! The finite part of the four-row formula for odd primes. The two
middle rows cannot reach the cutoff. We compute the resulting statistic
directly on the multiset, with the prime parts removed in the base list. -/
def lowerRows (p n s r M R : ℕ) : Multiset ℕ :=
  Multiset.replicate (n-M*p^(min s r)) 0 +
  (Finset.range (min s r)).val.bind fun i =>
    Multiset.replicate (((p-1)*M-R)*p^i) (s+r+1-2*(i+1)) +
    Multiset.replicate (R*p^i) (s+r+2-2*(i+1))

theorem lowerRows_small (p n s r M R j : ℕ) (hj : 2 ≤ j) :
    (lowerRows p n s r M R).filter (fun k => s+r+j ≤ k) = 0 := by
  rw [Multiset.filter_eq_nil]
  intro a ha
  simp only [lowerRows, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_bind] at ha
  rcases ha with ⟨_,eq⟩ | ⟨i,_,⟨_,eq⟩|⟨_,eq⟩⟩ <;> omega

theorem prime_part_test {K : Type*} [Field K] {p : ℕ} [CharP K p] (hp : p.Prime)
    (x : K) (n : ℕ) : x^(n / p^(n.factorization p)) = 1 ↔ x^n = 1 := by
  have h (z : K) (i : ℕ) : z^(p^i) = 1 ↔ z = 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_mul]
      let σ : K →+* K := primeFrob hp
      change σ _ = 1 ↔ _
      rw [← σ.map_one, σ.injective.eq_iff, ih, σ.map_one]
  rw [← h _ (n.factorization p), ← pow_mul, Nat.mul_comm, Nat.ordProj_mul_ordCompl_eq_self]

namespace Unramified
open scoped Classical
variable {K O : Type*} [Field K] [Fintype K] [DecidableEq K] [CommRing O]
  {p : ℕ} (A : Unramified p K O)

def depth (x : K) : ℕ :=
  if h : ∃ i : ℕ, ¬ (p:O)^(i+1) ∣ A.delta x then Nat.find h else 0

omit [Fintype K] [DecidableEq K] in
theorem depth_test (x : K) (hx : A.delta x ≠ 0) (j : ℕ) :
    j ≤ A.depth x ↔ (p:O)^j ∣ A.delta x := by
  have hex : ∃ i : ℕ, ¬ (p:O)^(i+1) ∣ A.delta x := by
    by_contra! h
    exact hx (A.separated _ (fun i => (pow_dvd_pow _ (Nat.le_succ _)).trans (h i)))
  rw [depth, dite_eq_left hex]
  constructor
  · cases j with
    | zero => simp
    | succ j => exact fun h => not_not.mp (Nat.find_min hex h)
  · intro h
    by_contra! lt
    exact Nat.find_spec hex ((pow_dvd_pow _ lt).trans h)

def basePoints (K : Type*) [Field K] [Fintype K] [DecidableEq K] (p n d : ℕ) :=
  (validPoints K).filter fun x =>
    x^(n / p^(n.factorization p)) = 1 ∧ (1+x)^(d / p^(d.factorization p)) = 1

def finiteTable (n d : ℕ) : Multiset ℕ :=
  let s := n.factorization p
  let r := d.factorization p
  let S := basePoints K p n d
  let R := (S.filter fun x => x^(p-1) = 1).card
  lowerRows p n s r S.card R +
    ((S.filter fun x => A.delta x ≠ 0).val.map fun x => s+r+A.depth x)

def U (j n d : ℕ) :=
  ((A.finiteTable n d).filter (fun k => (n*d).factorization p + j ≤ k)).card

theorem table_hits [CharP K p] (hp : p.Prime) {j n d : ℕ}
    (hj : 2 ≤ j) (hn : 0 < n) (hd : 0 < d) :
    A.U j n d = hits (A.level j) n d := by
  unfold U finiteTable hits
  simp only [Nat.factorization_mul hn.ne' hd.ne', add_apply, Multiset.filter_add,
    lowerRows_small _ _ _ _ _ _ _ hj, zero_add, Multiset.filter_map, Multiset.card_map,
    ← Finset.filter_val, Finset.card_val]
  congr 1
  ext x
  simp only [Function.comp_apply, basePoints, Finset.mem_filter, Nat.add_le_add_iff_left,
    prime_part_test hp, level]
  constructor
  · rintro ⟨⟨⟨hv,hl⟩,hz⟩,h⟩
    exact ⟨⟨hv,hz,(A.depth_test x hz j).mp h⟩,hl⟩
  · rintro ⟨⟨hv,hz,h⟩,hl⟩
    exact ⟨⟨⟨hv,hl⟩,hz⟩,(A.depth_test x hz j).mpr h⟩

end Unramified

/-! The chosen field splitting E is independent of both shift orders.
Enlarging the coefficient ring to split any particular pair of shift
polynomials adds no contributions, even if it creates new base points. -/
namespace Unramified
variable {K K' O O' : Type*} [Field K] [Field K'] [CommRing O] [CommRing O']
  {p : ℕ} (A : Unramified p K O) (D : Unramified p K' O')

structure Extension (ι : K →+* K') (f : O →+* O') : Prop where
  residual : ∀ a, D.red (f a) = ι (A.red a)
  intertwine : ∀ a, D.σ (f a) = f (A.σ a)

variable {A D} {ι : K →+* K'} {f : O →+* O'} (h : A.Extension D ι f)
include h

theorem Extension.lift_map (x : K) : D.lift (ι x) = f (A.lift x) := by
  have hf : D.σ (f (A.lift x)) = (f (A.lift x))^p := by
    rw [h.intertwine, A.frob, f.map_pow]
  rw [← A.section_eq x, ← h.residual, D.unique_lift hf, A.section_eq]

theorem Extension.delta_map (x : K) : D.delta (ι x) = f (A.delta x) := by
  unfold delta
  rw [← ι.map_one, ← ι.map_add, h.lift_map, h.lift_map, f.map_sub, f.map_add, f.map_one]

variable [IsDomain O'] [CharZero O']

theorem Extension.reflect (hp : p.Prime) (j : ℕ) (a : O) :
    (p:O')^j ∣ f a ↔ (p:O)^j ∣ a := by
  constructor
  · induction j generalizing a with
    | zero => simp
    | succ j ih =>
      intro hd
      have he : (p:O') ∣ f a := (dvd_pow_self _ (Nat.succ_ne_zero j)).trans hd
      rw [← D.kernel, h.residual, map_eq_zero_iff ι ι.injective, A.kernel] at he
      obtain ⟨b,rfl⟩ := he
      rw [f.map_mul, _root_.map_natCast, pow_succ',
        mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)] at hd
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (ih _ hd)
  · rintro ⟨b,rfl⟩
    rw [f.map_mul, f.map_pow, _root_.map_natCast]
    exact dvd_mul_right _ _

theorem Extension.zero_iff (hp : p.Prime) (a : O) : f a = 0 ↔ a = 0 := by
  constructor
  · intro e
    apply A.separated
    intro j
    rw [← h.reflect hp, e]
    exact dvd_zero _
  · exact fun e => by rw [e,f.map_zero]

variable [Fintype K] [Fintype K'] [DecidableEq K] [DecidableEq K']

theorem Extension.level_image (hp : p.Prime)
    (splitE : (E K p).roots.card = (E K p).natDegree) {j : ℕ} (hj : 2 ≤ j) :
    D.level j = (A.level j).image ι := by
  have he (x : K) : ι x ∈ D.level j ↔ x ∈ A.level j := by
    rw [D.mem_level, A.mem_level, h.delta_map, h.reflect hp, ← ι.map_one, ← ι.map_add]
    simp only [ne_eq, map_eq_zero_iff ι ι.injective, h.zero_iff hp]
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    have hd := ((D.mem_level 2 x).mp (D.level_anti hj hx)).2.2
    have hr : x ∈ (E K' p).roots := (mem_roots (E_degree K' hp).1.ne_zero).mpr
      ((D.second hp x).mp hd)
    rw [← E_map K p ι, ← roots_map_of_injective_of_card_eq_natDegree ι.injective splitE,
      Multiset.mem_map] at hr
    obtain ⟨y,_,rfl⟩ := hr
    exact ⟨y,(he y).mp hx,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact (he y).mpr hy

theorem Extension.statistic [CharP K p] [CharP K' p] (hp : p.Prime)
    (splitE : (E K p).roots.card = (E K p).natDegree) {j n d : ℕ} (hj : 2 ≤ j)
    (hn : 0 < n) (hd : 0 < d) : D.U j n d = A.U j n d := by
  rw [D.table_hits hp hj hn hd, A.table_hits hp hj hn hd, h.level_image hp splitE hj,
    hits, hits, Finset.filter_image, Finset.card_image_of_injective _ ι.injective]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [← ι.map_pow, ← ι.map_one, ← ι.map_add, ι.injective.eq_iff]

end Unramified

/-! A field splitting E automatically contains both cubic roots. -/
section Third
variable {p : ℕ}

theorem cyclotomic_test {R : Type*} [CommRing R] (hp : p.Prime) (large : 5 ≤ p)
    {x : R} (h : x^2+x+1 = 0) : (1+x)^p - 1 - x^p = 0 := by
  have hmod : p%3 ≠ 0 := by
    intro h0
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hc : x^3 = 1 := sub_eq_zero.mp (by
    rw [show x^3 - 1 = (x-1)*(x^2+x+1) by ring,h,mul_zero])
  have he : 1+x = -x^2 := eq_neg_of_add_eq_zero_left (by
    rw [show 1+x+x^2 = x^2+x+1 by ring,h])
  have hx : x^p = x^(p%3) := by
    conv_lhs => rw [← Nat.mod_add_div p 3, pow_add, pow_mul, hc, one_pow, mul_one]
  rw [he, (hp.odd_of_ne_two (by omega)).neg_pow, ← pow_mul, Nat.mul_comm 2, pow_mul, hx]
  rcases (show p%3 = 1 ∨ p%3 = 2 by omega) with h1|h2
  · rw [h1,pow_one]
    exact (show -(x^2)-1-x = -(x^2+x+1) by ring).trans (by rw [h, neg_zero])
  · rw [h2,show (x^2)^2 = x^3*x by ring,hc,one_mul]
    exact (show -x-1-x^2 = -(x^2+x+1) by ring).trans (by rw [h, neg_zero])

theorem cyclotomic_dvd (hp : p.Prime) (large : 5 ≤ p) :
    (X^2+X+1 : ℤ[X]) ∣ correction p := by
  let H : ℤ[X] := X^2+X+1
  have hm : H.Monic := by
    unfold H
    rw [add_assoc]
    apply monic_X_pow_add
    rw [← Polynomial.C_1, degree_X_add_C]
    exact (show (1:WithBot ℕ) < (2:ℕ) from WithBot.coe_lt_coe.mpr (by decide))
  let J := Ideal.span ({H} : Set ℤ[X])
  let q := Ideal.Quotient.mk J
  have hx : q H = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hd : H ∣ Polynomial.C (p:ℤ) * correction p := by
    rw [correction_identity hp]
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    change q _ = 0
    simp only [H, q.map_add,q.map_one,q.map_pow,q.map_sub] at hx ⊢
    exact cyclotomic_test hp large hx
  rw [← modByMonic_eq_zero_iff_dvd hm, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul] at hd
  exact (modByMonic_eq_zero_iff_dvd hm).mp ((mul_eq_zero.mp hd).resolve_left
    (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)))

theorem cubic_exists {K : Type*} [Field K] (hp : p.Prime) (large : 5 ≤ p)
    (splitE : (E K p).roots.card = (E K p).natDegree) : ∃ w : K, w^2+w+1 = 0 := by
  let H : K[X] := X^2+X+1
  have h : H ∣ E K p := by
    simpa [H,E] using Polynomial.map_dvd (Int.castRingHom K) (cyclotomic_dvd hp large)
  have deg : H.natDegree = 2 := by
    unfold H
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [← Polynomial.C_1,natDegree_X_add_C,natDegree_X_pow]
    decide
  obtain ⟨g,hg⟩ := h
  have hn := (E_degree K hp).1.ne_zero
  rw [hg] at hn splitE
  rw [roots_mul hn, Multiset.card_add, natDegree_mul (left_ne_zero_of_mul hn)
    (right_ne_zero_of_mul hn), deg] at splitE
  have := card_roots' g
  have he : H.roots ≠ 0 := by
    intro e
    rw [e,Multiset.card_zero] at splitE
    omega
  obtain ⟨w,hw⟩ := exists_isRoot_of_roots_ne_zero he
  exact ⟨w,by simpa [H,IsRoot.def] using hw⟩

end Third

/-- The sharp uniform result on the finite rows of the odd-prime formula.
It suffices for the finite field K to split E. All the polynomials
in the conclusion descend to the prime field F of size p. -/
theorem uniform {F K O : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [CommRing O] [IsDomain O] [CharZero O]
    {p : ℕ} [CharP K p] (hp : p.Prime) (large : 5 ≤ p)
    (ι : F →+* K) (size : Fintype.card F = p)
    (A : Unramified p K O) (splitE : (E K p).roots.card = (E K p).natDegree) :
    ∃ B : ℕ → F[X],
      (B 2).natDegree = p - 5 - rho F p ∧
      (∃ m, ∀ j ≥ m, B j = 1) ∧
      ∀ j, 2 ≤ j →
        let S := A.level j
        let L := spaceOrder S
        let T := timeOrder S
        (B j).map ι = simplePoly S ∧
        (B j).Monic ∧ Squarefree (B j) ∧ B (j+1) ∣ B j ∧
        0 < L ∧ 0 < T ∧
        (∀ n d, 0 < n → 0 < d →
          A.U j n d = (jointGcd (B j) n d).natDegree ∧
          A.U j n d ≤ (B j).natDegree ∧
          (A.U j n d = (B j).natDegree ↔ L ∣ n ∧ T ∣ d)) ∧
        A.U j (spaceOrder (A.level 2)) (timeOrder (A.level 2)) = (B j).natDegree ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → A.U j (n+k) d = A.U j n d) ↔ L ∣ k) ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → A.U j n (d+k) = A.U j n d) ↔ T ∣ k) := by
  obtain ⟨w,cube⟩ := cubic_exists hp large splitE
  have desc (j : ℕ) := descend ι hp size (A.level j) (A.stable hp j)
  let B (j : ℕ) := (desc j).choose
  have hB (j : ℕ) : (B j).map ι = simplePoly (A.level j) := (desc j).choose_spec
  have deg (j : ℕ) : (B j).natDegree = (A.level j).card := by
    rw [← natDegree_map ι, hB, simple_degree]
  refine ⟨B, (deg 2).trans (A.level_two_card ι hp large size splitE cube), ?_, ?_⟩
  · obtain ⟨m,hm⟩ := A.level_eventually
    refine ⟨m,fun j hj => Polynomial.map_injective ι ι.injective ?_⟩
    rw [hB,hm j hj, simplePoly, Finset.prod_empty, Polynomial.map_one]
  · intro j hj
    obtain ⟨hl,ht⟩ := periods_pos _ (A.level_valid j)
    refine ⟨hB j, monic_map_iff.mp ((hB j).symm ▸ simple_monic (A.level j)), ?_,
      (map_dvd_map' ι).mp ?_, hl, ht, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have he := Polynomial.map_dvd ι hq
      rw [hB, Polynomial.map_mul] at he
      exact (isUnit_map ι).mp (simple_squarefree _ _ he)
    · rw [hB,hB]
      exact simple_dvd _ (A.level_anti (Nat.le_succ j))
    · intro n d hn hd
      rw [A.table_hits hp hj hn hd, gcd_degree _ ι (hB j), deg]
      exact ⟨rfl, hit_bound _ _ _, maximum_iff _ _ _⟩
    · obtain ⟨hn,hd⟩ := periods_pos _ (A.level_valid 2)
      rw [A.table_hits hp hj hn hd, deg]
      exact simultaneous _ (A.level_anti hj)
    · intro k
      rw [← space_period_iff _ (A.level_valid j) k]
      apply forall_congr'
      intro n
      apply forall_congr'
      intro d
      apply forall_congr'
      intro hn
      apply forall_congr'
      intro hd
      rw [A.table_hits hp hj (Nat.add_pos_left hn _) hd, A.table_hits hp hj hn hd]
    · intro k
      rw [← time_period_iff _ (A.level_valid j) k]
      apply forall_congr'
      intro n
      apply forall_congr'
      intro d
      apply forall_congr'
      intro hn
      apply forall_congr'
      intro hd
      rw [A.table_hits hp hj hn (Nat.add_pos_left hd _), A.table_hits hp hj hn hd]

/-! Computing the successive polynomials in quotients. Evaluation at
finite-precision roots suffices, so no completeness hypothesis is needed. -/
namespace Unramified
variable {K O : Type*} [Field K] [CommRing O] {p : ℕ} (A : Unramified p K O)

theorem approx_root (H : O[X]) (x : K) (h : (H.map A.red).eval x = 0)
    (hs : (derivative (H.map A.red)).eval x ≠ 0) (j : ℕ) :
    ∃ u, A.red u = x ∧ (p:O)^(j+1) ∣ H.eval u := by
  induction j with
  | zero =>
    refine ⟨A.lift x,A.section_eq x,?_⟩
    rw [pow_one, ← A.kernel, ← eval₂_at_apply, ← eval_map, A.section_eq,h]
  | succ j ih =>
    obtain ⟨u,hu,v,hv⟩ := ih
    let a := (p:O)^(j+1)
    let t := (derivative H).eval u
    have ht : A.red t ≠ 0 := by
      unfold t
      rw [← eval₂_at_apply, ← eval_map, ← derivative_map,hu]
      exact hs
    let b := A.lift (-(A.red v) / A.red t)
    let w := u+a*b
    have hw : w-u = a*b := add_sub_cancel_left _ _
    have ha : A.red a = 0 := (A.kernel _).mpr (dvd_pow_self _ (Nat.succ_ne_zero _))
    refine ⟨w,by simp [w,ha,hu],?_⟩
    obtain ⟨z,hz⟩ := linear_difference H w u
    have eq : H.eval w = a * (v + b * (t + a*b*z)) := by
      rw [sub_eq_iff_eq_add.mp hz, hw, hv]
      unfold t a
      ring
    rw [eq, pow_succ (p:O) (j+1)]
    apply mul_dvd_mul (dvd_refl _)
    rw [← A.kernel]
    simp [ha,b,A.section_eq,div_mul_cancel₀ _ ht]

theorem approx_frob {u : O} {x : K} (hu : A.red u = x) (i : ℕ) :
    (p:O)^(i+1) ∣ u^(p^i) - A.lift (x^(p^i)) := by
  rw [A.lift_pow]
  induction i with
  | zero =>
    rw [pow_one, pow_zero,pow_one,pow_one, ← A.kernel, A.red.map_sub,A.section_eq,hu,sub_self]
  | succ i ih =>
    rw [pow_succ p i,pow_mul,pow_mul]
    exact power_gain ih

theorem frob_power [CharP K p] (hp : p.Prime) (x : K) (i j : ℕ) :
    (p:O)^j ∣ A.delta (x^(p^i)) ↔ (p:O)^j ∣ A.delta x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ p i, pow_mul, A.delta_frob hp, A.frob_dvd,ih]

def numerator (O : Type*) [CommRing O] (p i : ℕ) (H : O[X]) :=
  ((E O p).comp (X^(p^i))) %ₘ H

variable [IsDomain O] [CharZero O]

theorem test_numerator [CharP K p] (hp : p.Prime) {u : O} {x : K} (hu : A.red u = x)
    (i : ℕ) (H : O[X]) (hh : (p:O)^(i+1) ∣ H.eval u) {t : ℕ} (ht : t ≤ i+1) :
    (p:O)^t ∣ (numerator O p i H).eval u ↔ (p:O)^(t+1) ∣ A.delta x := by
  have hd := (pow_dvd_pow (p:O) ht).trans ((A.approx_frob hu i).trans
    (Polynomial.sub_dvd_eval_sub _ _ (E O p)))
  rw [numerator, modByMonic_eq_sub_mul_div, eval_sub, eval_mul,
    dvd_sub_left (dvd_mul_of_dvd_left ((pow_dvd_pow _ ht).trans hh) _), eval_comp,
    eval_pow, eval_X, ← A.frob_power hp x i, A.threshold hp]
  exact ⟨fun h => (dvd_sub_right h).mp hd, fun h => (dvd_sub_left h).mp hd⟩

theorem coefficients_dvd (hp : p.Prime) (S : Finset K) (q : O[X]) (j : ℕ)
    (bound : q.natDegree < S.card)
    (atRoots : ∀ x ∈ S, ∃ u, A.red u = x ∧ (p:O)^j ∣ q.eval u) :
    Polynomial.C ((p:O)^j) ∣ q := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
    have hn : q.map A.red = 0 := by
      by_contra ne
      have hbad : S.card ≤ (q.map A.red).natDegree := by
        apply card_le_degree_of_subset_roots
        intro x hx
        obtain ⟨u,rfl,hu⟩ := atRoots x hx
        rw [mem_roots ne, IsRoot.def,eval_map,eval₂_at_apply,A.kernel]
        exact (dvd_pow_self _ (Nat.succ_ne_zero _)).trans hu
      exact (not_le_of_gt bound) (hbad.trans natDegree_map_le)
    have hh : Polynomial.C (p:O) ∣ q := by
      apply (C_dvd_iff_dvd_coeff _ _).mpr
      intro i
      rw [← A.kernel, ← coeff_map,hn,coeff_zero]
    obtain ⟨b,rfl⟩ := hh
    have hpn : (p:O) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [natDegree_C_mul hpn] at bound
    rw [pow_succ', _root_.map_mul]
    apply mul_dvd_mul (dvd_refl _)
    apply ih _ bound
    intro x hx
    obtain ⟨u,hu,hd⟩ := atRoots x hx
    rw [eval_mul, eval_C, pow_succ', mul_dvd_mul_iff_left hpn] at hd
    exact ⟨u,hu,hd⟩

end Unramified

section Common
variable {K : Type*} [Field K]

theorem simple_dvd_iff (S : Finset K) (g : K[X]) :
    simplePoly S ∣ g ↔ ∀ x ∈ S, g.eval x = 0 := by
  by_cases hg : g = 0
  · simp [hg]
  have h : simplePoly S = (S.val.map fun a => X - Polynomial.C a).prod := rfl
  rw [h, Multiset.prod_X_sub_C_dvd_iff_le_roots hg, Multiset.le_iff_subset S.nodup]
  exact ⟨fun _h x hx => (mem_roots hg).mp (_h hx),
    fun h _x hx => (mem_roots hg).mpr (h _ hx)⟩

theorem simple_common (S T : Finset K) (g : K[X])
    (next : ∀ x, x ∈ T ↔ x ∈ S ∧ g.eval x = 0) (b : K[X]) :
    b ∣ simplePoly T ↔ b ∣ simplePoly S ∧ b ∣ g := by
  constructor
  · intro hb
    exact ⟨hb.trans (simple_dvd S (fun x hx => ((next x).mp hx).1)),
      hb.trans ((simple_dvd_iff T g).mpr fun x hx => ((next x).mp hx).2)⟩
  · rintro ⟨hb,hg⟩
    obtain ⟨nodup,deg⟩ := divisor_roots S hb
    have hn := ne_zero_of_dvd_ne_zero (simple_monic S).ne_zero hb
    have h : (b.roots.map fun x => X - Polynomial.C x).prod ∣ simplePoly T := by
      rw [Multiset.prod_X_sub_C_dvd_iff_le_roots (simple_monic T).ne_zero,
        Multiset.le_iff_subset nodup, simple_roots]
      intro x hx
      have hh := (mem_roots hn).mp hx
      apply (next x).mpr
      refine ⟨?_, (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hh).trans hg))⟩
      rw [← Finset.mem_val, ← simple_roots]
      exact (mem_roots (simple_monic S).ne_zero).mpr
        (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hh).trans hb))
    have unit : IsUnit (Polynomial.C b.leadingCoeff) :=
      (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)).map _
    rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C deg]
    obtain ⟨c,hc⟩ := h
    obtain ⟨d,hd⟩ := (show Polynomial.C b.leadingCoeff ∣ c from unit.dvd)
    exact ⟨d,by rw [hc,hd]; ring⟩

end Common

namespace Unramified
variable {K O : Type*} [Field K] [Fintype K] [DecidableEq K]
  [CommRing O] [IsDomain O] [CharZero O] {p : ℕ} [CharP K p]
  (A : Unramified p K O)

/-- In the quotient by any monic lift H, taking the coefficientwise
quotient by p^i and reducing produces the next monic gcd. Here j=i+1.
The last equivalence specifies a gcd up to units, with monicity supplied
by simple_monic. -/
theorem next_polynomial (hp : p.Prime) (i : ℕ) (H : O[X]) (hm : H.Monic)
    (h1 : H ≠ 1) (lifted : H.map A.red = simplePoly (A.level (i+1))) :
    ∃ q : O[X], numerator O p i H = Polynomial.C ((p:O)^i) * q ∧
      ∀ b : K[X], b ∣ simplePoly (A.level (i+2)) ↔
        b ∣ simplePoly (A.level (i+1)) ∧ b ∣ q.map A.red := by
  have approx (x : K) (hx : x ∈ A.level (i+1)) :
      ∃ u, A.red u = x ∧ (p:O)^(i+1) ∣ H.eval u := by
    apply A.approx_root
    · rw [lifted]
      exact (simple_dvd_iff _ _).mp (dvd_refl _) x hx
    · rw [lifted]
      intro h
      have hr : x ∈ (simplePoly (A.level (i+1))).roots := by rw [simple_roots]; exact hx
      have h2 := (one_lt_rootMultiplicity_iff_isRoot (simple_monic _).ne_zero).mpr
        ⟨isRoot_of_mem_roots hr,h⟩
      have nodup : (simplePoly (A.level (i+1))).roots.Nodup := by
        rw [simple_roots]; exact Finset.nodup _
      rw [← count_roots, Multiset.count_eq_one_of_mem nodup hr] at h2
      exact (lt_irrefl 1) h2
  have hd : Polynomial.C ((p:O)^i) ∣ numerator O p i H := by
    apply A.coefficients_dvd hp (A.level (i+1))
    · rw [← simple_degree, ← lifted, hm.natDegree_map]
      exact natDegree_modByMonic_lt _ hm h1
    · intro x hx
      obtain ⟨u,hu,hH⟩ := approx x hx
      refine ⟨u,hu,(A.test_numerator hp hu i H hH (Nat.le_succ i)).mpr ?_⟩
      exact ((A.mem_level _ _).mp hx).2.2
  obtain ⟨q,hq⟩ := hd
  refine ⟨q,hq,simple_common _ _ _ ?_⟩
  intro x
  by_cases hx : x ∈ A.level (i+1)
  · obtain ⟨u,hu,hH⟩ := approx x hx
    have he := A.test_numerator hp hu i H hH (le_refl _)
    rw [hq,eval_mul,eval_C,pow_succ (p:O) i,
      mul_dvd_mul_iff_left (pow_ne_zero i (Nat.cast_ne_zero.mpr hp.ne_zero)),
      ← A.kernel, ← eval₂_at_apply, ← eval_map,hu] at he
    obtain ⟨hv,hn,_⟩ := (A.mem_level _ _).mp hx
    rw [A.mem_level]
    rw [he]
    exact ⟨fun h => ⟨hx,h.2.2⟩,fun h => ⟨hv,hn,h.2⟩⟩
  · exact iff_of_false (fun h => hx (A.level_anti (Nat.le_succ _) h)) (fun h => hx h.1)

end Unramified

end

end Uniform

end Ducci
