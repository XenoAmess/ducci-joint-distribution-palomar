module
public import ReturnGrid
public import GridTower
public import LinearDiagonal
public import Uniform

@[expose] public section
namespace Ducci
namespace BinaryReturn
open Grid Polynomial

noncomputable section

def symbol (R : Type*) [CommRing R] : Symbol2 R :=
  Polynomial.X - Polynomial.C (1 + Polynomial.X)

def matrix (R : Type*) [CommRing R] : Matrix (Fin 1) (Fin 1) (Symbol2 R) :=
  timeSymbol (ducciP R)

theorem det_symbol {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapSymbol φ (matrix R).det = symbol S := by
  rw [matrix, scalarTime_det]
  simp [ducciP, scalarTime, symbol, mapSymbol]

theorem value_zero {R : Type*} [CommRing R] (x y : R) :
    value (symbol R) x y = 0 ↔ y = 1 + x := by
  simp [symbol,value,sub_eq_zero]

theorem regular {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    independentAt 2 (symbol K) x y := by
  rw [independentAt, value_zero]
  intro eq
  simp only [symbol, value, derivative_sub, derivative_X, derivative_C, sub_zero, eval_one,
    mul_one, eval_sub, eval_X, eval_C, derivative_add, derivative_one, zero_add, zero_sub,
    eval_neg, mul_neg]
  refine ⟨hy, fun c hc z => ?_⟩
  have : c * (c-1) = 0 := by rw [mul_sub, ← sq, ← hc, mul_one, sub_self]
  rcases mul_eq_zero.mp this with h|h
  · simp [h,hx] at z
  · rw [sub_eq_zero.mp h, one_mul,eq,← add_assoc,add_comm (-x),add_assoc, neg_add_cancel,
      add_zero] at z
    exact one_ne_zero z

theorem ne_root_zero {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} [NeZero m]
    (z : Roots R m) (i : Fin m) : z.val i ≠ 0 := by
  intro h
  simpa [h,NeZero.ne m] using z.pow_eq_one i


/-! Squaring the residue equation of odd-order square roots recovers
the extra binary digit of the ordinary equation at precision two. -/
section Digits
variable {X Y : Type*} [CommRing X] [CommRing Y] {f a b t : ℕ}
  {π : X →+* Y}

theorem odd_half {x : X} (hb : Odd b) (hx : x^b = 1) : ∃ u : X, u^2 = x := by
  obtain ⟨j,hj⟩ := odd_iff_exists_bit1.mp hb
  refine ⟨x^(j+1),?_⟩
  rw [← pow_mul,show (j+1)*2 = b+1 by omega,pow_succ,hx,one_mul]

theorem square_same (dr : DigitDrop 2 a f π) {x y : X} (h : π x = π y)
    (twice : (2:X) ∣ x-y) : x^2 = y^2 := by
  have hx : (2:X)*(x-y) = 0 := by
    simpa only [Nat.cast_ofNat] using (dr.2.1 _).mpr (show π (x-y) = 0 by
      rw [π.map_sub,h,sub_self])
  obtain ⟨q,hq⟩ := twice
  have hc : (x-y)^2 = 0 := by
    rw [sq]
    conv_rhs => rw [← mul_zero q, ← hx]
    conv_lhs => lhs; rw [hq]
    ring
  apply sub_eq_zero.mp
  rw [show x^2-y^2 = (x-y)^2 + (2*(x-y))*y by ring,hx,hc,zero_mul,zero_add]

theorem odd_unique (dr : DigitDrop 2 (a+1) f π)
    {T : Type*} [CommRing T] {σ : Y →+* T} (ds : DigitDrop 2 a f σ)
    {x y : X} (hb : Odd b) (ht : Odd t) (hx : x^b = 1) (hy : y^t = 1) (he : π x = π y) :
    x = y := by
  obtain ⟨j,hj⟩ := odd_iff_exists_bit1.mp (hb.mul ht)
  have h : π (x^(j+1)) = π (y^(j+1)) := by rw [π.map_pow,he,π.map_pow]
  have h2 := square_same dr h (by
    simpa only [Nat.cast_ofNat] using dr.divides ds (by decide)
      (x^(j+1)-y^(j+1)) (by rw [π.map_sub,h,sub_self]))
  rw [← pow_mul,← pow_mul,show (j+1)*2=b*t+1 by omega,pow_succ,pow_succ,pow_mul,hx,
    Nat.mul_comm b t,pow_mul,hy,one_pow,one_pow,one_mul,one_mul] at h2
  exact h2

end Digits

section Second
variable {X K : Type*} [CommRing X] [Field K] {f b t : ℕ}
  {π : X →+* K} {T : Type*} [CommRing T] {σ : K →+* T}

theorem binary_digit (dr : DigitDrop 2 1 f π) (ds : DigitDrop 2 0 f σ)
    {x y : X} (hb : Odd b) (ht : Odd t) (hx : x^b = 1) (hy : y^t = 1)
    (he : π y = 1 + π x) :
    ∃ u : X, u^2 = x ∧ y = 1+x+2*u := by
  obtain ⟨u,hu⟩ := odd_half hb hx
  obtain ⟨v,hv⟩ := odd_half ht hy
  have htwo : (2:K) = 0 := by simpa using dr.nil
  have hs : (π v - (1+π u))^2 = 0 := by
    rw [sub_sq, htwo, zero_mul, zero_mul, sub_zero, ← π.map_pow, hv, he, add_sq,
      htwo,zero_mul,zero_mul,add_zero, ← π.map_pow, hu,one_pow]
    rw [← two_mul,htwo,zero_mul]
  have e : π v = π (1+u) := by rw [π.map_add,π.map_one]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have eq := square_same dr e (by
    simpa only [Nat.cast_ofNat] using dr.divides ds (by decide) (v-(1+u)) (by rw [π.map_sub,e,sub_self]))
  refine ⟨u,hu,?_⟩
  rw [← hv,eq,← hu]
  ring

theorem deep_sign (dr : DigitDrop 2 1 f π) (ds : DigitDrop 2 0 f σ)
    {x y : X} (hb : Odd b) (ht : Odd t) (hx : x^b = 1) (hy : y^t = 1)
    (he : π y = 1 + π x) (hx0 : π x ≠ 0) (hy0 : π y ≠ 0)
    {s r : ℕ} (hz : signedValueZero 2 s r (symbol X) x y) :
    0 < r ∧ π x ^ 2 + π x + 1 = 0 := by
  obtain ⟨u,hu,eq⟩ := binary_digit dr ds hb ht hx hy he
  have digit (v : X) (h : 2*(u+v) = 0) : π u + π v = 0 := by
    rw [← π.map_add, ← dr.2.1]
    simpa only [Nat.cast_ofNat] using h
  have hs : π u ^ 2 = π x := by rw [← π.map_pow,hu]
  have h2 : (2:K) = 0 := by simpa using dr.nil
  have hx1 : π x ≠ 1 := by
    intro h
    rw [h,one_add_one_eq_two] at he
    exact hy0 (he.trans h2)
  simp only [signedValueZero, value_zero] at hz
  rcases hz with h|⟨_,hr,h⟩|⟨_,_,h⟩|⟨_,_,_,h⟩
  · have z := digit 0 (by rw [add_zero, ← add_left_cancel_iff (a := 1+x),← eq,h,add_zero])
    rw [π.map_zero,add_zero] at z
    rw [z,zero_pow (by decide)] at hs
    exact False.elim (hx0 hs.symm)
  · have h' : 2*(u+(1+x)) = 0 := by
      rw [show 2*(u+(1+x)) = (1+x+2*u)+(1+x) by ring,← eq,← h,add_neg_cancel]
    have z := digit _ h'
    rw [π.map_add,π.map_one] at z
    rw [eq_neg_of_add_eq_zero_left z,neg_sq,add_sq,h2,zero_mul,zero_mul,add_zero,one_pow] at hs
    refine ⟨hr,?_⟩
    rw [show π x^2+π x+1 = (1+π x^2)+π x by ring,hs,← two_mul,h2,zero_mul]
  · have z := digit x (by rw [show 2*(u+x) = 1+x+2*u-(1 + -x) by ring,← eq,← h, sub_self])
    rw [eq_neg_of_add_eq_zero_left z,neg_sq,sq] at hs
    exact False.elim (hx1 (mul_left_cancel₀ hx0 (hs.trans (mul_one _).symm)))
  · have z := digit 1 (by rw [show 2*(u+1) = (1+x+2*u)+(1 + -x) by ring,← eq,← h,add_neg_cancel])
    rw [π.map_one] at z
    rw [eq_neg_of_add_eq_zero_left z,neg_sq,one_pow] at hs
    exact False.elim (hx1 hs.symm)


/-- The parameter in the proof of Theorem 5.1, computed by the
square-root method. The residue test holds for every choice of quotient
in the second precision ring. -/
theorem signed_parameter (dr : DigitDrop 2 1 f π) (ds : DigitDrop 2 0 f σ)
    {x y : X} (hb : Odd b) (ht : Odd t) (hx : x^b = 1) (hy : y^t = 1)
    (he : π y = 1 + π x) (hx0 : π x ≠ 0) (hy0 : π y ≠ 0) (v : X)
    (quotient : 1+x = y*(1+2*v)) :
    let γ := π x / π y
    let τ := π v
    τ^2 = γ*(1+γ) ∧ τ ≠ 0 ∧ τ ≠ γ ∧ τ ≠ 1+γ ∧
      (τ = 1 ↔ π x ^ 2 + π x + 1 = 0) := by
  obtain ⟨u,hu,eq⟩ := binary_digit dr ds hb ht hx hy he
  have h2 : (2:K) = 0 := by simpa using dr.nil
  have hz : 2*(y*v+u) = 0 := by
    rw [show 2*(y*v+u) = y*(1+2*v) - y + 2*u by ring, ← quotient]
    rw [eq]; ring
  have hr := (dr.2.1 (y*v+u)).mp (by simpa only [Nat.cast_ofNat] using hz)
  rw [map_add,map_mul] at hr
  have hs : π y ^ 2 * π v ^ 2 = π x := by
    rw [← mul_pow,eq_neg_of_add_eq_zero_left hr,neg_sq,← π.map_pow,hu]
  let γ := π x / π y
  have eg : π y * γ = π x := mul_div_cancel₀ _ hy0
  have eg' : π y * (1+γ) = 1 := by
    rw [mul_add,mul_one,eg,he,add_assoc,← two_mul,h2,zero_mul,add_zero]
  have hτ : π v ^ 2 = γ * (1+γ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hy0)
    rw [hs,sq,mul_mul_mul_comm,eg,eg',mul_one]
  refine ⟨hτ,?_,?_,?_,?_⟩
  · intro h
    rw [h,zero_pow (by decide),mul_zero] at hs
    exact hx0 hs.symm
  · intro h
    rw [h,← mul_pow,eg,sq] at hs
    have h1 := mul_left_cancel₀ hx0 (hs.trans (mul_one _).symm)
    exact hy0 (by rw [he,h1,one_add_one_eq_two,h2])
  · intro h
    rw [h,← mul_pow,eg',one_pow] at hs
    exact hy0 (by rw [he,← hs,one_add_one_eq_two,h2])
  · have aux : π y ^ 2 - π x = π x ^ 2 + π x + 1 := by
      rw [he,add_sq,h2,zero_mul,zero_mul,add_zero,one_pow]
      have neg : -π x = π x := neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,h2,zero_mul])
      rw [sub_eq_add_neg,neg]
      ring
    rw [← aux, sub_eq_zero]
    constructor
    · intro e
      rw [e,one_pow,mul_one] at hs
      exact hs
    · intro e
      have h : π v ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 hy0)
        (hs.trans (by rw [e,mul_one]))
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [sub_sq,h,h2,zero_mul,zero_mul,sub_zero,one_pow,one_add_one_eq_two,h2]

end Second

section Tower
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {b t f : ℕ}
  {π : ∀ a, R (a+1) →+* R a}
  (dr : ∀ a, DigitDrop 2 a f (π a)) (hf : 0 < f)
  (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
  (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t)
  (cz : ∀ a i, π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a i, π a ((W (a+1)).val i) = (W a).val i)
  (hb : Odd b) (ht : Odd t) (u : Charts b t)

include dr hf field cz cw hb ht
theorem exact_cube [NeZero t] (he : (W 1).val u.2 = 1 + (Z 1).val u.1)
    (cube : (Z 1).val u.1 ^2 + (Z 1).val u.1 + 1 = 0) (a : ℕ) :
    -((W (a+1)).val u.2) = 1 + (Z (a+1)).val u.1 := by
  let x (i : ℕ) := (Z i).val u.1
  let y (i : ℕ) := (W i).val u.2
  have loc := (tower_level dr Nat.prime_two hf field 0).2
  have h2 : (2:R 1) = 0 := by simpa using (dr 1).nil
  have root : ∀ i, y (i+1) = x (i+1)^2 ∧ x (i+1)^3 = 1 := by
    intro i
    induction i with
    | zero =>
      constructor
      · change x 1 ^ 2 + x 1 + 1 = 0 at cube
        change y 1 = 1 + x 1 at he
        rw [he,show 1 + x 1 = (x 1 ^ 2 + x 1 + 1) - x 1 ^ 2 by ring,cube]
        rw [zero_sub, neg_eq_iff_add_eq_zero,← two_mul,h2,zero_mul]
      · apply sub_eq_zero.mp
        change x 1 ^ 2 + x 1 + 1 = 0 at cube
        rw [show x 1^3 - 1 = (x 1-1)*(x 1^2 + x 1 + 1) by ring,cube,mul_zero]
    | succ i ih =>
      have hpow : (x (i+2)^2)^b = 1 := by
        rw [← pow_mul,Nat.mul_comm,pow_mul,show x (i+2)^b = 1 from (Z (i+2)).pow_eq_one _,one_pow]
      have hcube : (x (i+2)^3)^b = 1 := by
        rw [← pow_mul,Nat.mul_comm,pow_mul,show x (i+2)^b = 1 from (Z (i+2)).pow_eq_one _,one_pow]
      refine ⟨odd_unique (dr (i+1)) (dr i) ht hb ((W (i+2)).pow_eq_one _) hpow ?_,
        odd_unique (dr (i+1)) (dr i) hb hb hcube (one_pow _) ?_⟩
      · rw [map_pow,cw,show π (i+1) (x (i+2)) = x (i+1) from cz _ _]
        exact ih.1
      · rw [map_pow,map_one,show π (i+1) (x (i+2)) = x (i+1) from cz _ _]
        exact ih.2
  have nz : x 1 - 1 ≠ 0 := by
    intro eq
    apply ne_root_zero (W 1) u.2
    rw [he,show (Z 1).val u.1 = 1 from sub_eq_zero.mp eq,one_add_one_eq_two,h2]
  have unit := tower_unit_at_one dr (by decide) field (fun i => x i - 1)
    (fun i => by rw [map_sub,map_one,show π i (x (i+1)) = x i from cz _ _]) nz a
  have hc : x (a+1)^2 + x (a+1) + 1 = 0 := by
    apply unit.mul_right_inj.mp
    rw [show (x (a+1) - 1) * (x (a+1)^2 + x (a+1) + 1) = x (a+1)^3-1 by ring,
      (root a).2,sub_self,mul_zero]
  change -(y (a+1)) = 1 + x (a+1)
  rw [(root a).1,neg_eq_iff_add_eq_zero,add_comm (1:R (a+1)),← add_assoc]
  exact hc

theorem depth_iff [NeZero b] [NeZero t]
    (he : (W 1).val u.2 = 1 + (Z 1).val u.1)
    {s r : ℕ} {z : Option ℕ}
    (test : ∀ a : ℕ, signedValueZero 2 s r (symbol (R (a+1)))
      ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ z.getD (a+1)) :
    (z = none ↔ 0 < r ∧ (Z 1).val u.1 ^ 2 + (Z 1).val u.1 + 1 = 0) ∧
      (z = none ∨ z = some 1) := by
  let _ := (tower_level dr Nat.prime_two hf field 0).2
  let _ : Field (R 1) := Field.ofIsUnitOrEqZero (fun x => or_iff_not_imp_right.mpr (field x))
  have deep : 2 ≤ z.getD 2 → 0 < r ∧ (Z 1).val u.1 ^ 2 + (Z 1).val u.1 + 1 = 0 := by
    intro hz
    have ds := deep_sign (dr 1) (dr 0) hb ht ((Z 2).pow_eq_one u.1) ((W 2).pow_eq_one u.2)
      (by rw [cw,cz,he]) (by rw [cz]; exact ne_root_zero _ _)
      (by rw [cw]; exact ne_root_zero _ _) ((test 1).mpr hz)
    rw [cz] at ds
    exact ds
  have all : 0 < r ∧ (Z 1).val u.1 ^ 2 + (Z 1).val u.1 + 1 = 0 → z = none := by
    intro h
    have hl (a : ℕ) := (test a).mp (Or.inr (Or.inl ⟨rfl,h.1,(value_zero _ _).mpr
      (exact_cube dr hf field Z W cz cw hb ht u he h.2 a)⟩))
    cases z with
    | none => rfl
    | some m => exact False.elim (Nat.not_succ_le_self m (hl m))
  refine ⟨⟨fun hz => deep (by simp [hz]),all⟩,?_⟩
  by_cases h : 2 ≤ z.getD 2
  · exact Or.inl (all (deep h))
  have hz := (test 0).mp (Or.inl ((value_zero _ _).mpr he))
  cases z <;> simp at h hz ⊢
  omega

end Tower

/-! The number of residue zeros and the exceptional count. -/
@[instance_reducible]
def binaryField : Field (ZMod 2) :=
  Field.ofIsUnitOrEqZero (fun x => by
    rcases (show ∀ y : ZMod 2, y = 1 ∨ y = 0 by decide) x with h|h
    · exact Or.inl (h.symm ▸ isUnit_one)
    · exact Or.inr h)

attribute [local instance] binaryField

def M (b t : ℕ) : ℕ :=
  (EuclideanDomain.gcd ((X:Polynomial (ZMod 2))^b-1) ((1+X)^t-1)).natDegree

def E (b t r : ℕ) := if 0 < r ∧ 3 ∣ b ∧ 3 ∣ t then 2 else 0

section Count
variable {K : Type*} [Field K] {b t : ℕ}
  (z : Roots K b) (w : Roots K t)

theorem root_injective : Function.Injective z.val := by
  intro i j e
  by_contra h
  exact (z.separated i j h).ne_zero (sub_eq_zero.mpr e)

theorem projection_inj {u v : Charts b t}
    (hu : u ∈ zeroGrid (symbol K) z w) (hv : v ∈ zeroGrid (symbol K) z w)
    (h : z.val u.1 = z.val v.1) : u = v := by
  rw [mem_zeroGrid, value_zero] at hu hv
  apply Prod.ext (root_injective z h)
  exact root_injective w (by rw [hu,hv,h])

variable [NeZero b] [NeZero t]

theorem grid_card (h2 : (2:K) = 0) : (zeroGrid (symbol K) z w).card = M b t := by
  classical
  let _ : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
  let φ := ZMod.castHom (dvd_refl 2) K
  let S := Finset.univ.image z.val
  have deg : S.card = b := by rw [Finset.card_image_of_injective _ (root_injective z),
    Finset.card_univ,Fintype.card_fin]
  have hr (x : K) : x ∈ S ↔ x^b = 1 := by
    simp only [S, Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,h⟩ => h ▸ z.pow_eq_one i, z.exhaustive⟩
  have factor : ((X:Polynomial (ZMod 2))^b-1).map φ = Uniform.simplePoly S := by
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,
      ← Polynomial.C_1]
    have hm := monic_X_pow_sub_C (1:K) (NeZero.ne b)
    have roots : ((X:Polynomial K)^b-Polynomial.C 1).roots = S.val := by
      apply roots_eq_of_natDegree_le_card_of_ne_zero _ _ hm.ne_zero
      · intro x hx
        rw [eval_sub,eval_X_pow,eval_C,(hr _).mp hx,sub_self]
      · rw [natDegree_X_pow_sub_C,deg]
    have split := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
      rw [roots,Finset.card_val,deg,natDegree_X_pow_sub_C])
    rw [roots] at split
    exact split.symm
  have card := Uniform.gcd_degree S φ factor b t
  rw [Uniform.jointGcd,EuclideanDomain.gcd_self] at card
  rw [M,card,Uniform.hits]
  apply Finset.card_bij (fun u _ => z.val u.1)
  · intro u hu
    rw [mem_zeroGrid,value_zero] at hu
    rw [Finset.mem_filter,hr,← hu]
    exact ⟨z.pow_eq_one _,z.pow_eq_one _,w.pow_eq_one _⟩
  · intro u hu v hv h
    exact projection_inj z w hu hv h
  · intro x hx
    obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi⟩ := z.exhaustive hx
    obtain ⟨j,hj⟩ := w.exhaustive hy
    refine ⟨(i,j),?_,hi⟩
    rw [mem_zeroGrid,value_zero]
    exact hj.trans (congrArg (1+·) hi.symm)

omit [NeZero b] [NeZero t] in
theorem primitive_pair (h2 : (2:K) = 0) (x : K) (hx : x^2+x+1 = 0) :
    orderOf x = 3 ∧ orderOf (1+x) = 3 := by
  have cube : x^3 = 1 := sub_eq_zero.mp (by
    rw [show x^3-1 = (x-1)*(x^2+x+1) by ring,hx,mul_zero])
  have eq : 1+x = x^2 := by
    rw [show 1+x = (x^2+x+1)-x^2 by ring,hx,zero_sub,neg_eq_iff_add_eq_zero,
      ← two_mul,h2,zero_mul]
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · apply orderOf_eq_prime cube
    intro h
    rw [h,one_pow,one_add_one_eq_two,h2,zero_add] at hx
    exact one_ne_zero hx
  · apply orderOf_eq_prime
    · rw [eq,← pow_mul,Nat.mul_comm,pow_mul,cube,one_pow]
    · intro h
      have hz := add_left_cancel (h.trans (add_zero (1:K)).symm)
      simp [hz] at hx

omit [NeZero t] in
include z in
theorem primitive_count (hb : 3 ∣ b) [DecidableEq K] :
    ((X^2+X+1 : Polynomial K).roots.toFinset).card = 2 := by
  let S := Finset.univ.image z.val
  have hS : (X^b-1 : Polynomial K) = Uniform.simplePoly S := by
    have hm : (X^b-1 : Polynomial K).Monic := by
      simpa using monic_X_pow_sub_C (1:K) (NeZero.ne b)
    have deg : S.card = b := by
      rw [Finset.card_image_of_injective _ (root_injective z),Finset.card_univ,Fintype.card_fin]
    have de : (X^b-1 : Polynomial K).natDegree = b := by
      simpa using natDegree_X_pow_sub_C (n := b) (1:K)
    have roots : (X^b-1 : Polynomial K).roots = S.val := by
      apply roots_eq_of_natDegree_le_card_of_ne_zero _ (by rw [de,deg]) hm.ne_zero
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      rw [eval_sub,eval_X_pow,eval_one,z.pow_eq_one,sub_self]
    have H := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
      rw [roots,Finset.card_val,deg,de])
    rw [roots] at H
    exact H.symm
  have hd : (X^2+X+1 : Polynomial K) ∣ Uniform.simplePoly S := by
    rw [← hS]
    apply dvd_trans (b := (X^3-1 : Polynomial K))
    · exact ⟨X-1,by ring⟩
    · obtain ⟨d,h⟩ := hb
      rw [h,pow_mul]
      exact ⟨_,(mul_geom_sum _ _).symm⟩
  obtain ⟨nodup,eq⟩ := Uniform.divisor_roots S hd
  rw [Multiset.toFinset_card_of_nodup nodup,eq,add_assoc,natDegree_add_eq_left_of_natDegree_lt,
    natDegree_X_pow]
  rw [← Polynomial.C_1,natDegree_X_add_C,natDegree_X_pow]
  decide

theorem exceptional_card (h2 : (2:K) = 0) (r : ℕ) (depth : Charts b t → Option ℕ)
    (h : ∀ u ∈ zeroGrid (symbol K) z w,
      depth u = none ↔ 0 < r ∧ z.val u.1 ^ 2 + z.val u.1 + 1 = 0) :
    ((zeroGrid (symbol K) z w).filter fun u => depth u = none).card = E b t r := by
  classical
  have hg (u : Charts b t) (hu : u ∈ (zeroGrid (symbol K) z w).filter fun u => depth u = none) :
      0 < r ∧ z.val u.1 ^ 2 + z.val u.1 + 1 = 0 :=
    let e := Finset.mem_filter.mp hu
    (h u e.1).mp e.2
  unfold E
  split
  · rename_i he
    have hn : (X^2+X+1 : Polynomial K) ≠ 0 := by
      intro h0
      simpa [h0] using primitive_count z he.2.1
    rw [← primitive_count z he.2.1]
    apply Finset.card_bij (fun u _ => z.val u.1)
    · intro u hu
      rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def]
      simpa using (hg u hu).2
    · intro u hu v hv h'
      exact projection_inj z w (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 h'
    · intro x hx
      rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def] at hx
      have hc : x^2+x+1 = 0 := by simpa using hx
      obtain ⟨hx,hy⟩ := primitive_pair h2 x hc
      obtain ⟨i,hi⟩ := z.exhaustive (x := x) (orderOf_dvd_iff_pow_eq_one.mp (hx.symm ▸ he.2.1))
      obtain ⟨j,hj⟩ := w.exhaustive (x := 1+x) (orderOf_dvd_iff_pow_eq_one.mp (hy.symm ▸ he.2.2))
      have hmem : (i,j) ∈ zeroGrid (symbol K) z w := by
        rw [mem_zeroGrid,value_zero]; exact hj.trans (congrArg (1+·) hi.symm)
      exact ⟨(i,j),Finset.mem_filter.mpr ⟨hmem,(h _ hmem).mpr ⟨he.1,by simpa [hi] using hc⟩⟩,hi⟩
  · rename_i he
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hr,hc⟩ := hg u hu
    obtain ⟨hx,hy⟩ := primitive_pair h2 _ hc
    have hy' := (Finset.mem_filter.mp hu).1
    rw [mem_zeroGrid,value_zero] at hy'
    apply he
    exact ⟨hr,by rw [← hx, orderOf_dvd_iff_pow_eq_one,z.pow_eq_one],
      by rw [← hy,← hy',orderOf_dvd_iff_pow_eq_one,w.pow_eq_one]⟩

end Count

/-! The four rows at the return width. -/
def entries (b t s r : ℕ) : List (Option ℕ) :=
  List.replicate (b*2^s - M b t * 2^min s r) (some 0) ++
  middleRow 2 s r (M b t) (min s r) ++
  List.replicate (M b t - E b t r) (some (s+r+1)) ++ List.replicate (E b t r) none

def exponent (a b t s r : ℕ) : ℕ :=
  E b t r * a + (M b t - E b t r) * min a (s+r+1) +
    M b t * ∑ i ∈ Finset.range (min s r), 2^i * min a (s+r+1-2*(i+1))

theorem entry_length (b t s r : ℕ) (hb : M b t ≤ b) (he : E b t r ≤ M b t) :
    (entries b t s r).length = b*2^s := by
  have hle : M b t * 2^min s r ≤ b*2^s :=
    Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) (min_le_left _ _))
  have hh := middle_length (p := 2) (by decide) s r (M b t) (min s r)
  simp only [entries,List.length_append,List.length_replicate]
  omega

theorem entry_mass (a b t s r : ℕ) :
    truncMass a (entries b t s r) = exponent a b t s r := by
  have hm : truncMass a (middleRow 2 s r (M b t) (min s r)) =
      M b t * ∑ i ∈ Finset.range (min s r), 2^i * min a (s+r+1-2*(i+1)) := by
    have h := shifted_mass_range a 0 (fun i => M b t*2^i)
      (fun i => s+r+1-2*(i+1)) (min s r)
    rw [shiftEntries_zero] at h
    simpa [middleRow,Finset.mul_sum,Nat.mul_assoc] using h
  unfold truncMass at hm
  simp [entries,exponent,truncMass,List.sum_replicate,hm]
  omega

theorem aggregate {b t : ℕ} (a s r : ℕ) (S : Finset (Charts b t)) (depth : Charts b t → Option ℕ)
    (h : ∀ u ∈ S, depth u = none ∨ depth u = some 1)
    (hm : S.card = M b t) (he : (S.filter (fun u => depth u = none)).card = E b t r) :
    (∑ u ∈ S, truncMass a (localEntries 2 s r (depth u))) = exponent a b t s r := by
  let L := ∑ i ∈ Finset.range (min s r), 2^i * min a (s+r+1-2*(i+1))
  have term (u : Charts b t) (hu : u ∈ S) : truncMass a (localEntries 2 s r (depth u)) =
      L + (if depth u = none then a else min a (s+r+1)) := by
    have H := tower_mass_closed 2 s r a (depth u)
    unfold localEntries
    simp only [truncMass,List.map_append,List.sum_append]
    rcases h u hu with e|e <;> simp [e,L,Nat.add_comm 1,truncMass,List.sum_replicate] at H ⊢ <;>
      exact H
  rw [Finset.sum_congr rfl term, Finset.sum_add_distrib, Finset.sum_ite]
  have hc := Finset.card_filter_add_card_filter_not (s := S) (fun u => depth u = none)
  rw [hm,he] at hc
  have hj : (S.filter fun u => ¬depth u = none).card = M b t - E b t r := by omega
  simp only [Finset.sum_const, smul_eq_mul, hm, he, hj, exponent,L]
  omega

/-- The binary fixed count and all four return rows, with the splitting
tower supplied only through its coordinates and roots at level one.
The zero modulus exponent is included in the precision variable. -/
theorem binary_profile {R : ℕ → Type*} [∀ a, CommRing (R a)] {b t f : ℕ}
    {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (2^a))}
    (co : DigitCoordinates 2 f π e) (hf : 0 < f)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Odd b) (ht : Odd t) (z : Roots (R 1) b) (w : Roots (R 1) t)
    (s r : ℕ) :
    KernelProfile 2 1 (b*2^s)
      (fun a => fixedCount (2^a) (b*2^s) (t*2^r)) (entries b t s r) ∧
    ∀ a, fixedCount (2^a) (b*2^s) (t*2^r) = 2 ^ exponent a b t s r := by
  let _ : NeZero b := ⟨hb.pos.ne'⟩
  let _ : NeZero t := ⟨ht.pos.ne'⟩
  have dr := co.drop Nat.prime_two.pos
  let _ := (tower_level dr Nat.prime_two hf field 0).2
  let _ : Field (R 1) := Field.ofIsUnitOrEqZero (fun x => or_iff_not_imp_right.mpr (field x))
  have h2 : (2:R 1) = 0 := by simpa using (dr 1).nil
  let A (a : ℕ) := matrix (ZMod (2^a))
  have det (a : ℕ) : detAt co Nat.prime_two A a = symbol (R a) :=
    det_symbol _
  have comp (a : ℕ) : mapSymbol (primeDrop 2 a) (A (a+1)).det = (A a).det := by
    rw [show mapSymbol (primeDrop 2 a) (A (a+1)).det = symbol _ from det_symbol _]
    unfold A matrix
    rw [scalarTime_det]
    rfl
  have reg (i : Fin b) (j : Fin t) :
      independentAt 2 (detAt co Nat.prime_two A 1) (z.val i) (w.val j) := by
    rw [det]
    exact regular (ne_root_zero z i) (ne_root_zero w j)
  obtain ⟨Z,W,hZ,hW,cz,cw,profile⟩ :=
    global_profile co Nat.prime_two A hf field hb.coprime_two_right ht.coprime_two_right z w comp reg
  subst z w
  obtain ⟨depth,test,total⟩ := profile s r
  simp only [det] at test total
  let S := zeroGrid (symbol (R 1)) (Z 1) (W 1)
  have hd (u : Charts b t) (hu : u ∈ S) := depth_iff dr hf field Z W cz cw hb ht u
    ((value_zero _ _).mp ((mem_zeroGrid _ _ _ _).mp hu)) (test u hu)
  have hm : S.card = M b t := grid_card _ _ h2
  have he := exceptional_card (Z 1) (W 1) h2 r depth (fun u hu => (hd u hu).1)
  have le : M b t ≤ b := by
    rw [← hm]
    apply le_trans (b := (Finset.univ : Finset (Fin b)).card) _ (by simp)
    apply Finset.card_le_card_of_injOn (fun u => u.1) (fun _ _ => Finset.mem_univ _)
    intro u hu v hv huv
    exact projection_inj _ _ hu hv (congrArg (Z 1).val huv)
  have le' : E b t r ≤ M b t := by
    rw [← hm,← he]
    exact Finset.card_filter_le _ _
  have hc (a : ℕ) : fixedCount (2^a) (b*2^s) (t*2^r) = 2 ^ exponent a b t s r := by
    cases a with
    | zero => simp [fixed_mod_one,exponent]
    | succ a =>
      rw [← ducci_fixed_count]
      exact (total a).trans (congrArg (fun n : ℕ => 2^n)
        (aggregate _ _ _ S depth (fun u hu => (hd u hu).2) hm he))
  exact ⟨⟨entry_length _ _ _ _ le le', fun a => by rw [one_mul,entry_mass]; exact hc a⟩,hc⟩

/-! Diagonal coordinates on the labelled word space. -/
def returnAction (p a n d : ℕ) : Word (p^a) n →+ Word (p^a) n where
  toFun x := step^[d] x - x
  map_zero' := by
    have h : step (0 : Word (p^a) n) = 0 := (fixed_iff_zero _).mpr rfl
    exact sub_eq_zero.mpr (Function.IsFixedPt.isPeriodicPt h d)
  map_add' x y := by rw [iter_add]; exact add_sub_add_comm _ _ _ _

theorem return_reduce (p a n d : ℕ) (x : Word (p^(a+1)) n) (i : ZMod n) :
    primeDrop p a (returnAction p (a+1) n d x i) =
      returnAction p a n d (fun j => primeDrop p a (x j)) i := by
  let F (x : Word (p^(a+1)) n) : Word (p^a) n := fun j => primeDrop p a (x j)
  have h : Function.Semiconj F step step := by
    intro y
    funext j
    simp only [F,step,map_add]
  change primeDrop p a (step^[d] x i - x i) = step^[d] (F x) i - F x i
  rw [map_sub,← h.iterate_right d x]

theorem return_smith_of_profile {p n d : ℕ} [NeZero n] (hp : p.Prime)
    {xs : List (Option ℕ)}
    (h : KernelProfile p 1 n (fun a => fixedCount (p^a) n d) xs) :
    LinearDiagonal.Presentation p xs (fun a (x : Word (p^a) n) => step^[d] x - x) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ys,len,diag⟩ := additive_linear_smith_tower hp (fun a => returnAction p a n d)
    (fun a => return_reduce p a n d)
  have ysProfile : KernelProfile p 1 n (fun a => fixedCount (p^a) n d) ys := by
    refine ⟨len.trans (ZMod.card n),?_⟩
    intro a
    have eq : Nat.card {x // returnAction p a n d x = 0} = fixedCount (p^a) n d :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => sub_eq_zero)
    rw [one_mul]
    exact eq.symm.trans (smith_kernel_card hp.pos (diag.level a).forget)
  have perm := KernelProfile.unique hp.two_le (by decide) ysProfile h
  exact diag.reorder perm

theorem binary_smith {b t : ℕ} (hb : Odd b) (ht : Odd t) (s r : ℕ) :
    (entries b t s r).length = b*2^s ∧
    LinearDiagonal.Presentation 2 (entries b t s r)
      (fun a (x : Word (2^a) (b*2^s)) => step^[t*2^r] x - x) ∧
    ∀ a, fixedCount (2^a) (b*2^s) (t*2^r) = 2 ^ exponent a b t s r := by
  let _ : NeZero b := ⟨hb.pos.ne'⟩
  let _ : NeZero t := ⟨ht.pos.ne'⟩
  obtain ⟨S,⟨z⟩,⟨w⟩⟩ := Tower.exists_grid Nat.prime_two hb.coprime_two_right ht.coprime_two_right
  obtain ⟨h,total⟩ := binary_profile S.co S.hf S.unit hb ht z w s r
  exact ⟨h.1,return_smith_of_profile Nat.prime_two h,total⟩

/-- Theorem 5.1 for all positive lengths and return times, with no
splitting data supplied. The same list works for every precision. -/
theorem binary_return {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    let s := n.factorization 2
    let r := d.factorization 2
    let b := n / 2^s
    let t := d / 2^r
    (entries b t s r).length = n ∧
    LinearDiagonal.Presentation 2 (entries b t s r)
      (fun a (x : Word (2^a) n) => step^[d] x - x) ∧
    ∀ a, fixedCount (2^a) n d = 2 ^ exponent a b t s r := by
  have hb := (Nat.coprime_ordCompl Nat.prime_two hn.ne').symm.odd_of_right
  have ht := (Nat.coprime_ordCompl Nat.prime_two hd.ne').symm.odd_of_right
  have h := binary_smith hb ht (n.factorization 2) (d.factorization 2)
  have part (m : ℕ) : m / 2^m.factorization 2 * 2^m.factorization 2 = m := by
    rw [Nat.mul_comm,Nat.ordProj_mul_ordCompl_eq_self]
  rw [part n,part d] at h
  exact h

/-! Linear equivalences over the inverse limit of the ZMod rings. -/
def flat (R : Type) [CommRing R] (n : ℕ) :
    (Unit → Array2 R n 1) ≃ₗ[R] (ZMod n → R) :=
  (LinearEquiv.funUnique Unit R _).trans (LinearEquiv.funUnique (ZMod 1) R _)

theorem lift_change {p n m : ℕ}
    (s : ∀ a, Word (p^a) n ≃ₗ[ZMod (p^a)] (Fin m → ZMod (p^a)))
    (cs : ∀ a x i, primeDrop p a (s (a+1) x i) =
      s a (LinearDiagonal.reduce p (ZMod n) a x) i) :
    ∃ u : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin m → Integral p),
      ∀ a x i, projection p a (u x i) = s a (fun j => projection p a (x j)) i := by
  obtain ⟨u,h⟩ := lift_grid_change (projection p) (fun a x => x.2 a)
    (fun _ _ h => Subtype.ext (funext h)) (fun x hx => ⟨⟨x,hx⟩,fun _ => rfl⟩)
    (fun a => (flat (ZMod (p^a)) n).trans (s a))
    (fun a x i => cs a (flat _ n x) i)
  refine ⟨(flat (Integral p) n).symm.trans u,fun a x i => ?_⟩
  exact h a ((flat (Integral p) n).symm x) i

def integralStep {p n : ℕ} (x : ZMod n → Integral p) : ZMod n → Integral p :=
  fun i => x i + x (i+1)

theorem return_limit_smith {p n d : ℕ} {xs : List (Option ℕ)}
    (h : LinearDiagonal.Presentation p xs (fun a (x : Word (p^a) n) => step^[d] x - x)) :
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (integralStep^[d] x - x) i = limitEntry (Integral p) p (xs.get i) * u x i := by
  obtain ⟨s,t,cs,ct,diag⟩ := h
  obtain ⟨u,hu⟩ := lift_change s cs
  obtain ⟨v,hv⟩ := lift_change t ct
  refine ⟨u,v,fun x i => Subtype.ext (funext fun a => ?_)⟩
  change projection p a (v (integralStep^[d] x - x) i) =
    projection p a (limitEntry (Integral p) p (xs.get i) * u x i)
  rw [hv,map_mul,project_limitEntry,hu]
  let F (z : ZMod n → Integral p) := fun j => projection p a (z j)
  have eq : Function.Semiconj F integralStep step := by
    intro z
    funext j
    simp [F,integralStep,step]
  have he : (fun j => projection p a ((integralStep^[d] x - x) j)) = step^[d] (F x) - F x := by
    rw [← eq.iterate_right d x]
    funext j
    exact map_sub _ _ _
  rw [he]
  exact diag a (F x) i

/-- Integral form of Theorem 5.1. The two linear equivalences diagonalize
the actual return map over the inverse limit. The same four rows yield
the fixed counts for all precisions of the labelled system. -/
theorem integral_binary_return {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    let s := n.factorization 2
    let r := d.factorization 2
    let b := n / 2^s
    let t := d / 2^r
    let xs := entries b t s r
    xs.length = n ∧
    (∃ u v : (ZMod n → Integral 2) ≃ₗ[Integral 2] (Fin xs.length → Integral 2),
      ∀ x i, v (integralStep^[d] x - x) i = limitEntry (Integral 2) 2 (xs.get i) * u x i) ∧
    ∀ a, fixedCount (2^a) n d = 2 ^ exponent a b t s r := by
  obtain ⟨len,diagonal,h⟩ := binary_return hn hd
  exact ⟨len,return_limit_smith diagonal,h⟩

end
end BinaryReturn
end Ducci
