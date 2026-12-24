module
public import GridTheorem

@[expose] public section
namespace Ducci.MatrixCases
noncomputable section
open Grid Function

/-! The rational tangent for the ternary return. -/

theorem rational_point {K : Type*} [Field K] (h3 : (3:K) = 0) (x y : K) :
    (x^1 = 1 ∧ y^2 = 1 ∧ value (scalarTime (1 + Polynomial.X)) x y = 0) ↔
    x = 1 ∧ y = -1 := by
  have hh : (1:K) + 1 = -1 := by
    apply add_eq_zero_iff_eq_neg.mp
    convert h3 using 1
    ring
  simp only [pow_one, scalarTime_zero, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X]
  constructor
  · rintro ⟨rfl,_,hy⟩
    exact ⟨rfl,hy.trans hh⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,by simp,hh.symm⟩

theorem rational_slope {K : Type*} [Field K] (h3 : (3:K) = 0) :
    value ((scalarTime (1 + Polynomial.X)).derivative) (1:K) (-1) = 1 ∧
    (1:K) * ((1 + Polynomial.X : Polynomial K).derivative.eval 1) /
      ((1 + Polynomial.X : Polynomial K).eval 1) = -1 ∧
    ¬ independentAt 3 (scalarTime (1 + Polynomial.X)) (1:K) (-1) := by
  have he := ((rational_point h3 1 (-1)).mpr ⟨rfl,rfl⟩).2.2
  have hy := (scalarTime_zero _ _ _).mp he
  have hx : (1:K) * ((1 + Polynomial.X : Polynomial K).derivative.eval 1) /
      ((1 + Polynomial.X : Polynomial K).eval 1) = -1 := by
    rw [← hy]
    simp
  refine ⟨by simp [value,scalarTime], hx, ?_⟩
  rw [scalarTime_slope _ _ _ _ (by simp), hx]
  exact fun h => h hy (by norm_num)

theorem ternary_depth (k : ℕ) :
    value (scalarTime (1 + Polynomial.X)) (1 : ZMod (3^k)) (-1) = 0 ↔ k ≤ 1 := by
  have v : value (scalarTime (1 + Polynomial.X)) (1 : ZMod (3^k)) (-1) = -(3:ZMod (3^k)) := by
    simp only [value,scalarTime,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
      Polynomial.eval_add,Polynomial.eval_one]
    ring
  rw [v,neg_eq_zero,show (3:ZMod (3^k)) = ((3:ℕ):ZMod (3^k)) by simp,
    ZMod.natCast_eq_zero_iff]
  constructor
  · intro d
    have le := Nat.le_of_dvd (by decide : 0 < 3) d
    by_contra! gt
    have big : 3^2 ≤ 3^k := Nat.pow_le_pow_right (by decide) gt
    omega
  · intro le
    simpa using Nat.pow_dvd_pow 3 le

/-- In residue characteristic three the twist a = 2 has contact exactly two. -/
theorem ternary_contact {K : Type*} [Field K] (h3 : (3:K) = 0) :
    (-(1+(1+Polynomial.X)) - (1+Polynomial.X)^2 : Polynomial K) =
      -(Polynomial.X^2) := by
  have e : (3:Polynomial K) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R := K)) h3
  linear_combination -(1+Polynomial.X)*e

/-- At the critical place the twisted evaluation is exactly one. -/
theorem ternary_critical {K : Type*} [Field K] (ξ : K) (hc : ξ^3 = 1) (hne : ξ ≠ 1) :
    -(1 + (1 + (ξ - 1))) / (1 + (ξ - 1))^2 = 1 := by
  have nz : ξ ≠ 0 := by intro h; simp [h] at hc
  have eq : ξ^2 + ξ + 1 = 0 := by
    apply (mul_eq_zero.mp (show (ξ-1)*(ξ^2+ξ+1) = 0 by
      rw [show (ξ-1)*(ξ^2+ξ+1) = ξ^3-1 by ring,hc,sub_self])).resolve_left
    exact sub_ne_zero.mpr hne
  rw [show 1 + (ξ - 1) = ξ by ring,div_eq_iff (pow_ne_zero _ nz)]
  linear_combination -eq

theorem cyclic_identity {R : Type*} [CommRing R] (x : R) (hx : x^3 = 1) :
    (1+x)^6 - 1 = 21*(1+x+x^2) := by
  linear_combination (x^3+6*x^2+15*x+21)*hx

/-- The operator identity, over an arbitrary alphabet modulus. -/
theorem six_steps {m : ℕ} (x : Word m 3) (i : ZMod 3) :
    step^[6] x i - x i = 21 * (x i + x (i+1) + x (i+1+1)) := by
  simp only [show 6 = Nat.succ 5 from rfl, iterate_succ_apply', iterate_zero_apply,
    step, show ∀ i : ZMod 3, i+1+1+1 = i by decide]
  ring

theorem ternary_fixed {a : ℕ} (x : Word (3^a) 3) :
    IsPeriodicPt step 6 x ↔ (3:ZMod (3^a)) * (x 0 + x 1 + x 2) = 0 := by
  have u : IsUnit (7 : ZMod (3^a)) := by
    exact (ZMod.isUnit_iff_coprime 7 (3^a)).mpr ((by decide : Nat.Coprime 7 3).pow_right _)
  have e (i : ZMod 3) : x i + x (i+1) + x (i+1+1) = x 0 + x 1 + x 2 := by
    rcases (show ∀ i : ZMod 3, i=0 ∨ i=1 ∨ i=2 by decide) i with rfl|rfl|rfl
    · rfl
    · change x 1 + x 2 + x 0 = _
      ac_rfl
    · change x 2 + x 0 + x 1 = _
      ac_rfl
  have t (i : ZMod 3) : step^[6] x i = x i ↔ (3:ZMod (3^a)) * (x 0 + x 1 + x 2) = 0 := by
    rw [← sub_eq_zero,six_steps,e,show (21:ZMod (3^a)) = 7*3 by norm_num,mul_assoc]
    exact u.mul_right_eq_zero
  exact ⟨fun h => (t 0).mp (congrFun h 0),fun h => funext fun i => (t i).mpr h⟩

def ternaryEquiv (a : ℕ) : {x : Word (3^a) 3 // IsPeriodicPt step 6 x} ≃
    {z : ZMod (3^a) // (3:ZMod (3^a)) * z = 0} × ZMod (3^a) × ZMod (3^a) where
  toFun x := (⟨_, (ternary_fixed x.val).mp x.property⟩, x.val 0, x.val 1)
  invFun t := ⟨fun i => if i = 0 then t.2.1 else if i = 1 then t.2.2 else
    t.1.val - (t.2.1 + t.2.2), by
    rw [ternary_fixed]
    change (3:ZMod (3^a)) * (t.2.1 + t.2.2 + (t.1.val - (t.2.1 + t.2.2))) = 0
    rw [add_sub_cancel]
    exact t.1.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    rcases (show ∀ i : ZMod 3, i=0 ∨ i=1 ∨ i=2 by decide) i with rfl|rfl|rfl
    · rfl
    · rfl
    · change x.val 0 + x.val 1 + x.val 2 - (x.val 0 + x.val 1) = x.val 2
      ring
  right_inv t := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change t.2.1 + t.2.2 + (t.1.val - (t.2.1 + t.2.2)) = t.1.val
    ring

theorem ternary_profile :
    KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) [some 1,none,none] := by
  refine ⟨rfl,fun a => ?_⟩
  have h := scalar_smith_card 3 a 1 (by decide)
  simp only [pow_one,Nat.cast_ofNat] at h
  change fixedCount (3^a) 3 6 = _
  rw [fixedCount,Nat.card_congr (ternaryEquiv a),Nat.card_prod,Nat.card_prod,h,
    Nat.card_zmod]
  simp [truncMass,pow_add]

theorem ternary_counterexample :
    ¬ KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) [some 1,some 1,some 3] := by
  intro h
  have bad := (ternary_profile.2 2).symm.trans (h.2 2)
  revert bad
  decide

/-! The binary two-by-two symbol. -/

open Polynomial

def symbol (R : Type*) [CommRing R] (h : ℕ) : Matrix (Fin 2) (Fin 2) (Symbol2 R) :=
  !![1 + (1+2^h)*Polynomial.C Polynomial.X - 2^h * Polynomial.X, Polynomial.X;
     (Polynomial.C Polynomial.X)^2, 1 + Polynomial.X^2]

def detPoly (R : Type*) [CommRing R] (h : ℕ) : Symbol2 R :=
  (1 + (1+2^h)*Polynomial.C Polynomial.X - 2^h * Polynomial.X) *
    (1 + Polynomial.X^2) - Polynomial.X * (Polynomial.C Polynomial.X)^2

def base (R : Type*) [CommRing R] : Symbol2 R :=
  (1 + Polynomial.C Polynomial.X) * (1 + Polynomial.X^2) +
    Polynomial.X * (Polynomial.C Polynomial.X)^2

theorem det_symbol (R : Type*) [CommRing R] (h : ℕ) : (symbol R h).det = detPoly R h := by
  rw [Matrix.det_fin_two]
  rfl

theorem map_det {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (h : ℕ) :
    mapSymbol φ (detPoly R h) = detPoly S h := by
  simp [mapSymbol,detPoly]

theorem tower_det (S : Tower 2) (h a : ℕ) :
    detAt S.co Nat.prime_two (levels (symbol (Integral 2) h)) a = detPoly (S.R a) h := by
  rw [detAt,levels,← RingHom.map_det,det_symbol,map_det,map_det]

theorem reduction {R : Type*} [CommRing R] (h2 : (2:R) = 0) {h : ℕ} (hh : 0 < h) :
    detPoly R h = base R := by
  have hz : (2:Symbol2 R) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R := Polynomial R))
      (congrArg (Polynomial.C (R := R)) h2)
  have neg (x : Symbol2 R) : -x = x :=
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,hz,zero_mul])
  simp [detPoly,base,hz,zero_pow hh.ne',sub_eq_add_neg,neg]

theorem fixed_reduction {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    levels (symbol (Integral 2) h) 1 = levels (symbol (Integral 2) k) 1 := by
  have two : (2 : Symbol2 (ZMod (2^1))) = 0 := by
    have e : (2 : ZMod (2^1)) = 0 := by decide
    simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R := Polynomial (ZMod (2^1))))
      (congrArg (Polynomial.C (R := ZMod (2^1))) e)
  ext i j : 1
  rcases (show ∀ i : Fin 2, i=0 ∨ i=1 by decide) i with rfl|rfl <;>
    rcases (show ∀ j : Fin 2, j=0 ∨ j=1 by decide) j with rfl|rfl <;>
    simp [levels,symbol,mapSymbol,two,zero_pow hh.ne',zero_pow hk.ne']

theorem eval_det {R : Type*} [CommRing R] (h : ℕ) (x y : R) :
    value (detPoly R h) x y =
      (1+(1+2^h)*x-2^h*y)*(1+y^2) - y*x^2 := by
  simp [value,detPoly]

theorem at_cube {R : Type*} [CommRing R] (h : ℕ) {x y : R}
    (cx : x^2 + x + 1 = 0) (cy : y^2 + y + 1 = 0) :
    value (detPoly R h) x y = -(2^h) * y * (x-y) := by
  rw [eval_det,show 1+y^2 = -y by linear_combination cy]
  linear_combination -y*cx

theorem cube_eq {R : Type*} [CommRing R] {x : R} (hx : x^3 = 1)
    (ux : IsUnit (x-1)) : x^2 + x + 1 = 0 := by
  apply ux.mul_right_inj.mp
  rw [show (x-1)*(x^2+x+1) = x^3-1 by ring,hx,sub_self,mul_zero]

section Residue
variable {K : Type*} [Field K]

theorem cube_ne {x : K} (hx : x^3 = 1) : x ≠ 0 := by
  intro h
  simp [h] at hx

theorem cube_eq' {x : K} (hx : x^3 = 1) (ne : x ≠ 1) : x^2 + x + 1 = 0 :=
  cube_eq hx (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))

theorem residue_zeros (h2 : (2:K) = 0) {x y : K} (hx : x^3=1) (hy : y^3=1) :
    value (base K) x y = 0 ↔ x ≠ 1 ∧ y ≠ 1 := by
  constructor
  · intro e
    simp only [value,base,eval_add,eval_mul,eval_one,eval_C,eval_pow,eval_X] at e
    constructor
    · intro h
      subst x
      simp [one_add_one_eq_two,h2] at e
      exact cube_ne hy e
    · intro h
      subst y
      simp [one_add_one_eq_two,h2] at e
      exact cube_ne hx e
  · rintro ⟨ux,uy⟩
    rw [← reduction h2 (h := 1) (by decide),at_cube _ (cube_eq' hx ux) (cube_eq' hy uy)]
    simp [h2]

theorem partials (h2 : (2:K) = 0) {x y : K} (cy : y^2 + y + 1 = 0) :
    x * ((base K).eval (Polynomial.C y)).derivative.eval x = x*y ∧
    y * value (base K).derivative x y = x^2*y := by
  have eq : (1:K) + y^2 = y := by
    linear_combination cy - y*h2
  simp only [base,value,sq,eval_add,eval_mul,eval_X,eval_C,eval_one,derivative_add,
    derivative_mul,derivative_C,derivative_X,derivative_one,one_mul,mul_one,
    mul_zero,zero_mul,zero_add,add_zero,← two_mul]
  rw [← sq y,eq]
  simp [h2]
  ring

theorem regular (h2 : (2:K) = 0) {x y : K} (hx : x^3 = 1) (hy : y^3 = 1) :
    independentAt 2 (base K) x y := by
  intro he
  obtain ⟨nx,ny⟩ := (residue_zeros h2 hx hy).mp he
  obtain ⟨dx,dy⟩ := partials (x := x) h2 (cube_eq' hy ny)
  rw [dx,dy]
  refine ⟨mul_ne_zero (pow_ne_zero _ (cube_ne hx)) (cube_ne hy),?_⟩
  intro c hc bad
  have e : c * x = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (cube_ne hx) (cube_ne hy))
    linear_combination bad - (x*y)*h2
  have idem : c = c^2 := hc
  have ex : c * x = (c*x)^2 := by rw [e,one_pow]
  rw [mul_pow,← idem] at ex
  rw [sq x,← mul_assoc,e,one_mul] at ex
  exact nx ex.symm

end Residue

/-- At any positive precision the other three signed evaluations are two
times a unit, uniformly in h. -/
theorem signed_factors {R : Type*} [CommRing R] {n h : ℕ} (nil : (2:R)^n = 0)
    (hh : 2 ≤ h) {x y : R} (ux : IsUnit x) (uy : IsUnit y)
    (cx : x^2+x+1=0) (cy : y^2+y+1=0) :
    (∃ a : R, IsUnit a ∧ value (detPoly R h) x (-y) = 2*a) ∧
    (∃ b : R, IsUnit b ∧ value (detPoly R h) (-x) y = 2*b) ∧
    (∃ c : R, IsUnit c ∧ value (detPoly R h) (-x) (-y) = 2*c) := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le hh
  subst h
  have lift {u : R} (hu : IsUnit u) (t : R) : IsUnit (u+2*t) := by
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    apply isUnit_of_mul_isUnit_left (y := v)
    rw [add_mul,hv,mul_assoc]
    exact (show IsNilpotent (2*(t*v)) from ⟨n,by rw [mul_pow,nil,zero_mul]⟩).isUnit_one_add
  have e : 1+y^2 = -y := by linear_combination cy
  refine ⟨⟨y*(x^2+2*(-2^k*(x+y))),uy.mul (lift (ux.pow _) _),?_⟩,
    ⟨y*(x+2*(2^k*(x+y))),uy.mul (lift ux _),?_⟩,
    ⟨y*(-1+2*(2^k*(x-y))),uy.mul (lift isUnit_one.neg _),?_⟩⟩
  · rw [eval_det,neg_sq,e,pow_add]
    linear_combination -y*cx
  · rw [eval_det,e,pow_add]
    linear_combination -y*cx
  · rw [eval_det,neg_sq,e,pow_add]
    linear_combination y*cx

/-- Subtracting the unaltered determinant preserves the odd factor. -/
theorem signed_changes {R : Type*} [CommRing R] {n h : ℕ} (nil : (2:R)^n = 0)
    (hh : 2 ≤ h) {x y : R} (ux : IsUnit x) (uy : IsUnit y)
    (cx : x^2+x+1=0) (cy : y^2+y+1=0) :
    let D := value (detPoly R h)
    (∃ a : R, IsUnit a ∧ D x (-y) - D x y = 2*a) ∧
    (∃ b : R, IsUnit b ∧ D (-x) y - D x y = 2*b) ∧
    (∃ c : R, IsUnit c ∧ D (-x) (-y) - D x y = 2*c) := by
  have diff {z : R} (e : ∃ a : R, IsUnit a ∧ z = 2*a) :
      ∃ a : R, IsUnit a ∧ z - value (detPoly R h) x y = 2*a := by
    obtain ⟨a,ua,rfl⟩ := e
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le hh
    subst h
    let t := 2^k*y*(x-y)
    refine ⟨a+2*t,?_,?_⟩
    · obtain ⟨v,hv⟩ := ua.exists_right_inv
      apply isUnit_of_mul_isUnit_left (y := v)
      rw [add_mul,hv,mul_assoc]
      exact (show IsNilpotent (2*(t*v)) from ⟨n,by rw [mul_pow,nil,zero_mul]⟩).isUnit_one_add
    · rw [at_cube _ cx cy,pow_add]
      dsimp [t]
      ring
  obtain ⟨a,b,c⟩ := signed_factors nil hh ux uy cx cy
  exact ⟨diff a,diff b,diff c⟩

theorem exact_power (S : Tower 2) (n h : ℕ) :
    (2 : S.R (n+1))^h = 0 ↔ n+1 ≤ h := by
  induction h generalizing n with
  | zero =>
    have _ := (tower_level (S.co.drop Nat.prime_two.pos) Nat.prime_two S.hf S.unit n).2
    simp
  | succ h ih =>
    rw [pow_succ']
    have step := (S.co.drop Nat.prime_two.pos n).2.1 ((2:S.R (n+1))^h)
    simp only [Nat.cast_ofNat,map_pow,map_ofNat] at step
    rw [step]
    cases n with
    | zero =>
      have hz := (S.co.drop Nat.prime_two.pos 0).nil
      have one : (1:S.R 0) = 0 := by simpa using hz
      have : (2:S.R 0)^h = 0 := by rw [← mul_one ((2:S.R 0)^h),one,mul_zero]
      simp [this]
    | succ n => rw [ih]; omega

theorem resolved_depth (S : Tower 2) {h : ℕ} (hh : 2 ≤ h) (s r : ℕ)
    (x y : ∀ i, S.R i)
    (cx : ∀ i, S.π i (x (i+1)) = x i) (cy : ∀ i, S.π i (y (i+1)) = y i)
    (hx : ∀ i, x i ^ 3 = 1) (hy : ∀ i, y i ^ 3 = 1)
    (nx : x 1 ≠ 1) (ny : y 1 ≠ 1) (d : Option ℕ)
    (test : ∀ a : ℕ, signedValueZero 2 s r (detPoly (S.R (a+1)) h)
      (x (a+1)) (y (a+1)) ↔ a+1 ≤ d.getD (a+1)) :
    (d = none ↔ x 1 = y 1) ∧ (d = none ∨ d = some h) := by
  let _ := S.field.toField
  have ux (i : ℕ) := tower_unit_at_one (S.co.drop Nat.prime_two.pos) Nat.prime_two.pos S.unit
    (fun k => x k - 1) (fun k => by rw [map_sub,cx,map_one]) (sub_ne_zero.mpr nx) i
  have uy (i : ℕ) := tower_unit_at_one (S.co.drop Nat.prime_two.pos) Nat.prime_two.pos S.unit
    (fun k => y k - 1) (fun k => by rw [map_sub,cy,map_one]) (sub_ne_zero.mpr ny) i
  have valueAt (i : ℕ) := at_cube h (cube_eq (hx (i+1)) (ux i)) (cube_eq (hy (i+1)) (uy i))
  by_cases eq : x 1 = y 1
  · have all := S.root_unique Nat.prime_two (b:=3) (by decide) x y cx cy hx hy eq
    have deep (i : ℕ) := (test i).mp (Or.inl (by rw [valueAt,all,sub_self,mul_zero]))
    cases d with
    | none => simp [eq]
    | some k => exact False.elim (Nat.not_succ_le_self k (deep k))
  have unit := tower_unit_at_one (S.co.drop Nat.prime_two.pos) Nat.prime_two.pos S.unit
    (fun k => x k - y k) (fun k => by rw [map_sub,cx,cy]) (sub_ne_zero.mpr eq)
  have XU := tower_unit_at_one (S.co.drop Nat.prime_two.pos) Nat.prime_two.pos S.unit x cx
    (cube_ne (hx 1))
  have YU := tower_unit_at_one (S.co.drop Nat.prime_two.pos) Nat.prime_two.pos S.unit y cy
    (cube_ne (hy 1))
  have vanish (i : ℕ) : value (detPoly (S.R (i+1)) h) (x (i+1)) (y (i+1)) = 0 ↔ i+1 ≤ h := by
    rw [valueAt,(unit i).mul_left_eq_zero,(YU i).mul_left_eq_zero,neg_eq_zero,exact_power]
  have lo := (test (h-1)).mp (Or.inl ((vanish _).mpr (by omega)))
  have hi : ¬ h+1 ≤ d.getD (h+1) := by
    intro e
    have nil : (2:S.R (h+1))^(h+1) = 0 := (exact_power S h (h+1)).mpr le_rfl
    obtain ⟨⟨a,ua,ha⟩,⟨b,ub,hb⟩,⟨c,uc,hc⟩⟩ := signed_factors nil hh (XU h) (YU h)
      (cube_eq (hx _) (ux _)) (cube_eq (hy _) (uy _))
    have nz : (2:S.R (h+1)) ≠ 0 := by
      simpa using (mt (exact_power S h 1).mp (by omega))
    rcases (test h).mpr e with z|⟨_,_,z⟩|⟨_,_,z⟩|⟨_,_,_,z⟩
    · exact Nat.not_succ_le_self _ ((vanish _).mp z)
    · exact nz (ua.mul_left_eq_zero.mp (ha.symm.trans z))
    · exact nz (ub.mul_left_eq_zero.mp (hb.symm.trans z))
    · exact nz (uc.mul_left_eq_zero.mp (hc.symm.trans z))
  cases d <;> simp [eq] at hi lo ⊢
  omega

section Count
variable {K : Type*} [Field K] (z w : Roots K 3)

theorem injective_roots : Injective z.val := by
  intro i j eq
  by_contra ne
  exact (z.separated i j ne).ne_zero (sub_eq_zero.mpr eq)

def nontrivialRoots (z : Roots K 3) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter (fun i => z.val i ≠ 1)

theorem mem_nontrivialRoots (i : Fin 3) : i ∈ nontrivialRoots z ↔ z.val i ≠ 1 := by
  classical
  simp [nontrivialRoots]

theorem nontrivial_card : (nontrivialRoots z).card = 2 := by
  obtain ⟨i,hi⟩ := z.exhaustive (x:=1) (one_pow 3)
  have eq : nontrivialRoots z = Finset.univ.erase i := by
    ext j
    simp [mem_nontrivialRoots,← hi,(injective_roots z).eq_iff]
  rw [eq,Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

theorem grid_description (h2 : (2:K) = 0) :
    zeroGrid (base K) z w = (nontrivialRoots z) ×ˢ (nontrivialRoots w) := by
  ext u
  rw [mem_zeroGrid,residue_zeros h2 (z.pow_eq_one _) (w.pow_eq_one _),
    Finset.mem_product,mem_nontrivialRoots,mem_nontrivialRoots]

theorem grid_card (h2 : (2:K) = 0) : (zeroGrid (base K) z w).card = 4 := by
  rw [grid_description z w h2,Finset.card_product,nontrivial_card,nontrivial_card]

theorem diagonal_card (h2 : (2:K) = 0) (depth : Charts 3 3 → Option ℕ)
    (hd : ∀ u ∈ zeroGrid (base K) z w, depth u = none ↔ z.val u.1 = w.val u.2) :
    ((zeroGrid (base K) z w).filter (fun u => depth u = none)).card = 2 := by
  rw [← nontrivial_card z]
  apply Finset.card_bij (fun u _ => u.1)
  · intro u hu
    exact (Finset.mem_product.mp ((grid_description z w h2) ▸ (Finset.mem_filter.mp hu).1)).1
  · intro u hu v hv eq
    obtain ⟨u0,u1⟩ := Finset.mem_filter.mp hu
    obtain ⟨v0,v1⟩ := Finset.mem_filter.mp hv
    apply Prod.ext eq
    apply injective_roots w
    rw [← (hd _ u0).mp u1,← (hd _ v0).mp v1,eq]
  · intro i hi
    obtain ⟨j,hj⟩ := w.exhaustive (z.pow_eq_one i)
    have mem : (i,j) ∈ zeroGrid (base K) z w := by
      rw [grid_description z w h2,Finset.mem_product]
      refine ⟨hi,?_⟩
      change j ∈ nontrivialRoots w
      rw [mem_nontrivialRoots,hj]
      exact (mem_nontrivialRoots z i).mp hi
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨mem,(hd _ mem).mpr hj.symm⟩,rfl⟩

end Count

/-- All orders, including s=0 or r=0. -/
def table (s r h : ℕ) : List (Option ℕ) :=
  List.replicate (2*(3*2^s)*(3*2^r) - 4*2^min s r) (some 0) ++
  middleRow 2 s r 4 (min s r) ++
  [some (s+r+h),some (s+r+h),none,none]

theorem table_mass (s r h a : ℕ) (Z : Finset (Charts 3 3)) (d : Charts 3 3 → Option ℕ)
    (hz : Z.card = 4) (hn : (Z.filter fun u => d u = none).card = 2)
    (hd : ∀ u ∈ Z, d u = none ∨ d u = some h) :
    truncMass a (entries 2 s r 2 Z d) = truncMass a (table s r h) := by
  have nn : (Z.filter fun u => ¬ d u = none).card = 2 := by
    have hs := Finset.card_filter_add_card_filter_not (s := Z) (fun u => d u = none)
    omega
  let f (u : Charts 3 3) := min a (((d u).map (fun c => c+(s+r))).getD a)
  have L : (Z.toList.map f).sum = ∑ u ∈ Z, f u := by
    rw [← List.sum_toFinset f Z.nodup_toList,Finset.toList_toFinset]
  have eq (u : Charts 3 3) (hu : u ∈ Z) :
      f u = if d u = none then a else min a (s+r+h) := by
    rcases hd u hu with he|he <;> simp [he,f,Nat.add_comm h]
  rw [Finset.sum_congr rfl eq,Finset.sum_ite,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,hn,nn] at L
  unfold f at L
  simp only [entries,table,truncMass,List.map_append,List.sum_append,hz,
    List.map_map,Function.comp_def,L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Option.getD_some,Option.getD_none,min_self]
  omega

theorem table_length (s r h : ℕ) (Z : Finset (Charts 3 3)) (d : Charts 3 3 → Option ℕ)
    (hz : Z.card = 4) :
    (table s r h).length = (entries 2 s r 2 Z d).length := by
  simp [table,entries,hz]

theorem binary_profile (s r h : ℕ) (hh : 2 ≤ h) :
    KernelProfile 2 1 (2*(3*2^s)*(3*2^r))
      (fun a => globalCount (3*2^s) (3*2^r) (levels (symbol (Integral 2) h) a))
      (table s r h) := by
  obtain ⟨S,z,w,_,_,grid⟩ := integral_smith Nat.prime_two
    (by decide : Nat.Coprime 3 2) (by decide : Nat.Coprime 3 2)
  let _ := S.field.toField
  have h2 : (2:S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_two
  have res : detAt S.co Nat.prime_two (levels (symbol (Integral 2) h)) 1 = base (S.R 1) := by
    rw [tower_det,reduction h2 (by omega : 0 < h)]
  have reg : S.logarithmicTest Nat.prime_two 3 3
      (detAt S.co Nat.prime_two (levels (symbol (Integral 2) h)) 1) := by
    rw [res]
    intro x y hx hy e
    exact (S.slope_iff Nat.prime_two _ _).mpr (regular h2 hx hy e)
  obtain ⟨Z,W,hZ,hW,cZ,cW,H⟩ := grid _ reg
  subst z w
  obtain ⟨d,test,prof,_⟩ := H s r
  simp only [res,Fintype.card_fin] at prof test
  let U := zeroGrid (base (S.R 1)) (Z 1) (W 1)
  have hU : U.card = 4 := grid_card _ _ h2
  have hd (u : Charts 3 3) (hu : u ∈ U) :
      (d u = none ↔ (Z 1).val u.1 = (W 1).val u.2) ∧ (d u = none ∨ d u = some h) := by
    have e := (mem_zeroGrid _ _ _ _).mp hu
    obtain ⟨nx,ny⟩ := (residue_zeros h2 ((Z 1).pow_eq_one u.1) ((W 1).pow_eq_one u.2)).mp e
    refine resolved_depth S hh s r (fun a => (Z a).val u.1) (fun a => (W a).val u.2)
      (fun a => cZ a _) (fun a => cW a _) (fun a => (Z a).pow_eq_one _)
      (fun a => (W a).pow_eq_one _) nx ny (d u) (fun a => ?_)
    simpa only [tower_det] using test u hu a
  have hn := diagonal_card (Z 1) (W 1) h2 d (fun u hu => (hd u hu).1)
  refine ⟨(table_length s r h U d hU).trans prof.1,fun a => ?_⟩
  rw [← table_mass s r h a U d hU hn (fun u hu => (hd u hu).2)]
  exact prof.2 a

/-- Integral Smith bases for the symbol over the entire parameter range. -/
theorem binary_smith (s r h : ℕ) (hh : 2 ≤ h) :
    ∃ u v : (Fin 2 → Array2 (Integral 2) (3*2^s) (3*2^r)) ≃ₗ[Integral 2]
        (Fin (table s r h).length → Integral 2),
      ∀ x i, v (matrixAct (symbol (Integral 2) h) x) i =
        limitEntry (Integral 2) 2 ((table s r h).get i) * u x i := by
  apply matrixAct_limit_smith (projection 2) (fun a x => x.2 a)
    (fun _ _ h => Subtype.ext (funext h))
    (fun x hx => ⟨⟨x,hx⟩,fun _ => rfl⟩) Nat.prime_two
  simpa only [levels,Fintype.card_fin] using binary_profile s r h hh

theorem order_72 (h : ℕ) (hh : 2 ≤ h) :
    KernelProfile 2 1 72
      (fun a => globalCount 6 6 (levels (symbol (Integral 2) h) a))
      (List.replicate 64 (some 0) ++ List.replicate 4 (some 1) ++
        [some (h+2),some (h+2),none,none]) := by
  rw [Nat.add_comm h 2]
  exact binary_profile 1 1 h hh

/-- The same reduction gives a pair of unbounded finite exponents and
exactly two zero entries, already at order 72. -/
theorem unbounded (bound : ℕ) :
    ∃ h : ℕ, 2 ≤ h ∧ bound < h+2 ∧
      levels (symbol (Integral 2) h) 1 = levels (symbol (Integral 2) 2) 1 ∧
      KernelProfile 2 1 72
        (fun a => globalCount 6 6 (levels (symbol (Integral 2) h) a))
        (List.replicate 64 (some 0) ++ List.replicate 4 (some 1) ++
          [some (h+2),some (h+2),none,none]) := by
  refine ⟨bound+2,by omega,by omega,fixed_reduction (by omega) (by decide),
    order_72 _ (by omega)⟩

theorem ternary_prediction :
    localEntries 3 1 1 (some 1) = [some 1,some 1,some 3] ∧
    ¬ KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) (localEntries 3 1 1 (some 1)) :=
  ⟨by decide,ternary_counterexample⟩

theorem ternary_grid :
    KernelProfile 3 1 18
      (fun a => globalCount 3 6 (timeSymbol (ducciP (ZMod (3^a)))))
      (List.replicate 15 (some 0) ++ [some 1,none,none]) := by
  refine ⟨by decide, fun a => ?_⟩
  simpa only [ducci_fixed_count,truncMass,List.map_append,List.sum_append,
    List.map_replicate,List.sum_replicate,Option.getD_some,Nat.min_zero,smul_eq_mul,
    mul_zero,zero_add] using ternary_profile.2 a

theorem ternary_return :
    KernelProfile 3 1 3 (fun a => returnCount 3 6 (ducciP (ZMod (3^a))))
      [some 1,none,none] := by
  have H := return_profile (n:=3) (d:=6) Nat.prime_three
    (fun a => ducciP (ZMod (3^a))) (xs:=List.replicate 15 (some 0) ++ [some 1,none,none])
    (by simpa only [Fintype.card_fin] using ternary_grid)
  simpa only [Fintype.card_fin,one_mul,show returnEntries 3
    (List.replicate 15 (some 0) ++ [some 1,none,none]) = [some 1,none,none] by decide] using H.1

/-- Compatible linear Smith bases on the three labelled sites. -/
theorem ternary_smith :
    LinearDiagonal.Presentation 3 [some 1,none,none]
      (fun a (x : Word (3^a) 3) => step^[6] x - x) := by
  let T (a : ℕ) : Word (3^a) 3 →+ Word (3^a) 3 :=
    { toFun x := step^[6] x - x
      map_zero' := by
        have h : step (0 : Word (3^a) 3) = 0 := (fixed_iff_zero _).mpr rfl
        exact sub_eq_zero.mpr (Function.IsFixedPt.isPeriodicPt h 6)
      map_add' x y := by rw [iter_add]; exact add_sub_add_comm _ _ _ _ }
  have comp (a : ℕ) (x : Word (3^(a+1)) 3) (i : ZMod 3) :
      primeDrop 3 a (T (a+1) x i) = T a (fun j => primeDrop 3 a (x j)) i := by
    change primeDrop 3 a (step^[6] x i - x i) =
      step^[6] (fun j => primeDrop 3 a (x j)) i - primeDrop 3 a (x i)
    rw [six_steps,six_steps,map_mul,map_ofNat,map_add,map_add]
  obtain ⟨es,len,diag⟩ := additive_linear_smith_tower Nat.prime_three T comp
  have prof : KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) es := by
    refine ⟨len.trans (ZMod.card 3),fun a => ?_⟩
    have eq : Nat.card {x // T a x = 0} = fixedCount (3^a) 3 6 :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => sub_eq_zero)
    rw [one_mul]
    exact eq.symm.trans (smith_kernel_card (by decide : 0 < 3) (diag.level a).forget)
  exact diag.reorder (prof.unique (by decide) (by decide) ternary_profile)

end
end Ducci.MatrixCases
