module

public import Critical
public import GridTower
public import ReturnGrid

@[expose] public section

namespace Ducci.Grid

noncomputable section
open PowerSeries

namespace OddContact

variable {R : Type*} [CommRing R] {p : ℕ}

/-- Solve y T = 1 + x(1+X), with v the inverse of y. -/
def branch (x v : R) : PowerSeries R :=
  PowerSeries.C ((1+x)*v) + PowerSeries.C (x*v)*X

def contact (U : PowerSeries R) (k : ℕ) : PowerSeries R :=
  U * invOfUnit ((1+X)^k) 1 - 1

theorem contact_eq (U : PowerSeries R) (k : ℕ) :
    (1+X)^k * (1 + contact U k) = U := by
  unfold contact
  rw [add_sub_cancel, mul_left_comm, mul_invOfUnit _ _ (by simp), mul_one]

theorem contact_diff (U : PowerSeries R) (k : ℕ) :
    (1+X)^k * contact U k = U - (1+X)^k := by
  rw [eq_sub_iff_add_eq, add_comm]
  simpa only [mul_add, mul_one] using contact_eq U k

theorem contact_origin (U : PowerSeries R) (k : ℕ) :
    constantCoeff (contact U k) = constantCoeff U - 1 := by
  simpa using congrArg constantCoeff (contact_diff U k)

theorem contact_map {T : Type*} [CommRing T] (π : R →+* T) (U : PowerSeries R) (k : ℕ) :
    PowerSeries.map π (contact U k) = contact (PowerSeries.map π U) k := by
  have u : IsUnit (1+X : PowerSeries T) := isUnit_iff_constantCoeff.mpr (by simp)
  apply (u.pow k).mul_right_inj.mp
  have h := congrArg (PowerSeries.map π) (contact_diff U k)
  rw [map_mul, map_sub, map_pow, map_add, map_one, map_X] at h
  rw [h, contact_diff]

theorem branch_origin (x v : R) : constantCoeff (branch x v) = (1+x)*v := by
  simp [branch]

theorem coefficient_one (k : ℕ) :
    coeff 1 ((1+X : PowerSeries R)^k) = (k : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one, map_add, ih, coeff_succ_mul_X 0,
      coeff_zero_eq_constantCoeff_apply]
    simp

theorem coefficient_two (k : ℕ) :
    2 * coeff 2 ((1+X : PowerSeries R)^k) = (k : R) * (k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one, map_add, coeff_succ_mul_X 1,
      coefficient_one, mul_add, ih, Nat.cast_succ]
    ring

/-- A nonzero slope different from one gives exact quadratic contact
after removing the matching integral power of 1+X. -/
theorem quadratic [IsDomain R] (x v : R) (k : ℕ)
    (h0 : (1+x)*v = 1) (h1 : (k:R) = x*v) (nz : x*v ≠ 0) (ne : x*v ≠ 1) :
    coeff 2 (contact (branch x v) k) ≠ 0 ∧
    ∀ i < 2, coeff i (contact (branch x v) k) = 0 := by
  let h := contact (branch x v) k
  have unit : IsUnit ((1+X : PowerSeries R)^k) :=
    (isUnit_iff_constantCoeff.mpr (by simp : IsUnit (constantCoeff (1+X : PowerSeries R)))).pow k
  have div (i : ℕ) : X^i ∣ h ↔ X^i ∣ branch x v - (1+X)^k := by
    rw [← contact_diff, unit.dvd_mul_left]
  have low : X^2 ∣ h := by
    rw [div, X_pow_dvd_iff]
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [coeff_zero_eq_constantCoeff_apply, map_sub, branch_origin, h0]
      simp
    · rw [map_sub, coefficient_one, h1, branch, map_add, coeff_succ_mul_X 0]
      simp
  have small := X_pow_dvd_iff.mp low
  refine ⟨?_, small⟩
  intro zero
  have big : X^3 ∣ h := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases eq : i = 2
    · subst i; exact zero
    exact small i (by omega)
  have bad := X_pow_dvd_iff.mp ((div 3).mp big) 2 (by decide)
  rw [map_sub, sub_eq_zero, branch, map_add, coeff_succ_mul_X 1] at bad
  have non := mul_ne_zero nz (sub_ne_zero.mpr ne)
  apply non
  rw [← h1, ← coefficient_two, ← bad]
  simp


/-- In the exceptional ternary block U = -2-X. The maximizing digit 2
makes U-(1+X)^2 the negative of the shifted third cyclotomic polynomial.
Consequently the twisted relation divides the first cycle relation. -/
theorem ternary_divisor :
    contact (branch (1 : R) (-1)) 2 ∣ iterLift 3 X 1 := by
  refine ⟨(1+X)^2 * (-X), ?_⟩
  rw [← mul_assoc, mul_comm (contact _ _), contact_diff]
  simp only [branch, map_mul, map_add, map_neg, map_one, iterLift, pow_one]
  ring

theorem depth_eq {c d : Option ℕ} (h : ∀ a : ℕ, a+1 ≤ c.getD (a+1) ↔ a+1 ≤ d.getD (a+1)) :
    c = d := by
  have l := h (c.getD 0)
  have r := h (d.getD 0)
  cases c <;> cases d <;> simp only [Option.getD_some, Option.getD_none, Option.some.injEq]
    at l r ⊢ <;> omega

/-- Infinite cyclotomic depth gives the explicit base list
[1, infinity, infinity] and all subsequent layers. -/
theorem ternary_profile {S : Tower 3} (hp : Nat.Prime 3)
    (h : ∀ a, PowerSeries (S.R a))
    (coh : ∀ a, PowerSeries.map (S.π a) (h (a+1)) = h a)
    (top : coeff 2 (h 1) ≠ 0) (small : ∀ i < 2, coeff i (h 1) = 0)
    (div : ∀ a, h a ∣ iterLift 3 X 1)
    (s j : ℕ) (le : s+1 ≤ j) :
    KernelProfile 3 S.f (3^(s+1))
      (fun i => blockCount (iterLift 3 X (s+1)) (((1+X)^2*(1+h i))^(3^j)-1))
      (shiftEntries (j-(s+1)) (contactIterations 3 1 2 1 [some 1,none,none] s)) := by
  have drops := S.co.drop hp.pos
  have oh := contact_residue_order drops hp S.hf S.unit coh top small
  have seed : KernelProfile 3 S.f 2
      (fun i => blockCount (h i) (iterLift 3 X (0+1))) [none,none] := by
    refine ⟨rfl, fun a => ?_⟩
    dsimp only
    rw [block_vanish (drops a).nil _ _ (oh a) (div a), (drops a).2.2.2.2]
    simp only [truncMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Option.getD_none, min_self, add_zero, ← pow_mul]
    congr 1
    ring
  have high := high_contact_tower (ρ := 0) drops hp (by decide) (by decide : (3-1)*3^0 ≤ 2)
    (by decide) oh coh seed s
  rw [show 0+1+s = s+1 by omega] at high
  exact contact_endpoint (ρ := 0) drops hp (by decide) (Nat.zero_le _) le 2
    (fun a i hi => (oh a).2 i (by omega)) coh high

end OddContact


namespace Tower

open OddContact

variable {p : ℕ} (S : Tower p) (hp : p.Prime)

include hp

theorem ternary_roots {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ t = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1) (three : p = 3) :
    ∀ a, x a = 1 ∧ y a = -1 := by
  subst p
  let _ := S.field.toField
  have nx := (IsUnit.of_pow_eq_one (hx 1) (NeZero.ne b)).ne_zero
  have ny := (IsUnit.of_pow_eq_one (hy 1) (NeZero.ne t)).ne_zero
  have eq : x 1 * (x 1 - 1) * y 1 = 0 := by
    rw [res]
    calc
      _ = x 1^3 - x 1 := by ring
      _ = 0 := sub_eq_zero.mpr fixed.symm
  have e := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right ny)).resolve_left nx)
  have h3 : (3 : S.R 1) = 0 := by simpa using S.residue_p_zero hp
  have ee : y 1 = -1 := by
    rw [res, e, eq_neg_iff_add_eq_zero]
    convert h3 using 1
    ring
  have even : Even t := by
    have ne : (-1:S.R 1) ≠ 1 := by
      intro h
      have z : (1:S.R 1) = 0 := by
        calc
          (1 : S.R 1) = 3 + (-1 - 1) := by ring
          _ = 0 := by rw [h3, h]; ring
      exact one_ne_zero z
    exact (neg_one_pow_eq_one_iff_even ne).mp (ee ▸ hy 1)
  have ex : x = fun a => (1:S.R a) := S.root_unique hp hb x _ cx (fun _ => map_one _)
    hx (fun _ => one_pow _) e
  have ey : y = fun a => (-1:S.R a) := S.root_unique hp ht y _ cy
    (fun _ => by rw [map_neg, map_one]) hy (fun _ => even.neg_one_pow) ee
  intro a
  exact ⟨congrFun ex a, congrFun ey a⟩

theorem affine_digit
    (x y v : S.R 1) (nx : IsUnit x) (inv : y*v = 1)
    (fixed : x = x^p) (res : y = 1+x) :
    ∃ k : ℕ, (k:S.R 1) = x*v ∧ x*v ≠ 0 ∧ x*v ≠ 1 := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := S.field.toField
  have ny := IsUnit.of_mul_eq_one v inv
  have nv := IsUnit.of_mul_eq_one y ((mul_comm _ _).trans inv)
  have fy : y^p = y := by rw [res,prime_sum_power hp (S.residue_p_zero hp),one_pow,← fixed]
  have fv : v^p = v := by
    apply ny.mul_right_inj.mp
    calc y * v ^ p = (y*v)^p := by rw [mul_pow, fy]
         _ = y*v := by rw [inv, one_pow]
  have fg : x*v = (x*v)^p := by rw [mul_pow, ← fixed, fv]
  obtain ⟨u, hu⟩ := (S.frobenius_fixed hp _).mp fg
  refine ⟨u.val, ?_, (nx.mul nv).ne_zero, ?_⟩
  · rw [← hu, ← map_natCast (S.residueScalar hp), ZMod.natCast_zmod_val]
  · intro bad
    have h := nv.mul_left_inj.mp (inv.trans bad.symm)
    rw [res] at h
    exact one_ne_zero (add_right_cancel (h.trans (zero_add x).symm))

theorem contact_seed (h : ∀ a, PowerSeries (S.R a))
    (coh : ∀ i, PowerSeries.map (S.π i) (h (i+1)) = h i)
    (c : Option ℕ) (hd : ∀ a : ℕ, constantCoeff (h (a+1)) = 0 ↔ a+1 ≤ c.getD (a+1)) :
    KernelProfile p S.f (p^0) (fun i => blockCount (iterLift p X 0) (h i)) [c] := by
  have drops := S.co.drop hp.pos
  have x := contact_rank_one drops hp S.unit coh
  have z : scalarDepth (fun i => constantCoeff (h i)) = c := by
    apply depth_eq
    intro a
    exact (scalarDepth_spec (contact_constant_compat coh)
      (precision_zero_eq (drops 0) _) (a+1)).symm.trans (hd a)
  rw [z] at x
  exact x


theorem branch_profile (odd : p ≠ 2) (x y v : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cv : ∀ a, S.π a (v (a+1)) = v a)
    (nx : IsUnit (x 1)) (inv : ∀ a, y a * v a = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (three : p = 3 → ∀ a, x a = 1 ∧ y a = -1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s j : ℕ) (le : s ≤ j) :
    KernelProfile p S.f (p^s)
      (fun i => blockCount (iterLift p X s) ((branch (x i) (v i))^(p^j)-1))
      (shiftEntries (j-s) (if p = 3 ∧ 0 < s then
        contactIterations p 1 2 1 [some 1,none,none] (s-1)
        else contactIterations p 1 2 0 [c] s)) := by
  let _ := S.field.toField
  have tri (p3 : p = 3) (i : ℕ) : x i = 1 ∧ v i = -1 := by
    obtain ⟨ex, ey⟩ := three p3 i
    have eq := inv i
    rw [ey, neg_mul, one_mul] at eq
    exact ⟨ex, by rw [← eq, neg_neg]⟩
  obtain ⟨k0, hk, nz, ne⟩ := S.affine_digit hp _ _ _ nx (inv 1) fixed res
  let k := if p = 3 then 2 else k0
  have digit : (k : S.R 1) = x 1 * v 1 := by
    unfold k
    split
    · next p3 =>
      have h3 : ((3 : ℕ) : S.R 1) = 0 :=
        (congrArg (fun n : ℕ => (n:S.R 1)) p3.symm).trans (S.residue_p_zero hp)
      rw [(tri p3 1).1, (tri p3 1).2, one_mul, eq_neg_iff_add_eq_zero,
        ← Nat.cast_succ]
      exact h3
    · exact hk
  let U := fun i => branch (x i) (v i)
  let h := fun i => contact (U i) k
  have coh (a : ℕ) : PowerSeries.map (S.π a) (h (a+1)) = h a := by
    simp only [h, U, contact_map, branch, map_add, map_mul, map_C, map_X, cx, cv, map_one]
  have h0 : (1+x 1)*v 1 = 1 := by rw [← res, inv]
  obtain ⟨top, small⟩ := quadratic (x 1) (v 1) k h0 digit nz ne
  have hd' (a : ℕ) : constantCoeff (h (a+1)) = 0 ↔ a+1 ≤ c.getD (a+1) := by
    rw [← hd, show h (a+1) = contact (U (a+1)) k from rfl,
      contact_origin, sub_eq_zero, branch_origin]
    have un := IsUnit.of_mul_eq_one (y (a+1)) ((mul_comm _ _).trans (inv (a+1)))
    exact (show (1+x (a+1))*v (a+1) = 1 ↔ (1+x (a+1))*v (a+1) = y (a+1)*v (a+1)
      by rw [inv]).trans (un.mul_left_inj.trans eq_comm)
  have seed := S.contact_seed hp h coh c hd'
  have drops := S.co.drop hp.pos
  have close (i : ℕ) : (1+X)^k * (1+h i) = branch (x i) (v i) := contact_eq _ _
  by_cases split : p = 3 ∧ 0 < s
  · rw [ite_eq_left split]
    obtain ⟨p3, hs⟩ := split
    subst p
    have k2 : k = 2 := by simp [k]
    have div (a : ℕ) : h a ∣ iterLift 3 X 1 := by
      unfold h U
      rw [k2, (tri rfl a).1, (tri rfl a).2]
      exact ternary_divisor
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    have out := ternary_profile (S := S) hp h coh top small div n j le
    simp only [← k2, close] at out
    simpa only [Nat.succ_sub_one, k2] using out
  rw [ite_eq_right split]
  by_cases sz : s = 0
  · subst s
    have hg (a : ℕ) : OrderAtLeast p (p^0) (h a) := by
      have oh := contact_residue_order (h := h) drops hp S.hf S.unit coh top small a
      exact fun i hi => oh.2 _ (lt_of_lt_of_le hi (by simp))
    have out := contact_endpoint (s := 0) (ρ := 0) drops hp odd le_rfl le k hg coh
      (xs := [c]) (by simpa only [Nat.sub_zero, iterLift_zero] using seed)
    simpa only [close, Nat.add_zero, contactIterations] using out
  have large : 2 < (p-1)*p^0 := by
    have := hp.two_le
    rw [pow_zero, Nat.mul_one]
    omega
  have out := ordinary_endpoint (h := h) (ρ := 0) drops hp S.hf S.unit odd (by simp) large
    coh top small (by simp) seed s k (by simpa using le : 0+s ≤ j)
  simpa only [Nat.zero_add, Nat.add_zero, pow_zero, close] using out


end Tower

namespace OddContact

variable {R : Type*} [CommRing R] {p a : ℕ}

theorem normalized (x y : R) :
    ((normalize x y).mapMatrix (timeSymbol (ducciP R))).det =
      Polynomial.C (PowerSeries.C y) * Polynomial.X -
        Polynomial.C (1+PowerSeries.C x * (1+X)) := by
  rw [← RingHom.map_det, scalarTime_det, normalize_comp]
  simp [scalarTime, ducciP, theta_X]

theorem branch_root (x y v : R) (inv : y*v = 1) :
    ((normalize x y).mapMatrix (timeSymbol (ducciP R))).det.IsRoot (branch x v) := by
  rw [normalized, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, sub_eq_zero]
  have eq : PowerSeries.C y * PowerSeries.C v = 1 := by rw [← map_mul, inv, map_one]
  unfold branch
  rw [map_mul, map_mul, map_add, map_one]
  calc
    _ = (PowerSeries.C y * PowerSeries.C v) * (1 + PowerSeries.C x * (1+X)) := by ring
    _ = _ := by rw [eq, one_mul]

theorem branch_simple (x y : R) (hy : IsUnit y) :
    IsUnit (constantCoeff
      (((normalize x y).mapMatrix (timeSymbol (ducciP R))).det.derivative.eval 1)) := by
  rw [normalized]
  simpa using hy

end OddContact

namespace Tower

open OddContact

variable {p : ℕ} (S : Tower p) (hp : p.Prime)
include hp

theorem odd_contact_le (odd : p ≠ 2)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (nx : IsUnit (x 1)) (ny : ∀ i, IsUnit (y i))
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (three : p = 3 → ∀ a, x a = 1 ∧ y a = -1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s j a : ℕ) (le : s ≤ j) :
    shiftBlockCount (p^s) (p^j) ((normalize (x (a+1)) (y (a+1))).mapMatrix
      (timeSymbol (ducciP (S.R (a+1))))) =
    p^(S.f * truncMass (a+1)
      (shiftEntries (j-s) (if p = 3 ∧ 0 < s then
        contactIterations p 1 2 1 [some 1,none,none] (s-1)
        else contactIterations p 1 2 0 [c] s))) := by
  let v := fun a => (↑(ny a).unit⁻¹ : S.R a)
  have inv (i : ℕ) : y i * v i = 1 := (ny i).mul_val_inv
  have cv (i : ℕ) : S.π i (v (i+1)) = v i := by
    apply (ny i).mul_right_inj.mp
    rw [inv, ← cy i, ← map_mul, inv, map_one]
  have prof := S.branch_profile hp odd x y v cx cv nx inv fixed res three c hd s j le
  have drops := S.co.drop hp.pos
  obtain ⟨fin, loc⟩ := tower_level drops hp S.hf S.unit a
  have nil := (drops a).2.2.1
  have near : ¬ IsUnit (1-constantCoeff (branch (x (a+1)) (v (a+1)))) := by
    have dv := tower_dvd_at_one drops hp S.hf S.unit (fun i => 1-(1+x i)*v i)
      (fun i => by rw [map_sub, map_one, map_mul, map_add, map_one, cx, cv])
      (by rw [← res, inv, sub_self]) a
    rw [branch_origin]
    obtain ⟨w, hw⟩ := dv
    have z : IsNilpotent (1-(1+x (a+1))*v (a+1)) :=
      ⟨a+1, by rw [hw, mul_pow, nil, zero_mul]⟩
    exact z.not_isUnit
  rw [shift_block_count hp nil _ _ _ _ (branch_root _ _ _ (inv _)) near
    (branch_simple _ _ (ny _))]
  exact prof.2 (a+1)

end Tower


namespace OddContact

variable {R : Type*} [CommRing R] {p a : ℕ}

/-! Reversing the two directions of the array replaces the pair
(x,y) by (-y,-x) and retains the same affine relation. -/

def weighted (x y : R) : Matrix (Fin 1) (Fin 1) (Symbol2 R) :=
  Matrix.of fun _ _ =>
    Polynomial.C (Polynomial.C y) * Polynomial.X -
      Polynomial.C (1 + Polynomial.C x * Polynomial.X)

def oneRoot (R : Type*) [CommRing R] : Roots R 1 where
  val _ := 1
  pow_eq_one _ := one_pow 1
  separated i j h := (h (Subsingleton.elim i j)).elim

theorem weighted_normalized (x y : R) (u : Charts 1 1) :
    chartMatrix (oneRoot R) (oneRoot R) (weighted x y) u =
      (normalize x y).mapMatrix (timeSymbol (ducciP R)) := by
  have eq : (chartMatrix (oneRoot R) (oneRoot R) (weighted x y) u).det =
      ((normalize x y).mapMatrix (timeSymbol (ducciP R))).det := by
    rw [normalized, chartMatrix, ← RingHom.map_det, Matrix.det_unique, normalize_comp]
    simp [weighted, oneRoot, theta_X, theta_C]
  apply Matrix.ext
  intro i j
  rw [Matrix.det_unique, Matrix.det_unique] at eq
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  exact eq

theorem weighted_count [Finite R] (hp : p.Prime) (nil : (p:R)^a = 0) (s r : ℕ) (x y : R) :
    globalCount (p^s) (p^r) (weighted x y) =
      shiftBlockCount (p^s) (p^r) ((normalize x y).mapMatrix (timeSymbol (ducciP R))) := by
  have eq := global_count_split (oneRoot R) (oneRoot R) hp nil s r
    (Nat.coprime_one_left _) (Nat.coprime_one_left _) (weighted x y)
  let _ : Unique (Charts 1 1) := ⟨⟨(0,0)⟩, fun _ => Subsingleton.elim _ _⟩
  rw [one_mul, one_mul, Fintype.prod_unique, weighted_normalized] at eq
  exact eq

theorem weighted_apply {q l : ℕ} (x y : R) (u : Fin 1 → Array2 R q l)
    (i : Fin 1) (t : ZMod l) (j : ZMod q) :
    matrixAct (weighted x y) u i t j = y * u i (t+1) j - (u i t j + x * u i t (j+1)) := by
  rw [matrixAct, Fintype.sum_unique, weighted, Matrix.of_apply]
  rw [Subsingleton.elim i default, act_sub, Pi.sub_apply, Pi.sub_apply, act_spatial]
  congr 1
  · rw [Polynomial.C_mul_X_eq_monomial, act, Polynomial.sum_monomial_index _ _
      (Polynomial.sum_zero_index _), Polynomial.sum_C_index]
    · simp
    · funext t i
      exact zero_mul _
  · rw [Polynomial.sum_add_index, Pi.add_apply, Polynomial.C_mul_X_eq_monomial,
      ← Polynomial.C_1, Polynomial.sum_C_index, Polynomial.sum_monomial_index]
    · simp
    · funext t
      exact zero_mul _
    · funext t
      exact zero_mul _
    · intro a
      funext t
      exact zero_mul _
    · intro a b c
      funext t
      exact add_mul _ _ _

theorem weighted_swap (q l : ℕ) (x y : R) :
    globalCount q l (weighted x y) = globalCount l q (weighted (-y) (-x)) := by
  let e : (Fin 1 → Array2 R q l) ≃ (Fin 1 → Array2 R l q) :=
    { toFun := fun u i j t => u i t j
      invFun := fun u i t j => u i j t
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have swap (u : Fin 1 → Array2 R q l) :
      e (matrixAct (weighted x y) u) = matrixAct (weighted (-y) (-x)) (e u) := by
    funext i j t
    change matrixAct (weighted x y) u i t j = _
    rw [weighted_apply, weighted_apply]
    change _ = -x*u i t (j+1) - (u i t j + -y*u i (t+1) j)
    ring
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e (fun u => ?_)
  rw [← e.injective.eq_iff, swap]
  rfl

theorem shift_swap [Finite R] (hp : p.Prime) (nil : (p:R)^a = 0) (s r : ℕ) (x y : R) :
    shiftBlockCount (p^s) (p^r) ((normalize x y).mapMatrix (timeSymbol (ducciP R))) =
      shiftBlockCount (p^r) (p^s) ((normalize (-y) (-x)).mapMatrix (timeSymbol (ducciP R))) := by
  rw [← weighted_count hp nil, ← weighted_count hp nil, weighted_swap]

end OddContact


namespace Tower

open OddContact

/-- The local contribution of a rational residue point of Y-1-X at
an odd prime, in either orientation, including the ternary exception.
The input c is specified only by its zero tests in the lifted algebras. -/
theorem odd_contact {p : ℕ} (S : Tower p) (hp : p.Prime) (odd : p ≠ 2)
    {b t : ℕ} [NeZero b] [NeZero t] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ t = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s r a : ℕ) :
    shiftBlockCount (p^s) (p^r) ((normalize (x (a+1)) (y (a+1))).mapMatrix
      (timeSymbol (ducciP (S.R (a+1))))) =
    p^(S.f * truncMass (a+1)
      (shiftEntries (max s r-min s r) (if p = 3 ∧ 0 < min s r then
        contactIterations p 1 2 1 [some 1,none,none] (min s r-1)
        else contactIterations p 1 2 0 [c] (min s r)))) := by
  have tri := S.ternary_roots hp hb ht x y cx cy hx hy fixed res
  have nx (i : ℕ) := IsUnit.of_pow_eq_one (hx i) (NeZero.ne b)
  have ny (i : ℕ) := IsUnit.of_pow_eq_one (hy i) (NeZero.ne t)
  rcases le_total s r with le | le
  · rw [min_eq_left le, max_eq_right le]
    exact S.odd_contact_le hp odd x y cx cy (nx 1) ny fixed res tri c hd s r a le
  obtain ⟨fin, _⟩ := tower_level (S.co.drop hp.pos) hp S.hf S.unit a
  rw [min_eq_right le, max_eq_left le, shift_swap hp (S.co.drop hp.pos a).2.2.1]
  have swap (i : ℕ) : -x i = 1 + -y i ↔ y i = 1+x i := by
    constructor
    · intro h
      calc
        y i = 1+x i + ((-x i) - (1 + -y i)) := by ring
        _ = _ := by rw [h, sub_self, add_zero]
    · intro h
      rw [h]
      ring
  refine S.odd_contact_le hp odd (fun i => -y i) (fun i => -x i)
    (fun i => by rw [map_neg, cy]) (fun i => by rw [map_neg, cx])
    (ny 1).neg (fun i => (nx i).neg) ?_ ((swap 1).mpr res) ?_ c
    (fun i => (swap _).trans (hd i)) r s a le
  · rw [(hp.odd_of_ne_two odd).neg_pow, res, prime_sum_power hp (S.residue_p_zero hp),
      one_pow, ← fixed]
  · intro p3 i
    obtain ⟨ex, ey⟩ := tri p3 i
    exact ⟨by rw [ey, neg_neg], by rw [ex]⟩

end Tower
end
end Ducci.Grid
