module
public import GridTower
public import LiftRealization

@[expose] public section
namespace Ducci.Grid
noncomputable section

open Function LiftRealization

/-- Reduction of the inverse-limit coefficient ring to its first digit. -/
def integralRed (p : ℕ) : Integral p →+* ZMod p :=
  (ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)).comp (projection p 1)

namespace Tower
variable {p : ℕ} (T : Tower p)

/-- The ring of compatible elements of the finite free coefficient tower. -/
def limitSubring : Subring (∀ a, T.R a) where
  carrier := {x | ∀ a, T.π a (x (a+1)) = x a}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' {x y} hx hy a := by
    change T.π a (x (a+1) + y (a+1)) = x a + y a
    rw [map_add,hx a,hy a]
  neg_mem' {x} hx a := by
    change T.π a (-x (a+1)) = -x a
    rw [map_neg,hx a]
  mul_mem' {x y} hx hy a := by
    change T.π a (x (a+1) * y (a+1)) = x a * y a
    rw [map_mul,hx a,hy a]

abbrev Limit := ↥T.limitSubring

def proj (a : ℕ) : T.Limit →+* T.R a where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

abbrev red : T.Limit →+* T.R 1 := T.proj 1

theorem proj_comp (a : ℕ) (x : T.Limit) : T.π a (T.proj (a+1) x) = T.proj a x :=
  x.2 a

theorem limit_ext {x y : T.Limit} (eq : ∀ a, T.proj a x = T.proj a y) : x = y :=
  Subtype.ext (funext eq)

theorem proj_onto (hp : p.Prime) (a : ℕ) : Surjective (T.proj a) := by
  let _ : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro z
  let digit (j : Fin T.f) := (T.e a z j).val
  let x (b : ℕ) := (T.e b).symm (fun j => (digit j:ZMod (p^b)))
  have co : ∀ b, T.π b (x (b+1)) = x b := by
    intro b
    apply (T.e b).injective
    funext j
    rw [T.co b]
    simp only [x,AddEquiv.apply_symm_apply,map_natCast]
  refine ⟨⟨x,co⟩,?_⟩
  change x a = z
  apply (T.e a).injective
  funext j
  simp only [x,digit,AddEquiv.apply_symm_apply,ZMod.natCast_zmod_val]

theorem red_onto (hp : p.Prime) : Surjective T.red := T.proj_onto hp 1

theorem red_kernel (hp : p.Prime) (z : T.Limit) :
    T.red z = 0 ↔ (p:T.Limit) ∣ z := by
  constructor
  · intro zero
    have div (a : ℕ) : (p:T.R a) ∣ T.proj a z := by
      cases a with
      | zero =>
        rw [precision_zero_eq (T.co.drop hp.pos 0) (T.proj 0 z)]
        exact dvd_zero _
      | succ i =>
        exact tower_dvd_at_one (T.co.drop hp.pos) hp T.hf T.unit
          (fun a => T.proj a z) (fun a => T.proj_comp a z) zero i
    obtain ⟨b,hb,eb⟩ := (divided_coordinate (T.co.drop hp.pos)
      (fun a => T.proj a z) (fun a => T.proj_comp a z) div).exists
    refine ⟨⟨b,hb⟩,T.limit_ext (fun a => ?_)⟩
    rw [map_mul,map_natCast]
    exact eb a
  · rintro ⟨y,rfl⟩
    rw [map_mul,map_natCast,T.residue_p_zero hp,zero_mul]

theorem proj_kernel (hp : p.Prime) (a : ℕ) (z : T.Limit) :
    T.proj a z = 0 ↔ (p:T.Limit)^a ∣ z := by
  constructor
  · induction a generalizing z with
    | zero => intro; rw [pow_zero]; exact one_dvd _
    | succ a ih =>
      intro h
      have low : T.red z = 0 := zero_below (x := fun i => T.proj i z)
        (π := T.π) (fun i => T.proj_comp i z) (show 1 ≤ a+1 by omega) h
      obtain ⟨y,rfl⟩ := (T.red_kernel hp z).mp low
      rw [map_mul,map_natCast,(T.co.drop hp.pos a).2.1,T.proj_comp] at h
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih _ h)
  · rintro ⟨v,rfl⟩
    rw [map_mul,map_pow,map_natCast,(T.co.drop hp.pos a).nil,zero_mul]

theorem separated (hp : p.Prime) (z : T.Limit) (dvd : ∀ n : ℕ, (p:T.Limit)^n ∣ z) :
    z = 0 := by
  apply T.limit_ext
  intro i
  rw [map_zero]
  exact (T.proj_kernel hp i z).mpr (dvd i)
end Tower

namespace Tower
variable {p : ℕ} (T : Tower p)

theorem p_cancel (hp : p.Prime) (x : T.Limit) (e : (p:T.Limit)*x = 0) : x = 0 := by
  apply T.limit_ext
  intro i
  have h := congrArg (T.proj (i+1)) e
  rw [map_mul,map_natCast,map_zero,(T.co.drop hp.pos i).2.1,T.proj_comp] at h
  rw [map_zero,h]

theorem p_ne (hp : p.Prime) : (p:T.Limit) ≠ 0 := by
  intro zero
  have h := T.p_cancel hp 1 (by rw [mul_one,zero])
  let _ := T.field.nontrivial
  exact one_ne_zero (show (1:T.R 1) = 0 by simpa using congrArg T.red h)

theorem cancel_at_digit (hp : p.Prime) (a : ℕ) (x y : T.Limit)
    (nz : T.proj a x ≠ 0) (eq : x*y = 0) : y = 0 := by
  induction a generalizing x with
  | zero => exact (nz (precision_zero_eq (T.co.drop hp.pos 0) _)).elim
  | succ a ih =>
    by_cases red : T.red x = 0
    · obtain ⟨z,rfl⟩ := (T.red_kernel hp x).mp red
      rw [mul_assoc] at eq
      rw [map_mul,map_natCast,Ne,(T.co.drop hp.pos a).2.1,T.proj_comp] at nz
      exact ih z nz (T.p_cancel hp _ eq)
    · apply T.limit_ext
      intro i
      rw [map_zero]
      cases i with
      | zero => exact precision_zero_eq (T.co.drop hp.pos 0) _
      | succ i =>
        have u := tower_unit_at_one (T.co.drop hp.pos) hp.pos T.unit
          (fun b => T.proj b x) (fun b => T.proj_comp b x) red i
        exact u.mul_right_eq_zero.mp (by rw [← map_mul,eq,map_zero])

theorem domain (hp : p.Prime) : IsDomain T.Limit := by
  let _ : Nontrivial T.Limit := ⟨_,_,T.p_ne hp⟩
  let _ : NoZeroDivisors T.Limit := ⟨by
    intro x y eq
    by_cases ex : ∃ a, T.proj a x ≠ 0
    · obtain ⟨a,h⟩ := ex
      exact Or.inr (T.cancel_at_digit hp a x y h eq)
    · exact Or.inl (T.limit_ext (fun i => by rw [map_zero]; exact of_not_not (fun h => ex ⟨i,h⟩)))⟩
  exact NoZeroDivisors.to_isDomain _

theorem complete_digits (hp : p.Prime) : CompleteDigits p T.Limit := by
  intro u step
  choose v hv using step
  let x := fun n => T.proj n (u n)
  have comp (n : ℕ) : T.π n (x (n+1)) = x n := by
    unfold x
    rw [T.proj_comp,hv,nsmul_eq_mul,Nat.cast_pow,map_add,map_mul,map_pow,map_natCast,
      (T.co.drop hp.pos n).nil,zero_mul,add_zero]
  let z : T.Limit := ⟨x,comp⟩
  refine ⟨z,?_⟩
  intro n
  have eq : T.proj n (z-u n) = 0 := by rw [map_sub,sub_eq_zero]; rfl
  obtain ⟨t,ht⟩ := (T.proj_kernel hp n _).mp eq
  exact ⟨t,by rw [nsmul_eq_mul,Nat.cast_pow,← ht,add_sub_cancel]⟩
end Tower

theorem complete_integral {p : ℕ} (hp : p.Prime) : CompleteDigits p (Integral p) :=
  (Tower.prime hp).complete_digits hp

namespace Tower
variable {p : ℕ} (T : Tower p)

def incl (hp : p.Prime) : Integral p →+* T.Limit where
  toFun z := ⟨fun a => scalarIn (T.co.drop hp.pos a).nil (projection p a z),by
    intro a
    have eq := scalarIn_comp hp.pos (T.co.drop hp.pos (a+1)).nil
      (T.co.drop hp.pos a).nil (T.π a)
    have e := DFunLike.congr_fun eq (projection p (a+1) z)
    rw [RingHom.comp_apply,RingHom.comp_apply,show primeDrop p a (projection p (a+1) z)
      = projection p a z from z.2 a] at e
    exact e⟩
  map_zero' := by apply T.limit_ext; intro a; simp [proj]
  map_one' := by apply T.limit_ext; intro a; simp [proj]
  map_add' x y := by apply T.limit_ext; intro a; simp [proj]
  map_mul' x y := by apply T.limit_ext; intro a; simp [proj]

theorem proj_incl (hp : p.Prime) (a : ℕ) (z : Integral p) :
    T.proj a (T.incl hp z) = scalarIn (T.co.drop hp.pos a).nil (projection p a z) := rfl

theorem red_incl (hp : p.Prime) [CharP (T.R 1) p] (z : Integral p) :
    T.red (T.incl hp z) = scalarMap p (T.R 1) (integralRed p z) := by
  let _ : NeZero (p^1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [red,T.proj_incl,integralRed,RingHom.comp_apply,
    ← ZMod.natCast_zmod_val (projection p 1 z),map_natCast,map_natCast,map_natCast]

theorem approx_incl (hp : p.Prime) (z : Integral p) (a : ℕ) :
    ∃ n : ℕ, (p:T.Limit)^a ∣ (T.incl hp z - n) := by
  let _ : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨(projection p a z).val,?_⟩
  rw [← T.proj_kernel hp,map_sub,map_natCast,T.proj_incl,sub_eq_zero]
  exact (congrArg (scalarIn (T.co.drop hp.pos a).nil) (ZMod.natCast_zmod_val _).symm).trans
    (map_natCast _ _)

theorem scalar_faithful (hp : p.Prime) (a : ℕ) (z : ZMod (p^a))
    (h : scalarIn (T.co.drop hp.pos a).nil z = 0) : z = 0 := by
  let _ : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let t := (T.e a).symm (fun _ => (1:ZMod (p^a)))
  have hz : z.val • t = 0 := by
    rw [nsmul_eq_mul,← map_natCast (scalarIn (T.co.drop hp.pos a).nil),ZMod.natCast_zmod_val,h,zero_mul]
  have eq := congrArg (T.e a) hz
  rw [map_nsmul,map_zero] at eq
  have v := congrFun eq (⟨0,T.hf⟩ : Fin T.f)
  simpa [t,nsmul_eq_mul] using v

theorem incl_injective (hp : p.Prime) : Injective (T.incl hp) := by
  intro z w eq
  apply Subtype.ext
  funext a
  have ex := congrArg (T.proj a) eq
  rw [T.proj_incl,T.proj_incl] at ex
  exact sub_eq_zero.mp (T.scalar_faithful hp a (projection p a z - projection p a w)
    (by rw [map_sub,ex,sub_self]))
end Tower

namespace Tower
variable {p : ℕ} (T : Tower p)

theorem limit_unit_iff (hp : p.Prime) (z : T.Limit) : IsUnit z ↔ T.red z ≠ 0 := by
  let _ := T.field.nontrivial
  refine ⟨fun h => (h.map T.red).ne_zero,?_⟩
  intro nonzero
  have u (i : ℕ) : IsUnit (T.proj i z) := by
    cases i with
    | zero =>
      rw [show T.proj 0 z = 1 by
        rw [precision_zero_eq (T.co.drop hp.pos 0) (T.proj 0 z),
          precision_zero_eq (T.co.drop hp.pos 0) 1]]
      exact isUnit_one
    | succ i =>
      exact tower_unit_at_one (T.co.drop hp.pos) hp.pos T.unit
        (fun n => T.proj n z) (fun n => T.proj_comp n z) nonzero i
  choose v hv using fun i => (u i).exists_right_inv
  have cv (a : ℕ) : T.π a (v (a+1)) = v a := by
    apply (u a).mul_right_inj.mp
    rw [hv,← T.proj_comp a z,← map_mul,hv,map_one]
  apply IsUnit.of_mul_eq_one ⟨v,cv⟩
  apply T.limit_ext
  intro a
  rw [map_mul,map_one]
  exact hv a

theorem limit_depth (hp : p.Prime) (z : T.Limit) (a : ℕ) :
    (p:T.Limit)^a ∣ z ↔ a ≤ (scalarDepth (fun i => T.proj i z)).getD a := by
  rw [← T.proj_kernel hp]
  exact scalarDepth_spec (π := T.π) (x := fun i => T.proj i z) (fun i => T.proj_comp i z)
    (precision_zero_eq (T.co.drop hp.pos 0) _) a

theorem limit_factor (hp : p.Prime) {z : T.Limit} (nz : z ≠ 0) :
    ∃ a : ℕ, ∃ u : T.Limit, IsUnit u ∧ z = (p:T.Limit)^a*u := by
  cases h : scalarDepth (fun i => T.proj i z) with
  | none =>
    exact (nz (T.separated hp z (fun i => (T.limit_depth hp z i).mpr
      (by rw [h,Option.getD_none])))).elim
  | some a =>
    obtain ⟨u,hu⟩ := (T.limit_depth hp z a).mpr (by rw [h,Option.getD_some])
    refine ⟨a,u,(T.limit_unit_iff hp u).mpr ?_,hu⟩
    intro zero
    have d : (p:T.Limit)^(a+1) ∣ z := by
      rw [hu,pow_succ]
      exact mul_dvd_mul_left _ ((T.red_kernel hp u).mp zero)
    have lt := (T.limit_depth hp z (a+1)).mp d
    rw [h,Option.getD_some] at lt
    omega
end Tower

end
end Ducci.Grid
