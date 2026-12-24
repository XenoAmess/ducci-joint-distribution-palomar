module
public import CompleteTower
public import OrbitSupport
public import OrbitRings

@[expose] public section
namespace Ducci.UnramifiedPeriod

open Function Grid OrbitSupport

noncomputable section

/-! For spatial order zero, each split coordinate is a single element
of the coefficient ring. We first treat a general lifted multiplier.
The final section identifies the automorphism on the fixed subgroup
and proves the order criterion on the original labelled words. -/

variable {p a n i d m B : ℕ}

/-- Exact valuation at a finite precision. The zero element has no such index. -/
def HasVal {R : Type*} [CommRing R] (p : ℕ) (x : R) (i : ℕ) : Prop :=
  (p:R)^i ∣ x ∧ ¬(p:R)^(i+1) ∣ x

theorem HasVal.ne_zero {R : Type*} [CommRing R] {x : R} (h : HasVal p x i) : x ≠ 0 :=
  fun e => h.2 (e.symm ▸ dvd_zero _)

theorem HasVal.unique {R : Type*} [CommRing R] {x : R} {j : ℕ}
    (h : HasVal p x i) (k : HasVal p x j) : i = j :=
  Nat.le_antisymm
    (le_of_not_gt fun gt => k.2 (dvd_trans (pow_dvd_pow _ gt) h.1))
    (le_of_not_gt fun gt => h.2 (dvd_trans (pow_dvd_pow _ gt) k.1))

section Digits
variable (T : Tower p) (hp : p.Prime)

include hp

theorem projection_dvd (hi : i ≤ a) (z : T.Limit) :
    (p:T.R a)^i ∣ T.proj a z ↔ (p:T.Limit)^i ∣ z := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨u,rfl⟩ := T.proj_onto hp a y
    have eq : T.proj a (z - (p:T.Limit)^i * u) = 0 := by
      rw [map_sub,map_mul,map_pow,map_natCast,hy,sub_self]
    have h := dvd_trans (pow_dvd_pow _ hi) ((T.proj_kernel hp a _).mp eq)
    simpa using dvd_add h (dvd_mul_right ((p:T.Limit)^i) u)
  · intro h
    simpa only [map_pow,map_natCast] using map_dvd (T.proj a) h

theorem projected_valuation (hi : i < a) (u : T.Limit) (hu : IsUnit u) :
    HasVal p (T.proj a ((p:T.Limit)^i*u)) i := by
  rw [HasVal,projection_dvd T hp hi.le,projection_dvd T hp hi,pow_succ]
  refine ⟨dvd_mul_right _ _,?_⟩
  let _ := T.domain hp
  rw [mul_dvd_mul_iff_left (pow_ne_zero _ (T.p_ne hp))]
  exact fun h => (T.limit_unit_iff hp u).mp hu ((T.red_kernel hp u).mpr h)

theorem valuation_exists {x : T.R a} (h : x ≠ 0) :
    ∃! i : ℕ, HasVal p x i := by
  obtain ⟨z,rfl⟩ := T.proj_onto hp a x
  obtain ⟨i,u,hu,rfl⟩ := T.limit_factor hp (z := z) (fun e => h (e.symm ▸ map_zero _))
  have hi : i < a := by
    by_contra! ge
    exact h ((T.proj_kernel hp a _).mpr
      (dvd_trans (pow_dvd_pow _ ge) (dvd_mul_right _ _)))
  have hval := projected_valuation T hp hi u hu
  exact ⟨i,hval,fun _ hj => hj.unique hval⟩

theorem valuation_factor {x : T.R a} (h : HasVal p x i) :
    i < a ∧ ∃ u : T.R a, IsUnit u ∧ x = (p:T.R a)^i * u := by
  obtain ⟨z,rfl⟩ := T.proj_onto hp a x
  obtain ⟨j,u,hu,rfl⟩ := T.limit_factor hp (z := z) (fun e => h.ne_zero (e.symm ▸ map_zero _))
  have hj : j < a := by
    by_contra! ge
    exact h.ne_zero ((T.proj_kernel hp a _).mpr
      (dvd_trans (pow_dvd_pow _ ge) (dvd_mul_right _ _)))
  rw [h.unique (projected_valuation T hp hj u hu)]
  exact ⟨hj,T.proj a u,hu.map _,by rw [map_mul,map_pow,map_natCast]⟩

theorem cancel_digits (hi : i ≤ a) (z : T.Limit) :
    (p:T.R a)^i * T.proj a z = 0 ↔ T.proj (a-i) z = 0 := by
  let _ := T.domain hp
  have e : (p:T.Limit)^a = (p:T.Limit)^i * (p:T.Limit)^(a-i) := by
    rw [← pow_add,Nat.add_sub_of_le hi]
  rw [← map_natCast (T.proj a),← map_pow,← map_mul,
    T.proj_kernel hp,T.proj_kernel hp,e,mul_dvd_mul_iff_left (pow_ne_zero _ (T.p_ne hp))]

end Digits

theorem mul_iterate {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    (fun z => y*z)^[k] x = y^k*x := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply',ih,pow_succ',mul_assoc]

/-- The return equation cancels the unit and the first i uniformizer digits. -/
theorem multiplier_test (T : Tower p) (hp : p.Prime) (w : T.Limit)
    {x : T.R a} (hx : HasVal p x i) (k : ℕ) :
    IsPeriodicPt (fun z => T.proj a w*z) k x ↔ T.proj (a-i) w ^ k = 1 := by
  obtain ⟨hi,u,hu,rfl⟩ := valuation_factor T hp hx
  change (fun z => T.proj a w*z)^[k] _ = _ ↔ _
  rw [mul_iterate,← mul_assoc,hu.mul_left_inj,← sub_eq_zero,
    mul_comm (_^k),← mul_sub_one,← map_pow,← map_one (T.proj a),← map_sub,
    cancel_digits T hp hi.le,map_sub,map_pow,map_one,sub_eq_zero]

theorem multiplier_period (T : Tower p) (hp : p.Prime) (w : T.Limit)
    {x : T.R a} (hx : HasVal p x i) :
    minimalPeriod (fun z => T.proj a w*z) x = orderOf (T.proj (a-i) w) := by
  have hd (k : ℕ) : minimalPeriod (fun z => T.proj a w*z) x ∣ k ↔
      orderOf (T.proj (a-i) w) ∣ k := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd,orderOf_dvd_iff_pow_eq_one]
    exact multiplier_test T hp w hx k
  exact Nat.dvd_antisymm ((hd _).mpr dvd_rfl) ((hd _).mp dvd_rfl)

theorem positive_order (T : Tower p) (hp : p.Prime) (w : T.Limit)
    (hw : T.red w ≠ 0) (a : ℕ) : 0 < orderOf (T.proj a w) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Finite (T.R a) := Finite.of_injective (T.e a) (T.e a).injective
  exact (((T.limit_unit_iff hp w).mpr hw).map (T.proj a)).isOfFinOrder.orderOf_pos

/-- The spatial length-one block uses the same weighted shift as the general
splitting formula. The sole index is fixed by addition of one. -/
theorem weighted_one (T : Tower p) (hp : p.Prime) (ζ : T.Limit)
    (x : ZMod 1 → T.R a) (hx : HasVal p (x 0) i) :
    minimalPeriod (weighted (T.proj a ζ)) x = orderOf (1 + T.proj (a-i) ζ) := by
  have hs : Semiconj (fun y : ZMod 1 → T.R a => y 0)
      (weighted (T.proj a ζ)) (fun y => T.proj a (1+ζ)*y) := by
    intro y
    simp [weighted,Subsingleton.elim (1 : ZMod 1) 0,add_mul]
  rw [← map_one (T.proj (a-i)),← map_add,← multiplier_period T hp (1+ζ) hx]
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  constructor
  · exact fun h => h.map hs
  · intro h
    change (weighted (T.proj a ζ))^[k] x = x
    funext j
    rw [Subsingleton.elim j 0]
    exact (hs.iterate_right k x).trans h

section Spatial
variable [NeZero n] (T : Tower p) (hp : p.Prime) (Z : ∀ a, Roots (T.R a) n)

/-- Extend the labelled word and take the tame transform of Splitting. -/
def coordinates (x : Word (p^a) n) : Fin n → T.R a :=
  tame (Z a) (fun j => scalarIn (T.co.drop hp.pos a).nil (x j))

theorem coordinates_injective :
    Injective (coordinates (a := a) T hp Z) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Finite (T.R a) := Finite.of_injective (T.e a) (T.e a).injective
  intro x y eq
  have h := (tame_bijective (Z a)).1 eq
  funext j
  apply sub_eq_zero.mp
  apply T.scalar_faithful hp a
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun h j)

theorem coordinates_step (x : Word (p^a) n) (j : Fin n) :
    coordinates T hp Z (step x) j =
      (1+(Z a).val j)*coordinates T hp Z x j := by
  let y : ZMod n → T.R a := fun k => scalarIn (T.co.drop hp.pos a).nil (x k)
  have eq : (fun k => scalarIn (T.co.drop hp.pos a).nil (step x k)) =
      y + (fun k => y (k+1)) := by
    funext k
    exact map_add _ _ _
  rw [coordinates,eq,map_add,Pi.add_apply,tame_shift,add_mul,one_mul]
  rfl

def localTime (x : Word (p^a) n) (j : Fin n) :=
  minimalPeriod (fun y => (1+(Z a).val j)*y) (coordinates T hp Z x j)

/-- This is pointwise equality of periods, including period zero in
Lean's convention for a nonperiodic starting word. -/
theorem word_period (x : Word (p^a) n) :
    minimalPeriod step x = Finset.univ.lcm (localTime T hp Z x) := by
  have test (k : ℕ) : minimalPeriod step x ∣ k ↔ Finset.univ.lcm (localTime T hp Z x) ∣ k := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd,Finset.lcm_dvd_iff]
    have h (j : Fin n) : Semiconj (fun y : Word (p^a) n => coordinates T hp Z y j) step
        (fun z => (1+(Z a).val j)*z) := fun y => coordinates_step T hp Z y j
    constructor
    · intro ret j _
      exact (ret.map (h j)).minimalPeriod_dvd
    · intro hd
      change step^[k] x = x
      apply coordinates_injective T hp Z
      funext j
      exact ((h j).iterate_right k x).trans
        (isPeriodicPt_iff_minimalPeriod_dvd.mpr (hd j (Finset.mem_univ _)))
  exact Nat.dvd_antisymm ((test _).mpr dvd_rfl) ((test _).mp dvd_rfl)

theorem local_time (cz : ∀ a j, T.π a ((Z (a+1)).val j) = (Z a).val j)
    (x : Word (p^a) n) (j : Fin n) :
    (coordinates T hp Z x j = 0 ∧ localTime T hp Z x j = 1) ∨
    ∃ i < a, HasVal p (coordinates T hp Z x j) i ∧
      localTime T hp Z x j = orderOf (1+(Z (a-i)).val j) := by
  by_cases e : coordinates T hp Z x j = 0
  · refine Or.inl ⟨e,?_⟩
    rw [localTime,e]
    exact minimalPeriod_eq_one_iff_isFixedPt.mpr (mul_zero _)
  · obtain ⟨i,h,_⟩ := valuation_exists T hp e
    let ζ : T.Limit := ⟨fun k => (Z k).val j,fun k => cz k j⟩
    refine Or.inr ⟨i,(valuation_factor T hp h).1,h,?_⟩
    have aux := multiplier_period T hp (1+ζ) h
    simp only [map_add,map_one] at aux
    exact aux

/-- At a length prime to p, no splitting data need to be supplied.
Every nonzero coordinate uses the reduced modulus dictated by its valuation. -/
theorem unramified_words (hp : p.Prime) (hn : Nat.Coprime n p) :
    ∃ (T : Tower p) (Z : ∀ a, Roots (T.R a) n),
      (∀ a j, T.π a ((Z (a+1)).val j) = (Z a).val j) ∧
      ∀ a (x : Word (p^a) n),
        minimalPeriod step x = Finset.univ.lcm (localTime T hp Z x) ∧
        ∀ j, (coordinates T hp Z x j = 0 ∧ localTime T hp Z x j = 1) ∨
          ∃ i < a, HasVal p (coordinates T hp Z x j) i ∧
            localTime T hp Z x j = orderOf (1+(Z (a-i)).val j) := by
  obtain ⟨S,⟨z⟩,_⟩ := Tower.exists_grid hp hn hn
  obtain ⟨Y,_,c⟩ := lift_roots (S.co.drop hp.pos) hp S.hf S.unit hn z
  exact ⟨S,Y,c,fun _ x => ⟨word_period S hp Y x,local_time S hp Y c x⟩⟩
end Spatial

section Retained
variable (F : Setup p a n B)

/-- At a retained spatial root the claimed order is positive and
the base of the corresponding orbit in the support formula divides it. -/
theorem retained (u : F.Pt) {x : F.S.R a} (hx : HasVal p x i) :
    let w := 1 + (F.Z a).val u.val.1
    let k := orderOf (1 + (F.Z (a-i)).val u.val.1)
    0 < k ∧ (F.param u).base ∣ k ∧
    minimalPeriod (fun z => w*z) x = k ∧
    ∀ d : ℕ, IsPeriodicPt (fun z => w*z) d x ↔ k ∣ d := by
  let ζ : F.S.Limit := ⟨fun t => (F.Z t).val u.val.1,fun t => F.cz t u.val.1⟩
  let k := orderOf (F.S.proj (a-i) (1+ζ))
  have res : F.S.red (1+ζ) = F.Y u := by
    rw [map_add,map_one,F.relation]
    rfl
  have pos : 0 < k := positive_order F.S F.hp _ (by
    let _ := F.S.field.nontrivial
    rw [res]
    exact OddReturn.root_ne (F.W 1) _) (a-i)
  have div : orderOf (F.Y u) ∣ k := by
    have e : F.S.proj (a-i) ((1+ζ)^k-1) = 0 := by
      rw [map_sub,map_one,map_pow,pow_orderOf_eq_one,sub_self]
    have hr := zero_below (π := F.S.π) (x := fun n => F.S.proj n ((1+ζ)^k-1))
      (fun n => F.S.proj_comp n _) (Nat.sub_pos_of_lt (valuation_factor F.S F.hp hx).1) e
    change F.S.red ((1+ζ)^k-1) = 0 at hr
    rw [map_sub,map_one,map_pow,res,sub_eq_zero] at hr
    exact orderOf_dvd_of_pow_eq_one hr
  have per := multiplier_period F.S F.hp (1+ζ) hx
  unfold k at pos div
  simp only [map_add,map_one] at pos div per
  refine ⟨pos,div,per,fun d => ?_⟩
  rw [isPeriodicPt_iff_minimalPeriod_dvd]
  exact iff_of_eq (congrArg (· ∣ d) per)

/-- An entire split coordinate over the unramified coefficient tower is
a multiplier block, and its period formula holds at every valuation. -/
theorem retained_block (u : F.Pt) (x : F.S.R a) (nx : x ≠ 0) :
    ∃! i, HasVal p x i ∧ i < a ∧
      minimalPeriod (fun z => (1 + (F.Z a).val u.val.1)*z) x =
        orderOf (1 + (F.Z (a-i)).val u.val.1) ∧
      0 < orderOf (1 + (F.Z (a-i)).val u.val.1) := by
  obtain ⟨i,h,unique⟩ := valuation_exists F.S F.hp nx
  have t := retained F u h
  exact ⟨i,⟨h,(valuation_factor F.S F.hp h).1,t.2.2.1,t.1⟩,fun j hj => unique j hj.1⟩
end Retained

section OrbitRing
variable (F : Setup p a n B) (u : F.Pt)

/-- The coefficient ring for the single spatial orbit is generated by its
lifted root. Repeating the generator specializes the two-root construction. -/
def zeta : F.S.Limit :=
  ⟨fun j => (F.Z j).val u.val.1,fun j => F.cz j u.val.1⟩

def orbitRing := Orbit.ring p (zeta F u) (zeta F u)

def block (k : ℕ) := (orbitRing F u).map (F.S.proj k)

def blockRoot (k : ℕ) : block F u k :=
  ⟨(F.Z k).val u.val.1,zeta F u,Orbit.left_mem _ _ _,rfl⟩

theorem orbit_saturated (k : ℕ) (x : F.S.Limit)
    (h : (p:F.S.Limit)^k*x ∈ orbitRing F u) : x ∈ orbitRing F u := by
  let _ := F.S.domain F.hp
  let _ := F.S.field.toField
  have hz : (zeta F u)^F.b = 1 := by
    apply F.S.limit_ext
    intro j
    rw [map_pow,map_one]
    exact (F.Z j).pow_eq_one _
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (Orbit.pair_saturated F.hp (F.S.p_ne F.hp) F.S.red
      (F.S.red_kernel F.hp) F.hb F.hb hz hz _ h)

/-- Divisibility can be tested in the splitting ring without changing the
valuation of an element of the orbit ring. -/
theorem block_dvd {k : ℕ} (x : block F u k) (hi : i ≤ k) :
    (p:block F u k)^i ∣ x ↔ (p:F.S.R k)^i ∣ x.val := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  · obtain ⟨v,hv,h⟩ := Subring.mem_map.mp x.property
    rw [← h,projection_dvd F.S F.hp hi]
    rintro ⟨w,rfl⟩
    refine ⟨⟨F.S.proj k w,Subring.mem_map.mpr ⟨w,orbit_saturated F u i w hv,rfl⟩⟩,?_⟩
    apply Subtype.ext
    rw [map_mul,map_pow,map_natCast] at h
    exact h.symm

theorem block_valuation (x : block F u a) (hi : i < a) :
    HasVal p x i ↔ HasVal p x.val i := by
  rw [HasVal,HasVal,block_dvd F u x hi.le,block_dvd F u x hi]

theorem block_val_lt (x : block F u a) (hx : HasVal p x i) : i < a := by
  by_contra! h
  obtain ⟨y,e⟩ := hx.1
  apply hx.ne_zero
  apply Subtype.ext
  rw [e]
  have nil := (F.S.co.drop F.hp.pos a).nil
  have hz : (p:F.S.R a)^i = 0 := by
    rw [← Nat.add_sub_of_le h,pow_add,nil,zero_mul]
  change (p:F.S.R a)^i*y.val = 0
  rw [hz,zero_mul]

theorem block_period (x : block F u a) (hx : HasVal p x i) :
    let y := 1 + blockRoot F u a
    let k := orderOf (1 + blockRoot F u (a-i))
    0 < k ∧ (F.param u).base ∣ k ∧ minimalPeriod (fun z => y*z) x = k ∧
      ∀ d, IsPeriodicPt (fun z => y*z) d x ↔ k ∣ d := by
  have hi := block_val_lt F u x hx
  have h := retained F u ((block_valuation F u x hi).mp hx)
  have ho : orderOf (1 + blockRoot F u (a-i)) =
      orderOf (1 + (F.Z (a-i)).val u.val.1) :=
    (orderOf_injective (block F u (a-i)).subtype.toMonoidHom
      (fun _ _ e => Subtype.ext e) _).symm
  have ht (d : ℕ) :
      IsPeriodicPt (fun z => (1 + blockRoot F u a)*z) d x ↔
      IsPeriodicPt (fun z => (1 + (F.Z a).val u.val.1)*z) d x.val := by
    have sem : Semiconj (fun v : block F u a => v.val)
        (fun z => (1 + blockRoot F u a)*z) (fun z => (1 + (F.Z a).val u.val.1)*z) :=
      fun _ => rfl
    exact ⟨fun ret => ret.map sem,fun ret => Subtype.ext ((sem.iterate_right d x).trans ret)⟩
  dsimp only
  rw [ho,minimalPeriod_eq_minimalPeriod_iff.mpr ht]
  exact ⟨h.1,h.2.1,h.2.2.1,fun d => (ht d).trans (h.2.2.2 d)⟩

theorem block_nonzero (x : block F u a) (nx : x ≠ 0) :
    ∃ i < a, HasVal p x i ∧
      minimalPeriod (fun z => (1 + blockRoot F u a)*z) x =
        orderOf (1 + blockRoot F u (a-i)) := by
  obtain ⟨i,h,_⟩ := valuation_exists F.S F.hp (x := x.val) (fun e => nx (Subtype.ext e))
  have lt := (valuation_factor F.S F.hp h).1
  have val := (block_valuation F u x lt).mpr h
  exact ⟨i,lt,val,(block_period F u x val).2.2.1⟩

def rootComponent : Word (p^a) F.b →+ F.S.R a where
  toFun x := coordinates F.S F.hp F.Z x u.val.1
  map_zero' := by
    simp [coordinates]
    exact congrFun (map_zero (tame (F.Z a))) u.val.1
  map_add' x y := by
    have eq : (fun j => scalarIn (F.S.co.drop F.hp.pos a).nil ((x+y) j)) =
        (fun j => scalarIn (F.S.co.drop F.hp.pos a).nil (x j)) +
        (fun j => scalarIn (F.S.co.drop F.hp.pos a).nil (y j)) :=
      funext fun _ => map_add _ _ _
    rw [coordinates,eq,map_add,Pi.add_apply]
    rfl

theorem component_in_block (x : Word (p^a) F.b) :
    rootComponent F u x ∈ block F u a := by
  let _ : NeZero p := ⟨F.hp.ne_zero⟩
  change ∑ j : ZMod F.b, (F.Z a).val u.val.1 ^ j.val *
    scalarIn (F.S.co.drop F.hp.pos a).nil (x (-j)) ∈ block F u a
  apply Subring.sum_mem
  intro j _
  apply Subring.mul_mem _ (Subring.pow_mem _ (blockRoot F u a).property _)
  rw [← ZMod.natCast_zmod_val (x (-j)),map_natCast]
  exact ((x (-j)).val : block F u a).property

def projectionBlock : Word (p^a) F.b →+ block F u a :=
  (rootComponent F u).codRestrict _ (component_in_block F u)

theorem projection_step :
    Semiconj (projectionBlock F u) step (fun z => (1+blockRoot F u a)*z) :=
  fun x => Subtype.ext (coordinates_step F.S F.hp F.Z x u.val.1)

/-- The generator acts by shifting the input. Closure under composition,
addition and negation then gives every polynomial in that generator. -/
theorem action_of_polynomial (v : F.S.Limit)
    (hv : v ∈ Subring.closure ({zeta F u,zeta F u} : Set F.S.Limit)) :
    ∀ x : Word (p^a) F.b, ∃ y, rootComponent F u y =
      F.S.proj a v * rootComponent F u x := by
  induction hv using Subring.closure_induction with
  | mem v hv =>
    have ev : v = zeta F u := by simpa using hv
    subst v
    intro x
    refine ⟨step x - x,?_⟩
    rw [map_sub,show rootComponent F u (step x) =
      (1+(F.Z a).val u.val.1)*rootComponent F u x from
        coordinates_step F.S F.hp F.Z x u.val.1,add_mul,one_mul,add_sub_cancel_left]
    rfl
  | zero => exact fun _ => ⟨0,by rw [map_zero,map_zero,zero_mul]⟩
  | one => exact fun x => ⟨x,by rw [map_one,one_mul]⟩
  | add v w _ _ ih jh =>
    intro x
    obtain ⟨y,hy⟩ := ih x
    obtain ⟨z,hz⟩ := jh x
    exact ⟨y+z,by rw [map_add,hy,hz,map_add,add_mul]⟩
  | neg v _ ih =>
    intro x
    obtain ⟨y,hy⟩ := ih x
    exact ⟨-y,by rw [map_neg,hy,map_neg,neg_mul]⟩
  | mul v w _ _ ih jh =>
    intro x
    obtain ⟨z,hz⟩ := jh x
    obtain ⟨y,hy⟩ := ih z
    exact ⟨y,by rw [hy,hz,map_mul,mul_assoc]⟩

theorem projection_surjective : Surjective (projectionBlock F u) := by
  intro x
  obtain ⟨w,hw,e⟩ := Subring.mem_map.mp x.property
  obtain ⟨v,hv,dv⟩ := hw a
  have eq := (F.S.proj_kernel F.hp a _).mpr dv
  rw [map_sub,sub_eq_zero] at eq
  let δ : Word (p^a) F.b := fun j => if j = 0 then 1 else 0
  have one : rootComponent F u δ = 1 := by
    change ∑ j : ZMod F.b, (F.Z a).val u.val.1 ^ j.val *
      scalarIn (F.S.co.drop F.hp.pos a).nil (δ (-j)) = 1
    simp [δ]
  obtain ⟨y,hy⟩ := action_of_polynomial F u v hv δ
  rw [one,mul_one,← eq,e] at hy
  exact ⟨y,Subtype.ext hy⟩

theorem block_complete (x : block F u a) (nx : x ≠ 0) :
    ∃! i, HasVal p x i ∧ i < a ∧
      (let y := 1 + blockRoot F u a
       let k := orderOf (1 + blockRoot F u (a-i))
       0 < k ∧ (F.param u).base ∣ k ∧ minimalPeriod (fun z => y*z) x = k ∧
         ∀ d, IsPeriodicPt (fun z => y*z) d x ↔ k ∣ d) := by
  obtain ⟨i,hi,h,_⟩ := block_nonzero F u x nx
  exact ⟨i,⟨h,hi,block_period F u x h⟩,fun _ hj => hj.1.unique h⟩

/-- For s=0 the original spatial length equals the tame length. This
exhibits the orbit multiplier as a surjective factor on the original
labelled words, and computes every nonzero block period internally. -/
theorem unramified_orbit (hs : F.s = 0) :
    (∃ π : Word (p^a) n →+ block F u a,
      Surjective π ∧ Semiconj π step (fun z => (1 + blockRoot F u a)*z)) ∧
    ∀ x : block F u a, x ≠ 0 →
      ∃! i, HasVal p x i ∧ i < a ∧
        (let y := 1 + blockRoot F u a
         let k := orderOf (1 + blockRoot F u (a-i))
         0 < k ∧ (F.param u).base ∣ k ∧ minimalPeriod (fun z => y*z) x = k ∧
           ∀ d, IsPeriodicPt (fun z => y*z) d x ↔ k ∣ d) := by
  refine ⟨?_,block_complete F u⟩
  have hn : n = F.b := F.bn.trans (by rw [hs,pow_zero,mul_one])
  have transfer (l : ℕ) (e : l = F.b) : ∃ π : Word (p^a) l →+ block F u a,
      Surjective π ∧ Semiconj π step (fun z => (1 + blockRoot F u a)*z) := by
    subst l
    exact ⟨projectionBlock F u,projection_surjective F u,projection_step F u⟩
  exact transfer n hn

/-- The image of the completed coefficient ring at precision k really
is the quotient by the ideal generated by p^k in that ring. -/
def reduceBlock (k : ℕ) : orbitRing F u →+* block F u k :=
  ((F.S.proj k).comp (orbitRing F u).subtype).codRestrict _
    (fun x => Subring.mem_map.mpr ⟨_,x.2,rfl⟩)

theorem reduce_onto (k : ℕ) : Surjective (reduceBlock F u k) := by
  intro y
  obtain ⟨v,hv,e⟩ := Subring.mem_map.mp y.2
  exact ⟨⟨v,hv⟩,Subtype.ext e⟩

theorem reduce_kernel (k : ℕ) :
    Ideal.span {(p:orbitRing F u)^k} = RingHom.ker (reduceBlock F u k) := by
  ext y
  rw [Ideal.mem_span_singleton,RingHom.mem_ker]
  constructor
  · rintro ⟨v,rfl⟩
    apply Subtype.ext
    change F.S.proj k ((p:F.S.Limit)^k*v.val) = 0
    exact (F.S.proj_kernel F.hp k _).mpr (dvd_mul_right _ _)
  · intro h
    have h0 : F.S.proj k y.val = 0 := congrArg Subtype.val h
    obtain ⟨v,e⟩ := (F.S.proj_kernel F.hp k _).mp h0
    exact ⟨⟨v,orbit_saturated F u k _ (e ▸ y.property)⟩,Subtype.ext e⟩

def quotientBlock (k : ℕ) :
    (orbitRing F u ⧸ Ideal.span {(p:orbitRing F u)^k}) ≃+* block F u k :=
  (Ideal.quotEquivOfEq (reduce_kernel F u k)).trans
    (RingHom.quotientKerEquivOfSurjective (reduce_onto F u k))

theorem quotient_root (k : ℕ) :
    quotientBlock F u k (Ideal.Quotient.mk (Ideal.span {(p:orbitRing F u)^k})
      ⟨zeta F u,Orbit.left_mem _ _ _⟩) = blockRoot F u k := rfl

theorem every_valuation (hi : i < a) :
    ∃ x : Word (p^a) F.b,
      HasVal p (projectionBlock F u x) i ∧
      minimalPeriod (fun z => (1+blockRoot F u a)*z) (projectionBlock F u x) =
        orderOf (1+blockRoot F u (a-i)) := by
  obtain ⟨x,eq⟩ := projection_surjective F u ((p:block F u a)^i)
  have hv : HasVal p (projectionBlock F u x) i := by
    rw [eq,block_valuation F u _ hi]
    have h := projected_valuation F.S F.hp hi 1 isUnit_one
    rw [mul_one,map_pow,map_natCast] at h
    exact h
  exact ⟨x,hv,(block_period F u _ hv).2.2.1⟩

theorem multiplier_isUnit : IsUnit (1+blockRoot F u a) := by
  obtain ⟨x,h,_⟩ := every_valuation F u F.ha
  have hpos := (block_period F u _ h).1
  rw [Nat.sub_zero] at hpos
  let v := 1+blockRoot F u a
  apply IsUnit.of_mul_eq_one (v^(orderOf v-1))
  change v * v^(orderOf v-1) = 1
  rw [← pow_succ',Nat.sub_add_cancel hpos,pow_orderOf_eq_one]

end OrbitRing

section Automorphism
open RegularCycle
variable {G : Type*} [AddCommGroup G] (f : G →+ G) (hd : 0 < d)

/-- The fixed subgroup of f^d is stable under f. The inverse there is f^(d-1). -/
def fixedAuto : AddAut (fixed f d) where
  toFun x := ⟨f x,stable_fixed f d 1 x x.2⟩
  invFun x := ⟨it f (d-1) x,stable_fixed f d (d-1) x x.2⟩
  left_inv x := by
    apply Subtype.ext
    change f^[d-1] (f x) = x
    rw [← iterate_succ_apply, Nat.succ_eq_add_one,Nat.sub_add_cancel hd]
    exact (mem_fixed f).mp x.2
  right_inv x := by
    apply Subtype.ext
    change f (f^[d-1] x) = x
    rw [← iterate_succ_apply' f,Nat.succ_eq_add_one,Nat.sub_add_cancel hd]
    exact (mem_fixed f).mp x.2
  map_add' x y := Subtype.ext (map_add f _ _)

theorem fixed_auto_iter (k : ℕ) (x : fixed f d) :
    ((k • fixedAuto f hd) x : G) = f^[k] x := by
  induction k with
  | zero => rw [zero_smul]; rfl
  | succ k ih =>
    rw [succ_nsmul',AddAut.coe_add,comp_apply,iterate_succ_apply']
    exact congrArg f ih

theorem fixed_auto_dvd (k : ℕ) :
    addOrderOf (fixedAuto f hd) ∣ k ↔
      ∀ x : G, IsPeriodicPt f d x → IsPeriodicPt f k x := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · intro h x hx
    let y : fixed f d := ⟨x,(mem_fixed f).mpr hx⟩
    change f^[k] y = y
    rw [← fixed_auto_iter f hd k y,h]
    rfl
  · intro h
    apply AddEquiv.ext
    intro x
    apply Subtype.ext
    rw [fixed_auto_iter]
    exact h x ((mem_fixed f).mp x.2)

theorem fixed_auto_order :
    addOrderOf (fixedAuto f hd) = d ↔ ∀ q : ℕ, q.Prime → q ∣ d →
      ∃ x : G, IsPeriodicPt f d x ∧ ¬ IsPeriodicPt f (d/q) x := by
  have dv : addOrderOf (fixedAuto f hd) ∣ d := (fixed_auto_dvd f hd d).mpr fun _ h => h
  constructor
  · intro eq q hq qd
    by_contra! h
    have small := (fixed_auto_dvd f hd (d/q)).mpr h
    rw [eq] at small
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hd qd) hq.pos)
      (Nat.div_lt_self hd hq.one_lt) small
  · intro test
    by_contra ne
    obtain ⟨q,hq,qd,e⟩ := proper_divisor_test dv ne
    obtain ⟨x,hx,move⟩ := test q hq qd
    exact move ((fixed_auto_dvd f hd _).mp e x hx)

end Automorphism

section Labelled
open RegularCycle

def endomorphism (m n : ℕ) : Word m n →+ Word m n where
  toFun := step
  map_zero' := (fixed_iff_zero _).mpr rfl
  map_add' := fun x y => iter_add 1 x y

abbrev Fix (m n d : ℕ) := fixed (endomorphism m n) d

theorem mem_fix {x : Word m n} : x ∈ Fix m n d ↔ IsPeriodicPt step d x :=
  mem_fixed (endomorphism m n)

theorem fix_card (m n d : ℕ) : Nat.card (Fix m n d) = fixedCount m n d :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_fix)

def ducciAuto (m n : ℕ) (hd : 0 < d) : AddAut (Fix m n d) :=
  fixedAuto (endomorphism m n) hd

theorem ducciAuto_apply (hd : 0 < d) (x : Fix m n d) :
    (ducciAuto m n hd x : Word m n) = step x := rfl

theorem ducciAuto_period (hd : 0 < d) (x : Fix m n d) :
    minimalPeriod (ducciAuto m n hd) x = minimalPeriod step (x : Word m n) := by
  have h : Semiconj (fun y : Fix m n d => (y : Word m n)) (ducciAuto m n hd) step :=
    fun y => ducciAuto_apply hd y
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro k
  exact ⟨fun ret => ret.map h,fun ret => Subtype.ext ((h.iterate_right k x).trans ret)⟩

theorem order_dvd_iff (m n : ℕ) (hd : 0 < d) (k : ℕ) :
    addOrderOf (ducciAuto m n hd) ∣ k ↔
      ∀ x : Word m n, IsPeriodicPt step d x → IsPeriodicPt step k x :=
  fixed_auto_dvd (endomorphism m n) hd k

theorem order_dvd (m n : ℕ) (hd : 0 < d) : addOrderOf (ducciAuto m n hd) ∣ d :=
  (order_dvd_iff m n hd d).mpr fun _ h => h

variable [NeZero m] [NeZero n]

/-- In the additive group of automorphisms, addition denotes composition.
The order is d precisely when every prime divisor gives strict growth. -/
theorem order_prime_test (hd : 0 < d) :
    addOrderOf (ducciAuto m n hd) = d ↔
    ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by
  rw [ducciAuto,fixed_auto_order]
  exact forall_congr' fun q => forall_congr' fun _ => forall_congr' fun qd =>
    (fixed_growth_iff (m := m) (n := n) (Nat.div_dvd_of_dvd qd)).symm

/-- The regular cycle on the fixed subgroup, even when its order is
a proper divisor of d. The proof uses the certified prime test on words. -/
theorem regular_cycle (m n : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    ∃ x : Fix m n d, minimalPeriod (ducciAuto m n hd) x = addOrderOf (ducciAuto m n hd) := by
  let k := addOrderOf (ducciAuto m n hd)
  have kd : k ∣ d := order_dvd m n hd
  have hk := Nat.pos_of_dvd_of_pos kd hd
  have all : ∀ x : Word m n, IsPeriodicPt step d x → IsPeriodicPt step k x :=
    (order_dvd_iff m n hd k).mp dvd_rfl
  have test (q : ℕ) (hq : q.Prime) (qd : q ∣ k) : fixedCount m n (k/q) < fixedCount m n k := by
    rw [fixed_growth_iff (Nat.div_dvd_of_dvd qd)]
    by_contra! h
    have small : k ∣ k/q := (order_dvd_iff m n hd _).mpr fun x ret => h x (all x ret)
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hk qd) hq.pos)
      (Nat.div_lt_self hk hq.one_lt) small
  obtain ⟨x,per⟩ := (period_prime_test hk).mpr test
  have ret : IsPeriodicPt step d x :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (per.2.symm ▸ kd)
  exact ⟨⟨x,mem_fix.mpr ret⟩,(ducciAuto_period hd _).trans per.2⟩

theorem exact_order_iff (hd : 0 < d) :
    addOrderOf (ducciAuto m n hd) = d ↔ ∃ x : Word m n, ExactPeriod x d := by
  constructor
  · intro eq
    obtain ⟨x,hx⟩ := regular_cycle m n hd
    exact ⟨x,hd,(ducciAuto_period hd x).symm.trans (hx.trans eq)⟩
  · rintro ⟨x,hx⟩
    have h := ((order_dvd_iff m n hd _).mp dvd_rfl x hx.returns).minimalPeriod_dvd
    rw [hx.2] at h
    exact Nat.dvd_antisymm (order_dvd m n hd) h

theorem order_orbit_iff (hd : 0 < d) :
    addOrderOf (ducciAuto m n hd) = d ↔ (tables m n).Occurs d :=
  (exact_order_iff hd).trans (Tables.period_iff _ d)

theorem joint_order_iff (hd : 0 < d) (h : ℕ) :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧ addOrderOf (ducciAuto m n hd) = d := by
  rw [joint_prime_support, order_prime_test hd]
  exact and_congr_right fun _ => and_iff_right hd

end Labelled

end
end Ducci.UnramifiedPeriod
