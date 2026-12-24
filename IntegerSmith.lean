module
public import BaseRecovery

@[expose] public section

namespace Ducci.IntegerSmith
noncomputable section
open BaseRecovery Finset

/-!
Integer Smith coordinates for additive maps between free groups of the
same finite rank. A nonzero entry of least absolute value under independent
changes of basis divides every entry. Eliminating that pivot preserves its
divisibility in the smaller problem.
-/

variable {n r a s : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Change (n : ℕ) := Vec n ≃+ Vec n
abbrev Endo (n : ℕ) := Vec n →+ Vec n

def unitVec (j : Fin n) : Vec n := fun i => if i = j then 1 else 0

def matrix (g : Endo n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => g (unitVec j) i

theorem expansion (x : Vec n) : (∑ j, x j • unitVec j) = x := by
  funext i
  simp [unitVec]

theorem matrix_action (g : Endo n) (x : Vec n) : (matrix g).mulVec x = g x := by
  conv_rhs => rw [← expansion x,map_sum]
  funext i
  simp only [Finset.sum_apply]
  change (∑ j, g (unitVec j) i * x j) = _
  exact sum_congr rfl fun j _ => by rw [map_zsmul,Pi.smul_apply,smul_eq_mul,mul_comm]

def transform (f : Endo n) (u v : Change n) : Endo n :=
  v.toAddMonoidHom.comp (f.comp u.toAddMonoidHom)

def bound (a : ℕ) (g : Endo n) : Prop :=
  ∀ (u v : Change n) (i j : Fin n), v (g (u (unitVec j))) i ≠ 0 →
    a ≤ (v (g (u (unitVec j))) i).natAbs

theorem bound.change {g : Endo n} (h : bound a g) (u v : Change n) :
    bound a (transform g u v) :=
  fun l m => h (l.trans u) (v.trans m)

def swap (j : Fin (r+1)) : Change (r+1) :=
  ⟨Equiv.arrowCongr (Equiv.swap 0 j).symm (Equiv.refl ℤ),fun _ _ => rfl⟩

theorem swap_unit (j : Fin (r+1)) : swap j (unitVec 0) = unitVec j := by
  funext i
  change (if Equiv.swap 0 j i = 0 then (1:ℤ) else 0) = _
  simp [← Equiv.eq_symm_apply,unitVec]

def flip (b : ℤ) (n : ℕ) : Change n :=
  if 0 ≤ b then AddEquiv.refl _ else
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add }

theorem flip_value (x : Vec n) (i : Fin n) : flip (x i) n x i = ((x i).natAbs:ℤ) := by
  unfold flip
  split
  · change x i = _
    omega
  · change -(x i) = _
    omega

theorem pivot (g : Endo (r+1)) (nz : ∃ x i, g x i ≠ 0) :
    ∃ (u v : Change (r+1)) (a : ℕ), 0 < a ∧
      transform g u v (unitVec 0) 0 = a ∧ bound a (transform g u v) := by
  classical
  let P := fun d : ℕ => 0 < d ∧ ∃ (u v : Change (r+1)) (i j : Fin (r+1)),
    (v (g (u (unitVec j))) i).natAbs = d
  have ex : ∃ d, P d := by
    obtain ⟨x,i,h⟩ := nz
    rw [← matrix_action] at h
    change (∑ j, g (unitVec j) i * x j) ≠ 0 at h
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h
    have hn := left_ne_zero_of_mul hj
    exact ⟨_,Int.natAbs_pos.mpr hn,AddEquiv.refl _,AddEquiv.refl _,i,j,rfl⟩
  let d := Nat.find ex
  have low : bound d g := fun u v i j h =>
    Nat.find_min' ex ⟨Int.natAbs_pos.mpr h,u,v,i,j,rfl⟩
  obtain ⟨hd,u,v,i,j,he⟩ := Nat.find_spec ex
  let y := swap i (v (g (u (unitVec j))))
  refine ⟨(swap j).trans u,v.trans ((swap i).trans (flip (y 0) _)),d,hd,?_,low.change _ _⟩
  change flip (y 0) _ (swap i (v (g (u (swap j (unitVec 0)))))) 0 = _
  rw [swap_unit]
  have eq : y 0 = v (g (u (unitVec j))) i := by
    change v (g (u (unitVec j))) (Equiv.swap 0 i 0) = _
    rw [Equiv.swap_apply_left]
  exact (flip_value y 0).trans (by rw [eq,he])

def shear (i j : Fin n) (_h : i ≠ j) (q : ℤ) : Change n where
  toFun x k := if k=i then x k + q*x j else x k
  invFun x k := if k=i then x k - q*x j else x k
  left_inv x := by funext k; by_cases e : k=i <;> simp [e,_h.symm]
  right_inv x := by funext k; by_cases e : k=i <;> simp [e,_h.symm]
  map_add' x y := by
    funext k
    by_cases e : k=i <;> simp [e,mul_add]
    ring

theorem shear_unit {i j : Fin n} (h : i ≠ j) (q : ℤ) :
    shear i j h q (unitVec j) = unitVec j + q • unitVec i := by
  funext k
  change (if k=i then unitVec j k + q*unitVec j j else unitVec j k) = _
  by_cases e : k=i <;> simp [unitVec,e]

theorem minimal_dvd (ha : 0 < a) (x : ℤ)
    (h : ∀ q : ℤ, x+q*a ≠ 0 → a ≤ (x+q*a).natAbs) : (a:ℤ) ∣ x := by
  have id : x + -(x/a)*a = x%a := by rw [neg_mul,← sub_eq_add_neg,mul_comm,Int.emod_def]
  have hq := h (-(x/a))
  rw [id] at hq
  have hb : (0:ℤ) < a := by omega
  have e : x%a = 0 := by
    by_contra ne
    have lo := Int.emod_nonneg x hb.ne'
    have hi := Int.emod_lt_of_pos x hb
    have := hq ne
    omega
  exact Int.dvd_of_emod_eq_zero e

theorem first_row (g : Endo (r+1)) (ha : 0 < a) (eq : g (unitVec 0) 0 = a)
    (h : bound a g) (j : Fin (r+1)) : (a:ℤ) ∣ g (unitVec j) 0 := by
  by_cases e : 0 = j
  · rw [← e,eq]
  apply minimal_dvd ha
  intro q
  have t := h (shear 0 j e q) (AddEquiv.refl _) 0 j
  rw [shear_unit,map_add,map_zsmul] at t
  simpa only [AddEquiv.refl_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq] using t

theorem first_column (g : Endo (r+1)) (ha : 0 < a) (eq : g (unitVec 0) 0 = a)
    (h : bound a g) (i : Fin (r+1)) : (a:ℤ) ∣ g (unitVec 0) i := by
  by_cases e : i = 0
  · rw [e,eq]
  apply minimal_dvd ha
  intro q
  have t := h (AddEquiv.refl _) (shear i 0 e q) i 0
  simpa [shear,eq] using t

theorem all_entries (g : Endo (r+1)) (ha : 0 < a) (eq : g (unitVec 0) 0 = a)
    (h : bound a g) (i j : Fin (r+1)) : (a:ℤ) ∣ matrix g i j := by
  by_cases e : i = 0
  · subst i
    exact first_row g ha eq h j
  obtain ⟨q,hq⟩ := first_column g ha eq h i
  let v := (shear i 0 e (-q)).trans (shear 0 i (Ne.symm e) 1)
  have ev (x : Vec (r+1)) : v x 0 = x 0 + (x i + -q*x 0) := by simp [v,shear,Ne.symm e]
  have et : transform g (AddEquiv.refl _) v (unitVec 0) 0 = a := by
    change v (g (unitVec 0)) 0 = a
    rw [ev,eq,hq]
    ring
  have dv := first_row _ ha et (h.change _ _) j
  change (a:ℤ) ∣ v (g (unitVec j)) 0 at dv
  rw [ev] at dv
  have d := first_row g ha eq h j
  exact (dvd_add_left (dvd_mul_of_dvd_right d (-q))).mp ((dvd_add_right d).mp dv)

def coordinates (g : Endo n) (xs : List ℕ) : Prop :=
  xs.length = n ∧ ∃ u v : Vec n ≃+ Vec xs.length,
    ∀ x i, v (g x) i = (xs.get i:ℤ) * u x i

theorem restore (g : Endo n) (u v : Change n) (xs : List ℕ)
    (h : coordinates (transform g u v) xs) : coordinates g xs := by
  obtain ⟨len,l,m,h⟩ := h
  refine ⟨len,u.symm.trans l,v.trans m,fun x i => ?_⟩
  have e := h (u.symm x) i
  change m (v (g (u (u.symm x)))) i = _ at e
  rw [u.apply_symm_apply] at e
  exact e

theorem zero_coordinates (g : Endo n) (z : ∀ x i, g x i = 0) :
    coordinates g (List.replicate n 0) := by
  have len : (List.replicate n (0:ℕ)).length = n := List.length_replicate
  let e : Vec n ≃+ Vec (List.replicate n (0:ℕ)).length :=
    ⟨Equiv.arrowCongr (finCongr len.symm) (Equiv.refl ℤ),fun _ _ => rfl⟩
  refine ⟨len,e,e,fun x i => ?_⟩
  rw [show g x = 0 from funext (z x),map_zero]
  simp

theorem extend (g : Endo (r+1)) (B : Matrix (Fin (r+1)) (Fin (r+1)) ℤ)
    (u : IsUnit (B 0 0)) (factor : ∀ i j, matrix g i j = a * B i j)
    (c : Fin r → ℤ) (col : ∀ i : Fin r, matrix g i.succ 0 = c i * matrix g 0 0)
    {es : List ℕ}
    (tail : coordinates (Diagonal.remainderMatrix (matrix g) c).mulVecLin.toAddMonoidHom es) :
    coordinates g (a::es) := by
  obtain ⟨len,s,t,diag⟩ := tail
  let concat := Fin.consEquiv (fun _ : Fin (es.length + 1) => ℤ)
  let U := (Diagonal.input B u).trans
    ((Equiv.prodCongr (Equiv.refl _) s.toEquiv).trans concat)
  let V := (Diagonal.output c).trans
    ((Equiv.prodCongr (Equiv.refl _) t.toEquiv).trans concat)
  have addU (x y : Vec (r+1)) : U (x+y) = U x + U y := by
    funext i
    cases i using Fin.cases with
    | zero => exact congrFun (Matrix.mulVec_add B x y) 0
    | succ i => exact congrFun (map_add s (Fin.tail x) (Fin.tail y)) i
  have addV (x y : Vec (r+1)) : V (x+y) = V x + V y := by
    have sheared : (Diagonal.output c (x+y)).2 =
        (Diagonal.output c x).2 + (Diagonal.output c y).2 := by
      funext i
      change x i.succ + y i.succ - c i * (x 0 + y 0) =
        (x i.succ - c i * x 0) + (y i.succ - c i * y 0)
      ring
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change t (Diagonal.output c (x+y)).2 i =
        t (Diagonal.output c x).2 i + t (Diagonal.output c y).2 i
      rw [sheared,map_add]
      rfl
  refine ⟨by simp [len],⟨U,addU⟩,⟨V,addV⟩,fun x i => ?_⟩
  rw [← matrix_action]
  change Fin (es.length+1) at i
  cases i using Fin.cases with
  | zero =>
    change (∑ j, matrix g 0 j * x j) = (a:ℤ) * ∑ j, B 0 j * x j
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [factor,mul_assoc]
  | succ i =>
    change t (Diagonal.output c ((matrix g).mulVec x)).2 i =
      (es.get i:ℤ) * s (Fin.tail x) i
    rw [Diagonal.eliminate _ _ col]
    exact diag _ _

def sorted (s : ℕ) (g : Endo n) : Prop :=
  ∃ (k z : ℕ) (d : Fin k → ℕ), (∀ i, d i ≠ 0) ∧ (∀ i, s ∣ d i) ∧
    (∀ i j, i < j → d i ∣ d j) ∧
    coordinates g (List.ofFn d ++ List.replicate z 0)

theorem sorted_cons {g : Endo (r+1)} {f : Endo r} (ha : 0 < a) (sa : s ∣ a)
    (lift : ∀ xs, coordinates f xs → coordinates g (a::xs)) (h : sorted a f) :
    sorted s g := by
  obtain ⟨k,z,d,pos,dv,ord,c⟩ := h
  let e : Fin (k+1) → ℕ := Fin.cons a d
  refine ⟨k+1,z,e,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ha.ne'
    | succ i => exact pos i
  · intro i
    cases i using Fin.cases with
    | zero => exact sa
    | succ i => exact sa.trans (dv i)
  · intro i j h
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ h).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact dv j
      | succ i => exact ord i j (Fin.succ_lt_succ_iff.mp h)
  · rw [List.ofFn_succ,List.cons_append]
    exact lift _ c

theorem sorted_zero (s : ℕ) (g : Endo n) (h : ∀ x i, g x i = 0) : sorted s g := by
  refine ⟨0,n,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
  simpa using zero_coordinates g h

/-- Divisibility by an earlier pivot survives independent basis changes. -/
theorem sorted_exists (g : Endo n) (s : ℕ) (div : ∀ x i, (s:ℤ) ∣ g x i) :
    sorted s g := by
  classical
  induction n generalizing s with
  | zero => exact sorted_zero s g fun _ i => i.elim0
  | succ r ih =>
    by_cases nz : ∃ x i, g x i ≠ 0
    · obtain ⟨u,v,a,ha,eq,h⟩ := pivot g nz
      let f := transform g u v
      have sa : s ∣ a := by
        choose w hw using div (u (unitVec 0))
        have e : g (u (unitVec 0)) = (s:ℤ) • w := funext hw
        apply Int.natCast_dvd_natCast.mp
        change v (g (u (unitVec 0))) 0 = a at eq
        rw [← eq,e,map_zsmul,Pi.smul_apply,smul_eq_mul]
        exact dvd_mul_right _ _
      choose b hb using all_entries f ha eq h
      let B := Matrix.of b
      have factor (i j) : matrix f i j = (a:ℤ) * B i j := hb i j
      have one : B 0 0 = 1 := by
        apply mul_left_cancel₀ (show (a:ℤ) ≠ 0 by omega)
        rw [← factor,mul_one]
        exact eq
      let c : Fin r → ℤ := fun i => B i.succ 0
      have col (i : Fin r) : matrix f i.succ 0 = c i * matrix f 0 0 := by
        rw [factor,factor,one,mul_one,mul_comm]
      let M := Diagonal.remainderMatrix (matrix f) c
      have next (x : Vec r) (i : Fin r) : (a:ℤ) ∣ M.mulVecLin.toAddMonoidHom x i := by
        change (a:ℤ) ∣ ∑ j, (matrix f i.succ j.succ - c i * matrix f 0 j.succ) * x j
        refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (dvd_sub ?_ ?_) _
        · exact ⟨_,factor _ _⟩
        · exact dvd_mul_of_dvd_right ⟨_,factor _ _⟩ _
      exact sorted_cons ha sa (fun xs hxs =>
        restore g u v _ (extend f B (one.symm ▸ isUnit_one) factor c col hxs))
        (ih _ _ next)
    · exact sorted_zero s g fun x i => of_not_not fun h => nz ⟨x,i,h⟩

/-- Smith coordinates over the integers, with nonnegative entries and
all zero entries at the end. -/
theorem integer_coordinates (g : Endo n) :
    ∃ (k z : ℕ) (d : Fin k → ℕ), (∀ i, d i ≠ 0) ∧
      (∀ i j, i < j → d i ∣ d j) ∧ coordinates g (List.ofFn d ++ List.replicate z 0) := by
  obtain ⟨k,z,d,h,_,ord,c⟩ := sorted_exists g 1 (by simp)
  exact ⟨k,z,d,h,ord,c⟩

def stepHom (n : ℕ) : (ZMod n → ℤ) →+ (ZMod n → ℤ) where
  toFun := integerStep
  map_zero' := by funext i; exact zero_add (0:ℤ)
  map_add' x y := by funext i; exact add_add_add_comm _ _ _ _

def difference (n d : ℕ) : (ZMod n → ℤ) →+ (ZMod n → ℤ) where
  toFun x := integerStep^[d] x - x
  map_zero' := by
    have h : Function.IsFixedPt (stepHom n) 0 := map_zero _
    exact sub_eq_zero.mpr (h.isPeriodicPt d)
  map_add' x y := by
    have add (k : ℕ) : integerStep^[k] (x+y) = integerStep^[k] x + integerStep^[k] y := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply',ih]
        exact map_add (stepHom n) _ _
    rw [add,add_sub_add_comm]

/-- Existence in precisely the integral coordinates used for reconstruction. -/
theorem return_diagonal (n d : ℕ) [NeZero n] :
    ∃ (k z : ℕ) (a : Fin k → ℕ), (∀ i, a i ≠ 0) ∧ (∀ i j, i < j → a i ∣ a j) ∧
      Diagonal n d (List.ofFn a ++ List.replicate z 0) := by
  let e := reverseWord n
  let g : Endo n := e.toAddMonoidHom.comp ((difference n d).comp e.symm.toAddMonoidHom)
  obtain ⟨k,z,a,h,ord,len,u,v,diag⟩ := integer_coordinates g
  refine ⟨k,z,a,h,ord,len,e.trans u,e.trans v,fun x i => ?_⟩
  have q := diag (e x) i
  change v (e (difference n d (e.symm (e x)))) i = _ at q
  rw [e.symm_apply_apply] at q
  exact q

open UniformReturn

/-- The modular recipe gives an actual integral diagonal and its product,
including in the singular case. -/
theorem reconstructed (n d : ℕ) [NeZero n] [NeZero d] :
    let F := reducedF n d
    let G := reducedG n d
    let R := (monicResultant F G (reduced_monic n d)).natAbs
    let z := (common ℤ n d).natDegree
    let xs := rebuild R F.natDegree z (fun p => table p n d)
    R ≠ 0 ∧ Diagonal n d xs ∧ ∃ a : Fin F.natDegree → ℕ,
      (∀ i, a i ≠ 0) ∧ (∀ i j, i < j → a i ∣ a j) ∧ R = ∏ i, a i ∧
      xs = List.ofFn a ++ List.replicate z 0 := by
  obtain ⟨k,z,a,pos,ord,diag⟩ := return_diagonal n d
  obtain ⟨hz,hk⟩ := diagonal_rank a pos diag
  subst k z
  obtain ⟨ne,eq⟩ := integer_formula a pos ord diag
  exact ⟨ne,eq.symm ▸ diag,a,pos,ord,resultant_product a pos diag,eq⟩

theorem return_injective (n d : ℕ) [NeZero n] [NeZero d] :
    Function.Injective (fun x : ZMod n → ℤ => integerStep^[d] x - x) ↔ ¬ singular n d := by
  obtain ⟨k,z,a,pos,_,diag⟩ := return_diagonal n d
  have hz := (diagonal_rank a pos diag).1
  rw [common_degree] at hz
  obtain ⟨_,u,v,h⟩ := diag
  constructor
  · intro hi hs
    rw [ite_eq_left hs] at hz
    let xs := List.ofFn a ++ List.replicate z 0
    have len : xs.length = k + z := by simp [xs]
    let i : Fin xs.length := ⟨k, by omega⟩
    have ei : xs.get i = 0 := by
      simp [xs,i]
    have ne : unitVec i ≠ 0 := by
      intro e
      have := congrFun e i
      simp [unitVec] at this
    apply ne
    rw [← u.apply_symm_apply (unitVec i),← map_zero u]
    apply congrArg u
    apply hi
    apply v.injective
    funext j
    change v (integerStep^[d] _ - _) j = v (integerStep^[d] _ - _) j
    rw [h,h,u.apply_symm_apply,map_zero]
    by_cases e : j = i
    · subst j
      change (xs.get i:ℤ) * _ = (xs.get i:ℤ) * _
      rw [ei]
      simp
    · simp [unitVec,e]
  · intro hs x y e
    rw [ite_eq_right hs] at hz
    apply u.injective
    funext i
    have nz : ((List.ofFn a ++ List.replicate z 0).get i : ℤ) ≠ 0 := by
      intro ne
      have mem := List.get_mem (List.ofFn a ++ List.replicate z 0) i
      rw [Int.natCast_eq_zero.mp ne] at mem
      simp [hz,pos] at mem
    apply mul_left_cancel₀ nz
    rw [← h,← h]
    exact congrArg (fun x => v x i) e

end
end Ducci.IntegerSmith
