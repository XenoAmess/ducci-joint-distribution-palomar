module

public import Ducci
public import Splitting

@[expose] public section

namespace Ducci
noncomputable section
open Function Finset

/-! Simultaneous Smith coordinates for a compatible matrix tower. A single
index list, with `none` denoting a zero diagonal entry, works at every positive
precision. Division takes place in the tower before the rank reduction. -/

namespace Diagonal

abbrev Level (p a : ℕ) := ZMod (p^a)

variable {p : ℕ} {I : Type*}

def Compatible (A : ∀ a, Matrix I I (Level p a)) : Prop :=
  ∀ a i j, primeDrop p a (A (a+1) i j) = A a i j

/-- If an entry vanishes in precision `k`, divide its whole family by `p^k`.
Each new coefficient comes from a higher level, including the last digit. -/
theorem divide (hp : p.Prime) (k : ℕ) (x : ∀ a, Level p a)
    (comp : ∀ a, primeDrop p a (x (a+1)) = x a) (zero : x k = 0) :
    ∃ y : ∀ a, Level p a, (∀ a, primeDrop p a (y (a+1)) = y a) ∧
      ∀ a, x a = p^k * y a := by
  induction k generalizing x with
  | zero => exact ⟨x,comp,fun a => by simp⟩
  | succ k ih =>
    have low (i : ℕ) (hi : i ≤ k+1) : x i = 0 := by
      induction hi using Nat.decreasingInduction with
      | self => exact zero
      | of_succ i _ h => rw [← comp i, h, map_zero]
    have div (a : ℕ) : (p : Level p a) ∣ x a := by
      cases a with
      | zero => rw [low _ (Nat.zero_le _)]; exact dvd_zero _
      | succ a =>
        exact tower_dvd_at_one (R := Level p) (π := primeDrop p) (prime_digitDrop hp.pos)
          hp (by decide) (prime_one_field hp) x comp (low _ (by omega)) a
    obtain ⟨z,⟨cz,ez⟩,_⟩ := divided_coordinate (R := Level p) (π := primeDrop p)
      (prime_digitDrop hp.pos) x comp div
    have zk : z k = 0 := by
      rw [← cz k, ← primeDrop_ann hp.pos, ← ez, zero]
    obtain ⟨y, cy, ey⟩ := ih z cz zk
    refine ⟨y, cy, fun a => ?_⟩
    rw [ez, ey, pow_succ', mul_assoc]

/-- A nonzero tower has a common power of `p` whose removal exposes a unit
pivot at precision one. -/
theorem common_factor (hp : p.Prime) (A : ∀ a, Matrix I I (Level p a)) (comp : Compatible A)
    (nz : ∃ k, ∃ i j, A (k+1) i j ≠ 0) :
    ∃ (k : ℕ) (B : ∀ a, Matrix I I (Level p a)), Compatible B ∧
      (∀ a i j, A a i j = p^k * B a i j) ∧ ∃ i j, B 1 i j ≠ 0 := by
  classical
  let k := Nat.find nz
  have zero (i j : I) : A k i j = 0 := by
    cases e : k with
    | zero =>
        exact precision_zero_eq (R := Level p) (π := primeDrop p)
          (prime_digitDrop hp.pos 0) _
    | succ t =>
        exact of_not_not fun ne => Nat.find_min nz
          (show t < k by omega) ⟨i,j,ne⟩
  choose b cb eb using fun i j => divide hp k (fun a => A a i j)
    (fun a => comp a i j) (zero i j)
  let B := fun a => Matrix.of fun i j => b i j a
  have compat : Compatible B := fun a i j => cb i j a
  have value (a : ℕ) (i j : I) : A a i j = p^k * B a i j := eb i j a
  obtain ⟨i,j,ne⟩ := Nat.find_spec nz
  refine ⟨k, B, compat, value, i, j, ?_⟩
  intro h
  obtain ⟨v,_,hv⟩ := divide hp 1 (fun a => B a i j) (fun a => compat a i j) h
  apply ne
  change A (k+1) i j = 0
  have eq : B (k+1) i j = p^1 * v (k+1) := hv (k+1)
  rw [value, eq, ← mul_assoc, ← pow_add, (prime_digitDrop hp.pos k).2.2.1, zero_mul]

variable {r : ℕ}

section Pivot

variable {R : Type*} [CommRing R]

/-- The input head is the full pivot row applied to the vector. -/
def input (B : Matrix (Fin (r+1)) (Fin (r+1)) R) (u : IsUnit (B 0 0)) :
    (Fin (r+1) → R) ≃ R × (Fin r → R) where
  toFun x := (B.mulVec x 0, Fin.tail x)
  invFun z := Fin.cons ((↑(u.unit⁻¹) : R) * (z.1 - ∑ j : Fin r, B 0 j.succ * z.2 j)) z.2
  left_inv x := by
    funext i
    cases i using Fin.cases with
    | zero =>
      change ↑(u.unit⁻¹) * ((∑ j, B 0 j * x j) - ∑ j : Fin r, B 0 j.succ * x j.succ) = _
      rw [Fin.sum_univ_succ, add_sub_cancel_right]
      exact u.unit.inv_mul_cancel_left _
    | succ j => rfl
  right_inv z := by
    refine Prod.ext ?_ ?_
    · let x : Fin (r+1) → R :=
        Fin.cons ((↑(u.unit⁻¹) : R) * (z.1 - ∑ j : Fin r, B 0 j.succ * z.2 j)) z.2
      change (∑ j, B 0 j * x j) = z.1
      rw [Fin.sum_univ_succ]
      simp only [x, Fin.cons_zero, Fin.cons_succ]
      have hu (t : R) : B 0 0 * (↑(u.unit⁻¹) * t) = t := u.unit.mul_inv_cancel_left t
      rw [hu, sub_add_cancel]
    · exact funext fun j => rfl

/-- Eliminate the first column by shear on the output coordinates. -/
def output (c : Fin r → R) : (Fin (r+1) → R) ≃ R × (Fin r → R) where
  toFun y := (y 0, fun i => y i.succ - c i * y 0)
  invFun z := Fin.cons z.1 (fun i => z.2 i + c i * z.1)
  left_inv y := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp only [Fin.cons_succ, sub_add_cancel]
  right_inv z := by
    refine Prod.ext rfl ?_
    funext i
    simp only [Fin.cons_succ, Fin.cons_zero, add_sub_cancel_right]

def remainderMatrix (A : Matrix (Fin (r+1)) (Fin (r+1)) R) (c : Fin r → R) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => A i.succ j.succ - c i * A 0 j.succ

theorem eliminate (A : Matrix (Fin (r+1)) (Fin (r+1)) R) (c : Fin r → R)
    (col : ∀ i : Fin r, A i.succ 0 = c i * A 0 0) (x : Fin (r+1) → R) :
    (output c (A.mulVec x)).2 = (remainderMatrix A c).mulVec (Fin.tail x) := by
  funext i
  change (∑ j, A i.succ j * x j) - c i * (∑ j, A 0 j * x j) =
    ∑ j : Fin r, (A i.succ j.succ - c i * A 0 j.succ) * x j.succ
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun j => A 0 j * x j), col, mul_assoc,
    mul_add, add_sub_add_left_eq_sub, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [sub_mul, mul_assoc]

end Pivot

theorem pivot_step {a k : ℕ} (A B : Matrix (Fin (r+1)) (Fin (r+1)) (Level p a))
    (u : IsUnit (B 0 0)) (factor : ∀ i j, A i j = p^k * B i j)
    (c : Fin r → Level p a) (col : ∀ i : Fin r, A i.succ 0 = c i * A 0 0)
    {es : List (Option ℕ)} (tail : SmithCoordinates p a es (remainderMatrix A c).mulVec) :
    SmithCoordinates p a (some k :: es) A.mulVec := by
  obtain ⟨s,t,t0,diag⟩ := tail
  let concat := Fin.consEquiv (fun _ : Fin (es.length + 1) => Level p a)
  let U := (input B u).trans ((Equiv.prodCongr (Equiv.refl _) s).trans concat)
  let V := (output c).trans ((Equiv.prodCongr (Equiv.refl _) t).trans concat)
  refine ⟨U,V,?_,?_⟩
  · funext i
    change Fin (es.length+1) at i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change t (fun i => (0 : Level p a) - c i * 0) i = 0
      simp only [mul_zero,sub_zero]
      exact congrFun t0 i
  · intro x i
    change Fin (es.length+1) at i
    cases i using Fin.cases with
    | zero =>
      change (∑ j, A 0 j * x j) = (p : Level p a)^k * ∑ j, B 0 j * x j
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [factor, mul_assoc]
    | succ i =>
      change t (output c (A.mulVec x)).2 i = diagEntry p a (es.get i) * s (Fin.tail x) i
      rw [eliminate A c col, diag]

theorem reindex {a : ℕ} {J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I (Level p a)) (row col : J ≃ I) {es : List (Option ℕ)}
    (diag : SmithCoordinates p a es (A.submatrix row col).mulVec) :
    SmithCoordinates p a es A.mulVec := by
  obtain ⟨s,t,t0,H⟩ := diag
  let u := Equiv.arrowCongr col.symm (Equiv.refl (Level p a))
  let v := Equiv.arrowCongr row.symm (Equiv.refl (Level p a))
  refine ⟨u.trans s,v.trans t,t0,fun x i => ?_⟩
  have eq : v (A.mulVec x) = (A.submatrix row col).mulVec (u x) := by
    funext j
    exact (col.sum_comp (fun l => A (row j) l * x l)).symm
  change t (v (A.mulVec x)) i = diagEntry p a (es.get i) * s (u x) i
  rw [eq, H]

theorem zero_matrix {a : ℕ} (A : Matrix (Fin r) (Fin r) (Level p a))
    (zero : ∀ i j, A i j = 0) :
    SmithCoordinates p a (List.replicate r none) A.mulVec := by
  let es : List (Option ℕ) := List.replicate r none
  have len : es.length = r := List.length_replicate
  let u := Equiv.arrowCongr (finCongr len.symm) (Equiv.refl (Level p a))
  refine ⟨u,u,rfl,fun x i => ?_⟩
  have z : A.mulVec x = 0 := by
    funext j
    change ∑ k, A j k * x k = 0
    simp [zero]
  rw [z]
  have entry : (List.replicate r (none : Option ℕ)).get i = none := by simp
  rw [entry, diagEntry, Option.getD_none, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  rfl

/-- With a fixed pivot in the leading position, the row shear is uniquely
determined by the divided matrix, and so commutes with every reduction. -/
theorem pivot_tower (hp : p.Prime)
    (A B : ∀ a, Matrix (Fin (r+1)) (Fin (r+1)) (Level p a))
    (ca : Compatible A) (cb : Compatible B) (nz : B 1 0 0 ≠ 0) (k : ℕ)
    (factor : ∀ a i j, A a i j = p^k * B a i j) :
    ∃ T : ∀ a, Matrix (Fin r) (Fin r) (Level p a), Compatible T ∧
      ∀ a es, SmithCoordinates p a es (T a).mulVec →
        SmithCoordinates p a (some k :: es) (A a).mulVec := by
  have u (a : ℕ) : IsUnit (B a 0 0) := by
    have ua := tower_unit_at_one (R := Level p) (π := primeDrop p)
      (prime_digitDrop hp.pos) hp.pos (prime_one_field hp)
      (fun i => B i 0 0) (fun i => cb i 0 0) nz a
    rw [← cb a 0 0]
    exact ua.map (primeDrop p a)
  let c := fun (a : ℕ) (i : Fin r) => B a i.succ 0 * ↑((u a).unit⁻¹)
  have colB (a : ℕ) (i : Fin r) : B a i.succ 0 = c a i * B a 0 0 := by
    have h : (↑((u a).unit⁻¹) : Level p a) * B a 0 0 = 1 := (u a).unit.inv_mul
    unfold c
    rw [mul_assoc,h,mul_one]
  have colA (a : ℕ) (i : Fin r) : A a i.succ 0 = c a i * A a 0 0 := by
    rw [factor, factor, colB, mul_left_comm]
  have cc (a : ℕ) (i : Fin r) : primeDrop p a (c (a+1) i) = c a i := by
    apply (u a).mul_left_inj.mp
    rw [← colB, ← cb a 0 0, ← map_mul, ← colB, cb]
  refine ⟨fun a => remainderMatrix (A a) (c a), ?_,
    fun a _ tail => pivot_step (A a) (B a) (u a) (factor a) (c a) (colA a) tail⟩
  intro a i j
  unfold Compatible at ca
  simp only [remainderMatrix, Matrix.of_apply, map_sub, map_mul, ca, cc]

theorem fin_tower (hp : p.Prime) (r : ℕ)
    (A : ∀ a, Matrix (Fin r) (Fin r) (Level p a)) (ca : Compatible A) :
    ∃ es : List (Option ℕ), es.length = r ∧ ∀ a, SmithCoordinates p a es (A a).mulVec := by
  classical
  induction r with
  | zero =>
    exact ⟨[], rfl, fun a => zero_matrix (A a) (fun i => Fin.elim0 i)⟩
  | succ r ih =>
    by_cases nz : ∃ k, ∃ i j, A (k+1) i j ≠ 0
    · obtain ⟨k,B,cb,factor,i,j,h⟩ := common_factor hp A ca nz
      let row := Equiv.swap 0 i
      let col := Equiv.swap 0 j
      let M := fun a => (A a).submatrix row col
      let N := fun a => (B a).submatrix row col
      have pivot : N 1 0 0 ≠ 0 := by
        change B 1 (row 0) (col 0) ≠ 0
        simpa only [row,col,Equiv.swap_apply_left] using h
      obtain ⟨T,ct,step⟩ := pivot_tower hp M N
        (fun a x y => ca a (row x) (col y)) (fun a x y => cb a (row x) (col y))
        pivot k (fun a x y => factor a (row x) (col y))
      obtain ⟨es,len,diag⟩ := ih T ct
      exact ⟨some k :: es, by simp [len], fun a =>
        reindex (A a) row col (step a es (diag a))⟩
    · refine ⟨List.replicate (r+1) none,List.length_replicate,fun a =>
        zero_matrix (A a) (fun i j => ?_)⟩
      cases a with
      | zero =>
        exact precision_zero_eq (R := Level p) (π := primeDrop p)
          (prime_digitDrop hp.pos 0) _
      | succ a => exact of_not_not fun h => nz ⟨a,i,j,h⟩

end Diagonal

/-- Every compatible tower of square matrices over the standard residue rings
has a diagonal presentation of the original width at all precisions. -/
theorem matrix_smith_tower {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (A : ∀ a, Matrix I I (ZMod (p^a)))
    (comp : ∀ a i j, primeDrop p a (A (a+1) i j) = A a i j) :
    ∃ es : List (Option ℕ), es.length = Fintype.card I ∧
      ∀ a, SmithCoordinates p a es (A a).mulVec := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨es,len,diag⟩ := Diagonal.fin_tower hp (Fintype.card I)
    (fun a => (A a).submatrix e e) (fun a i j => comp a (e i) (e j))
  exact ⟨es,len,fun a => Diagonal.reindex (A a) e e (diag a)⟩

/-- On the standard coordinates even additivity suffices, since every base
scalar is represented by a natural number. -/
theorem additive_smith_tower {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (T : ∀ a, (I → ZMod (p^a)) →+ (I → ZMod (p^a)))
    (comp : ∀ a x i, primeDrop p a (T (a+1) x i) = T a (fun j => primeDrop p a (x j)) i) :
    ∃ es : List (Option ℕ), es.length = Fintype.card I ∧
      ∀ a, SmithCoordinates p a es (T a) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let basis (a : ℕ) (i : I) : I → ZMod (p^a) := fun j => if j = i then 1 else 0
  let A := fun a => Matrix.of fun i j => T a (basis a j) i
  have ca (a : ℕ) (i j : I) : primeDrop p a (A (a+1) i j) = A a i j := by
    change primeDrop p a (T (a+1) (basis (a+1) j) i) = T a (basis a j) i
    rw [comp]
    simp only [basis, apply_ite (primeDrop p a), map_one, map_zero]
  have eq (a : ℕ) : ⇑(T a) = (A a).mulVec := by
    funext x i
    have expansion : x = ∑ j : I, (x j).val • basis a j := by
      funext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, basis]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val,
        mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
    conv_lhs => rw [expansion, map_sum, Finset.sum_apply]
    change _ = ∑ j, T a (basis a j) i * x j
    exact sum_congr rfl fun j _ => by
      rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  obtain ⟨es,len,diag⟩ := matrix_smith_tower hp A ca
  exact ⟨es,len,fun a => by rw [eq]; exact diag a⟩

private theorem index_perm {α : Type*} {xs ys : List α} (h : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i, ys.get (e i) = xs.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | @cons x xs ys h ih =>
    obtain ⟨e,he⟩ := ih
    let f := (finSuccEquiv xs.length).trans
      ((Equiv.optionCongr e).trans (finSuccEquiv ys.length).symm)
    refine ⟨f,fun i => ?_⟩
    change Fin (xs.length+1) at i
    cases i using Fin.cases with
    | zero =>
      have eq : f 0 = 0 := by
        apply (finSuccEquiv ys.length).injective
        simp [f]
      rw [eq]
      rfl
    | succ i =>
      have eq : f i.succ = (e i).succ := by
        apply (finSuccEquiv ys.length).injective
        simp [f]
      rw [eq]
      exact he i
  | swap x y l =>
    let j := (0 : Fin (l.length+1)).succ
    refine ⟨Equiv.swap 0 j, fun i => ?_⟩
    change Fin (l.length+1+1) at i
    cases i using Fin.cases with
    | zero => rw [Equiv.swap_apply_left]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [Equiv.swap_apply_right]; rfl
      | succ i =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by exact fun h => (Fin.succ_ne_zero i) (Fin.succ_inj.mp h))]
        rfl
  | trans _ _ ih jk =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨f,hf⟩ := jk
    exact ⟨e.trans f, fun i => (hf (e i)).trans (he i)⟩

theorem SmithCoordinates.reorder {V W : Type*} [Zero W] {p a : ℕ} {xs ys : List (Option ℕ)}
    {T : V → W} (diag : SmithCoordinates p a xs T) (perm : xs.Perm ys) :
    SmithCoordinates p a ys T := by
  obtain ⟨s,t,t0,h⟩ := diag
  obtain ⟨f,hf⟩ := index_perm perm.symm
  let w := Equiv.arrowCongr f.symm (Equiv.refl (ZMod (p^a)))
  refine ⟨s.trans w,t.trans w,by rw [Equiv.trans_apply,t0]; rfl,fun x i => ?_⟩
  change t (T x) (f i) = diagEntry p a (ys.get i) * s x (f i)
  rw [h, hf]

namespace Grid

section Reduction

variable {R S : Type*} [CommRing R] [CommRing S] {n d : ℕ}

theorem act_add_input (P : Symbol2 R) (x y : Array2 R n d) :
    act P (x+y) = act P x + act P y := by
  funext t i
  simp only [act,Polynomial.sum_def,Finset.sum_apply,Pi.add_apply,mul_add,sum_add_distrib]

/-- Coefficients may disappear under reduction, so both polynomial sums
are first extended to the support in the source ring. -/
theorem act_reduce_input (φ : R →+* S) (P : Symbol2 R) (x : Array2 R n d) :
    (fun t i => φ (act P x t i)) = act (mapSymbol φ P) (fun t i => φ (x t i)) := by
  unfold act mapSymbol
  simp only [Polynomial.coe_mapRingHom]
  rw [Polynomial.sum_eq_of_subset _ _
    (Polynomial.support_map_subset (Polynomial.mapRingHom φ) P)]
  · rw [Polynomial.sum_def]
    funext t i
    rw [Finset.sum_apply,Finset.sum_apply,map_sum,Finset.sum_apply,Finset.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map,Polynomial.coe_mapRingHom]
    rw [Polynomial.sum_eq_of_subset _ _ (Polynomial.support_map_subset φ (P.coeff j))]
    · simp only [Polynomial.sum_def,Finset.sum_apply,Polynomial.coeff_map,map_sum,map_mul]
    · intro k
      funext a b
      simp
  · intro j
    simp

variable {I : Type*} [Fintype I]

def flattenGrid (n d : ℕ) : (I → Array2 R n d) ≃ ((I × ZMod d × ZMod n) → R) where
  toFun x i := x i.1 i.2.1 i.2.2
  invFun y i t j := y (i,t,j)
  left_inv _ := rfl
  right_inv _ := rfl

def flatAction (n d : ℕ) (A : Matrix I I (Symbol2 R)) :
    ((I × ZMod d × ZMod n) → R) →+ ((I × ZMod d × ZMod n) → R) :=
  AddMonoidHom.mk' (fun x => flattenGrid n d (matrixAct A ((flattenGrid n d).symm x))) (by
    intro x y
    funext i
    change (∑ j, act (A i.1 j) ((fun t k => x (j,t,k)) + (fun t k => y (j,t,k)))) i.2.1 i.2.2 =
      ((∑ j, act (A i.1 j) (fun t k => x (j,t,k))) +
       (∑ j, act (A i.1 j) (fun t k => y (j,t,k)))) i.2.1 i.2.2
    simp only [act_add_input,sum_add_distrib])

theorem flatAction_reduce (n d : ℕ) (φ : R →+* S) (A : Matrix I I (Symbol2 R))
    (x : (I × ZMod d × ZMod n) → R) (i : I × ZMod d × ZMod n) :
    φ (flatAction n d A x i) =
      flatAction n d (Matrix.of fun j k => mapSymbol φ (A j k)) (fun j => φ (x j)) i := by
  change φ ((∑ j, act (A i.1 j) (fun t k => x (j,t,k))) i.2.1 i.2.2) =
    (∑ j, act (mapSymbol φ (A i.1 j)) (fun t k => φ (x (j,t,k)))) i.2.1 i.2.2
  simp only [Finset.sum_apply,map_sum]
  refine sum_congr rfl fun j _ => ?_
  exact congrFun (congrFun (act_reduce_input (n := n) (d := d) φ (A i.1 j) (fun t k => x (j,t,k)))
    i.2.1) i.2.2

end Reduction

section Smith

variable {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
  (compatible : ∀ a i j, mapSymbol (primeDrop p a) (A (a+1) i j) = A a i j)

include hp compatible

theorem matrixAct_smith_tower (n d : ℕ) [NeZero n] [NeZero d] :
    ∃ es : List (Option ℕ), es.length = Fintype.card I * n * d ∧
      ∀ a, SmithCoordinates p a es (matrixAct (n := n) (d := d) (A a)) := by
  have comp (a : ℕ) x i : primeDrop p a (flatAction n d (A (a+1)) x i) =
      flatAction n d (A a) (fun j => primeDrop p a (x j)) i := by
    rw [flatAction_reduce]
    have eq : (Matrix.of fun j k => mapSymbol (primeDrop p a) (A (a+1) j k)) = A a :=
      Matrix.ext fun j k => compatible a j k
    rw [eq]
  obtain ⟨es,len,diag⟩ := additive_smith_tower hp (fun a => flatAction n d (A a)) comp
  refine ⟨es,?_,fun a => ?_⟩
  · rw [len, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  · obtain ⟨s,t,t0,h⟩ := diag a
    exact ⟨(flattenGrid n d).trans s,(flattenGrid n d).trans t,t0,
      fun x i => h (flattenGrid n d x) i⟩

theorem matrixAct_smith_profile [DecidableEq I] {n d : ℕ} [NeZero n] [NeZero d]
    {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * n * d)
      (fun a => globalCount n d (A a)) xs) :
    ∀ a, SmithCoordinates p a xs (matrixAct (n := n) (d := d) (A a)) := by
  obtain ⟨ys,_,diag⟩ := matrixAct_smith_tower hp A compatible n d
  have perm := identifies_smith hp A profile (fun a => diag (a+1))
  exact fun a => (diag a).reorder perm.symm

end Smith

section Global
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f b t : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  (co : DigitCoordinates p f π e) (hp : p.Prime)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
  [NeZero b] [NeZero t]

/-- The two cyclic shifts on the original labelled coordinates have the
stated Smith entries at every precision. The hypothesis on the entries
expresses successive reductions of a single symbol. -/
theorem global_smith
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (compatible : ∀ a i j, mapSymbol (primeDrop p a) (A (a+1) i j) = A a i j)
    (reg : ∀ i j, independentAt p (detAt co hp A 1) (z.val i) (w.val j)) :
    ∃ (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t),
      Z 1 = z ∧ W 1 = w ∧
      (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
      (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
      ∀ s r, ∃ depth : Charts b t → Option ℕ,
        (∀ u ∈ zeroGrid (detAt co hp A 1) z w, ∀ a : ℕ,
          signedValueZero p s r (detAt co hp A (a+1))
            ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (depth u).getD (a+1)) ∧
        ∀ a, SmithCoordinates p a
          (entries p s r (Fintype.card I) (zeroGrid (detAt co hp A 1) z w) depth)
          (matrixAct (n := b*p^s) (d := t*p^r) (A a)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have det_comp (a : ℕ) : mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => compatible a i j)
  obtain ⟨Z,W,hZ,hW,cZ,cW,h⟩ :=
    global_kernel_profile co hp A hf field hb ht z w det_comp reg
  refine ⟨Z,W,hZ,hW,cZ,cW,fun s r => ?_⟩
  obtain ⟨depth,hd,profile⟩ := h s r
  exact ⟨depth,hd,matrixAct_smith_profile hp A compatible profile⟩

end Global

end Grid

end
end Ducci
