module

public import Diagonal

@[expose] public section

namespace Ducci
noncomputable section
open Function Finset Diagonal

/-! Linear changes of coordinates on both sides of the Smith form.
The two families of changes also commute with all precision reductions. -/

def LinearSmithCoordinates {V : Type*} [AddCommGroup V] (p a : ℕ)
    [Module (ZMod (p^a)) V] (es : List (Option ℕ)) (T : V → V) : Prop :=
  ∃ u v : V ≃ₗ[ZMod (p^a)] (Fin es.length → ZMod (p^a)),
    ∀ x i, v (T x) i = diagEntry p a (es.get i) * (u x) i

theorem LinearSmithCoordinates.forget {V : Type*} [AddCommGroup V] {p a : ℕ}
    [Module (ZMod (p^a)) V] {es : List (Option ℕ)} {T : V → V}
    (diag : LinearSmithCoordinates p a es T) : SmithCoordinates p a es T := by
  obtain ⟨u,v,h⟩ := diag
  exact ⟨u.toEquiv,v.toEquiv,map_zero v,h⟩

section Towers

variable {V : ℕ → Type*} [∀ a, AddCommGroup (V a)]

def LinearSmithTower (p : ℕ) [∀ a, Module (ZMod (p^a)) (V a)]
    (drop : ∀ a, V (a+1) → V a) (es : List (Option ℕ)) (T : ∀ a, V a → V a) : Prop :=
  ∃ u v : ∀ a, V a ≃ₗ[ZMod (p^a)] (Fin es.length → ZMod (p^a)),
    (∀ a x i, primeDrop p a (u (a+1) x i) = u a (drop a x) i) ∧
    (∀ a x i, primeDrop p a (v (a+1) x i) = v a (drop a x) i) ∧
    ∀ a x i, v a (T a x) i = diagEntry p a (es.get i) * u a x i

variable {p : ℕ} [∀ a, Module (ZMod (p^a)) (V a)]
    {drop : ∀ a, V (a+1) → V a} {es : List (Option ℕ)} {T : ∀ a, V a → V a}

theorem LinearSmithTower.level (tower : LinearSmithTower p drop es T) (a : ℕ) :
    LinearSmithCoordinates p a es (T a) := by
  obtain ⟨u,v,_,_,diag⟩ := tower
  exact ⟨u a,v a,diag a⟩

end Towers

namespace LinearDiagonal

variable {p : ℕ} {I : Type*} {r : ℕ}

def linearize {m : ℕ} [NeZero m] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod m) V] [Module (ZMod m) W] (e : V ≃ W)
    (add : ∀ x y, e (x+y) = e x + e y) : V ≃ₗ[ZMod m] W :=
  let f : V ≃+ W := ⟨e,add⟩
  f.toLinearEquiv (by
    intro c x
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul])

def reduce (p : ℕ) (I : Type*) (a : ℕ) (x : I → Level p (a+1)) : I → Level p a :=
  fun i => primeDrop p a (x i)

abbrev Presentation (p : ℕ) (es : List (Option ℕ))
    (T : ∀ a, (I → Level p a) → I → Level p a) :=
  LinearSmithTower (V := fun a => I → Level p a) p (reduce p I) es T

/-- Include the pivot coordinate and the row shear in the linear equivalences
and keep track of their reductions, including the transition to level zero. -/
theorem linear_pivot [NeZero p] {k : ℕ}
    (A B : ∀ a, Matrix (Fin (r+1)) (Fin (r+1)) (Level p a))
    (u : ∀ a, IsUnit (B a 0 0)) (cb : Compatible B)
    (factor : ∀ a i j, A a i j = p^k * B a i j)
    (c : ∀ a, Fin r → Level p a)
    (cc : ∀ a i, primeDrop p a (c (a+1) i) = c a i)
    (col : ∀ a (i : Fin r), A a i.succ 0 = c a i * A a 0 0)
    {es : List (Option ℕ)}
    (tail : Presentation p es (fun a => (remainderMatrix (A a) (c a)).mulVec)) :
    Presentation p (some k :: es) (fun a => (A a).mulVec) := by
  obtain ⟨s,t,cs,ct,diag⟩ := tail
  let concat (a : ℕ) := Fin.consEquiv (fun _ : Fin (es.length + 1) => Level p a)
  let U (a : ℕ) := (input (B a) (u a)).trans
    ((Equiv.prodCongr (Equiv.refl _) (s a).toEquiv).trans (concat a))
  let V (a : ℕ) := (output (c a)).trans
    ((Equiv.prodCongr (Equiv.refl _) (t a).toEquiv).trans (concat a))
  have addU (a : ℕ) (x y : Fin (r+1) → Level p a) : U a (x+y) = U a x + U a y := by
    funext i
    cases i using Fin.cases with
    | zero => exact congrFun (Matrix.mulVec_add (B a) x y) 0
    | succ i => exact congrFun (map_add (s a) (Fin.tail x) (Fin.tail y)) i
  have addV (a : ℕ) (x y : Fin (r+1) → Level p a) : V a (x+y) = V a x + V a y := by
    have sheared : (output (c a) (x+y)).2 =
        (output (c a) x).2 + (output (c a) y).2 := by
      funext i
      change x i.succ + y i.succ - c a i * (x 0 + y 0) =
        (x i.succ - c a i * x 0) + (y i.succ - c a i * y 0)
      ring
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change t a (output (c a) (x+y)).2 i =
        t a (output (c a) x).2 i + t a (output (c a) y).2 i
      rw [sheared, map_add]
      rfl
  refine ⟨fun a => linearize (U a) (addU a),fun a => linearize (V a) (addV a),?_,?_,?_⟩
  · intro a x i
    change Fin (es.length+1) at i
    cases i using Fin.cases with
    | zero =>
      change primeDrop p a (∑ j, B (a+1) 0 j * x j) =
        ∑ j, B a 0 j * primeDrop p a (x j)
      unfold Compatible at cb
      simp only [map_sum,map_mul,cb]
    | succ i => exact cs a (Fin.tail x) i
  · intro a x i
    change Fin (es.length+1) at i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change primeDrop p a (t (a+1) (output (c (a+1)) x).2 i) =
        t a (output (c a) (reduce p _ a x)).2 i
      rw [ct]
      have eq : reduce p _ a (output (c (a+1)) x).2 =
          (output (c a) (reduce p _ a x)).2 := by
        funext j
        change primeDrop p a (x j.succ - c (a+1) j * x 0) =
          primeDrop p a (x j.succ) - c a j * primeDrop p a (x 0)
        rw [map_sub,map_mul,cc]
      rw [eq]
  · intro a x i
    change Fin (es.length+1) at i
    cases i using Fin.cases with
    | zero =>
      change (∑ j, A a 0 j * x j) = (p : Level p a)^k * ∑ j, B a 0 j * x j
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [factor, mul_assoc]
    | succ i =>
      change t a (output (c a) ((A a).mulVec x)).2 i =
        diagEntry p a (es.get i) * s a (Fin.tail x) i
      rw [eliminate (A a) (c a) (col a), diag]

theorem linear_reindex [NeZero p] {J : Type*} [Fintype I] [Fintype J]
    (A : ∀ a, Matrix I I (Level p a)) (row col : J ≃ I) {es : List (Option ℕ)}
    (diag : Presentation p es (fun a => ((A a).submatrix row col).mulVec)) :
    Presentation p es (fun a => (A a).mulVec) := by
  obtain ⟨s,t,cs,ct,H⟩ := diag
  let perm (e : J ≃ I) (a : ℕ) := linearize (m := p^a)
    (Equiv.arrowCongr e.symm (Equiv.refl (Level p a))) (fun _ _ => rfl)
  refine ⟨fun a => (perm col a).trans (s a),fun a => (perm row a).trans (t a),
    fun a x i => cs a (perm col (a+1) x) i,
    fun a x i => ct a (perm row (a+1) x) i,fun a x i => ?_⟩
  have eq : perm row a ((A a).mulVec x) =
      ((A a).submatrix row col).mulVec (perm col a x) := by
    funext j
    exact (col.sum_comp (fun l => A a (row j) l * x l)).symm
  change t a (perm row a ((A a).mulVec x)) i =
    diagEntry p a (es.get i) * s a (perm col a x) i
  rw [eq, H]

theorem linear_zero [NeZero p] (A : ∀ a, Matrix (Fin r) (Fin r) (Level p a))
    (zero : ∀ a i j, A a i j = 0) :
    Presentation p (List.replicate r none) (fun a => (A a).mulVec) := by
  let es : List (Option ℕ) := List.replicate r none
  have len : es.length = r := List.length_replicate
  let u (a : ℕ) := linearize (m := p^a)
    (Equiv.arrowCongr (finCongr len.symm) (Equiv.refl (Level p a))) (fun _ _ => rfl)
  refine ⟨u,u,fun _ _ _ => rfl,fun _ _ _ => rfl,fun a x i => ?_⟩
  have z : (A a).mulVec x = 0 := by
    funext j
    change ∑ k, A a j k * x k = 0
    simp [zero]
  dsimp only
  rw [z, map_zero]
  have entry : (List.replicate r (none : Option ℕ)).get i = none := by simp
  rw [entry, diagEntry, Option.getD_none, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  rfl

/-- With a fixed pivot in the leading position, the row shear is uniquely
determined by the divided matrix, and so commutes with every reduction. -/
theorem linear_pivot_tower (hp : p.Prime)
    (A B : ∀ a, Matrix (Fin (r+1)) (Fin (r+1)) (Level p a))
    (ca : Compatible A) (cb : Compatible B) (nz : B 1 0 0 ≠ 0) (k : ℕ)
    (factor : ∀ a i j, A a i j = p^k * B a i j) :
    ∃ T : ∀ a, Matrix (Fin r) (Fin r) (Level p a), Compatible T ∧
      ∀ es, Presentation p es (fun a => (T a).mulVec) →
        Presentation p (some k :: es) (fun a => (A a).mulVec) := by
  have : NeZero p := ⟨hp.ne_zero⟩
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
    fun _ tail => linear_pivot A B u cb factor c cc colA tail⟩
  intro a i j
  unfold Compatible at ca
  simp only [remainderMatrix, Matrix.of_apply, map_sub, map_mul, ca, cc]

theorem linear_fin_tower (hp : p.Prime) (r : ℕ)
    (A : ∀ a, Matrix (Fin r) (Fin r) (Level p a)) (ca : Compatible A) :
    ∃ es : List (Option ℕ), es.length = r ∧ Presentation p es (fun a => (A a).mulVec) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  induction r with
  | zero =>
    exact ⟨[], rfl, linear_zero A (fun _ i => Fin.elim0 i)⟩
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
      obtain ⟨T,ct,step⟩ := linear_pivot_tower hp M N
        (fun a x y => ca a (row x) (col y)) (fun a x y => cb a (row x) (col y))
        pivot k (fun a x y => factor a (row x) (col y))
      obtain ⟨es,len,diag⟩ := ih T ct
      exact ⟨some k :: es, by simp [len], linear_reindex A row col (step es diag)⟩
    · refine ⟨List.replicate (r+1) none,List.length_replicate,linear_zero A (fun a i j => ?_)⟩
      cases a with
      | zero =>
        exact precision_zero_eq (R := Level p) (π := primeDrop p)
          (prime_digitDrop hp.pos 0) _
      | succ a => exact of_not_not fun h => nz ⟨a,i,j,h⟩

end LinearDiagonal

/-- Every compatible tower of square matrices over the standard residue rings
has a diagonal presentation of the original width at all precisions. -/
theorem matrix_linear_smith_tower {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (A : ∀ a, Matrix I I (ZMod (p^a)))
    (comp : ∀ a i j, primeDrop p a (A (a+1) i j) = A a i j) :
    ∃ es : List (Option ℕ), es.length = Fintype.card I ∧
      LinearDiagonal.Presentation p es (fun a => (A a).mulVec) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let e := (Fintype.equivFin I).symm
  obtain ⟨es,len,diag⟩ := LinearDiagonal.linear_fin_tower hp (Fintype.card I)
    (fun a => (A a).submatrix e e) (fun a i j => comp a (e i) (e j))
  exact ⟨es,len,LinearDiagonal.linear_reindex A e e diag⟩

/-- On the standard coordinates even additivity suffices, since every base
scalar is represented by a natural number. -/
theorem additive_linear_smith_tower {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (T : ∀ a, (I → ZMod (p^a)) →+ (I → ZMod (p^a)))
    (comp : ∀ a x i, primeDrop p a (T (a+1) x i) = T a (fun j => primeDrop p a (x j)) i) :
    ∃ es : List (Option ℕ), es.length = Fintype.card I ∧
      LinearDiagonal.Presentation p es (fun a => T a) := by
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
  obtain ⟨es,len,diag⟩ := matrix_linear_smith_tower hp A ca
  refine ⟨es,len,?_⟩
  have transfer : (fun a => ⇑(T a)) = fun a => (A a).mulVec := funext eq
  rw [transfer]
  exact diag

private theorem linear_index_perm {α : Type*} {xs ys : List α} (h : xs.Perm ys) :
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


theorem LinearSmithTower.reorder {V : ℕ → Type*} [∀ a, AddCommGroup (V a)]
    {p : ℕ} [NeZero p] [∀ a, Module (ZMod (p^a)) (V a)] {drop : ∀ a, V (a+1) → V a}
    {xs ys : List (Option ℕ)} {T : ∀ a, V a → V a}
    (diag : LinearSmithTower p drop xs T) (perm : xs.Perm ys) :
    LinearSmithTower p drop ys T := by
  obtain ⟨s,t,cs,ct,h⟩ := diag
  obtain ⟨f,hf⟩ := linear_index_perm perm.symm
  let w (a : ℕ) := LinearDiagonal.linearize (m := p^a)
    (Equiv.arrowCongr f.symm (Equiv.refl (ZMod (p^a)))) (fun _ _ => rfl)
  refine ⟨fun a => (s a).trans (w a),fun a => (t a).trans (w a),
    fun a x i => cs a x (f i), fun a x i => ct a x (f i), fun a x i => ?_⟩
  change t a (T a x) (f i) = diagEntry p a (ys.get i) * s a x (f i)
  rw [h, hf]

/-- Inverse changes of coordinates are compatible as well. -/
theorem linear_inverse_reduce {V : ℕ → Type*} [∀ a, AddCommGroup (V a)]
    {p : ℕ} [∀ a, Module (ZMod (p^a)) (V a)] {drop : ∀ a, V (a+1) → V a}
    {I : Type*} (u : ∀ a, V a ≃ₗ[ZMod (p^a)] (I → ZMod (p^a)))
    (comp : ∀ a x i, primeDrop p a (u (a+1) x i) = u a (drop a x) i)
    (a : ℕ) (y : I → ZMod (p^(a+1))) :
    drop a ((u (a+1)).symm y) = (u a).symm (fun i => primeDrop p a (y i)) := by
  apply (u a).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [← comp,LinearEquiv.apply_symm_apply]

/-- The original equivalences need not be additive. Their index list
nevertheless agrees, with multiplicity, with the list of a linear tower. -/
theorem LinearSmithTower.match_coordinates {V : ℕ → Type*} [∀ a, AddCommGroup (V a)]
    {p : ℕ} [∀ a, Module (ZMod (p^a)) (V a)] {drop : ∀ a, V (a+1) → V a}
    {xs ys : List (Option ℕ)} {T : ∀ a, V a → V a}
    (tower : LinearSmithTower p drop ys T) (hp : p.Prime)
    (coords : ∀ a, SmithCoordinates p a xs (T a)) :
    ys.Perm xs ∧ LinearSmithTower p drop xs T := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have len : ys.length = xs.length := by
    obtain ⟨u,_,_,_⟩ := (tower.level 1).forget
    obtain ⟨v,_,_,_⟩ := coords 1
    have eq := Nat.card_congr (u.symm.trans v)
    simp only [Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_one] at eq
    exact Nat.pow_right_injective hp.two_le eq
  have perm : ys.Perm xs := by
    refine recover_with_rank len fun a => Nat.pow_right_injective hp.two_le ?_
    exact (smith_kernel_card hp.pos (tower.level a).forget).symm.trans
      (smith_kernel_card hp.pos (coords a))
  exact ⟨perm, tower.reorder perm⟩

namespace Grid

section Smith

variable {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
  (compatible : ∀ a i j, mapSymbol (primeDrop p a) (A (a+1) i j) = A a i j)

def gridReduce (p : ℕ) (I : Type*) (n d a : ℕ)
    (x : I → Array2 (ZMod (p^(a+1))) n d) : I → Array2 (ZMod (p^a)) n d :=
  fun i t j => primeDrop p a (x i t j)

abbrev GridLinearSmith (p n d : ℕ) (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (es : List (Option ℕ)) :=
  LinearSmithTower (V := fun a => I → Array2 (ZMod (p^a)) n d) p
    (gridReduce p I n d) es (fun a => matrixAct (A a))

include hp compatible

theorem matrixAct_linear_smith_tower (n d : ℕ) [NeZero n] [NeZero d] :
    ∃ es : List (Option ℕ), es.length = Fintype.card I * n * d ∧
      GridLinearSmith p n d A es := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have comp (a : ℕ) x i : primeDrop p a (flatAction n d (A (a+1)) x i) =
      flatAction n d (A a) (fun j => primeDrop p a (x j)) i := by
    rw [flatAction_reduce]
    have eq : (Matrix.of fun j k => mapSymbol (primeDrop p a) (A (a+1) j k)) = A a :=
      Matrix.ext fun j k => compatible a j k
    rw [eq]
  obtain ⟨es,len,s,t,cs,ct,h⟩ :=
    additive_linear_smith_tower hp (fun a => flatAction n d (A a)) comp
  let F (a : ℕ) := LinearDiagonal.linearize (m := p^a)
    (flattenGrid (I := I) (R := ZMod (p^a)) n d) (fun _ _ => rfl)
  refine ⟨es,?_,fun a => (F a).trans (s a),fun a => (F a).trans (t a),
    fun a x i => cs a (F (a+1) x) i,
    fun a x i => ct a (F (a+1) x) i,
    fun a x i => h a (F a x) i⟩
  rw [len, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
  ring

/-- A full table of kernel sizes now gives the prescribed list with two
linear and compatible coordinate changes, in the order of that table. -/
theorem matrixAct_linear_smith_profile [DecidableEq I] {n d : ℕ} [NeZero n] [NeZero d]
    {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * n * d)
      (fun a => globalCount n d (A a)) xs) :
    GridLinearSmith p n d A xs := by
  obtain ⟨ys,_,diag⟩ := matrixAct_linear_smith_tower hp A compatible n d
  exact (diag.match_coordinates hp (matrixAct_smith_profile hp A compatible profile)).2

theorem matrixAct_linear_smith_level [DecidableEq I] {n d : ℕ} [NeZero n] [NeZero d]
    {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * n * d)
      (fun a => globalCount n d (A a)) xs) (a : ℕ) :
    LinearSmithCoordinates p a xs (matrixAct (n := n) (d := d) (A a)) :=
  (matrixAct_linear_smith_profile hp A compatible profile).level a

end Smith

section Global
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f b t : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  (co : DigitCoordinates p f π e) (hp : p.Prime)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
  [NeZero b] [NeZero t]

/-- The two cyclic shifts on the original labelled coordinates have the
stated Smith entries with compatible linear equivalences at every precision. The hypothesis on the entries
expresses successive reductions of a single symbol. -/
theorem global_linear_smith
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
        GridLinearSmith p (b*p^s) (t*p^r) A
          (entries p s r (Fintype.card I) (zeroGrid (detAt co hp A 1) z w) depth) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have det_comp (a : ℕ) : mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => compatible a i j)
  obtain ⟨Z,W,hZ,hW,cZ,cW,h⟩ :=
    global_kernel_profile co hp A hf field hb ht z w det_comp reg
  refine ⟨Z,W,hZ,hW,cZ,cW,fun s r => ?_⟩
  obtain ⟨depth,hd,profile⟩ := h s r
  exact ⟨depth,hd,matrixAct_linear_smith_profile hp A compatible profile⟩

end Global


/-! Passing from the compatible family of linear equivalences to a single
linear equivalence over the inverse limit. The ring is specified by the
separation and realization properties of its projections. -/

section Limit

variable {R : Type*} [CommRing R] {I : Type*} {n d p : ℕ}
  (π : ∀ a, R →+* ZMod (p^a))
  (comp : ∀ a x, primeDrop p a (π (a+1) x) = π a x)
  (sep : ∀ x y : R, (∀ a, π a x = π a y) → x = y)
  (realize : ∀ x : ∀ a, ZMod (p^a), (∀ a, primeDrop p a (x (a+1)) = x a) →
    ∃ r : R, ∀ a, π a r = x a)

def projectGrid (a : ℕ) (x : I → Array2 R n d) : I → Array2 (ZMod (p^a)) n d :=
  fun i t j => π a (x i t j)

include comp sep realize in
theorem lift_grid_change {J : Type*}
    (s : ∀ a, (I → Array2 (ZMod (p^a)) n d) ≃ₗ[ZMod (p^a)] (J → ZMod (p^a)))
    (cs : ∀ a x j, primeDrop p a (s (a+1) x j) = s a (gridReduce p I n d a x) j) :
    ∃ u : (I → Array2 R n d) ≃ₗ[R] (J → R),
      ∀ a x j, π a (u x j) = s a (projectGrid π a x) j := by
  have reduce (x : I → Array2 R n d) (a : ℕ) :
      gridReduce p I n d a (projectGrid π (a+1) x) = projectGrid π a x := by
    funext i t j
    exact comp a _
  have compatible (x : I → Array2 R n d) (j : J) (a : ℕ) :
      primeDrop p a (s (a+1) (projectGrid π (a+1) x) j) = s a (projectGrid π a x) j := by
    rw [cs,reduce]
  choose f hf using fun x j =>
    realize (fun a => s a (projectGrid π a x) j) (compatible x j)
  have inj : Injective f := by
    intro x y e
    have equal (a : ℕ) : projectGrid π a x = projectGrid π a y := by
      apply (s a).injective
      funext j
      rw [← hf, ← hf, e]
    funext i t j
    exact sep _ _ fun a => congrFun (congrFun (congrFun (equal a) i) t) j
  have onto : Surjective f := by
    intro y
    let z := fun a => (s a).symm (fun j => π a (y j))
    have cz (a : ℕ) : gridReduce p I n d a (z (a+1)) = z a := by
      unfold z
      rw [linear_inverse_reduce (drop := gridReduce p I n d) s cs]
      simp only [comp]
    choose x hx using fun (i : I) (t : ZMod d) (j : ZMod n) =>
      realize (fun a => z a i t j) (fun a => congrFun (congrFun (congrFun (cz a) i) t) j)
    have proj (a : ℕ) : projectGrid π a x = z a := by
      funext i t j
      exact hx i t j a
    refine ⟨x,funext fun j => sep _ _ fun a => ?_⟩
    rw [hf,proj]
    exact congrFun ((s a).apply_symm_apply _) j
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  have add (x y : I → Array2 R n d) : e (x+y) = e x + e y := by
    funext j
    apply sep
    intro a
    have proj : projectGrid π a (x+y) = projectGrid π a x + projectGrid π a y := by
      funext i t k
      exact map_add (π a) _ _
    change π a (f (x+y) j) = π a (f x j + f y j)
    rw [map_add,hf,hf,hf,proj,map_add]
    rfl
  let E : (I → Array2 R n d) ≃+ (J → R) := ⟨e,add⟩
  have scale (c : R) (x : I → Array2 R n d) : E (c • x) = c • E x := by
    funext j
    apply sep
    intro a
    have proj : projectGrid π a (c • x) = π a c • projectGrid π a x := by
      funext i t k
      exact map_mul (π a) _ _
    change π a (f (c • x) j) = π a (c * f x j)
    rw [map_mul,hf,hf,proj,map_smul]
    rfl
  exact ⟨E.toLinearEquiv scale,fun a x j => hf x j a⟩

variable [Fintype I] [DecidableEq I]

theorem project_matrix_act (a : ℕ) (A : Matrix I I (Symbol2 R)) (x : I → Array2 R n d) :
    projectGrid π a (matrixAct A x) =
      matrixAct ((mapSymbol (π a)).mapMatrix A) (projectGrid π a x) := by
  funext i t j
  exact flatAction_reduce n d (π a) A (flattenGrid n d x) (i,t,j)

/-- A zero entry is encoded by `none`, including over the inverse limit. -/
def limitEntry (R : Type*) [CommRing R] (p : ℕ) (e : Option ℕ) : R :=
  match e with
  | none => 0
  | some k => p^k

theorem project_limitEntry (a : ℕ) (e : Option ℕ) :
    π a (limitEntry R p e) = diagEntry p a e := by
  cases e with
  | none => rw [limitEntry,map_zero,diagEntry,Option.getD_none,← Nat.cast_pow,ZMod.natCast_self]
  | some k => rw [limitEntry,map_pow,map_natCast]; rfl

include comp sep realize in
/-- The kernel table of all reductions determines the Smith form of the
original operator over the complete coefficient ring. -/
theorem matrixAct_limit_smith [NeZero n] [NeZero d] (hp : p.Prime)
    (A : Matrix I I (Symbol2 R)) {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * n * d)
      (fun a => globalCount n d ((mapSymbol (π a)).mapMatrix A)) xs) :
    ∃ u v : (I → Array2 R n d) ≃ₗ[R] (Fin xs.length → R),
      ∀ x i, v (matrixAct A x) i = limitEntry R p (xs.get i) * u x i := by
  let B := fun a => (mapSymbol (π a)).mapMatrix A
  have cb (a : ℕ) (i j : I) : mapSymbol (primeDrop p a) (B (a+1) i j) = B a i j := by
    change mapSymbol (primeDrop p a) (mapSymbol (π (a+1)) (A i j)) =
      mapSymbol (π a) (A i j)
    rw [mapSymbol_comp,show (primeDrop p a).comp (π (a+1)) = π a from RingHom.ext (comp a)]
  obtain ⟨s,t,cs,ct,diag⟩ := matrixAct_linear_smith_profile hp B cb profile
  obtain ⟨u,hu⟩ := lift_grid_change π comp sep realize s cs
  obtain ⟨v,hv⟩ := lift_grid_change π comp sep realize t ct
  refine ⟨u,v,fun x i => sep _ _ fun a => ?_⟩
  rw [hv,project_matrix_act,map_mul,project_limitEntry,hu]
  exact diag a (projectGrid π a x) i

end Limit

end Grid

end
end Ducci
