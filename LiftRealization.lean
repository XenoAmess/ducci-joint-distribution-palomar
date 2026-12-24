module
public import Ducci
@[expose] public section
namespace Ducci

/-! Interpolation on the reduced grid and the determinant digit of a lift.
The input for interpolation consists of one point per orbit, the embeddings
in a common splitting field, and disjointness of the conjugate points. -/
namespace LiftRealization

open Matrix

noncomputable section

section Interpolation

variable {p b t : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p]

def scalarMap (p : ℕ) (L : Type*) [CommRing L] [CharP L p] : ZMod p →+* L :=
  ZMod.castHom (dvd_refl p) L

def primePower (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [CharP L p] : L →+* L where
  toFun x := x^p
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_one' := one_pow _
  map_add' := prime_sum_power Fact.out (CharP.cast_eq_zero L p)
  map_mul' := fun x y => mul_pow x y p

theorem scalar_fixed (v : ZMod p) : (scalarMap p L v)^p = scalarMap p L v := by
  change primePower p L _ = _
  rw [← ZMod.natCast_zmod_val v, map_natCast, map_natCast]

theorem fixed_scalar (z : L) (hz : z^p = z) : ∃ v, scalarMap p L v = z := by
  classical
  let f : Polynomial L := Polynomial.X ^ p - Polynomial.X
  have deg : f.natDegree = p := by
    rw [show f = _ from rfl, Polynomial.natDegree_sub_eq_left_of_natDegree_lt,
      Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    exact (Fact.out : p.Prime).one_lt
  have nz : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at deg
    exact (Fact.out : p.Prime).ne_zero deg.symm
  have root (x : L) (hx : x^p = x) : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots nz]
    simp [Polynomial.IsRoot,f,hx]
  have sub : Finset.univ.image (scalarMap p L) ⊆ f.roots.toFinset :=
    Finset.image_subset_iff.mpr (fun x _ => root _ (scalar_fixed x))
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [scalarMap,Finset.card_image_of_injective _ (ZMod.castHom_injective (n := p) (R := L)), Finset.card_univ, ZMod.card]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans deg.le))
  have mem := root z hz
  rw [← eq, Finset.mem_image] at mem
  exact ⟨mem.choose, mem.choose_spec.2⟩

theorem orbit_sum_fixed (z : L) (d : ℕ) (h : z^(p^d) = z) :
    primePower p L (∑ j : Fin d, z ^ (p^j.val)) = ∑ j : Fin d, z ^ (p^j.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => z^(p^j)),map_sum,← sub_eq_zero,← Finset.sum_sub_distrib]
  have step (i : ℕ) : primePower p L (z ^ (p^i)) = z ^ (p^(i+1)) := by
    change (z ^ (p^i))^p = _
    rw [← pow_mul,pow_succ]
  simp only [step]
  rw [Finset.sum_range_sub (fun j => z^(p^j)),h,pow_zero,pow_one,sub_self]

theorem grid_sum {x y : L} (hx : x^b = 1) (hy : y^b = 1) (hb : 0 < b)
    [DecidableEq L] :
    (∑ i : Fin b, (x⁻¹*y)^i.val) = if y = x then (b : L) else 0 := by
  have nx : x ≠ 0 := by
    intro e
    rw [e,zero_pow hb.ne'] at hx
    exact zero_ne_one hx
  split
  · next e => simp [e, nx]
  · next e =>
    rw [Fin.sum_univ_eq_sum_range (fun j => (x⁻¹*y)^j)]
    have z := geom_sum_mul (x⁻¹*y) b
    rw [mul_pow,inv_pow,hx,hy,inv_one,one_mul,sub_self] at z
    exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (fun h => e (by
      have u := congrArg (x * ·) h
      rwa [← mul_assoc, mul_inv_cancel₀ nx, one_mul,mul_one] at u)))

variable {I : Type*} [Fintype I] {K : I → Type*} [∀ i, Field (K i)]

/-- The residue fields are embedded in a single splitting field. The
disjointness test compares each representative with all conjugates. -/
structure Grid (p b t : ℕ) {I : Type*} (K : I → Type*) [∀ i, Field (K i)]
    (L : Type*) [Field L] where
  hb : ¬ p ∣ b
  ht : ¬ p ∣ t
  d : I → ℕ
  hd : ∀ i, 0 < d i
  fixed : ∀ i (z : K i), z^(p^d i) = z
  embed : ∀ i, K i →+* L
  x : ∀ i, K i
  y : ∀ i, K i
  hx : ∀ i, x i ^ b = 1
  hy : ∀ i, y i ^ t = 1
  disjoint : ∀ i j (k : Fin (d j)),
    embed i (x i) = embed j (x j) ^ (p^k.val) →
    embed i (y i) = embed j (y j) ^ (p^k.val) → i = j ∧ k.val = 0

def boxEval {R F : Type*} [CommRing R] [CommRing F] (φ : R →+* F) (x y : F)
    (a : Fin b × Fin t → R) : F :=
  ∑ e, φ (a e) * x^e.1.val * y^e.2.val

variable (g : Grid p b t K L)

def Grid.coeff (v : ∀ i, K i) (e : Fin b × Fin t) : L :=
  ∑ i, ∑ j : Fin (g.d i),
    (g.embed i ((v i / (b*t : K i)) * (g.x i)⁻¹^e.1.val * (g.y i)⁻¹^e.2.val)) ^ (p^j.val)

theorem Grid.coeff_fixed (v : ∀ i, K i) (e : Fin b × Fin t) :
    (g.coeff v e)^p = g.coeff v e := by
  change primePower p L _ = _
  rw [Grid.coeff,map_sum]
  refine Finset.sum_congr rfl fun i _ => orbit_sum_fixed _ _ ?_
  rw [← map_pow,g.fixed]

omit [Fact p.Prime] [CharP L p] [Fintype I] in
theorem Grid.coeff_term [DecidableEq L] (v : ∀ i, K i) (i j : I) (k : Fin (g.d j)) :
    (∑ e : Fin b × Fin t,
      (g.embed j ((v j / (b*t : K j)) * (g.x j)⁻¹^e.1.val * (g.y j)⁻¹^e.2.val)) ^ (p^k.val)
        * (g.embed i (g.x i))^e.1.val * (g.embed i (g.y i))^e.2.val) =
    (g.embed j (v j / (b*t : K j)))^(p^k.val) *
      (if g.embed i (g.x i) = g.embed j (g.x j)^(p^k.val) then (b : L) else 0) *
      (if g.embed i (g.y i) = g.embed j (g.y j)^(p^k.val) then (t : L) else 0) := by
  have xj : (g.embed j (g.x j)^(p^k.val))^b = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← map_pow,g.hx,map_one,one_pow]
  have yj : (g.embed j (g.y j)^(p^k.val))^t = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← map_pow,g.hy,map_one,one_pow]
  have xi : g.embed i (g.x i) ^ b = 1 := by rw [← map_pow,g.hx,map_one]
  have yi : g.embed i (g.y i) ^ t = 1 := by rw [← map_pow,g.hy,map_one]
  have hb : 0 < b := Nat.pos_of_ne_zero (fun e => g.hb (e ▸ dvd_zero p))
  have ht : 0 < t := Nat.pos_of_ne_zero (fun e => g.ht (e ▸ dvd_zero p))
  rw [← grid_sum xj xi hb,← grid_sum yj yi ht,Fintype.sum_prod_type,
    mul_assoc ((g.embed j _) ^ _),Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [map_mul,map_pow,map_inv₀,mul_pow,inv_pow,← pow_mul]
  rw [Nat.mul_comm u.val (p^k.val),Nat.mul_comm w.val (p^k.val)]
  ring


variable [∀ i, CharP (K i) p]

/-- Every tuple is interpolated by an array of exactly b × t prime-field
coefficients. The proof uses the character sums on the two cyclic groups. -/
theorem Grid.interpolate (v : ∀ i, K i) :
    ∃ a : Fin b × Fin t → ZMod p,
      ∀ i, boxEval (scalarMap p (K i)) (g.x i) (g.y i) a = v i := by
  classical
  choose a ha using fun e => fixed_scalar _ (g.coeff_fixed v e)
  refine ⟨a, fun i => (g.embed i).injective ?_⟩
  have act (z : ZMod p) : g.embed i (scalarMap p (K i) z) = scalarMap p L z := by
    rw [← ZMod.natCast_zmod_val z,map_natCast,map_natCast,map_natCast]
  simp only [boxEval,map_sum,map_mul,map_pow,act,ha]
  simp only [Grid.coeff,Finset.sum_mul]
  rw [Finset.sum_comm]
  have term (j : I) (k : Fin (g.d j)) := g.coeff_term v i j k
  rw [Fintype.sum_eq_single i]
  · rw [Finset.sum_comm,Fintype.sum_eq_single (⟨0,g.hd i⟩ : Fin (g.d i))]
    · have nb : (b : L) ≠ 0 := fun h => g.hb ((CharP.cast_eq_zero_iff L p b).mp h)
      have nt : (t : L) ≠ 0 := fun h => g.ht ((CharP.cast_eq_zero_iff L p t).mp h)
      rw [term]
      simp only [pow_zero,pow_one,ite_true,map_div₀,map_mul,map_natCast]
      rw [mul_assoc,div_mul_cancel₀ _ (mul_ne_zero nb nt)]
    · intro k hk
      rw [term]
      split
      · next hx =>
        split
        · next hy => exact (hk (Fin.ext (g.disjoint i i k hx hy).2)).elim
        · rw [mul_zero]
      · rw [mul_zero,zero_mul]
  · intro j hj
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [term]
    split
    · next hx =>
      split
      · next hy => exact (hj (g.disjoint i j k hx hy).1.symm).elim
      · rw [mul_zero]
    · rw [mul_zero,zero_mul]

end Interpolation

section Determinant

variable {N R F : Type*} [Fintype N] [DecidableEq N] [CommRing R] [CommRing F]

/-- Trace of the product with the adjugate, with the varied entry first. -/
def jac (A : Matrix N N R) : Matrix N N R →+ R where
  toFun B := ∑ i, (B * A.adjugate) i i
  map_zero' := by simp
  map_add' B C := by simp [add_mul,Finset.sum_add_distrib]

theorem jac_smul (A B : Matrix N N R) (x : R) : jac A (x • B) = x * jac A B := by
  change (∑ i, (x • B * A.adjugate) i i) = x * ∑ i, (B * A.adjugate) i i
  simp [Finset.mul_sum]

theorem jac_columns (A B : Matrix N N R) :
    jac A B = ∑ i, (A.updateCol i fun j => B j i).det := by
  change (∑ i, (B * A.adjugate) i i) = _
  simp only [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec, dotProduct,Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem poly_jac (A : Matrix N N (Polynomial R)) (y : R) :
    A.det.derivative.eval y =
    jac ((Polynomial.evalRingHom y).mapMatrix A)
      ((Polynomial.evalRingHom y).mapMatrix (A.map Polynomial.derivative)) := by
  let D := (Polynomial.derivative (R := R)).toAddMonoidHom
  change Polynomial.evalRingHom y (D A.det) = _
  rw [determinant_derivation D (fun _ _ => Polynomial.derivative_mul) A,map_sum,jac_columns]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_updateCol]
  rfl

/-- Exact first variation. The quotient by the increment is given before
reducing it, so no division operation on the coefficient ring is needed. -/
theorem determinant_digit (φ : R →+* F) (A B : Matrix N N R) (x : R) (hx : φ x = 0) :
    ∃ q : R, (A + x • B).det = A.det + x*q ∧
      φ q = jac (φ.mapMatrix A) (φ.mapMatrix B) := by
  let M (s : Finset N) := Matrix.of fun i j => A i j + if j ∈ s then x * B i j else 0
  have red (s : Finset N) : φ.mapMatrix (M s) = φ.mapMatrix A := by
    ext i j
    by_cases h : j ∈ s <;> simp [M,h,hx]
  have aux (s : Finset N) :
      ∃ q : R, (M s).det = A.det + x*q ∧
        φ q = ∑ i ∈ s, ((φ.mapMatrix A).updateCol i fun j => φ (B j i)).det := by
    induction s using Finset.induction_on with
    | empty =>
      have e : M ∅ = A := by ext i j; simp [M]
      exact ⟨0,by simp [e],by simp⟩
    | @insert i s hi ih =>
      obtain ⟨q,hq,eq⟩ := ih
      let C := (M s).updateCol i fun j => B j i
      have e : M (insert i s) = (M s).updateCol i
          ((fun j => M s j i) + x • (fun j => B j i)) := by
        ext u v
        by_cases h : v = i <;> simp [M,h,hi]
      refine ⟨C.det + q,?_,?_⟩
      · rw [e,Matrix.det_updateCol_add,Matrix.updateCol_eq_self,Matrix.det_updateCol_smul,hq]
        dsimp [C]
        ring
      · rw [map_add,eq,Finset.sum_insert hi,RingHom.map_det]
        have c : φ.mapMatrix C = (φ.mapMatrix (M s)).updateCol i fun j => φ (B j i) :=
          Matrix.map_updateCol _
        rw [c,red]
  have e : M Finset.univ = A + x • B := by ext i j; simp [M]
  rw [← e,jac_columns]
  exact aux Finset.univ

end Determinant

section Maps

variable {p b t : ℕ} [Fact p.Prime] {I L N : Type*} [Fintype I] [Field L] [CharP L p]
    [Fintype N] [DecidableEq N] {K : I → Type*} [∀ i, Field (K i)] [∀ i, CharP (K i) p]
    (g : Grid p b t K L)

abbrev Rectangle (b t : ℕ) (N R : Type*) := Matrix N N (Fin b × Fin t → R)
abbrev Strip (b : ℕ) (N R : Type*) := Matrix N N (Fin b → R)

def lineEval {R F : Type*} [CommRing R] [CommRing F] (φ : R →+* F) (x : F)
    (a : Fin b → R) : F :=
  ∑ e, φ (a e) * x^e.val

def Grid.boxDigit (A : ∀ i, Matrix N N (K i)) :
    Rectangle b t N (ZMod p) →+ (∀ i, K i) where
  toFun B i := jac (A i) (B.map (boxEval (scalarMap p (K i)) (g.x i) (g.y i)))
  map_zero' := by
    funext i
    have e : (0 : Rectangle b t N (ZMod p)).map
        (boxEval (scalarMap p (K i)) (g.x i) (g.y i)) = 0 := by
      ext
      simp [boxEval]
    rw [e,map_zero]; rfl
  map_add' B C := by
    funext i
    rw [Matrix.map_add _ (fun _ _ => by simp [boxEval,add_mul,Finset.sum_add_distrib]),map_add]
    rfl

def Grid.returnDigit (A : ∀ i, Matrix N N (K i)) :
    Strip b N (ZMod p) →+ (∀ i, K i) where
  toFun B i := jac (A i) (-(B.map (lineEval (scalarMap p (K i)) (g.x i))))
  map_zero' := by
    funext i
    have e : (0 : Strip b N (ZMod p)).map (lineEval (scalarMap p (K i)) (g.x i)) = 0 := by
      ext
      simp [lineEval]
    rw [e,neg_zero,map_zero]; rfl
  map_add' B C := by
    funext i
    rw [Matrix.map_add _ (fun _ _ => by simp [lineEval,add_mul,Finset.sum_add_distrib]),
      neg_add,map_add]
    rfl

/-- After specialization in X the symbol is a matrix of polynomials in Y. -/
theorem Grid.box_surjective (A : ∀ i, Matrix N N (Polynomial (K i)))
    (simple : ∀ i, (A i).det.derivative.eval (g.y i) ≠ 0) :
    Function.Surjective (g.boxDigit fun i => (Polynomial.evalRingHom (g.y i)).mapMatrix (A i)) := by
  intro v
  let D i := (Polynomial.evalRingHom (g.y i)).mapMatrix ((A i).map Polynomial.derivative)
  let c i := v i / (A i).det.derivative.eval (g.y i)
  choose a ha using fun r s : N => g.interpolate (fun i => c i * D i r s)
  refine ⟨Matrix.of a,funext fun i => ?_⟩
  have e : (Matrix.of a).map (boxEval (scalarMap p (K i)) (g.x i) (g.y i)) = c i • D i := by
    ext r s
    exact ha r s i
  change jac _ ((Matrix.of a).map _) = _
  rw [e,jac_smul]
  dsimp only [D,c]
  rw [← poly_jac,div_mul_cancel₀ _ (simple i)]

omit [Fact p.Prime] [Fintype I] [CharP L p] in
theorem Grid.line_reduce (f : Polynomial (ZMod p)) :
    ∃ a : Fin b → ZMod p, ∀ i, lineEval (scalarMap p (K i)) (g.x i) a =
        Polynomial.eval₂RingHom (scalarMap p (K i)) (g.x i) f := by
  induction f using Polynomial.induction_on' with
  | add f h hf hh =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨c,hc⟩ := hh
    refine ⟨a+c,fun i => ?_⟩
    rw [map_add,← ha,← hc]
    simp [lineEval,add_mul,Finset.sum_add_distrib]
  | monomial n a =>
    have hb : 0 < b := Nat.pos_of_ne_zero (fun e => g.hb (e ▸ dvd_zero p))
    let k : Fin b := ⟨n % b,Nat.mod_lt _ hb⟩
    refine ⟨fun j => if j = k then a else 0,fun i => ?_⟩
    have e : (g.x i)^k.val = (g.x i)^n := calc
      _ = (g.x i)^(n % b + b*(n/b)) := by rw [pow_add,pow_mul,g.hx,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
    change _ = Polynomial.eval₂ _ _ _
    rw [lineEval,Fintype.sum_eq_single k,ite_eq_left rfl,e,Polynomial.eval₂_monomial]
    intro j h
    rw [ite_eq_right h,map_zero,zero_mul]

def characteristic (Q : Matrix N N L) : Matrix N N (Polynomial L) :=
  (Polynomial.X : Polynomial L) • (1 : Matrix N N (Polynomial L)) -
    (Polynomial.C (R := L)).mapMatrix Q

omit [CharP L p] in
theorem characteristic_eval (Q : Matrix N N L) (y : L) :
    (Polynomial.evalRingHom y).mapMatrix (characteristic Q) = y • (1 : Matrix N N L) - Q := by
  ext i j
  by_cases e : i = j <;> simp [characteristic, e]

omit [CharP L p] in
theorem characteristic_jac (Q : Matrix N N L) (y : L) :
    (characteristic Q).det.derivative.eval y = jac (y • 1 - Q) 1 := by
  rw [poly_jac,characteristic_eval]
  congr 1
  ext i j
  by_cases e : i = j <;> simp [characteristic, Matrix.one_apply,e]

omit [CharP L p] in
theorem eig_adjugate (Q : Matrix N N L) (y : L)
    (zero : (y • 1 - Q).det = 0) (k : ℕ) :
    Q^k * (y • 1 - Q).adjugate = y^k • (y • 1 - Q).adjugate := by
  have h := Matrix.mul_adjugate (y • 1 - Q)
  rw [zero,zero_smul,sub_mul,Matrix.smul_mul,one_mul,sub_eq_zero] at h
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',mul_assoc,ih,Matrix.mul_smul,← h,smul_smul,mul_comm (y^k)]

def Grid.atX (i : I) := Polynomial.eval₂RingHom (scalarMap p (K i)) (g.x i)

def Grid.returnAt (P : Matrix N N (Polynomial (ZMod p))) (i : I) : Matrix N N (K i) :=
  g.y i • 1 - (g.atX i).mapMatrix P

def substitute (a : Fin b × Fin t → ZMod p) (P : Matrix N N (Polynomial (ZMod p))) :=
  ∑ e, (Polynomial.C (a e) * Polynomial.X^e.1.val) • P^e.2.val

omit [Fact p.Prime] [Fintype I] [CharP L p] in
theorem Grid.substitute_adjugate (a : Fin b × Fin t → ZMod p)
    (P : Matrix N N (Polynomial (ZMod p))) (i : I) (zero : (g.returnAt P i).det = 0) :
    (g.atX i).mapMatrix (substitute a P) * (g.returnAt P i).adjugate =
      boxEval (scalarMap p (K i)) (g.x i) (g.y i) a • (g.returnAt P i).adjugate := by
  rw [substitute,map_sum,Finset.sum_mul,boxEval,Finset.sum_smul]
  refine Finset.sum_congr rfl fun e _ => ?_
  have sm (r : Polynomial (ZMod p)) (M : Matrix N N (Polynomial (ZMod p))) :
      (g.atX i).mapMatrix (r • M) = g.atX i r • (g.atX i).mapMatrix M := by
    ext u v
    simp
  rw [sm,map_pow,Matrix.smul_mul,Grid.returnAt,eig_adjugate _ _ zero,smul_smul,map_mul]
  have C (z : ZMod p) : g.atX i (Polynomial.C z) = scalarMap p (K i) z :=
    Polynomial.eval₂_C _ _
  have X : g.atX i Polynomial.X = g.x i := Polynomial.eval₂_X _ _
  rw [C,map_pow,X]

/-- Only powers of X below b vary. A repeated first coordinate causes
no restriction on the determinant digit at distinct points. -/
theorem Grid.return_surjective (P : Matrix N N (Polynomial (ZMod p)))
    (zero : ∀ i, (g.returnAt P i).det = 0)
    (simple : ∀ i, (characteristic ((g.atX i).mapMatrix P)).det.derivative.eval (g.y i) ≠ 0) :
    Function.Surjective (g.returnDigit (g.returnAt P)) := by
  intro v
  let c i := -v i / jac (g.returnAt P i) 1
  obtain ⟨a,ha⟩ := g.interpolate c
  choose B hB using fun r s : N => g.line_reduce (substitute a P r s)
  refine ⟨Matrix.of B,funext fun i => ?_⟩
  have e : (Matrix.of B).map (lineEval (scalarMap p (K i)) (g.x i)) =
      (g.atX i).mapMatrix (substitute a P) := by
    ext r s
    exact hB r s i
  have nz : jac (g.returnAt P i) 1 ≠ 0 := by
    have h := simple i
    rw [characteristic_jac] at h
    exact h
  change jac (g.returnAt P i) (-((Matrix.of B).map _)) = _
  rw [e,map_neg]
  have tr : jac (g.returnAt P i) ((g.atX i).mapMatrix (substitute a P)) =
      c i * jac (g.returnAt P i) 1 := by
    change (∑ j, ((g.atX i).mapMatrix (substitute a P) * (g.returnAt P i).adjugate) j j) =
      c i * ∑ j, ((1 : Matrix N N (K i)) * (g.returnAt P i).adjugate) j j
    simp only [g.substitute_adjugate a P i (zero i),ha,one_mul,Finset.mul_sum,
      Matrix.smul_apply,smul_eq_mul]
  rw [tr,show c i = _ from rfl,div_mul_cancel₀ _ nz,neg_neg]

end Maps

/-- Algebraic form of completeness for p-adic coefficient modules. -/
def CompleteDigits (p : ℕ) (W : Type*) [AddCommGroup W] : Prop :=
  ∀ u : ℕ → W, (∀ n, ∃ v, u (n+1) = u n + p^n • v) →
    ∃ w, ∀ n, ∃ v, w = u n + p^n • v

theorem complete_pi {p : ℕ} {W T : Type*} [AddCommGroup W]
    (h : CompleteDigits p W) : CompleteDigits p (T → W) := by
  intro u step
  choose v hv using step
  choose w hw using fun t : T => h (fun n => u n t) (fun n => ⟨v n t,congrFun (hv n) t⟩)
  refine ⟨w,fun n => ?_⟩
  choose a ha using fun t => hw t n
  exact ⟨a,funext ha⟩

theorem complete_matrix {p : ℕ} {W N : Type*} [AddCommGroup W]
    (h : CompleteDigits p W) : CompleteDigits p (Matrix N N W) :=
  complete_pi (complete_pi h)

/-- Signed matrix evaluations and their allowed coefficient increments.
Only the reduction of the trace functional is stipulated. The determinant
variation, coherent lifting and precision are proved below. -/
structure Family (p : ℕ) (S N V W : Type*) {I : Type*} (K R : I → Type*)
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] where
  red : ∀ i, R i →+* K i
  kernel : ∀ i z, red i z = 0 ↔ (p : R i) ∣ z
  reduce : W →+ V
  onto : Function.Surjective reduce
  A : ∀ i, S → Matrix N N (R i)
  B : ∀ i, S → W →+ Matrix N N (R i)
  F : V →+ (∀ i, K i)
  linear : ∀ i s w, jac ((red i).mapMatrix (A i s)) ((red i).mapMatrix (B i s w)) = F (reduce w) i

namespace Family
variable {p : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] (f : Family p S N V W K R)

def value (h : ℕ) (w : W) (i : I) (s : S) :=
  (f.A i s + (p^h : ℕ) • f.B i s w).det

theorem value_zero (h : ℕ) (i : I) (s : S) : f.value h 0 i s = (f.A i s).det := by
  simp [value]

theorem red_power (i : I) {h : ℕ} (hh : 0 < h) : f.red i ((p : R i)^h) = 0 :=
  (f.kernel i _).mpr (dvd_pow_self _ hh.ne')

theorem variation {h : ℕ} (hh : 0 < h) (w v : W) (n : ℕ) (i : I) (s : S) :
    ∃ q, f.value h (w + p^n • v) i s = f.value h w i s + (p : R i)^(h+n)*q ∧
      f.red i q = f.F (f.reduce v) i := by
  let M := f.A i s + (p^h : ℕ) • f.B i s w
  have redM : (f.red i).mapMatrix M = (f.red i).mapMatrix (f.A i s) := by
    ext a b
    change f.red i (f.A i s a b + (p^h : ℕ) • (f.B i s w a b)) = _
    rw [nsmul_eq_mul,Nat.cast_pow,map_add,map_mul,f.red_power i hh,zero_mul,add_zero]
    rfl
  obtain ⟨q,e,d⟩ := determinant_digit (f.red i) M (f.B i s v)
    ((p : R i)^(h+n)) (f.red_power i (by omega))
  rw [redM,f.linear] at d
  refine ⟨q,?_,d⟩
  rw [value,map_add,map_nsmul,smul_add,← add_assoc,← mul_smul,← pow_add,
    ← Nat.cast_smul_eq_nsmul (R i) (p^(h+n)),Nat.cast_pow]
  exact e

theorem next_digit {h : ℕ} (hh : 0 < h) (sur : Function.Surjective f.F)
    (a : I → S) (target : ∀ i, R i) (n : ℕ) (w : W)
    (ok : ∀ i, (p : R i)^(h+n) ∣ target i - f.value h w i (a i)) :
    ∃ v, ∀ i, (p : R i)^(h+(n+1)) ∣ target i - f.value h (w + p^n • v) i (a i) := by
  choose c hc using ok
  obtain ⟨d,hd⟩ := sur (fun i => f.red i (c i))
  obtain ⟨v,hv⟩ := f.onto d
  refine ⟨v,fun i => ?_⟩
  obtain ⟨q,e,eq⟩ := f.variation hh w v n i (a i)
  have dvd : (p : R i) ∣ c i - q := by
    rw [← f.kernel,map_sub,eq,hv,hd,sub_self]
  rw [e,← sub_sub,hc,← mul_sub,← Nat.add_assoc,pow_succ]
  exact mul_dvd_mul_left _ dvd

/-- At every prescribed starting precision, every compatible tuple of
actual determinant values at any choice of one sign per orbit is attained.
In particular a target may be zero at any subset of the orbits. -/
theorem prescribe {h : ℕ} (hh : 0 < h) (sur : Function.Surjective f.F)
    (complete : CompleteDigits p W)
    (sep : ∀ i (z : R i), (∀ n : ℕ, (p : R i)^n ∣ z) → z = 0)
    (a : I → S) (target : ∀ i, R i)
    (start : ∀ i, (p : R i)^h ∣ target i - (f.A i (a i)).det) :
    ∃ w, ∀ i, f.value h w i (a i) = target i := by
  let Good (n : ℕ) (w : W) := ∀ i, (p : R i)^(h+n) ∣ target i - f.value h w i (a i)
  have initial : Good 0 0 := fun i => by rw [f.value_zero]; exact start i
  choose v hv using fun n (w : {w // Good n w}) =>
    f.next_digit hh sur a target n w.val w.property
  let u := Nat.rec (motive := fun n => {w // Good n w}) ⟨0,initial⟩
    (fun n w => ⟨w.val + p^n • v n w,hv n w⟩)
  obtain ⟨w,hw⟩ := complete (fun n => (u n).val) (fun n => ⟨v n (u n),rfl⟩)
  refine ⟨w,fun i => Eq.symm (sub_eq_zero.mp (sep i _ ?_))⟩
  intro n
  obtain ⟨z,hz⟩ := hw n
  obtain ⟨q,e,_⟩ := f.variation hh (u n).val z n i (a i)
  rw [hz,e,← sub_sub]
  exact (pow_dvd_pow _ (Nat.le_add_left n h)).trans
    (dvd_sub ((u n).property i) (dvd_mul_right _ _))

end Family

section Specialization
variable {p b t : ℕ} {I L S N C : Type*} {K R : I → Type*}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]

/-- Signed evaluation points over the chosen representatives. -/
structure Signed (g : Grid p b t K L) (S C : Type*) [CommRing C] (R : I → Type*)
    [∀ i, CommRing (R i)] where
  red : ∀ i, R i →+* K i
  kernel : ∀ i z, red i z = 0 ↔ (p : R i) ∣ z
  coeff : C →+* ZMod p
  incl : ∀ i, C →+* R i
  comm : ∀ i z, red i (incl i z) = scalarMap p (K i) (coeff z)
  X : ∀ i, S → R i
  Y : ∀ i, S → R i
  xred : ∀ i s, red i (X i s) = g.x i
  yred : ∀ i s, red i (Y i s) = g.y i

def coeffReduce {T : Type*} (φ : C →+* ZMod p) :
    Matrix N N (T → C) →+ Matrix N N (T → ZMod p) where
  toFun M := Matrix.of fun r s u => φ (M r s u)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

omit [Fintype N] [DecidableEq N] in
theorem coeffReduce_onto {T : Type*} [NeZero p] (φ : C →+* ZMod p) :
    Function.Surjective (coeffReduce (T := T) (N := N) φ) := by
  intro M
  refine ⟨Matrix.of (fun r s u => ((M r s u).val : C)),?_⟩
  ext r s u
  exact (map_natCast φ _).trans (ZMod.natCast_zmod_val _)

namespace Signed
variable {g : Grid p b t K L} (z : Signed g S C R)

def boxAt (i : I) (s : S) : Rectangle b t N C →+ Matrix N N (R i) where
  toFun B := B.map (boxEval (z.incl i) (z.X i s) (z.Y i s))
  map_zero' := by ext; simp [boxEval]
  map_add' := Matrix.map_add _ (fun _ _ => by simp [boxEval,add_mul,Finset.sum_add_distrib])

def returnAt (i : I) (s : S) : Strip b N C →+ Matrix N N (R i) where
  toFun B := -(B.map (lineEval (z.incl i) (z.X i s)))
  map_zero' := by ext; simp [lineEval]
  map_add' B D := by
    rw [Matrix.map_add _ (fun _ _ => by simp [lineEval,add_mul,Finset.sum_add_distrib]),neg_add]

variable [NeZero p]

def boxFamily (M : ∀ i, S → Matrix N N (R i)) (A : ∀ i, Matrix N N (K i))
    (redM : ∀ i s, (z.red i).mapMatrix (M i s) = A i) :
    Family p S N (Rectangle b t N (ZMod p)) (Rectangle b t N C) K R where
  red := z.red
  kernel := z.kernel
  reduce := coeffReduce z.coeff
  onto := coeffReduce_onto _
  A := M
  B := z.boxAt
  F := g.boxDigit A
  linear i s w := by
    rw [redM]
    change jac (A i) _ = jac (A i) ((coeffReduce z.coeff w).map _)
    congr 1
    ext r u
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,boxAt,AddMonoidHom.coe_mk,
      ZeroHom.coe_mk,boxEval,map_sum,map_mul,map_pow,z.comm,z.xred,z.yred]
    rfl

def returnFamily (M : ∀ i, S → Matrix N N (R i)) (A : ∀ i, Matrix N N (K i))
    (redM : ∀ i s, (z.red i).mapMatrix (M i s) = A i) :
    Family p S N (Strip b N (ZMod p)) (Strip b N C) K R where
  red := z.red
  kernel := z.kernel
  reduce := coeffReduce z.coeff
  onto := coeffReduce_onto _
  A := M
  B := z.returnAt
  F := g.returnDigit A
  linear i s w := by
    rw [redM]
    change jac (A i) _ = jac (A i) (-((coeffReduce z.coeff w).map _))
    congr 1
    ext r u
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,returnAt,AddMonoidHom.coe_mk,
      ZeroHom.coe_mk,lineEval,Matrix.neg_apply,map_neg,map_sum,map_mul,map_pow,z.comm,z.xred]
    rfl

end Signed
end Specialization

namespace Family
variable {p : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] (f : Family p S N V W K R)

theorem fixed_precision {h : ℕ} (hh : 0 < h) (w : W) (i : I) (s : S)
    (n : ℕ) (le : n ≤ h) :
    (p : R i)^n ∣ f.value h w i s ↔ (p : R i)^n ∣ (f.A i s).det := by
  obtain ⟨q,e,_⟩ := f.variation hh 0 w 0 i s
  rw [pow_zero,one_smul,zero_add,value_zero,Nat.add_zero] at e
  rw [e,dvd_add_left ((pow_dvd_pow _ le).trans (dvd_mul_right _ _))]

variable [∀ i, IsDomain (R i)]

/-- Equality at every lower precision for the tuple of chosen signs is
equivalent to equality of all free coefficients at that precision. -/
theorem isometry {h : ℕ} (hh : 0 < h) (nz : ∀ i, (p : R i) ≠ 0)
    (inj : Function.Injective f.F) (ker : ∀ z, f.reduce z = 0 → ∃ c, z = p • c)
    (a : I → S) (w v : W) (n : ℕ) :
    (∀ i, (p : R i)^(h+n) ∣ f.value h w i (a i) - f.value h v i (a i)) ↔
      ∃ u, w = v + p^n • u := by
  constructor
  · induction n with
    | zero => exact fun _ => ⟨w-v,by simp⟩
    | succ n ih =>
      intro e
      obtain ⟨u,hu⟩ := ih (fun i =>
        (pow_dvd_pow _ (by omega : h+n ≤ h+(n+1))).trans (e i))
      have z : f.reduce u = 0 := by
        apply inj
        rw [map_zero]
        funext i
        obtain ⟨q,eq,r⟩ := f.variation hh v u n i (a i)
        have d := e i
        rw [hu,eq,add_sub_cancel_left,← Nat.add_assoc,pow_succ,
          mul_dvd_mul_iff_left (pow_ne_zero _ (nz i))] at d
        exact r.symm.trans ((f.kernel i q).mpr d)
      obtain ⟨c,hc⟩ := ker _ z
      exact ⟨c,by rw [hu,hc,← mul_smul,pow_succ]⟩
  · rintro ⟨u,rfl⟩ i
    obtain ⟨q,e,_⟩ := f.variation hh v u n i (a i)
    rw [e,add_sub_cancel_left]
    exact dvd_mul_right _ _

/-- The first cancellation test holds simultaneously at all signs. -/
theorem first_iff (nz : ∀ i, (p : R i) ≠ 0) (w : W) (i : I) (s : S)
    (d : R i) (start : (f.A i s).det = p*d) :
    (p : R i)^2 ∣ f.value 1 w i s ↔ f.red i d + f.F (f.reduce w) i = 0 := by
  obtain ⟨q,e,r⟩ := f.variation (by decide : 0 < 1) 0 w 0 i s
  rw [pow_zero,one_smul,zero_add,value_zero,Nat.add_zero,pow_one,start,← mul_add] at e
  rw [e,sq,mul_dvd_mul_iff_left (nz i),← f.kernel,map_add,r]

/-- The depth specification stores the number of steps beyond depth two.
For an infinite entry the target is the actual zero element. -/
def requested {T : Type*} [CommRing T] (p : ℕ) (d : Option ℕ) : T :=
  match d with
  | none => 0
  | some n => (p : T)^(2+n)

def matchesRecord (p : ℕ) {T : Type*} [CommRing T] (r : Option (S × Option ℕ)) (D : S → T) :=
  match r with
  | none => ∀ s, ¬ (p : T)^2 ∣ D s
  | some (a,d) => D a = requested p d ∧ ∀ s, s ≠ a → ¬ (p : T)^2 ∣ D s

theorem requested_dvd {T : Type*} [CommRing T] (p : ℕ) (d : Option ℕ) :
    (p : T)^2 ∣ requested p d := by
  cases d
  · exact dvd_zero _
  · exact pow_dvd_pow _ (Nat.le_add_right 2 _)

include f in
theorem requested_exact (nz : ∀ i, (p : R i) ≠ 0) (i : I) (n : ℕ) :
    ¬(p : R i)^(2+n+1) ∣ requested p (some n) := by
  change ¬(p : R i)^(2+n+1) ∣ (p : R i)^(2+n)
  intro h
  rw [pow_succ] at h
  have e := mul_dvd_mul_iff_left (pow_ne_zero (2+n) (nz i)) (b := (p : R i)) (c := 1)
  rw [mul_one] at e
  have t := (f.kernel i 1).mpr (e.mp h)
  rw [map_one] at t
  exact one_ne_zero t

/-- Realization including empty records, with the sharp orbit-size test.
The input d consists of the initial signed determinants divided by p. -/
theorem realize [Fintype S] [Nonempty S] [∀ i, Fintype (K i)]
    (nz : ∀ i, (p : R i) ≠ 0) (res : ∀ i, Function.Surjective (f.red i))
    (sur : Function.Surjective f.F) (complete : CompleteDigits p W)
    (sep : ∀ i (z : R i), (∀ n : ℕ, (p : R i)^n ∣ z) → z = 0)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s)))
    (r : I → Option (S × Option ℕ)) :
    (∃ w, ∀ i, matchesRecord p (r i) (f.value 1 w i)) ↔
      ∀ i, r i = none → Fintype.card S < Fintype.card (K i) := by
  classical
  constructor
  · rintro ⟨w,h⟩ i e
    have e' := h i
    rw [e,matchesRecord] at e'
    have no : ¬ ∃ s, f.red i (d i s) + f.F (f.reduce w) i = 0 :=
      fun ⟨s,hs⟩ => e' s ((f.first_iff nz w i s _ (start i s)).mpr hs)
    have pos : 0 < Nat.card {x // ¬∃ s, f.red i (d i s) + x = 0} :=
      Nat.card_pos_iff.mpr ⟨⟨_,no⟩,inferInstance⟩
    rw [avoiding_digits _ (inj i)] at pos
    omega
  · intro room
    have pick (i : I) : ∃ (a : S) (t : R i), (p : R i)^1 ∣ t - (f.A i a).det ∧
        ∀ w, f.value 1 w i a = t → matchesRecord p (r i) (f.value 1 w i) := by
      cases h : r i with
      | none =>
        let a : S := Classical.arbitrary S
        have pos : 0 < Nat.card {x // ¬∃ s, f.red i (d i s) + x = 0} := by
          rw [avoiding_digits _ (inj i)]
          exact Nat.sub_pos_of_lt (room i h)
        obtain ⟨⟨x,hx⟩⟩ := (Nat.card_pos_iff.mp pos).1
        obtain ⟨u,hu⟩ := res i x
        refine ⟨a, (f.A i a).det + p*u,by rw [add_sub_cancel_left,pow_one]; exact dvd_mul_right _ _,?_⟩
        intro w hw
        obtain ⟨q,e,eq⟩ := f.variation (by decide : 0 < 1) 0 w 0 i a
        rw [pow_zero,one_smul,zero_add,value_zero,Nat.add_zero,pow_one,hw] at e
        have uq := mul_left_cancel₀ (nz i) (add_left_cancel e)
        rw [← uq,hu] at eq
        intro s hs
        exact hx ⟨s,eq.symm ▸ (f.first_iff nz w i s _ (start i s)).mp hs⟩
      | some pair =>
        obtain ⟨a,k⟩ := pair
        refine ⟨a,requested p k,?_,?_⟩
        · rw [pow_one,start]
          exact dvd_sub ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (requested_dvd _ _))
            (dvd_mul_right _ _)
        · intro w hw
          have c := (f.first_iff nz w i a _ (start i a)).mp (hw.symm ▸ requested_dvd p k)
          exact ⟨hw,fun s ne hs => ne (inj i (add_right_cancel
            (((f.first_iff nz w i s _ (start i s)).mp hs).trans c.symm)))⟩
    choose a t ht using pick
    obtain ⟨w,hw⟩ := f.prescribe (by decide : 0 < 1) sur complete sep a t (fun i => (ht i).1)
    exact ⟨w,fun i => (ht i).2 w (hw i)⟩

end Family

section FiniteDigits
variable {p n : ℕ} {V W : Type*} [AddCommGroup V] [AddCommGroup W]

def assemble (p : ℕ) (lift : V → W) (x : Fin n → V) : W :=
  ∑ k, p^k.val • lift (x k)

def lower (p : ℕ) (lift : V → W) (x : Fin n → V) (j : Fin n) : W :=
  ∑ k, if k < j then p^k.val • lift (x k) else 0

omit [AddCommGroup V] in
theorem lower_congr (lift : V → W) (x y : Fin n → V) (j : Fin n)
    (eq : ∀ k, k < j → x k = y k) : lower p lift x j = lower p lift y j := by
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k < j
  · rw [eq k h]
  · rw [ite_eq_right h,ite_eq_right h]

theorem assemble_split (π : W →+ V) (hz : ∀ v, p • v = (0 : V))
    (lift : V → W) (hl : ∀ v, π (lift v) = v) (x : Fin n → V) (j : Fin n) :
    ∃ v, assemble p lift x = lower p lift x j + p^j.val • v ∧ π v = x j := by
  let v k := if j ≤ k then p^(k.val-j.val) • lift (x k) else 0
  refine ⟨∑ k, v k,?_,?_⟩
  · rw [lower,Finset.smul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : k < j
    · simp [v,e,not_le_of_gt e]
    · have le := le_of_not_gt e
      simp only [v,ite_eq_right e,ite_eq_left le,zero_add,← mul_smul,← pow_add,
        Nat.add_sub_of_le (show j.val ≤ k.val from le)]
  · rw [map_sum,Fintype.sum_eq_single j]
    · simp [v,hl]
    · intro k ne
      by_cases h : j ≤ k
      · have lt : j.val < k.val := (show j < k from lt_of_le_of_ne h (Ne.symm ne))
        have pow : p^(k.val-j.val) = p * p^(k.val-j.val-1) := by
          rw [← pow_succ',Nat.sub_add_cancel (by omega)]
        simp only [v,ite_eq_left h,map_nsmul,pow,mul_smul,hz]
      · simp [v,h]

theorem zeroRun_ge {F : Type*} [Field F] [DecidableEq F] (z : Fin n → F)
    (k : ℕ) (le : k ≤ n) :
    k ≤ zeroRun n z ↔ ∀ j : Fin n, j.val < k → z j = 0 := by
  induction n generalizing k with
  | zero => simp [Nat.eq_zero_of_le_zero le]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Fin.forall_fin_succ]
      by_cases h : z 0 = 0
      · simp [zeroRun,h,ih _ k (Nat.le_of_succ_le_succ le),Fin.tail]
      · simp [zeroRun,h]

end FiniteDigits

namespace Family
variable {p m : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] (f : Family p S N V W K R)

open scoped Classical in
def quotDigit (i : I) (n : ℕ) (z : R i) : K i :=
  if h : (p : R i)^n ∣ z then f.red i h.choose else 0

theorem quotDigit_spec (i : I) (n : ℕ) (z : R i) (dvd : (p : R i)^n ∣ z) :
    ∃ u, z = (p : R i)^n * u ∧ f.quotDigit i n z = f.red i u :=
  ⟨dvd.choose,dvd.choose_spec,by rw [quotDigit,dite_eq_left dvd]⟩

def offset (a : I → S) (lift : V → W) (x : Fin (m+1) → V) (j : Fin (m+1)) (i : I) : K i :=
  if j = 0 then 0 else f.quotDigit i (1+j.val) (f.value 1 (lower p lift x j) i (a i))

theorem offset_past (a : I → S) (lift : V → W)
    (x y : Fin (m+1) → V) (j : Fin (m+1)) (h : ∀ k, k < j → x k = y k) :
    f.offset a lift x j = f.offset a lift y j := by
  funext i
  rw [offset,offset,lower_congr lift x y j h]

variable [∀ i, IsDomain (R i)] (nz : ∀ i, (p : R i) ≠ 0)
  (hz : ∀ v : V, p • v = 0) (lift : V → W) (hl : ∀ v, f.reduce (lift v) = v)

include nz hz hl in
theorem step_iff (a : I → S) (x : Fin (m+1) → V) (j : Fin (m+1)) (i : I) (ne : j ≠ 0)
    (dvd : (p : R i)^(1+j.val) ∣ f.value 1 (assemble p lift x) i (a i)) :
    (p : R i)^(1+j.val+1) ∣ f.value 1 (assemble p lift x) i (a i) ↔
      f.F (x j) i + f.offset a lift x j i = 0 := by
  obtain ⟨v,hv,eq⟩ := assemble_split f.reduce hz lift hl x j
  obtain ⟨q,e,r⟩ := f.variation (by decide : 0 < 1) (lower p lift x j) v j.val i (a i)
  rw [hv,e,dvd_add_left (dvd_mul_right _ _)] at dvd
  obtain ⟨u,hu,du⟩ := f.quotDigit_spec i _ _ dvd
  rw [hv,e,hu,← mul_add,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (nz i)),
    ← f.kernel,map_add,r,eq,offset,ite_eq_right ne,du,add_comm]

include nz hz hl in
theorem initial_iff (a : I → S) (x : Fin (m+1) → V) (i : I) (s : S)
    (d : R i) (start : (f.A i s).det = p*d) :
    (p : R i)^2 ∣ f.value 1 (assemble p lift x) i s ↔
      f.red i d + (f.F (x 0) i + f.offset a lift x 0 i) = 0 := by
  obtain ⟨v,hv,eq⟩ := assemble_split f.reduce hz lift hl x 0
  have e : lower p lift x 0 = 0 := by simp [lower]
  rw [e,Fin.val_zero,pow_zero,one_smul,zero_add] at hv
  rw [f.first_iff nz _ _ _ _ start,hv,eq,offset,ite_eq_left rfl,add_zero]

include nz hz hl in
theorem depth_iff [∀ i, DecidableEq (K i)] (a : I → S) (x : Fin (m+1) → V) (i : I)
    (head : (p : R i)^2 ∣ f.value 1 (assemble p lift x) i (a i))
    (n : ℕ) (le : n ≤ m) :
    (p : R i)^(2+n) ∣ f.value 1 (assemble p lift x) i (a i) ↔
      n ≤ zeroRun m (Fin.tail (fun j => f.F (x j) i + f.offset a lift x j i)) := by
  rw [zeroRun_ge _ n le]
  induction n with
  | zero =>
    exact iff_of_true head (fun j h => (Nat.not_lt_zero _ h).elim)
  | succ n ih =>
    let j : Fin m := ⟨n,le⟩
    have h : 2+n = 1+j.succ.val := by simp [j]; omega
    constructor
    · intro dvd k lt
      have d := (pow_dvd_pow _ (by omega : 2+n ≤ 2+(n+1))).trans dvd
      by_cases e : k = j
      · subst k
        rw [h] at d
        rw [← Nat.add_assoc,h] at dvd
        exact (f.step_iff nz hz lift hl a x j.succ i j.succ_ne_zero d).mp dvd
      · exact (ih (by omega)).mp d k (by have : k.val ≠ n := fun u => e (Fin.ext u); omega)
    · intro all
      have d := (ih (by omega)).mpr (fun k lt => all k (by omega))
      rw [h] at d
      rw [← Nat.add_assoc,h]
      exact (f.step_iff nz hz lift hl a x j.succ i j.succ_ne_zero d).mpr (all j (by simp [j]))

/-- Orbit events written directly in terms of divisibility of the lifted
determinants. The cap is m+2, as in Ducci.liftEvent. -/
def observed (w : W) (i : I) (r : LiftChoice S m) : Prop :=
  match r with
  | none => ¬∃ s, (p : R i)^2 ∣ f.value 1 w i s
  | some (a,k) =>
    (p : R i)^2 ∣ f.value 1 w i a ∧
    ∀ n ≤ m, (p : R i)^(2+n) ∣ f.value 1 w i a ↔ n ≤ k.val

include nz hz hl in
theorem observed_iff [∀ i, DecidableEq (K i)] (d : ∀ i, S → R i)
    (start : ∀ i s, (f.A i s).det = p*d i s)
    (a : I → S) (x : Fin (m+1) → V) (i : I) (r : LiftChoice S m)
    (chosen : ∀ s k, r = some (s,k) → s = a i) :
    f.observed (assemble p lift x) i r ↔
      liftEvent (fun s => f.red i (d i s)) r (fun j => f.F (x j) i + f.offset a lift x j i) := by
  cases r with
  | none =>
    rw [observed,liftEvent]
    exact not_congr (exists_congr fun s => f.initial_iff nz hz lift hl a x i s _ (start i s))
  | some pair =>
    obtain ⟨s,k⟩ := pair
    have e := chosen s k rfl
    subst s
    rw [observed,liftEvent]
    have first := f.initial_iff nz hz lift hl a x i (a i) _ (start i _)
    constructor
    · rintro ⟨head,all⟩
      have test (n : ℕ) (h : n ≤ m) :=
        (f.depth_iff nz hz lift hl a x i head n h).symm.trans (all n h)
      exact ⟨first.mp head,le_antisymm
        ((test _ (zeroRun_le _)).mp le_rfl)
        ((test _ (Nat.le_of_lt_succ k.isLt)).mpr le_rfl)⟩
    · rintro ⟨c,e⟩
      have head := first.mpr c
      refine ⟨head,fun n h => ?_⟩
      rw [f.depth_iff nz hz lift hl a x i head n h,e]

include nz hz hl in
/-- Joint frequencies in the actual matrix family, for an arbitrary
section of coefficient reduction and arbitrary prescribed records. -/
theorem determinant_law [Fintype I] [Fintype S] [Nonempty S] [Finite V]
    [∀ i, Fintype (K i)] (sur : Function.Surjective f.F)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s)))
    (r : I → LiftChoice S m) :
    Nat.card {x : Fin (m+1) → V // ∀ i, f.observed (assemble p lift x) i (r i)} =
      Nat.card f.F.ker ^ (m+1) *
        ∏ i, liftMultiplicity (Fintype.card (K i)) (Fintype.card S) (r i) ∧
    Nat.card (Fin (m+1) → V) =
      Nat.card f.F.ker ^ (m+1) * ∏ i, Fintype.card (K i) ^ (m+1) := by
  classical
  let a i := ((r i).map Prod.fst).getD (Classical.arbitrary S)
  have chosen (i : I) (s : S) (k : Fin (m+1)) (h : r i = some (s,k)) : s = a i := by
    simp [a,h]
  have e (x : Fin (m+1) → V) :=
    forall_congr' fun i => f.observed_iff nz hz lift hl d start a x i (r i) (chosen i)
  rw [Nat.card_congr (Equiv.subtypeEquivRight e)]
  exact lift_joint_card f.F sur (f.offset a lift) (f.offset_past a lift) _ inj r

include nz hz hl in
theorem determinant_test [Fintype I] [Finite V] [∀ i, Finite (K i)]
    (m : ℕ) (a : I → S) (d : ∀ i, R i) (start : ∀ i, (f.A i (a i)).det = p*d i)
    (w : I → ℕ) (size : ∀ i, Nat.card (K i) = p ^ w i) :
    Nat.card {x : Fin (m+1) → V //
        ∀ i, (p : R i)^2 ∣ f.value 1 (assemble p lift x) i (a i)} *
      p ^ (∑ i, w i) = Nat.card (Fin (m+1) → V) ↔ Function.Surjective f.F := by
  let b i := -(f.red i (d i))
  have test (x : Fin (m+1) → V) :
      (∀ i, (p : R i)^2 ∣ f.value 1 (assemble p lift x) i (a i)) ↔
        f.F (x 0) = b ∧ (fun _ : Fin m → V => True) (Fin.tail x) := by
    simp only [f.initial_iff nz hz lift hl a x _ _ _ (start _),offset,ite_true,zero_add,
      and_true,funext_iff,b,eq_neg_iff_add_eq_zero,add_comm]
  have card : Nat.card (∀ i, K i) = p ^ (∑ i, w i) := by
    rw [Nat.card_pi,show (∏ i, Nat.card (K i)) = ∏ i, p ^ w i from
      Finset.prod_congr rfl (fun i _ => size i),Finset.prod_pow_eq_pow_sum]
  rw [Nat.card_congr (Equiv.subtypeEquivRight test),head_tail_card m (fun v => f.F v = b)
    (fun _ => True),Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : Fin m → V => True)
      (fun _ => trivial)),← card,← digit_single_event _ b]
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,pow_succ',mul_right_comm,
    mul_left_inj' (pow_pos (Nat.card_pos (α := V)) m).ne']

end Family

section SignedDigits
open Polynomial
variable {R K C N : Type*} [CommRing R] [Field K] [CommRing C] [Fintype N] [DecidableEq N]

def signAt (x : R) (s : Bool) := if s then -x else x

theorem sign_step [CharP K 2] (φ : R →+* K) (f : Polynomial R) (x : R) (s : Bool) :
    ∃ q : R, f.eval (signAt x s) = f.eval x + 2*q ∧
      φ q = if s then φ (x*f.derivative.eval x) else 0 := by
  cases s with
  | false => exact ⟨0,by simp [signAt],by simp⟩
  | true =>
    obtain ⟨w,hw⟩ := linear_difference f (-x) x
    refine ⟨-x * (f.derivative.eval x + (-x-x)*w),?_,?_⟩
    · rw [signAt,ite_eq_left rfl,sub_eq_iff_eq_add.mp hw]
      ring
    · simp [CharTwo.neg_eq]

def asY (φ : C →+* R) (x : R) : Polynomial (Polynomial C) →+* Polynomial R :=
  mapRingHom (eval₂RingHom φ x)

def asX (φ : C →+* R) (y : R) : Polynomial (Polynomial C) →+* Polynomial R :=
  eval₂RingHom (mapRingHom φ) (Polynomial.C y)

def atPair (φ : C →+* R) (x y : R) : Polynomial (Polynomial C) →+* R :=
  (evalRingHom y).comp (asY φ x)

theorem switch_eval (φ : C →+* R) (x y : R) (G : Polynomial (Polynomial C)) :
    atPair φ x y G = (asX φ y G).eval x := by
  have h : (evalRingHom x).comp (mapRingHom φ) = eval₂RingHom φ x := by
    ext P
    all_goals simp
  change (G.map (eval₂RingHom φ x)).eval y = evalRingHom x (G.eval₂ _ _)
  rw [eval_map,eval₂_eq_eval_map (mapRingHom φ),
    ← eval₂_at_apply (evalRingHom x) (Polynomial.C y),eval₂_map,h]
  simp

theorem asY_reduce (φ : C →+* R) (ρ : R →+* K) (x : R) (G : Polynomial (Polynomial C)) :
    (asY φ x G).map ρ = asY (ρ.comp φ) (ρ x) G := by
  have h : ρ.comp (eval₂RingHom φ x) = eval₂RingHom (ρ.comp φ) (ρ x) := by
    ext P
    all_goals simp
  change (G.map _).map ρ = G.map _
  rw [Polynomial.map_map,h]

theorem atPair_reduce (φ : C →+* R) (ρ : R →+* K) (x y : R) (G : Polynomial (Polynomial C)) :
    ρ (atPair φ x y G) = atPair (ρ.comp φ) (ρ x) (ρ y) G := by
  change ρ ((asY φ x G).eval y) = _
  rw [← eval_map_apply,asY_reduce]
  rfl

/-- The four determinants above a binary point have distinct first
digits after division by two, computed from the two logarithmic derivatives. -/
theorem signed_first [CharP K 2] (φ : C →+* R) (ρ : R →+* K)
    (x y : R) (A : Matrix N N (Polynomial (Polynomial C)))
    (zero : (2 : R) ∣ atPair φ x y A.det)
    (hx : ρ (x * (asX φ y A.det).derivative.eval x) ≠ 0)
    (hy : ρ (y * (asY φ x A.det).derivative.eval y) ≠ 0)
    (diff : ρ (x * (asX φ y A.det).derivative.eval x) ≠
      ρ (y * (asY φ x A.det).derivative.eval y)) :
    ∃ d : Bool × Bool → R,
      (∀ s, ((atPair φ (signAt x s.1) (signAt y s.2)).mapMatrix A).det = 2*d s) ∧
      Function.Injective (fun s => ρ (d s)) := by
  obtain ⟨w,hw⟩ := zero
  choose u hu using fun s => sign_step ρ (asX φ y A.det) x s
  choose v hv using fun s t => sign_step ρ (asY φ (signAt x s) A.det) y t
  refine ⟨fun s => w + (u s.1 + v s.1 s.2),?_,?_⟩
  · rintro ⟨s,t⟩
    rw [← RingHom.map_det]
    change (asY φ (signAt x s) A.det).eval (signAt y t) = _
    rw [(hv s t).1]
    change atPair φ (signAt x s) y A.det + _ = _
    rw [switch_eval,(hu s).1,← switch_eval,hw]
    ring
  · have e (s : Bool) : ρ (y * (asY φ (signAt x s) A.det).derivative.eval y) =
        ρ (y * (asY φ x A.det).derivative.eval y) := by
      have ex : ρ (signAt x s) = ρ x := by cases s <;> simp [signAt,CharTwo.neg_eq]
      rw [map_mul,map_mul,← eval_map_apply,← eval_map_apply,← derivative_map,← derivative_map,
        asY_reduce,asY_reduce,ex]
    have hj := signed_digit_injective (ρ w) _ _ hx hy diff
    intro s t h
    apply hj
    simp only [map_add,(hu _).2,(hv _ _).2,e] at h
    exact h

end SignedDigits

namespace Signed
open Polynomial
variable {p b t : ℕ} {I L S N C : Type*} {K R : I → Type*}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
    {g : Grid p b t K L} (z : Signed g S C R)

def matrixAt (A : Matrix N N (Polynomial (Polynomial C))) (i : I) (s : S) :=
  (atPair (z.incl i) (z.X i s) (z.Y i s)).mapMatrix A

def reducedY (A : Matrix N N (Polynomial (Polynomial C))) (i : I) :=
  (asY ((z.red i).comp (z.incl i)) (g.x i)).mapMatrix A

theorem matrixAt_reduce (A : Matrix N N (Polynomial (Polynomial C))) (i : I) (s : S) :
    (z.red i).mapMatrix (z.matrixAt A i s) =
      (evalRingHom (g.y i)).mapMatrix (z.reducedY A i) := by
  ext r u
  change z.red i (atPair _ _ _ _) = _
  rw [atPair_reduce,z.xred,z.yred]
  rfl

def returnSymbol (P : Matrix N N (Polynomial C)) : Matrix N N (Polynomial (Polynomial C)) :=
  (Polynomial.X : Polynomial (Polynomial C)) • (1 : Matrix N N (Polynomial (Polynomial C))) -
    (Polynomial.C (R := Polynomial C)).mapMatrix P

theorem returnSymbol_at (P : Matrix N N (Polynomial C)) (i : I) (s : S) :
    z.matrixAt (returnSymbol P) i s =
      z.Y i s • 1 - (eval₂RingHom (z.incl i) (z.X i s)).mapMatrix P := by
  ext r u
  by_cases e : r = u <;> simp [matrixAt,returnSymbol,atPair,asY,e]

def reduceP (P : Matrix N N (Polynomial C)) : Matrix N N (Polynomial (ZMod p)) :=
  (mapRingHom z.coeff).mapMatrix P

theorem returnSymbol_red (P : Matrix N N (Polynomial C)) (i : I) (s : S) :
    (z.red i).mapMatrix (z.matrixAt (returnSymbol P) i s) = g.returnAt (z.reduceP P) i := by
  have comm : (z.red i).comp (z.incl i) = (scalarMap p (K i)).comp z.coeff :=
    RingHom.ext (z.comm i)
  have ev (q : Polynomial C) : z.red i (eval₂RingHom (z.incl i) (z.X i s) q) =
      g.atX i (q.map z.coeff) := by
    change z.red i (q.eval₂ _ _) = eval₂ _ _ _
    rw [eval₂_eq_eval_map,← eval_map_apply,z.xred,Polynomial.map_map,eval_map,eval₂_map,comm]
  rw [z.returnSymbol_at,Grid.returnAt,map_sub]
  congr 1
  · ext r u
    by_cases e : r = u <;> simp [e,z.yred]
  · ext r u
    exact ev _

variable [Fact p.Prime] [Fintype I] [CharP L p]

def rectangle (A : Matrix N N (Polynomial (Polynomial C))) :=
  z.boxFamily (z.matrixAt A) _ (z.matrixAt_reduce A)

def strip (P : Matrix N N (Polynomial C)) :=
  z.returnFamily (z.matrixAt (returnSymbol P)) _ (z.returnSymbol_red P)

theorem rectangle_surjective (A : Matrix N N (Polynomial (Polynomial C)))
    (simple : ∀ i, (z.reducedY A i).det.derivative.eval (g.y i) ≠ 0) :
    Function.Surjective (z.rectangle A).F :=
  g.box_surjective (z.reducedY A) simple

theorem strip_surjective (P : Matrix N N (Polynomial C))
    (zero : ∀ i, (g.returnAt (z.reduceP P) i).det = 0)
    (simple : ∀ i,
      (characteristic ((g.atX i).mapMatrix (z.reduceP P))).det.derivative.eval (g.y i) ≠ 0) :
    Function.Surjective (z.strip P).F :=
  g.return_surjective (z.reduceP P) zero simple

end Signed

section Coordinates

abbrev Position (N E : Type*) := N × N × E

variable {N E T : Type*} [DecidableEq N] [DecidableEq E] [AddCommGroup T]
    {p D : ℕ} [Fact p.Prime]

/-- Free coordinates indexed by one monomial and two matrix indices. -/
def place {A : Type*} [AddCommGroup A] (U : Finset (Position N E)) :
    (U → A) →+ Matrix N N (E → A) where
  toFun x := Matrix.of fun i j e => if h : (i,j,e) ∈ U then x ⟨(i,j,e),h⟩ else 0
  map_zero' := by ext; simp
  map_add' x y := by
    ext i j e
    by_cases h : (i,j,e) ∈ U <;> simp [h]

def columns (F : Matrix N N (E → ZMod p) →+ T) (U : Finset (Position N E)) :=
  F.comp (place U)

theorem clear_column (F : Matrix N N (E → ZMod p) →+ T) (U : Finset (Position N E))
    (h : Function.Surjective (columns F U))
    (v : U → ZMod p) (ker : columns F U v = 0) (k : U) (nz : v k ≠ 0) :
    Function.Surjective (columns F (U.erase k.val)) := by
  intro t
  obtain ⟨x,hx⟩ := h t
  let c := (x k * (v k)⁻¹).val
  let y := x - c • v
  have unit : IsUnit (v k) := by
    rw [← ZMod.natCast_zmod_val (v k),ZMod.isUnit_iff_coprime,Nat.coprime_comm,
      (Fact.out : p.Prime).coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr nz)) (ZMod.val_lt _)
  have yk : y k = 0 := by
    change x k - c • v k = 0
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_assoc,ZMod.inv_mul_of_unit _ unit,mul_one,sub_self]
  let z : U.erase k.val → ZMod p := fun j => y ⟨j.val,Finset.mem_of_mem_erase j.property⟩
  have e : place (U.erase k.val) z = place U y := by
    ext i j u
    by_cases a : (i,j,u) = k.val
    · have km : (i,j,u) ∈ U := a.symm ▸ k.property
      have eq : (⟨(i,j,u),km⟩ : U) = k := Subtype.ext a
      simp only [place,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Matrix.of_apply,
        dite_eq_right (show (i,j,u) ∉ U.erase k.val from a.symm ▸ Finset.notMem_erase _ _),
        dite_eq_left km,eq,yk]
    · by_cases m : (i,j,u) ∈ U <;> simp [place,z,a,m]
  refine ⟨z,?_⟩
  change F (place _ z) = _
  rw [e]
  change columns F U y = _
  rw [show y = _ from rfl,map_sub,map_nsmul,ker,smul_zero,sub_zero,hx]

omit [DecidableEq N] [DecidableEq E] in
theorem coordinate_count (U : Finset (Position N E)) :
    Nat.card (U → ZMod p) = p^U.card := by
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,Fintype.card_coe]

theorem coordinate_budget (F : Matrix N N (E → ZMod p) →+ T)
    (size : Nat.card T = p^D) (U : Finset (Position N E))
    (sur : Function.Surjective (columns F U)) :
    D ≤ U.card ∧ (D = U.card → Function.Bijective (columns F U)) :=
  digit_budget (Fact.out : p.Prime).one_lt (coordinate_count U) size _ sur

/-- A minimum surjective set of allowed monomials is a basis.
The proof clears a pivot of any relation and removes that position. -/
theorem minimum_coordinates [Fintype N] [Fintype E] [Finite T]
    (F : Matrix N N (E → ZMod p) →+ T) (sur : Function.Surjective F)
    (size : Nat.card T = p^D) :
    ∃ U : Finset (Position N E), U.card = D ∧ Function.Bijective (columns F U) := by
  classical
  have full : Function.Surjective (columns F Finset.univ) := by
    intro t
    obtain ⟨v,rfl⟩ := sur t
    refine ⟨fun k => v k.val.1 k.val.2.1 k.val.2.2,congrArg F ?_⟩
    ext i j e
    simp [place]
  let good := Finset.univ.filter (fun U => Function.Surjective (columns F U))
  have ok (U) : U ∈ good ↔ Function.Surjective (columns F U) := by simp [good]
  obtain ⟨U,mem,small⟩ := good.exists_min_image Finset.card ⟨_,(ok _).mpr full⟩
  have hU := (ok _).mp mem
  have inj : Function.Injective (columns F U) := by
    intro x y e
    have ker : columns F U (x-y) = 0 := by rw [map_sub,e,sub_self]
    funext k
    by_contra hne
    have onto := clear_column F U hU _ ker k (sub_ne_zero.mpr hne)
    exact (Finset.card_erase_lt_of_mem k.property).not_ge (small _ ((ok _).mpr onto))
  have bij := And.intro inj hU
  have e := (coordinate_count U (p := p)).symm.trans
    ((Nat.card_congr (Equiv.ofBijective (columns F U) bij)).trans size)
  exact ⟨U,Nat.pow_right_injective (Fact.out : p.Prime).two_le e,bij⟩
end Coordinates

namespace Family
variable {p : ℕ} [NeZero p] {S N E I C : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [DecidableEq E] [CommRing C]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    (f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → C)) K R)

def freeReduce (U : Finset (Position N E)) (φ : C →+* ZMod p) :
    (U → C) →+ (U → ZMod p) where
  toFun x j := φ (x j)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- First fix any coefficients at their specified values. Then vary only
the chosen coordinates. There is no dependence of the Jacobian on this fixing. -/
def restrict (φ : C →+* ZMod p) (red : f.reduce = coeffReduce φ)
    (U : Finset (Position N E)) (fixed : Matrix N N (E → C)) :
    Family p S N (U → ZMod p) (U → C) K R where
  red := f.red
  kernel := f.kernel
  reduce := freeReduce U φ
  onto v := ⟨fun j => ((v j).val : C), funext fun j =>
    (map_natCast φ _).trans (ZMod.natCast_zmod_val _)⟩
  A i s := f.A i s + p • f.B i s fixed
  B i s := (f.B i s).comp (place U)
  F := columns f.F U
  linear i s w := by
    have rm : (f.red i).mapMatrix (f.A i s + p • f.B i s fixed) =
        (f.red i).mapMatrix (f.A i s) := by
      ext a b
      change f.red i (f.A i s a b + p • f.B i s fixed a b) = _
      have z : f.red i p = 0 := (f.kernel i _).mpr dvd_rfl
      rw [nsmul_eq_mul,map_add,map_mul,z,zero_mul,add_zero]
      rfl
    have e : coeffReduce φ (place U w) = place U (freeReduce U φ w) := by
      ext a b u
      by_cases h : (a,b,u) ∈ U <;> simp [coeffReduce,place,freeReduce,h]
    rw [rm,AddMonoidHom.comp_apply,f.linear,red,e]
    rfl

omit [NeZero p] [Fintype N] [DecidableEq N] [DecidableEq E] in
theorem free_kernel (U : Finset (Position N E)) (φ : C →+* ZMod p)
    (ker : ∀ z : C, φ z = 0 → (p : C) ∣ z) (v : U → C) (hv : freeReduce U φ v = 0) :
    ∃ w : U → C, v = p • w := by
  choose w hw using fun j => ker (v j) (congrFun hv j)
  exact ⟨w, funext fun j => (hw j).trans (nsmul_eq_mul _ _).symm⟩

theorem restrict_first (φ : C →+* ZMod p) (red : f.reduce = coeffReduce φ)
    (U : Finset (Position N E)) (fixed : Matrix N N (E → C))
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s))) :
    ∃ d' : ∀ i, S → R i,
      (∀ i s, ((f.restrict φ red U fixed).A i s).det = p*d' i s) ∧
      ∀ i, Function.Injective (fun s => f.red i (d' i s)) := by
  choose q hq using fun i s => f.variation (by decide : 0 < 1) 0 fixed 0 i s
  refine ⟨fun i s => d i s + q i s,?_,?_⟩
  · intro i s
    have e := (hq i s).1
    rw [pow_zero,one_smul,zero_add,value_zero,Nat.add_zero,pow_one,start,← mul_add,value,
      pow_one] at e
    exact e
  · intro i s t h
    dsimp only at h
    rw [map_add,map_add,(hq i s).2,(hq i t).2] at h
    exact inj i (add_right_cancel h)

end Family

namespace Family
variable {p : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    (f : Family p S N V W K R)

/-- A bijection of the entire coefficient module onto the product of local
rings. It preserves and reflects every p-power congruence, so in particular
it is a bijection at each of the finite precisions. -/
theorem divided_bijection (nz : ∀ i, (p : R i) ≠ 0) (bij : Function.Bijective f.F)
    (ker : ∀ z, f.reduce z = 0 → ∃ c, z = p • c)
    (complete : CompleteDigits p W)
    (separated : ∀ z : W, (∀ n : ℕ, ∃ u, z = p^n • u) → z = 0)
    (sep : ∀ i (z : R i), (∀ n : ℕ, (p : R i)^n ∣ z) → z = 0)
    (a : I → S) (start : ∀ i, (p : R i) ∣ (f.A i (a i)).det) :
    ∃ D : W ≃ (∀ i, R i),
      (∀ w i, f.value 1 w i (a i) = p * D w i) ∧
      ∀ n : ℕ, ∀ w v, (∀ i, (p : R i)^n ∣ D w i - D v i) ↔
        ∃ u, w = v + p^n • u := by
  have dv (w : W) (i : I) : (p : R i) ∣ f.value 1 w i (a i) := by
    have e := f.fixed_precision (by decide : 0 < 1) w i (a i) 1 le_rfl
    rw [pow_one] at e
    exact e.mpr (start i)
  choose D hD using dv
  have iso (n : ℕ) (w v : W) : (∀ i, (p : R i)^n ∣ D w i - D v i) ↔
      ∃ u, w = v + p^n • u := by
    rw [← f.isometry (by decide : 0 < 1) nz bij.1 ker a w v n]
    refine forall_congr' fun i => ?_
    rw [hD,hD,← mul_sub,pow_add,pow_one,mul_dvd_mul_iff_left (nz i)]
  have inj : Function.Injective D := by
    intro w v e
    apply sub_eq_zero.mp
    apply separated
    intro n
    obtain ⟨u,h⟩ := (iso n w v).mp (fun i => by rw [e,sub_self]; exact dvd_zero _)
    exact ⟨u,by rw [h,add_sub_cancel_left]⟩
  have sur : Function.Surjective D := by
    intro t
    obtain ⟨w,hw⟩ := f.prescribe (by decide : 0 < 1) bij.2 complete sep a
      (fun i => p*t i) (fun i => by rw [pow_one]; exact dvd_sub (dvd_mul_right _ _) (start i))
    exact ⟨w,funext fun i => mul_left_cancel₀ (nz i) ((hD w i).symm.trans (hw i))⟩
  exact ⟨Equiv.ofBijective D ⟨inj,sur⟩,hD,iso⟩

end Family

section Representatives
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] {p n : ℕ}

omit [AddCommGroup V] in
theorem assemble_head (lift : V → W) (x : Fin (n+1) → V) (u : W) :
    assemble p lift x + p^(n+1) • u =
      lift (x 0) + p • (assemble p lift (Fin.tail x) + p^n • u) := by
  rw [assemble,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_smul,smul_add,
    ← add_assoc,assemble,Finset.smul_sum]
  simp only [Fin.val_succ,pow_succ',mul_smul,Fin.tail]

/-- Arbitrary residue representatives parametrize the classes of free
coefficients modulo p^n exactly once. -/
theorem digit_representatives (π : W →+ V) (ker : ∀ z, π z = 0 → ∃ w, z = p • w)
    (hz : ∀ v : V, p • v = 0) (reg : Function.Injective (fun w : W => p • w))
    (lift : V → W) (hl : ∀ v, π (lift v) = v) (n : ℕ) (w : W) :
    ∃! x : Fin n → V, ∃ u : W, w = assemble p lift x + p^n • u := by
  induction n generalizing w with
  | zero =>
    exact ⟨Fin.elim0,⟨w,by simp [assemble]⟩,fun _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨z,hz'⟩ := ker (w - lift (π w)) (by rw [map_sub,hl,sub_self])
    have ew : w = lift (π w) + p • z := by rw [← hz',add_sub_cancel]
    obtain ⟨x,⟨u,hu⟩,uniq⟩ := ih z
    refine ⟨Fin.cons (π w) x,⟨u,?_⟩,?_⟩
    · rw [assemble_head,Fin.cons_zero,Fin.tail_cons,← hu]
      exact ew
    · rintro y ⟨c,hc⟩
      rw [assemble_head] at hc
      have ey := congrArg π hc
      rw [map_add,hl,map_nsmul,hz,add_zero] at ey
      rw [← ey] at hc
      have e : z = assemble p lift (Fin.tail y) + p^n • c :=
        reg (add_left_cancel (ew.symm.trans hc))
      have htail := uniq (Fin.tail y) ⟨c,e⟩
      rw [ey,← htail,Fin.cons_self_tail]
end Representatives

section Reading
variable {X Y A B : Type*} [Finite X] [Finite Y] [Fintype A]

theorem partition_size (P : X → A → Prop) (single : ∀ x, ∃! a, P x a)
    (E : A → Prop) [DecidablePred E] :
    Nat.card {x // ∃ a, P x a ∧ E a} = ∑ a : {a // E a}, Nat.card {x // P x a.val} := by
  let f (x : Σ a : {a // E a}, {x // P x a.val}) : {x // ∃ a, P x a ∧ E a} :=
    ⟨x.2.val,x.1.val,x.2.property,x.1.property⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a,ha⟩,⟨x,hx⟩⟩ ⟨⟨b,hb⟩,⟨y,hy⟩⟩ h
      have e : x = y := congrArg Subtype.val h
      subst y
      have ab : a = b := (single x).unique hx hy
      subst b
      rfl
    · rintro ⟨x,a,hx,ha⟩
      exact ⟨⟨⟨a,ha⟩,⟨x,hx⟩⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_sigma]

theorem project_law (P : X → A → Prop) (Q : Y → A → Prop)
    (single : ∀ x, ∃! a, P x a) (single' : ∀ y, ∃! a, Q y a)
    (equal : ∀ a, Nat.card {x // P x a} * Nat.card Y = Nat.card {y // Q y a} * Nat.card X)
    (E : A → Prop) :
    Nat.card {x // ∃ a, P x a ∧ E a} * Nat.card Y =
      Nat.card {y // ∃ a, Q y a ∧ E a} * Nat.card X := by
  classical
  rw [partition_size P single,partition_size Q single',Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => equal a.val

end Reading

namespace Family
variable {p m : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    (f : Family p S N V W K R) (nz : ∀ i, (p : R i) ≠ 0)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s)))

include nz start inj in
theorem unique_sign (w : W) (i : I) (s t : S) (hs : (p : R i)^2 ∣ f.value 1 w i s)
    (ht : (p : R i)^2 ∣ f.value 1 w i t) : s = t :=
  inj i (add_right_cancel (((f.first_iff nz w i s _ (start i s)).mp hs).trans
    ((f.first_iff nz w i t _ (start i t)).mp ht).symm))

include nz start inj in
theorem unique_observed (m : ℕ) (w : W) (i : I) :
    ∃! r : LiftChoice S m, f.observed w i r := by
  classical
  by_cases h : ∃ s, (p : R i)^2 ∣ f.value 1 w i s
  · obtain ⟨s,hs⟩ := h
    let P (n : ℕ) := (p : R i)^(2+n) ∣ f.value 1 w i s
    let k : Fin (m+1) := ⟨Nat.findGreatest P m,Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩
    have depth (n : ℕ) (le : n ≤ m) : P n ↔ n ≤ k.val := by
      refine ⟨Nat.le_findGreatest le,fun hn => ?_⟩
      exact (pow_dvd_pow _ (Nat.add_le_add_left hn 2)).trans
        (Nat.findGreatest_spec (P := P) (Nat.zero_le m) hs)
    refine ⟨some (s,k),⟨hs,depth⟩,?_⟩
    rintro (_ | ⟨t,j⟩) h'
    · exact (h' ⟨s,hs⟩).elim
    · rw [observed] at h'
      have e := f.unique_sign nz d start inj w i s t hs h'.1
      subst t
      have jk : j.val ≤ k.val := (depth _ (Nat.le_of_lt_succ j.isLt)).mp
        ((h'.2 _ (Nat.le_of_lt_succ j.isLt)).mpr le_rfl)
      have kj : k.val ≤ j.val := (h'.2 _ (Nat.le_of_lt_succ k.isLt)).mp
        ((depth _ (Nat.le_of_lt_succ k.isLt)).mpr le_rfl)
      rw [Fin.ext (le_antisymm jk kj)]
  · refine ⟨none,h,?_⟩
    rintro (_ | ⟨s,k⟩) h'
    · rfl
    · exact (h ⟨s,h'.1⟩).elim

include nz start inj in
theorem orbit_tuple (m : ℕ) (w : W) :
    ∃! r : I → LiftChoice S m, ∀ i, f.observed w i (r i) := by
  choose r hr using fun i => (f.unique_observed nz d start inj m w i).exists
  exact ⟨r,hr,fun t ht => funext fun i =>
    (f.unique_observed nz d start inj m w i).unique (ht i) (hr i)⟩

def selected (s : S) (r : LiftChoice S m) := ∃ k, r = some (s,k)

include nz start inj in
theorem selected_iff (w : W) (i : I) (r : LiftChoice S m)
    (obs : f.observed w i r) (s : S) :
    selected s r ↔ (p : R i)^2 ∣ f.value 1 w i s := by
  constructor
  · rintro ⟨k,rfl⟩
    exact obs.1
  · intro hs
    rcases r with (_ | ⟨t,k⟩)
    · exact (obs ⟨s,hs⟩).elim
    · exact ⟨k,by rw [f.unique_sign nz d start inj w i t s obs.1 hs]⟩

end Family

namespace Family
variable {p m : ℕ} {S N V W I V' W' : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup V'] [AddCommGroup W']
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} {g : Family p S N V' W' K R}

/-- A choice of representatives for coefficient digits and the signed
first residues. No distribution property is assumed. -/
structure Sampling (f : Family p S N V W K R) where
  nz : ∀ i, (p : R i) ≠ 0
  hz : ∀ v : V, p • v = 0
  lift : V → W
  section_lift : ∀ v, f.reduce (lift v) = v
  d : ∀ i, S → R i
  start : ∀ i s, (f.A i s).det = p*d i s
  inj : ∀ i, Function.Injective (fun s => f.red i (d i s))

namespace Sampling
variable (P : Sampling f) (Q : Sampling g)

def outcome (x : Fin (m+1) → V) (r : I → LiftChoice S m) :=
  ∀ i, f.observed (assemble p P.lift x) i (r i)

theorem unique (x : Fin (m+1) → V) : ∃! r, P.outcome x r :=
  f.orbit_tuple P.nz P.d P.start P.inj m _

def frequency (E : (I → LiftChoice S m) → Prop) :=
  Nat.card {x : Fin (m+1) → V // ∃ r, P.outcome x r ∧ E r}

variable [Fintype I] [Fintype S] [Nonempty S] [Finite V] [Finite V'] [∀ i, Fintype (K i)]

omit [Fintype S] [Nonempty S] in
theorem head_test (m : ℕ) (a : I → S) (w : I → ℕ) (size : ∀ i, Nat.card (K i) = p ^ w i) :
    P.frequency (m := m) (fun r => ∀ i, selected (a i) (r i)) * p^(∑ i, w i) =
      Nat.card (Fin (m+1) → V) ↔ Function.Surjective f.F := by
  have test (x : Fin (m+1) → V) :
      (∃ r, P.outcome x r ∧ ∀ i, selected (a i) (r i)) ↔
        ∀ i, (p : R i)^2 ∣ f.value 1 (assemble p P.lift x) i (a i) := by
    constructor
    · rintro ⟨r,obs,h⟩ i
      exact (f.selected_iff P.nz P.d P.start P.inj _ i _ (obs i) (a i)).mp (h i)
    · intro h
      obtain ⟨r,obs⟩ := (P.unique x).exists
      exact ⟨r,obs,fun i => (f.selected_iff P.nz P.d P.start P.inj _ i _ (obs i) (a i)).mpr (h i)⟩
  rw [frequency,Nat.card_congr (Equiv.subtypeEquivRight test)]
  exact f.determinant_test P.nz P.hz P.lift P.section_lift m a
    (fun i => P.d i (a i)) (fun i => P.start i (a i)) w size

theorem same_frequency (sur : Function.Surjective f.F) (sur' : Function.Surjective g.F)
    (E : (I → LiftChoice S m) → Prop) :
    P.frequency E * Nat.card (Fin (m+1) → V') = Q.frequency E * Nat.card (Fin (m+1) → V) := by
  classical
  refine project_law P.outcome Q.outcome P.unique Q.unique ?_ E
  intro r
  have h := f.determinant_law P.nz P.hz P.lift P.section_lift sur P.d P.start P.inj r
  have h' := g.determinant_law Q.nz Q.hz Q.lift Q.section_lift sur' Q.d Q.start Q.inj r
  unfold outcome
  rw [h.1,h'.1,h.2,h'.2]
  ring

/-- The coordinate criterion for any common statistic which can detect
the all-orbit cancellation at the base orders. This includes the entire
array of unlabelled cumulative weights. -/
theorem same_law_iff {B : Type*} (read : (I → LiftChoice S m) → B)
    (test : B → Prop) (a : I → S) (detect : ∀ r, test (read r) ↔ ∀ i, selected (a i) (r i))
    (sur' : Function.Surjective g.F) (w : I → ℕ) (size : ∀ i, Nat.card (K i) = p ^ w i) :
    (∀ E : B → Prop, P.frequency (E ∘ read) * Nat.card (Fin (m+1) → V') =
        Q.frequency (E ∘ read) * Nat.card (Fin (m+1) → V)) ↔ Function.Surjective f.F := by
  constructor
  · intro h
    have event := h test
    have e : test ∘ read = fun r => ∀ i, selected (a i) (r i) :=
      funext fun r => propext (detect r)
    rw [e] at event
    rw [← P.head_test m a w size]
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Fin (m+1) → V'))
    rw [mul_right_comm,event,mul_right_comm,(Q.head_test m a w size).mpr sur',mul_comm]
  · exact fun sur E => P.same_frequency Q sur sur' (E ∘ read)

end Sampling

variable [Fintype I] {O : Type*}

open scoped Classical in
def table (w : I → ℕ) (allowed : O → S → Prop) (r : I → LiftChoice S m)
    (o : O) (n : ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i => ∃ s k, r i = some (s,k) ∧ allowed o s ∧ n ≤ k.val), w i

theorem table_detect (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (allowed : O → S → Prop) (o : O) (a : S) (one : ∀ s, allowed o s ↔ s = a)
    (r : I → LiftChoice S m) :
    table w allowed r o 0 = ∑ i, w i ↔ ∀ i, selected a (r i) := by
  classical
  let A := Finset.univ.filter (fun i => ∃ s k, r i = some (s,k) ∧ allowed o s ∧ 0 ≤ k.val)
  have mem (i : I) : i ∈ A ↔ selected a (r i) := by
    simp [A,selected,one]
  change (∑ i ∈ A, w i) = _ ↔ _
  constructor
  · intro h i
    have e := weight_strict w hw A Finset.univ (Finset.subset_univ _) h
    exact (mem i).mp (e.symm ▸ Finset.mem_univ i)
  · intro h
    have e : A = Finset.univ := Finset.ext fun i =>
      iff_of_true ((mem i).mpr (h i)) (Finset.mem_univ i)
    rw [e]

/-- Joint law of the unlabelled tables, including any family of order
pairs containing an order which admits exactly the base sign. -/
theorem table_law_iff [Fintype S] [Nonempty S] [Finite V] [Finite V'] [∀ i, Fintype (K i)]
    (P : Sampling f) (Q : Sampling g) (sur' : Function.Surjective g.F)
    (m : ℕ) (w : I → ℕ) (hw : ∀ i, 0 < w i) (size : ∀ i, Nat.card (K i) = p ^ w i)
    (allowed : O → S → Prop) (o : O) (a : S) (one : ∀ s, allowed o s ↔ s = a) :
    (∀ E : (O → ℕ → ℕ) → Prop,
      P.frequency (m := m) (E ∘ table w allowed) * Nat.card (Fin (m+1) → V') =
      Q.frequency (m := m) (E ∘ table w allowed) * Nat.card (Fin (m+1) → V)) ↔
      Function.Surjective f.F :=
  P.same_law_iff Q (table w allowed) (fun H => H o 0 = ∑ i, w i) (fun _ => a)
    (table_detect w hw allowed o a one) sur' w size
end Family

namespace Family
variable {p : ℕ} [NeZero p] {S N E I C O : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [DecidableEq E] [CommRing C]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    {f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → C)) K R}

def Sampling.restricted (P : Sampling f) (φ : C →+* ZMod p) (red : f.reduce = coeffReduce φ)
    (U : Finset (Position N E)) (fixed : Matrix N N (E → C)) :
    Sampling (f.restrict φ red U fixed) where
  nz := P.nz
  hz v := funext fun j => show p • (v j) = 0 by rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  lift v j := ((v j).val : C)
  section_lift v := funext fun j => (map_natCast φ _).trans (ZMod.natCast_zmod_val _)
  d := (f.restrict_first φ red U fixed P.d P.start P.inj).choose
  start := (f.restrict_first φ red U fixed P.d P.start P.inj).choose_spec.1
  inj := (f.restrict_first φ red U fixed P.d P.start P.inj).choose_spec.2

/-- All fixed complements are allowed. Arbitrary finite precision and all
orders are tested against the same restriction of the digit map. -/
theorem coordinates [Fintype E] [Fintype I] [Fintype S] [Nonempty S]
    [∀ i, Fintype (K i)] [∀ i, IsDomain (R i)]
    (P : Sampling f) (φ : C →+* ZMod p) (red : f.reduce = coeffReduce φ)
    (sur : Function.Surjective f.F) (U : Finset (Position N E)) (fixed : Matrix N N (E → C))
    (m : ℕ) (w : I → ℕ) (hw : ∀ i, 0 < w i) (size : ∀ i, Nat.card (K i) = p ^ w i)
    (allowed : O → S → Prop) (o : O) (a : S) (one : ∀ s, allowed o s ↔ s = a) :
    let Q := P.restricted φ red U fixed
    ((∀ Evt : (O → ℕ → ℕ) → Prop,
      Q.frequency (m := m) (Evt ∘ table w allowed) * Nat.card (Fin (m+1) → Matrix N N (E → ZMod p)) =
      P.frequency (m := m) (Evt ∘ table w allowed) * Nat.card (Fin (m+1) → U → ZMod p)) ↔
        Function.Surjective (columns f.F U)) ∧
    (Q.frequency (m := m) (fun r => ∀ i, selected a (r i)) * p^(∑ i, w i) =
        Nat.card (Fin (m+1) → U → ZMod p) ↔ Function.Surjective (columns f.F U)) := by
  intro Q
  exact ⟨table_law_iff Q P sur m w hw size allowed o a one,Q.head_test m (fun _ => a) w size⟩

end Family

namespace Signed
variable {p b t : ℕ} {I L S N C : Type*} {K R : I → Type*}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
    {g : Grid p b t K L} (z : Signed g S C R)

def Initial (A : Matrix N N (Polynomial (Polynomial C))) : Prop :=
  ∃ d : ∀ i, S → R i, (∀ i s, (z.matrixAt A i s).det = p*d i s) ∧
    ∀ i, Function.Injective (fun s => z.red i (d i s))

theorem single_initial [Subsingleton S] (A : Matrix N N (Polynomial (Polynomial C)))
    (zero : ∀ i, (z.reducedY A i).det.eval (g.y i) = 0) :
    z.Initial A := by
  have dvd (i : I) (s : S) : (p : R i) ∣ (z.matrixAt A i s).det := by
    rw [← z.kernel,RingHom.map_det,z.matrixAt_reduce,← RingHom.map_det]
    exact zero i
  choose d hd using dvd
  exact ⟨d,hd,fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem binary_initial [∀ i, CharP (K i) 2] {G : Grid 2 b t K L}
    (Z : Signed G (Bool × Bool) C R) (A : Matrix N N (Polynomial (Polynomial C)))
    (x y : ∀ i, R i)
    (X : ∀ i s, Z.X i s = signAt (x i) s.1) (Y : ∀ i s, Z.Y i s = signAt (y i) s.2)
    (zero : ∀ i, (Z.reducedY A i).det.eval (G.y i) = 0)
    (hx : ∀ i, Z.red i (x i * (asX (Z.incl i) (y i) A.det).derivative.eval (x i)) ≠ 0)
    (hy : ∀ i, Z.red i (y i * (asY (Z.incl i) (x i) A.det).derivative.eval (y i)) ≠ 0)
    (diff : ∀ i, Z.red i (x i * (asX (Z.incl i) (y i) A.det).derivative.eval (x i)) ≠
      Z.red i (y i * (asY (Z.incl i) (x i) A.det).derivative.eval (y i))) :
    Z.Initial A := by
  have dvd (i : I) : (2 : R i) ∣ atPair (Z.incl i) (x i) (y i) A.det := by
    have red := Z.matrixAt_reduce A i (false,false)
    have e : Z.red i (Z.matrixAt A i (false,false)).det = 0 := by
      rw [RingHom.map_det,red,← RingHom.map_det]
      exact zero i
    have h := (Z.kernel i _).mp e
    rw [matrixAt,X,Y,← RingHom.map_det,Nat.cast_ofNat] at h
    exact h
  choose d hd using fun i => signed_first (Z.incl i) (Z.red i) (x i) (y i) A
    (dvd i) (hx i) (hy i) (diff i)
  refine ⟨d,fun i s => ?_,fun i => (hd i).2⟩
  rw [matrixAt,X,Y,Nat.cast_ofNat]
  exact (hd i).1 s

variable [Fact p.Prime] [Fintype I] [CharP L p] [∀ i, IsDomain (R i)]
    [Fintype S] [Nonempty S] [∀ i, Fintype (K i)]

theorem rectangle_realize (A : Matrix N N (Polynomial (Polynomial C)))
    (simple : ∀ i, (z.reducedY A i).det.derivative.eval (g.y i) ≠ 0)
    (initial : z.Initial A) (nz : ∀ i, (p : R i) ≠ 0)
    (res : ∀ i, Function.Surjective (z.red i)) (complete : CompleteDigits p C)
    (sep : ∀ i (u : R i), (∀ n : ℕ, (p : R i)^n ∣ u) → u = 0)
    (r : I → Option (S × Option ℕ)) :
    (∃ B : Rectangle b t N C, ∀ i, Family.matchesRecord p (r i)
        (fun s => (z.matrixAt A i s + p • z.boxAt i s B).det)) ↔
      ∀ i, r i = none → Fintype.card S < Fintype.card (K i) := by
  obtain ⟨d,start,inj⟩ := initial
  have real := (z.rectangle A).realize nz res (z.rectangle_surjective A simple)
    (complete_matrix (complete_pi complete)) sep d start inj r
  have e (B : Rectangle b t N C) (i : I) : (z.rectangle A).value 1 B i =
      fun s => (z.matrixAt A i s + p • z.boxAt i s B).det := by
    funext s
    rw [Family.value,pow_one]
    rfl
  simp only [e] at real
  exact real

theorem strip_realize (P : Matrix N N (Polynomial (ZMod p)))
    (P₀ : Matrix N N (Polynomial C)) (eq : z.reduceP P₀ = P)
    (zero : ∀ i, (g.returnAt P i).det = 0)
    (simple : ∀ i, (characteristic ((g.atX i).mapMatrix P)).det.derivative.eval (g.y i) ≠ 0)
    (initial : z.Initial (returnSymbol P₀)) (nz : ∀ i, (p : R i) ≠ 0)
    (res : ∀ i, Function.Surjective (z.red i)) (complete : CompleteDigits p C)
    (sep : ∀ i (u : R i), (∀ n : ℕ, (p : R i)^n ∣ u) → u = 0)
    (r : I → Option (S × Option ℕ)) :
    (∃ B : Strip b N C, ∀ i, Family.matchesRecord p (r i)
        (fun s => (z.matrixAt (returnSymbol P₀) i s + p • z.returnAt i s B).det)) ↔
      ∀ i, r i = none → Fintype.card S < Fintype.card (K i) := by
  subst P
  obtain ⟨d,start,inj⟩ := initial
  have real := (z.strip P₀).realize nz res (z.strip_surjective P₀ zero simple)
    (complete_matrix (complete_pi complete)) sep d start inj r
  have e (B : Strip b N C) (i : I) : (z.strip P₀).value 1 B i =
      fun s => (z.matrixAt (returnSymbol P₀) i s + p • z.returnAt i s B).det := by
    funext s
    rw [Family.value,pow_one]
    rfl
  simp only [e] at real
  exact real

end Signed

namespace Signed
open Polynomial
variable {p b t : ℕ} [NeZero p] {I L S N C : Type*} {K R : I → Type*}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
    {g : Grid p b t K L} (z : Signed g S C R)

/-- Expand the bounded array using monomials X^i Y^j with i < b and j < t. -/
def expandBox (B : Rectangle b t N C) : Matrix N N (Polynomial (Polynomial C)) :=
  Matrix.of fun r u => ∑ e : Fin b × Fin t,
    monomial e.2.val (monomial e.1.val (B r u e))

def expandLine (B : Strip b N C) : Matrix N N (Polynomial C) :=
  Matrix.of fun r u => ∑ e : Fin b, monomial e.val (B r u e)

omit [NeZero p] in
theorem box_evaluation (A : Matrix N N (Polynomial (Polynomial C)))
    (B : Rectangle b t N C) (h : ℕ) (i : I) (s : S) :
    z.matrixAt (A + (p^h : ℕ) • expandBox B) i s =
      z.matrixAt A i s + (p^h : ℕ) • z.boxAt i s B := by
  have e : z.matrixAt (expandBox B) i s = z.boxAt i s B := by
    ext r u
    change atPair _ _ _ (∑ e : Fin b × Fin t, monomial e.2.val (monomial e.1.val (B r u e))) =
      boxEval _ _ _ _
    rw [map_sum,boxEval]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((Polynomial.map _ _).eval _) = _
    rw [eval_map,eval₂_monomial]
    change eval₂ _ _ (monomial _ _) * _ = _
    rw [eval₂_monomial]
  unfold matrixAt at *
  rw [map_add,map_nsmul,e]

omit [NeZero p] in
theorem strip_evaluation (P : Matrix N N (Polynomial C))
    (B : Strip b N C) (h : ℕ) (i : I) (s : S) :
    z.matrixAt (returnSymbol (P + (p^h : ℕ) • expandLine B)) i s =
      z.matrixAt (returnSymbol P) i s + (p^h : ℕ) • z.returnAt i s B := by
  let ev := eval₂RingHom (z.incl i) (z.X i s)
  have e : z.returnAt i s B = -(ev.mapMatrix (expandLine B)) := by
    ext r u
    change -(lineEval _ _ _) = -ev (∑ k : Fin b, monomial k.val (B r u k))
    rw [map_sum,lineEval]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (eval₂_monomial _ _).symm
  rw [returnSymbol_at,returnSymbol_at,map_add,map_nsmul,e,smul_neg,← sub_eq_add_neg,sub_add_eq_sub_sub]

variable [Fact p.Prime]

def rectangleSampling (A : Matrix N N (Polynomial (Polynomial C)))
    (initial : z.Initial A) (nz : ∀ i, (p : R i) ≠ 0) : (z.rectangle A).Sampling where
  nz := nz
  hz v := by
    ext i j e
    change p • v i j e = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  lift := Function.surjInv (z.rectangle A).onto
  section_lift := Function.surjInv_eq _
  d := initial.choose
  start := initial.choose_spec.1
  inj := initial.choose_spec.2

def stripSampling (P : Matrix N N (Polynomial C))
    (initial : z.Initial (returnSymbol P)) (nz : ∀ i, (p : R i) ≠ 0) : (z.strip P).Sampling where
  nz := nz
  hz v := by
    ext i j e
    change p • v i j e = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  lift := Function.surjInv (z.strip P).onto
  section_lift := Function.surjInv_eq _
  d := initial.choose
  start := initial.choose_spec.1
  inj := initial.choose_spec.2

end Signed
end
end LiftRealization
end Ducci
