module

public import Splitting

@[expose] public section

namespace Ducci

noncomputable section

namespace Grid

open Function Finset

/-! Eliminate the time shift in the matrix YI-P(X). We first work
over an arbitrary commutative ring, without a slope hypothesis. -/

variable {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def timeSymbol (P : Matrix I I (Polynomial R)) : Matrix I I (Symbol2 R) :=
  Matrix.diagonal (fun _ => Polynomial.X) - Polynomial.C.mapMatrix P

/-- P evaluated on the forward spatial shift. -/
def spatialAct (P : Matrix I I (Polynomial R)) (x : I → ZMod n → R) : I → ZMod n → R :=
  fun i => ∑ j, (P i j).sum fun k c => fun a => c * x j (a+k)

/-- P(S_n)^d - I on the original labelled states. -/
def returnAct (d : ℕ) (P : Matrix I I (Polynomial R)) (x : I → ZMod n → R) :
    I → ZMod n → R :=
  (spatialAct P)^[d] x - x

def returnCount (n d : ℕ) (P : Matrix I I (Polynomial R)) :=
  Nat.card {x : I → ZMod n → R // returnAct d P x = 0}

theorem act_add (A B : Symbol2 R) (x : Array2 R n d) :
    act (A+B) x = act A x + act B x := by
  unfold act
  apply Polynomial.sum_add_index
  · intro j
    apply Polynomial.sum_zero_index
  · intro j f g
    apply Polynomial.sum_add_index
    · intro i
      funext t a
      exact zero_mul _
    · intro i c e
      funext t a
      exact add_mul _ _ _

theorem act_sub (A B : Symbol2 R) (x : Array2 R n d) :
    act (A-B) x = act A x - act B x := by
  rw [eq_sub_iff_add_eq, ← act_add, sub_add_cancel]

theorem act_Y (x : Array2 R n d) :
    act Polynomial.X x = fun t => x (t+1) := by
  unfold act
  rw [Polynomial.sum_X_index (Polynomial.sum_zero_index _)]
  rw [← Polynomial.C_1, Polynomial.sum_C_index]
  · funext t a
    simp
  · funext t a
    exact zero_mul _

theorem act_spatial (f : Polynomial R) (x : Array2 R n d) (t : ZMod d) :
    act (Polynomial.C f) x t = f.sum fun i c => fun a => c * x t (a+i) := by
  unfold act
  rw [Polynomial.sum_C_index (Polynomial.sum_zero_index _)]
  simp only [Polynomial.sum, Finset.sum_apply, Nat.cast_zero, add_zero]

theorem act_timeSymbol (P : Matrix I I (Polynomial R)) (x : I → Array2 R n d)
    (i : I) (t : ZMod d) :
    matrixAct (timeSymbol P) x i t =
      x i (t+1) - spatialAct P (fun j => x j t) i := by
  have diag (j : I) : act ((Matrix.diagonal (fun _ : I => (Polynomial.X : Symbol2 R))) i j)
      (x j) t = if i = j then x j (t+1) else 0 := by
    rw [Matrix.diagonal_apply]
    split
    · rw [act_Y]
    · simp only [act, Polynomial.sum_zero_index, Pi.zero_apply]
  simp only [matrixAct, timeSymbol, Matrix.sub_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, act_sub, Finset.sum_apply, Pi.sub_apply, diag, act_spatial,
    Finset.sum_sub_distrib, spatialAct]
  simp

theorem timeSymbol_kernel (P : Matrix I I (Polynomial R)) (x : I → Array2 R n d) :
    matrixAct (timeSymbol P) x = 0 ↔
      ∀ t, (fun j => x j (t+1)) = spatialAct P (fun j => x j t) := by
  constructor
  · intro h t
    funext i
    apply sub_eq_zero.mp
    rw [← act_timeSymbol, h]
    rfl
  · intro h
    funext i t
    rw [act_timeSymbol]
    exact sub_eq_zero.mpr (congrFun (h t) i)

/-- Restriction to the initial time is a bijection, even for a nonunit P. -/
def returnEquiv (n d : ℕ) [NeZero d] (P : Matrix I I (Polynomial R)) :
    {x : I → Array2 R n d // matrixAct (timeSymbol P) x = 0} ≃
      {x : I → ZMod n → R // returnAct d P x = 0} := by
  let e := Equiv.piComm (fun (_ : I) (_ : ZMod d) => ZMod n → R)
  let f := cyclicEquiv d (spatialAct (n := n) P)
  exact ((Equiv.subtypeEquiv e (fun x => timeSymbol_kernel P x)).trans f).trans
    (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => sub_eq_zero.symm))

theorem return_count (n d : ℕ) [NeZero d] (P : Matrix I I (Polynomial R)) :
    globalCount n d (timeSymbol P) = returnCount n d P :=
  Nat.card_congr (returnEquiv n d P)


/-! The rank changes from m*n*d to m*n. Recover the deleted unit
entries by checking the kernel size at precision one. -/

def returnEntries (width : ℕ) (xs : List (Option ℕ)) : List (Option ℕ) :=
  let nonunits := xs.filter (· != some 0)
  List.replicate (width - nonunits.length) (some 0) ++ nonunits

theorem nonunit_mass (a : ℕ) (xs : List (Option ℕ)) :
    truncMass a (xs.filter (· != some 0)) = truncMass a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold truncMass at *
    cases x with
    | none => simp [ih]
    | some k => cases k <;> simp [ih]

theorem nonunit_length (xs : List (Option ℕ)) :
    (xs.filter (· != some 0)).length = truncMass 1 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold truncMass at *
    cases x with
    | none => simp [ih, Nat.add_comm]
    | some k => cases k <;> simp [ih, Nat.add_comm]

theorem unit_mass (a k : ℕ) (xs : List (Option ℕ)) :
    truncMass a (List.replicate k (some 0) ++ xs) = truncMass a xs := by
  simp [truncMass, List.sum_replicate]

theorem returnEntries_mass (a w : ℕ) (xs : List (Option ℕ)) :
    truncMass a (returnEntries w xs) = truncMass a xs := by
  unfold returnEntries
  exact (unit_mass _ _ _).trans (nonunit_mass _ _)

theorem returnEntries_length {w : ℕ} {xs : List (Option ℕ)} (h : truncMass 1 xs ≤ w) :
    (returnEntries w xs).length = w := by
  simp only [returnEntries, List.length_append, List.length_replicate,
    nonunit_length, Nat.sub_add_cancel h]

omit [DecidableEq I] in
theorem returnCount_bound {p : ℕ} (hp : 0 < p) (n d : ℕ) [NeZero n]
    (P : Matrix I I (Polynomial (ZMod p))) :
    returnCount n d P ≤ p^(Fintype.card I*n) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have h : returnCount n d P ≤ Nat.card (I → ZMod n → ZMod p) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  simp only [Nat.card_fun, Nat.card_zmod, ← pow_mul] at h
  simpa only [Nat.card_eq_fintype_card, Nat.mul_comm n] using h

variable {p : ℕ}

/-- If both lists are given by kernel sizes, deletion is exact up to
permutation. No slope or compatibility assumption is needed. -/
theorem return_deletes_units [NeZero d] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {xs ys : List (Option ℕ)}
    (x : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (timeSymbol (P a))) xs)
    (y : KernelProfile p 1 (Fintype.card I*n)
      (fun a => returnCount n d (P a)) ys) :
    xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++ ys) := by
  apply recover_with_rank
  · rw [x.1, List.length_append, List.length_replicate, y.1, ← Nat.mul_succ,
      Nat.succ_eq_add_one, Nat.sub_add_cancel (NeZero.pos d)]
  intro a
  rw [unit_mass]
  have eq := (x.2 a).symm.trans ((return_count n d (P a)).trans (y.2 a))
  simp only [one_mul] at eq
  exact Nat.pow_right_injective hp.two_le eq

/-- A grid profile alone determines a return profile of the correct width. -/
theorem return_profile [NeZero n] [NeZero d] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {xs : List (Option ℕ)}
    (x : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (timeSymbol (P a))) xs) :
    KernelProfile p 1 (Fintype.card I*n) (fun a => returnCount n d (P a))
      (returnEntries (Fintype.card I*n) xs) ∧
    xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++
      returnEntries (Fintype.card I*n) xs) := by
  have bound : truncMass 1 xs ≤ Fintype.card I*n := by
    have eq := x.2 1
    dsimp only at eq
    rw [return_count, one_mul] at eq
    have le := returnCount_bound (pow_pos hp.pos 1) n d (P 1)
    rw [eq, pow_one] at le
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp le
  have y : KernelProfile p 1 (Fintype.card I*n) (fun a => returnCount n d (P a))
      (returnEntries (Fintype.card I*n) xs) := by
    refine ⟨returnEntries_length bound, fun a => ?_⟩
    dsimp only
    rw [returnEntries_mass, ← return_count]
    exact x.2 a
  exact ⟨y, return_deletes_units hp P x y⟩


omit [DecidableEq I] in
theorem return_smith_profile [NeZero n] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {ys : List (Option ℕ)}
    (diag : ∀ a, SmithCoordinates p (a+1) ys
      (returnAct (n := n) d (P (a+1)))) :
    KernelProfile p 1 (Fintype.card I*n) (fun a => returnCount n d (P a)) ys := by
  obtain ⟨u,_⟩ := diag 0
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have h := Nat.card_congr u
  simp only [Nat.card_fun, Nat.card_fin] at h
  simp only [Nat.card_eq_fintype_card, ZMod.card, Nat.zero_add, pow_one, ← pow_mul] at h
  have len : ys.length = Fintype.card I*n := by
    rw [← Nat.pow_right_injective hp.two_le h, Nat.mul_comm]
  refine ⟨len, fun a => ?_⟩
  rw [one_mul]
  cases a with
  | zero =>
    simp only [truncMass, Nat.zero_min, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_zero, pow_zero]
    have _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨0,Subsingleton.elim _ _⟩⟩⟩
  | succ a => exact smith_kernel_card hp.pos (diag a)

/-- Any two diagonal presentations valid at all positive precisions satisfy
the deletion rule, even at rational tangencies. -/
theorem timeSymbol_smith [NeZero n] [NeZero d] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {xs ys : List (Option ℕ)}
    (grid : ∀ a, SmithCoordinates p (a+1) xs
      (matrixAct (n := n) (d := d) (timeSymbol (P (a+1)))))
    (ret : ∀ a, SmithCoordinates p (a+1) ys (returnAct (n := n) d (P (a+1)))) :
    xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++ ys) := by
  obtain ⟨u,_⟩ := grid 0
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have h := Nat.card_congr u
  simp only [Array2, Nat.card_fun, Nat.card_fin] at h
  simp only [Nat.card_eq_fintype_card, ZMod.card, Nat.zero_add, pow_one, ← pow_mul] at h
  have len : xs.length = Fintype.card I*n*d := by
    rw [← Nat.pow_right_injective hp.two_le h]
    ring
  refine return_deletes_units hp P ⟨len, fun a => ?_⟩ (return_smith_profile hp P ret)
  rw [one_mul]
  cases a with
  | zero =>
    simp only [truncMass, Nat.zero_min, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_zero, pow_zero]
    have _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨0,Subsingleton.elim _ _⟩⟩⟩
  | succ a => exact smith_kernel_card hp.pos (grid a)

theorem map_timeSymbol {S : Type*} [CommRing S] (φ : R →+* S)
    (P : Matrix I I (Polynomial R)) :
    (mapSymbol φ).mapMatrix (timeSymbol P) =
      timeSymbol ((Polynomial.mapRingHom φ).mapMatrix P) := by
  ext i j : 2
  simp only [timeSymbol, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, mapSymbol, Polynomial.coe_mapRingHom, Polynomial.map_sub,
    Polynomial.map_C]
  split <;> simp

theorem map_timeSymbol_det {S : Type*} [CommRing S] (φ : R →+* S)
    (P : Matrix I I (Polynomial R)) :
    mapSymbol φ (timeSymbol P).det = (timeSymbol ((Polynomial.mapRingHom φ).mapMatrix P)).det := by
  rw [RingHom.map_det, map_timeSymbol]


section Corollary

variable {b t f : ℕ} [NeZero b] [NeZero t] [Nonempty I]
  {A : ℕ → Type*} [∀ a, CommRing (A a)]
  {π : ∀ a, A (a+1) →+* A a} {e : ∀ a, A a ≃+ (Fin f → ZMod (p^a))}
  (co : DigitCoordinates p f π e) (hp : p.Prime)
  (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a))))

/-- Corollary 1.2 in the compatible finite precision formulation. The
logarithmic derivative test is applied to the determinant of YI-P(X).
The grid list comes from the signed evaluations of that same determinant. -/
theorem global_return_profile
    (hf : 0 < f) (field : ∀ x : A 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (A 1) b) (w : Roots (A 1) t)
    (comp : ∀ a, (Polynomial.mapRingHom (primeDrop p a)).mapMatrix (P (a+1)) = P a)
    (reg : ∀ i j, independentAt p (detAt co hp (fun a => timeSymbol (P a)) 1)
      (z.val i) (w.val j)) :
    ∃ (Z : ∀ a, Roots (A a) b) (W : ∀ a, Roots (A a) t),
      Z 1 = z ∧ W 1 = w ∧
      (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
      (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
      ∀ s r, ∃ depth : Charts b t → Option ℕ,
        let G := detAt co hp (fun a => timeSymbol (P a))
        let zeros := zeroGrid (G 1) z w
        let xs := entries p s r (Fintype.card I) zeros depth
        let width := Fintype.card I * (b*p^s)
        (∀ u ∈ zeros, ∀ a : ℕ,
          signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔
            a+1 ≤ (depth u).getD (a+1)) ∧
        KernelProfile p 1 width (fun a => returnCount (b*p^s) (t*p^r) (P a))
          (returnEntries width xs) ∧
        xs.Perm (List.replicate (width*(t*p^r-1)) (some 0) ++ returnEntries width xs) := by
  have h (a : ℕ) :
      mapSymbol (primeDrop p a) (timeSymbol (P (a+1))).det = (timeSymbol (P a)).det := by
    rw [map_timeSymbol_det, comp a]
  obtain ⟨Z, W, hz, hw, cz, cw, profile⟩ :=
    global_kernel_profile co hp (fun a => timeSymbol (P a)) hf field hb ht z w h reg
  refine ⟨Z, W, hz, hw, cz, cw, fun s r => ?_⟩
  obtain ⟨depth, hd, hc⟩ := profile s r
  have _ : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨depth, hd, return_profile hp P hc⟩

end Corollary

/-- The one by one symbol Y-P(X). -/
def scalarTime (P : Polynomial R) : Symbol2 R := Polynomial.X - Polynomial.C P

theorem scalarTime_det [Unique I] (P : Matrix I I (Polynomial R)) :
    (timeSymbol P).det = scalarTime (P default default) := by
  rw [Matrix.det_unique]
  simp only [timeSymbol, Matrix.sub_apply, Matrix.diagonal_apply_eq, RingHom.mapMatrix_apply,
    Matrix.map_apply, scalarTime]

theorem scalarTime_zero (P : Polynomial R) (ζ η : R) :
    value (scalarTime P) ζ η = 0 ↔ η = P.eval ζ := by
  simp [value, scalarTime, sub_eq_zero]

theorem scalarTime_independent (P : Polynomial R) (p : ℕ) (ζ η : R) :
    independentAt p (scalarTime P) ζ η ↔
      (η = P.eval ζ → η ≠ 0 ∧
        ∀ c : R, c = c^p → ζ * P.derivative.eval ζ ≠ c * η) := by
  rw [independentAt, scalarTime_zero]
  simp only [scalarTime, value, Polynomial.derivative_sub, Polynomial.derivative_C,
    Polynomial.derivative_X, sub_zero, Polynomial.eval_one, mul_one, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub, Polynomial.eval_neg, mul_neg]
  simp only [neg_add_eq_sub, ne_eq, sub_eq_zero]
  exact forall_congr' fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => not_congr eq_comm

theorem scalarTime_slope {K : Type*} [Field K] (P : Polynomial K) (p : ℕ)
    (ζ η : K) (hη : η ≠ 0) :
    independentAt p (scalarTime P) ζ η ↔
      (η = P.eval ζ →
        ζ * P.derivative.eval ζ / P.eval ζ ≠ (ζ * P.derivative.eval ζ / P.eval ζ)^p) := by
  rw [scalarTime_independent]
  refine forall_congr' fun eq => ?_
  rw [← eq, and_iff_right hη]
  constructor
  · intro h fixed
    exact h _ fixed (div_mul_cancel₀ _ hη).symm
  · intro h c fixed same
    apply h
    rw [(div_eq_iff hη).mpr same, fixed.symm]


section DucciReturn

def ducciP (R : Type*) [CommRing R] : Matrix (Fin 1) (Fin 1) (Polynomial R) :=
  Matrix.of fun _ _ => 1 + Polynomial.X

theorem spatial_ducci {m : ℕ} (x : Fin 1 → Word m n) :
    spatialAct (ducciP (ZMod m)) x 0 = step (x 0) := by
  rw [spatialAct, Fintype.sum_unique]
  change (1 + Polynomial.X : Polynomial (ZMod m)).sum
    (fun i c => fun a => c * x 0 (a+i)) = _
  rw [Polynomial.sum_add_index, Polynomial.sum_X_index, ← Polynomial.C_1,
    Polynomial.sum_C_index]
  · funext a
    simp [step]
  · funext a
    exact zero_mul _
  · funext a
    exact zero_mul _
  · intro i
    funext a
    exact zero_mul _
  · intro i c e
    funext a
    exact add_mul _ _ _

theorem ducci_fixed_count (m n d : ℕ) [NeZero d] :
    globalCount n d (timeSymbol (ducciP (ZMod m))) = fixedCount m n d := by
  rw [return_count]
  let e : (Fin 1 → Word m n) ≃ Word m n :=
    { toFun := fun x => x 0
      invFun := fun y _ => y
      left_inv := fun x => funext fun i => congrArg x (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  have iter (x : Fin 1 → Word m n) (k : ℕ) :
      (spatialAct (ducciP (ZMod m)))^[k] x 0 = step^[k] (x 0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', spatial_ducci, ih]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e (fun x => ?_)
  rw [returnAct, sub_eq_zero, ← e.injective.eq_iff]
  exact (congrArg (· = x 0) (iter x d)).to_iff

end DucciReturn


section Roots

variable {K : Type*} [Field K]

theorem exhaust_roots {ι : Type*} [Fintype ι] (F : Polynomial K) (hF : F ≠ 0)
    (hdeg : F.natDegree = Fintype.card ι) (f : ι → K) (inj : Injective f)
    (roots : ∀ i, F.eval (f i) = 0) {x : K} (hx : F.eval x = 0) :
    ∃ i, f i = x := by
  classical
  by_contra h
  have fresh : x ∉ univ.image f := by simpa using h
  apply hF
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' F (insert x (univ.image f))
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact roots i
  · rw [card_insert_of_notMem fresh, card_image_of_injective _ inj, card_univ, hdeg]
    exact Nat.lt_succ_self _

theorem Roots.exhaustive {b : ℕ} [NeZero b] (z : Roots K b) {x : K} (hx : x^b = 1) :
    ∃ i, z.val i = x := by
  refine exhaust_roots (Polynomial.X^b - Polynomial.C (1 : K))
    (Polynomial.X_pow_sub_C_ne_zero (NeZero.pos b) _)
    (by rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_fin]) z.val ?_ ?_ ?_
  · intro i j eq
    by_contra ne
    exact (z.separated i j ne).ne_zero (sub_eq_zero.mpr eq)
  · intro i
    rw [Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C, z.pow_eq_one, sub_self]
  · rw [Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C, hx, sub_self]

/-- The Frobenius-fixed elements are precisely the embedded prime field. -/
theorem fixed_iff_prime_field (hp : p.Prime) (φ : ZMod p →+* K) (x : K) :
    x = x^p ↔ x ∈ Set.range φ := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have inj : Injective φ := by
    intro u v eq
    by_contra ne
    let z := u-v
    have nz : z.val ≠ 0 := by
      intro h
      exact ne (sub_eq_zero.mp ((ZMod.natCast_zmod_val z).symm.trans (by rw [h,Nat.cast_zero])))
    have cop := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) z.val_lt)).symm
    have unit : IsUnit z := by simpa using (ZMod.isUnit_iff_coprime z.val p).mpr cop
    exact (unit.map φ).ne_zero (by unfold z; rw [map_sub, eq, sub_self])
  have hz : (p : K) = 0 := by rw [← map_natCast φ, ZMod.natCast_self, map_zero]
  have fixed (u : ZMod p) : (φ u)^p = φ u := by
    have cast (j : ℕ) : (j : K)^p = (j : K) := by
      induction j with
      | zero => rw [Nat.cast_zero, zero_pow hp.ne_zero]
      | succ j ih => rw [Nat.cast_succ, prime_sum_power hp hz, ih, one_pow]
    rw [← ZMod.natCast_zmod_val u, map_natCast, cast]
  constructor
  · intro h
    exact exhaust_roots (Polynomial.X^p - Polynomial.X : Polynomial K)
      (Polynomial.X_pow_sub_X_ne_zero hp.one_lt)
      (by rw [Polynomial.natDegree_X_pow_sub_X hp.one_lt, ZMod.card]) φ inj
      (fun u => by rw [Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X,
        fixed, sub_self])
      (by rw [Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X, h.symm, sub_self])
  · rintro ⟨u, rfl⟩
    exact (fixed u).symm

/-- Scalar specialization with exactly the roots and the prime field in
Corollary 1.2. -/
theorem scalarTime_test {b t : ℕ} [NeZero b] [NeZero t]
    (hp : p.Prime) (φ : ZMod p →+* K) (z : Roots K b) (w : Roots K t)
    (P : Polynomial K) :
    (∀ i j, independentAt p (scalarTime P) (z.val i) (w.val j)) ↔
      ∀ ζ : K, ζ^b = 1 → (P.eval ζ)^t = 1 →
        ζ * P.derivative.eval ζ / P.eval ζ ∉ Set.range φ := by
  have nz (j : Fin t) : w.val j ≠ 0 := by
    intro h
    have eq := w.pow_eq_one j
    rw [h, zero_pow (NeZero.ne t)] at eq
    exact zero_ne_one eq
  constructor
  · intro ind ζ hz hw
    obtain ⟨i, rfl⟩ := z.exhaustive hz
    obtain ⟨j, eq⟩ := w.exhaustive hw
    rw [← fixed_iff_prime_field hp φ]
    exact (scalarTime_slope P p _ _ (nz j)).mp (ind i j) eq
  · intro test i j
    rw [scalarTime_slope P p _ _ (nz j)]
    intro eq
    rw [ne_eq, fixed_iff_prime_field hp φ]
    exact test _ (z.pow_eq_one i) (by rw [← eq, w.pow_eq_one])

end Roots

end Grid
end
end Ducci
