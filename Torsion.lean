module

public import GridTheorem

/-!
## Torsion length at a residue zero

The list uses `some 0` for a unit and `none` for a zero diagonal entry.
We compute the total of the finite exponents and the number of free
summands separately. The formulas apply to both orientations of the
two cyclic variables, including zero on either axis.
-/
@[expose] public section

namespace Ducci.Grid.Torsion

open Finset

/-- The sum of the finite Smith exponents, with units contributing zero. -/
def torsionLength (xs : List (Option ℕ)) : ℕ := (xs.map (·.getD 0)).sum

/-- The number of zero diagonal entries. -/
def freeRank (xs : List (Option ℕ)) : ℕ := xs.count none

theorem finite_sum (xs : List (Option ℕ)) :
    torsionLength xs = (xs.filterMap id).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [torsionLength] at ih ⊢ <;> exact ih

@[simp] theorem length_append (xs ys : List (Option ℕ)) :
    torsionLength (xs ++ ys) = torsionLength xs + torsionLength ys := by
  simp [torsionLength]

@[simp] theorem rank_append (xs ys : List (Option ℕ)) :
    freeRank (xs ++ ys) = freeRank xs + freeRank ys := by
  simp [freeRank]

@[simp] theorem length_replicate (n c : ℕ) :
    torsionLength (List.replicate n (some c)) = n*c := by
  simp [torsionLength, List.sum_replicate]

@[simp] theorem rank_replicate (n c : ℕ) :
    freeRank (List.replicate n (some c)) = 0 := by
  simp [freeRank, List.count_replicate]

theorem perm_invariant {xs ys : List (Option ℕ)} (e : xs.Perm ys) :
    torsionLength xs = torsionLength ys ∧ freeRank xs = freeRank ys :=
  ⟨(e.map (fun x : Option ℕ => x.getD 0)).sum_eq, e.count_eq none⟩

/-- At sufficiently high precision the two invariants are respectively
the constant term and slope of the truncated mass. -/
theorem mass_linear (xs : List (Option ℕ)) {a : ℕ} (ha : torsionLength xs ≤ a) :
    truncMass a xs = torsionLength xs + a * freeRank xs := by
  induction xs with
  | nil => simp [truncMass, torsionLength, freeRank]
  | cons x xs ih =>
    have e : torsionLength (x :: xs) = x.getD 0 + torsionLength xs := by
      simp [torsionLength]
    rw [e] at ha ⊢
    have h := ih (by omega)
    rw [show truncMass a (x :: xs) = min a (x.getD a) + truncMass a xs by
      simp [truncMass], h]
    cases x with
    | none => simp [freeRank, Nat.mul_add]; omega
    | some c =>
      simp only [Option.getD_some] at ha ⊢
      rw [min_eq_right (by omega : c ≤ a)]
      simp [freeRank, Nat.add_assoc]

private theorem linear_unique {l₁ l₂ r₁ r₂ a : ℕ}
    (h : ∀ i ≥ a, l₁+i*r₁ = l₂+i*r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have e := h a le_rfl
  have d := h (a+1) (Nat.le_succ _)
  rw [Nat.add_mul, Nat.add_mul, one_mul, one_mul] at d
  have r : r₁ = r₂ := by omega
  rw [r] at e
  exact ⟨Nat.add_right_cancel e, r⟩

theorem mass_invariant {xs ys : List (Option ℕ)}
    (eq : ∀ a, truncMass a xs = truncMass a ys) :
    torsionLength xs = torsionLength ys ∧ freeRank xs = freeRank ys := by
  let a := max (torsionLength xs) (torsionLength ys)
  have h (i : ℕ) (hi : a ≤ i) := (mass_linear xs ((le_max_left _ _).trans hi)).symm.trans
    ((eq i).trans (mass_linear ys ((le_max_right _ _).trans hi)))
  exact linear_unique h

theorem rank_shift (g : ℕ) (xs : List (Option ℕ)) :
    freeRank (shiftEntries g xs) = freeRank xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [freeRank, shiftEntries] at ih ⊢ <;> exact ih

/-- Every finite coordinate gains g, while infinity stays infinite. -/
theorem length_shift (g : ℕ) (xs : List (Option ℕ)) :
    torsionLength (shiftEntries g xs) + g * freeRank xs =
      torsionLength xs + g * xs.length := by
  induction xs with
  | nil => simp [torsionLength, shiftEntries, freeRank]
  | cons x xs ih =>
    cases x <;> simp [torsionLength, freeRank, shiftEntries, Nat.mul_add] at ih ⊢ <;> omega

theorem length_shift_finite (g : ℕ) (xs : List (Option ℕ)) :
    torsionLength (shiftEntries g xs) =
      torsionLength xs + g * (xs.length - freeRank xs) := by
  have bound : freeRank xs ≤ xs.length := List.count_le_length
  have h := length_shift g xs
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left g bound
  omega

/-- The quotient in the torsion formula. -/
def geometric (p k : ℕ) : ℕ := (p+1)*(p^k-1)/(p-1)

variable {p : ℕ}

theorem geometric_exact (hp : 2 ≤ p) (k : ℕ) :
    (p-1) * ((p+1) * ∑ j ∈ range k, p^j) = (p+1)*(p^k-1) := by
  have sum : (p-1)*(∑ j ∈ range k, p^j) + 1 = p^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.mul_add, add_right_comm, ih, pow_succ',
        Nat.sub_mul, one_mul, Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ (by omega))]
  rw [Nat.mul_left_comm, ← sum, Nat.add_sub_cancel]

theorem geometric_sum (hp : 2 ≤ p) (k : ℕ) :
    geometric p k = (p+1) * ∑ j ∈ range k, p^j := by
  rw [geometric, ← geometric_exact hp k, Nat.mul_div_cancel_left _ (by omega : 0 < p-1)]

theorem geometric_step (hp : 2 ≤ p) (k : ℕ) :
    geometric p (k+1) = geometric p k + (p+1)*p^k := by
  rw [geometric_sum hp, geometric_sum hp, sum_range_succ, Nat.mul_add]

private theorem tower_step (p k : ℕ) (c : Option ℕ) :
    towerList p (k+1) c =
      List.replicate (p^(k+1)-p^k) (some 1) ++ shiftEntries 2 (towerList p k c) := by
  rw [towerList_step, nextProfile]
  congr 1
  generalize towerList p k c = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [shiftEntries, raiseEntries] at ih ⊢ <;> exact ih

theorem tower_width (hp : 2 ≤ p) (k : ℕ) (c : Option ℕ) :
    (towerList p k c).length = p^k := by
  induction k with
  | zero => rw [towerList_zero]; simp
  | succ k ih =>
    rw [tower_step, List.length_append, List.length_replicate, shiftEntries,
      List.length_map, ih, Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))]

theorem tower_rank (p k : ℕ) (c : Option ℕ) :
    freeRank (towerList p k c) = if c = none then 1 else 0 := by
  induction k with
  | zero => rw [towerList_zero]; cases c <;> simp [freeRank]
  | succ k ih => rw [tower_step, rank_append, rank_replicate, rank_shift, zero_add, ih]

/-- Equal levels. The terminal entry is counted exactly when finite. -/
theorem tower_length (hp : 2 ≤ p) (k : ℕ) (c : Option ℕ) :
    torsionLength (towerList p k c) + 2*k * freeRank (towerList p k c) =
      geometric p k + c.getD 0 := by
  induction k with
  | zero => simp [towerList_zero, torsionLength, geometric]
  | succ k ih =>
    have step := length_shift 2 (towerList p k c)
    rw [tower_width hp] at step
    have le : p^k ≤ p^(k+1) := Nat.pow_le_pow_right (n := p) (by omega) (Nat.le_succ k)
    rw [tower_step, length_append, length_replicate, Nat.mul_one, rank_append,
      rank_replicate, zero_add, rank_shift, Nat.mul_succ, Nat.add_mul,
      geometric_step hp, Nat.add_mul p 1, one_mul, ← pow_succ']
    omega


/-- The absolute difference between the two levels. -/
def gap (s r : ℕ) := max s r - min s r

theorem gap_balance (s r : ℕ) : 2*min s r + gap s r = s+r := by
  unfold gap
  omega

theorem local_rank (p s r : ℕ) (c : Option ℕ) :
    freeRank (localEntries p s r c) = if c = none then 1 else 0 := by
  simp [localEntries, rank_shift, tower_rank]

theorem local_balance (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    torsionLength (localEntries p s r c) + (s+r)*freeRank (localEntries p s r c) =
      geometric p (min s r) + gap s r * p^min s r + c.getD 0 := by
  rw [localEntries, length_append, length_replicate, Nat.mul_zero, zero_add,
    rank_append, rank_replicate, zero_add, rank_shift, ← gap_balance s r, Nat.add_mul]
  have h := length_shift (gap s r) (towerList p (min s r) c)
  rw [tower_width hp] at h
  have t := tower_length hp (min s r) c
  unfold gap at *
  omega

theorem local_finite (hp : 2 ≤ p) (s r c : ℕ) :
    torsionLength (localEntries p s r (some c)) =
      geometric p (min s r) + gap s r * p^min s r + c ∧
    freeRank (localEntries p s r (some c)) = 0 := by
  simpa [local_rank] using local_balance hp s r (some c)

theorem local_infinite (hp : 2 ≤ p) (s r : ℕ) :
    torsionLength (localEntries p s r none) + (s+r) =
      geometric p (min s r) + gap s r * p^min s r ∧
    freeRank (localEntries p s r none) = 1 := by
  simpa [local_rank] using local_balance hp s r none

/-- The signed formula uses ordinary integer subtraction at infinite depth. -/
theorem local_formula (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    (torsionLength (localEntries p s r c) : ℤ) =
      ↑((p+1)*(p^min s r-1)/(p-1)) + ↑((max s r - min s r) * p^min s r) +
      (match c with
       | some n => (n : ℤ)
       | none => -(↑(s+r) : ℤ)) := by
  change _ = (↑(geometric p (min s r)) : ℤ) + ↑(gap s r * p^min s r) + _
  cases c with
  | some n => simp only; exact_mod_cast (local_finite hp s r n).1
  | none =>
    have h := (local_infinite hp s r).1
    simp only
    omega

theorem axes (hp : 2 ≤ p) {s r : ℕ} (h : s = 0 ∨ r = 0) (c : Option ℕ) :
    torsionLength (localEntries p s r c) = (c.map (· + (s+r))).getD 0 ∧
    freeRank (localEntries p s r c) = if c = none then 1 else 0 := by
  have k : min s r = 0 := by omega
  have g : gap s r = s+r := by unfold gap; omega
  refine ⟨?_, local_rank ..⟩
  cases c with
  | some n => simp [(local_finite hp s r n).1, k, g, geometric, Nat.add_comm]
  | none =>
    have e := (local_infinite hp s r).1
    simp [k, g, geometric] at e
    simp [e]


/-- The row indexed by i < k has the same multiplicity at levels k,k
and at levels s,r. Its positive exponent increases by the level gap. -/
theorem row_shift {s r i : ℕ} (hi : i < min s r) :
    0 < min s r + min s r + 1 - 2*(i+1) ∧
    s+r+1-2*(i+1) = min s r + min s r + 1 - 2*(i+1) + gap s r := by
  unfold gap
  omega

theorem middle_rank (p s r count k : ℕ) :
    freeRank (middleRow p s r count k) = 0 := by
  induction k with
  | zero => simp [middleRow, freeRank]
  | succ k ih =>
    unfold middleRow at *
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, rank_append, rank_replicate, ih, zero_add]

theorem middle_sum (p s r count k : ℕ) :
    torsionLength (middleRow p s r count k) =
      count * ∑ i ∈ range k, (p-1)*p^i*(s+r+1-2*(i+1)) := by
  induction k with
  | zero => simp [middleRow, torsionLength]
  | succ k ih =>
    unfold middleRow at *
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, length_append, length_replicate, ih, sum_range_succ,
      Nat.mul_add count, Nat.mul_assoc]

/-- After dropping the initial units, the local list is precisely the
displayed intermediate rows and one terminal entry, up to permutation. -/
theorem local_rows (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    (shiftEntries (gap s r) (towerList p (min s r) c)).Perm
      (middleRow p s r 1 (min s r) ++ [c.map (· + (s+r))]) := by
  apply recover_with_rank
  · rw [shiftEntries, List.length_map, tower_width hp, List.length_append,
      List.length_singleton, middle_length (by omega : 0 < p), one_mul]
  intro a
  have middle : truncMass a (middleRow p s r 1 (min s r)) =
      ∑ i ∈ range (min s r), (p-1)*p^i*min a (s+r+1-2*(i+1)) := by
    have H := shifted_mass_range a 0 (fun i => (p-1)*p^i)
      (fun i => s+r+1-2*(i+1)) (min s r)
    have idShift (xs : List (Option ℕ)) : shiftEntries 0 xs = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => cases x <;> simp [shiftEntries] at ih ⊢
    rw [idShift] at H
    simpa only [middleRow, one_mul, Nat.add_zero] using H
  rw [gap, tower_mass_closed, ← middle]
  simp [truncMass]

theorem local_decomposition (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    torsionLength (localEntries p s r c) =
      torsionLength (middleRow p s r 1 (min s r)) + (c.map (· + (s+r))).getD 0 := by
  have h := (perm_invariant (local_rows hp s r c)).1
  unfold gap at h
  rw [localEntries, length_append, length_replicate, Nat.mul_zero, zero_add, h, length_append]
  simp [torsionLength]

theorem middle_equal (hp : 2 ≤ p) (k : ℕ) :
    torsionLength (middleRow p k k 1 k) + 2*k = geometric p k := by
  have h := (local_infinite hp k k).1
  rw [local_decomposition hp] at h
  simpa [gap, two_mul] using h

theorem middle_equal_sub (hp : 2 ≤ p) (k : ℕ) :
    torsionLength (middleRow p k k 1 k) = (p+1)*(p^k-1)/(p-1) - 2*k :=
  Nat.eq_sub_of_add_eq (middle_equal hp k)

theorem middle_unequal (hp : 2 ≤ p) (s r : ℕ) :
    torsionLength (middleRow p s r 1 (min s r)) =
      torsionLength (middleRow p (min s r) (min s r) 1 (min s r)) +
      gap s r * (p^min s r - 1) := by
  have h := (local_infinite hp s r).1
  rw [local_decomposition hp] at h
  simp only [Option.map_none, Option.getD_none, Nat.add_zero] at h
  have e := middle_equal hp (min s r)
  have g := gap_balance s r
  have le := Nat.le_mul_of_pos_right (gap s r) (pow_pos (by omega : 0 < p) (min s r))
  rw [Nat.mul_sub, Nat.mul_one]
  omega


section Global

variable {b t : ℕ}

/-- Summing the one-zero formulas recovers the two invariants of the
actual Smith table, including its units, for an arbitrary zero set. -/
theorem entries_invariants (p s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    torsionLength (entries p s r m Z depth) =
      ∑ u ∈ Z, torsionLength (localEntries p s r (depth u)) ∧
    freeRank (entries p s r m Z depth) =
      ∑ u ∈ Z, freeRank (localEntries p s r (depth u)) := by
  let L (u : Charts b t) := torsionLength (localEntries p s r (depth u))
  apply linear_unique (a := torsionLength (entries p s r m Z depth) + ∑ u ∈ Z, L u)
  intro i hi
  rw [← mass_linear _ ((Nat.le_add_right _ _).trans hi), entries_mass, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  have le : L u ≤ ∑ v ∈ Z, L v := single_le_sum (f := L) (fun _ _ => Nat.zero_le _) hu
  exact mass_linear _ (le.trans ((Nat.le_add_left _ _).trans hi))

theorem entries_rank (p s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    freeRank (entries p s r m Z depth) = (Z.filter fun u => depth u = none).card := by
  rw [(entries_invariants p s r m Z depth).2, card_filter]
  simp only [local_rank]

theorem entries_balance (hp : 2 ≤ p) (s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    torsionLength (entries p s r m Z depth) + (s+r)*freeRank (entries p s r m Z depth) =
      Z.card * (geometric p (min s r) + gap s r * p^min s r) +
      ∑ u ∈ Z, (depth u).getD 0 := by
  obtain ⟨h, e⟩ := entries_invariants p s r m Z depth
  rw [h, e, mul_sum, ← sum_add_distrib]
  simp only [local_balance hp, sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_add]

theorem entries_length_formula (hp : 2 ≤ p) (s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    torsionLength (entries p s r m Z depth) =
      Z.card * (geometric p (min s r) + gap s r * p^min s r) +
      (∑ u ∈ Z, (depth u).getD 0) - (s+r)*(Z.filter fun u => depth u = none).card := by
  rw [← entries_balance hp s r m Z depth, entries_rank, Nat.add_sub_cancel]

end Global


section Cokernel

abbrev ZeroSlot (xs : List (Option ℕ)) := {i : Fin xs.length // xs.get i = none}
abbrev FiniteSlot (xs : List (Option ℕ)) := {i : Fin xs.length // xs.get i ≠ none}

theorem zero_slots (xs : List (Option ℕ)) :
    Fintype.card (ZeroSlot xs) = freeRank xs := by
  unfold ZeroSlot
  rw [Fintype.card_subtype, card_filter]
  induction xs with
  | nil => simp [freeRank]
  | cons x xs ih =>
    change (∑ i : Fin (xs.length+1), if (x :: xs).get i = none then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    cases x <;> simp [freeRank, Nat.add_comm] at ih ⊢ <;> exact ih

theorem finite_slots (xs : List (Option ℕ)) :
    (∑ i : FiniteSlot xs, (xs.get i.val).getD 0) = torsionLength xs := by
  have a := Fintype.sum_subtype_add_sum_subtype (fun i => xs.get i = none)
    (fun i => (xs.get i).getD 0)
  have z : ∑ i : ZeroSlot xs, (xs.get i.val).getD 0 = 0 :=
    sum_eq_zero fun i _ => by rw [i.property]; rfl
  rw [z, zero_add] at a
  rw [a, ← List.sum_ofFn]
  simpa only [torsionLength, List.map_ofFn, Function.comp_def] using
    congrArg (fun ys : List (Option ℕ) => (ys.map (·.getD 0)).sum) (List.ofFn_get xs)

variable (R : Type*) [CommRing R]

/-- The finite-exponent factors. A unit contributes the zero quotient. -/
abbrev FinitePart (p : ℕ) (xs : List (Option ℕ)) :=
  (i : FiniteSlot xs) → R ⧸ Ideal.span { (p:R) ^ (xs.get i.val).getD 0 }

theorem finite_annihilator (p : ℕ) (xs : List (Option ℕ)) (z : FinitePart R p xs) :
    (p:R)^torsionLength xs • z = 0 := by
  funext i
  rw [Pi.smul_apply]
  let e := (xs.get i.val).getD 0
  let J : Ideal R := Ideal.span {(p:R)^e}
  have le : e ≤ torsionLength xs := by
    rw [← finite_slots]
    exact single_le_sum (f := fun j : FiniteSlot xs => (xs.get j.val).getD 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨x,hx⟩ := J.mkQ_surjective (z i)
  rw [← hx, ← map_smul, Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
  unfold J
  rw [Ideal.mem_span_singleton, smul_eq_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (p:R) le) x

variable {R} {V : Type*} [AddCommGroup V] [Module R V]

/-- A diagonalization gives an actual splitting of the cokernel into free
coordinates and the stated cyclic quotients, even at infinite depth. -/
theorem diagonal_cokernel {xs : List (Option ℕ)} (p : ℕ) (T : V → V)
    (u v : V ≃ₗ[R] (Fin xs.length → R))
    (diag : ∀ x i, v (T x) i = limitEntry R p (xs.get i) * u x i) :
    ∃ f : V →ₗ[R] V, (∀ x, f x = T x) ∧
      Nonempty ((V ⧸ f.range) ≃ₗ[R] ((Fin (freeRank xs) → R) × FinitePart R p xs)) := by
  let f : V →ₗ[R] V :=
    { toFun := T
      map_add' := by
        intro x y
        apply v.injective
        funext i
        rw [map_add, Pi.add_apply, diag, diag, diag, map_add, Pi.add_apply, mul_add]
      map_smul' := by
        intro a x
        apply v.injective
        funext i
        rw [RingHom.id_apply, map_smul, Pi.smul_apply, diag, diag,
          map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  let J (i : FiniteSlot xs) : Ideal R := Ideal.span {(p:R)^(xs.get i.val).getD 0}
  let q : V →ₗ[R] ((ZeroSlot xs → R) × FinitePart R p xs) :=
    { toFun := fun y => (fun i => v y i.val, fun i => (J i).mkQ (v y i.val))
      map_add' := by
        intro x y
        simp only [map_add, Pi.add_apply, Prod.mk_add_mk]
        rfl
      map_smul' := by
        intro a x
        simp only [RingHom.id_apply, map_smul, Pi.smul_apply, Prod.smul_mk]
        rfl }
  have onto : Function.Surjective q := by
    rintro ⟨z,w⟩
    choose x hx using fun i => (J i).mkQ_surjective (w i)
    let y (i : Fin xs.length) := if h : xs.get i = none then z ⟨i,h⟩ else x ⟨i,h⟩
    refine ⟨v.symm y, Prod.ext ?_ ?_⟩
    · funext i
      change v (v.symm y) i.val = z i
      rw [LinearEquiv.apply_symm_apply]
      unfold y
      rw [dite_eq_left i.property]
    · funext i
      change (J i).mkQ (v (v.symm y) i.val) = w i
      rw [LinearEquiv.apply_symm_apply]
      unfold y
      rw [dite_eq_right i.property]
      exact hx i
  have eq : f.range = q.ker := by
    ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x,rfl⟩
      apply Prod.ext
      · funext i
        change v (T x) i.val = 0
        rw [diag, i.property, limitEntry, zero_mul]
      · funext i
        change (J i).mkQ (v (T x) i.val) = 0
        unfold J
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Ideal.mem_span_singleton, diag]
        cases hi : xs.get i.val with
        | none => exact (i.property hi).elim
        | some n => exact dvd_mul_right _ _
    · intro h
      have div (i : Fin xs.length) : limitEntry R p (xs.get i) ∣ v y i := by
        by_cases e : xs.get i = none
        · have zero : v y i = 0 := congrFun (congrArg Prod.fst h) ⟨i,e⟩
          rw [zero]
          exact dvd_zero _
        · have a : (J ⟨i,e⟩).mkQ (v y i) = 0 := congrFun (congrArg Prod.snd h) ⟨i,e⟩
          unfold J at a
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
            Ideal.mem_span_singleton] at a
          change (p:R)^(xs.get i).getD 0 ∣ v y i at a
          cases hi : xs.get i with
          | none => exact (e hi).elim
          | some n => rw [hi] at a; exact a
      choose x hx using div
      refine ⟨u.symm x, v.injective ?_⟩
      funext i
      change v (T (u.symm x)) i = v y i
      rw [diag, LinearEquiv.apply_symm_apply, ← hx]
  let e := (Fintype.equivFinOfCardEq (zero_slots xs)).symm
  exact ⟨f, fun _ => rfl, ⟨((Submodule.quotEquivOfEq _ _ eq).trans
    (q.quotKerEquivOfSurjective onto)).trans
    ((LinearEquiv.funCongrLeft R R e).prodCongr (LinearEquiv.refl R _))⟩⟩

end Cokernel


section Determinant

/-- Product of the integral Smith entries, keeping infinity distinct
from a unit. -/
theorem diagonal_product (R : Type*) [CommRing R] (p : ℕ) (xs : List (Option ℕ)) :
    (xs.map (limitEntry R p)).prod =
      if freeRank xs = 0 then (p:R)^torsionLength xs else 0 := by
  induction xs with
  | nil => simp [freeRank, torsionLength]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases x with
    | none => simp [limitEntry, freeRank]
    | some n =>
      by_cases h : freeRank xs = 0
      · unfold freeRank at h
        simp [freeRank, h, limitEntry, torsionLength, pow_add]
      · unfold freeRank at h
        simp [freeRank, h, limitEntry]

theorem diagonal_det (R : Type*) [CommRing R] (p : ℕ) (xs : List (Option ℕ)) :
    (Matrix.diagonal (fun i => limitEntry R p (xs.get i))).det =
      if freeRank xs = 0 then (p:R)^torsionLength xs else 0 := by
  rw [Matrix.det_diagonal, ← diagonal_product, ← List.prod_ofFn]
  simpa only [List.map_ofFn, Function.comp_def] using
    congrArg (fun ys => (ys.map (limitEntry R p)).prod) (List.ofFn_get xs)

theorem integral_power_ne (hp : 2 ≤ p) (n : ℕ) : (p : Integral p)^n ≠ 0 := by
  intro h
  have e := congrArg (projection p (n+1)) h
  rw [map_pow, map_natCast, map_zero, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at e
  exact Nat.not_dvd_of_pos_of_lt (Nat.pow_pos (by omega : 0 < p))
    (Nat.pow_lt_pow_right hp (Nat.lt_succ_self n)) e

theorem diagonal_det_zero (hp : 2 ≤ p) (xs : List (Option ℕ)) :
    (Matrix.diagonal (fun i => limitEntry (Integral p) p (xs.get i))).det = 0 ↔
      0 < freeRank xs := by
  rw [diagonal_det]
  split
  · exact iff_of_false (integral_power_ne hp _) (by omega)
  · exact iff_of_true rfl (by omega)

end Determinant


/-- The same depth and table witnesses as for integral Smith coordinates give
the signed tests, the two numerical invariants and a splitting of the actual
cokernel over the integral ring. -/
theorem integral_torsion {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        S.logarithmicTest hp b t (detAt S.co hp (levels A) 1) →
        ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t),
          Z 1 = z ∧ W 1 = w ∧
          (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
          (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
          ∀ s r, ∃ depth : Charts b t → Option ℕ,
            let G := detAt S.co hp (levels A)
            let zeros := zeroGrid (G 1) z w
            let xs := entries p s r (Fintype.card I) zeros depth
            (∀ u ∈ zeros, ∀ a : ℕ,
              signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
                ↔ a+1 ≤ (depth u).getD (a+1)) ∧
            KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
              (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
            (∀ u ∈ zeros, depth u = none ↔ ∀ a : ℕ,
              signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)) ∧
            freeRank xs = (zeros.filter fun u => depth u = none).card ∧
            torsionLength xs = (∑ u ∈ zeros, torsionLength (localEntries p s r (depth u))) ∧
            torsionLength xs + (s+r)*freeRank xs =
              zeros.card * (geometric p (min s r) + gap s r * p^min s r) +
              (∑ u ∈ zeros, (depth u).getD 0) ∧
            (∀ a ≥ torsionLength xs, globalCount (b*p^s) (t*p^r) (levels A a) =
              p^(torsionLength xs + a*freeRank xs)) ∧
            let V := I → Array2 (Integral p) (b*p^s) (t*p^r)
            ((Matrix.diagonal (fun i => limitEntry (Integral p) p (xs.get i))).det = 0 ↔
              0 < freeRank xs) ∧
            (∃ u v : V ≃ₗ[Integral p] (Fin xs.length → Integral p),
              ∀ x i, v (matrixAct A x) i = limitEntry (Integral p) p (xs.get i) * u x i) ∧
            ∃ f : V →ₗ[Integral p] V, (∀ x, f x = matrixAct A x) ∧
              Nonempty ((V ⧸ f.range) ≃ₗ[Integral p]
                ((Fin (freeRank xs) → Integral p) × FinitePart (Integral p) p xs)) := by
  obtain ⟨S,z,w,cz,cw,H⟩ := integral_smith hp hb ht
  refine ⟨S,z,w,cz,cw,?_⟩
  intro I _ _ _ A reg
  obtain ⟨Z,W,hz,hw,cZ,cW,h⟩ := H A reg
  refine ⟨Z,W,hz,hw,cZ,cW,fun s r => ?_⟩
  obtain ⟨depth,hd,prof,u,v,diag⟩ := h s r
  refine ⟨depth,hd,prof,?_,entries_rank ..,(entries_invariants ..).1,
    entries_balance hp.two_le ..,?_,diagonal_det_zero hp.two_le _,⟨u,v,diag⟩,
    diagonal_cokernel p (matrixAct A) u v diag⟩
  · intro i hi
    constructor
    · intro e a
      rw [hd i hi a, e, Option.getD_none]
    · intro e
      cases d : depth i with
      | none => rfl
      | some n =>
        have bad := (hd i hi n).mp (e n)
        rw [d, Option.getD_some] at bad
        omega
  · intro a ha
    simpa only [Nat.one_mul, mass_linear _ ha] using prof.2 a

end Ducci.Grid.Torsion
