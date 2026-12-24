module

public import Torsion

@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Ducci.Grid.Torsion Finset

/-- Section 2.3, sum over the finite exponents. -/
theorem torsionFiniteSum (xs : List (Option ℕ)) :
    torsionLength xs = (xs.filterMap id).sum :=
  Ducci.Grid.Torsion.finite_sum xs

/-- Section 2.3, torsion length of a concatenation. -/
theorem torsionLengthAppend (xs ys : List (Option ℕ)) :
    torsionLength (xs ++ ys) = torsionLength xs + torsionLength ys :=
  Ducci.Grid.Torsion.length_append xs ys

/-- Section 2.3, free rank of a concatenation. -/
theorem torsionRankAppend (xs ys : List (Option ℕ)) :
    freeRank (xs ++ ys) = freeRank xs + freeRank ys :=
  Ducci.Grid.Torsion.rank_append xs ys

/-- Section 2.3, torsion length of a repeated exponent. -/
theorem torsionLengthReplicate (n c : ℕ) :
    torsionLength (List.replicate n (some c)) = n*c :=
  Ducci.Grid.Torsion.length_replicate n c

/-- Section 2.3, free rank of a repeated finite exponent. -/
theorem torsionRankReplicate (n c : ℕ) :
    freeRank (List.replicate n (some c)) = 0 :=
  Ducci.Grid.Torsion.rank_replicate n c

/-- Section 2.3, invariance of both quantities under permutation. -/
theorem torsionPermInvariant {xs ys : List (Option ℕ)} (e : xs.Perm ys) :
    torsionLength xs = torsionLength ys ∧ freeRank xs = freeRank ys :=
  Ducci.Grid.Torsion.perm_invariant e

/-- Section 2.3, linear growth of the truncated sum at high precision. -/
theorem torsionMassLinear (xs : List (Option ℕ)) {a : ℕ} (ha : torsionLength xs ≤ a) :
    truncMass a xs = torsionLength xs + a * freeRank xs :=
  Ducci.Grid.Torsion.mass_linear xs ha

/-- Section 2.3, recovery of both quantities from the truncated sums. -/
theorem torsionMassInvariant {xs ys : List (Option ℕ)}
    (eq : ∀ a, truncMass a xs = truncMass a ys) :
    torsionLength xs = torsionLength ys ∧ freeRank xs = freeRank ys :=
  Ducci.Grid.Torsion.mass_invariant eq

/-- Section 2.3, preservation of free rank under translation. -/
theorem torsionRankShift (g : ℕ) (xs : List (Option ℕ)) :
    freeRank (shiftEntries g xs) = freeRank xs :=
  Ducci.Grid.Torsion.rank_shift g xs

/-- Section 2.3, correction for infinite exponents under translation. -/
theorem torsionLengthShift (g : ℕ) (xs : List (Option ℕ)) :
    torsionLength (shiftEntries g xs) + g * freeRank xs =
      torsionLength xs + g * xs.length :=
  Ducci.Grid.Torsion.length_shift g xs

/-- Section 2.3, translation of the finite exponents alone. -/
theorem torsionLengthShiftFinite (g : ℕ) (xs : List (Option ℕ)) :
    torsionLength (shiftEntries g xs) =
      torsionLength xs + g * (xs.length - freeRank xs) :=
  Ducci.Grid.Torsion.length_shift_finite g xs

variable {p : ℕ}

/-- Section 2.3, exact division in the geometric term. -/
theorem torsionGeometricExact (hp : 2 ≤ p) (k : ℕ) :
    (p-1) * ((p+1) * ∑ j ∈ range k, p^j) = (p+1)*(p^k-1) :=
  Ducci.Grid.Torsion.geometric_exact hp k

/-- Section 2.3, the geometric series identity. -/
theorem torsionGeometricSum (hp : 2 ≤ p) (k : ℕ) :
    geometric p k = (p+1) * ∑ j ∈ range k, p^j :=
  Ducci.Grid.Torsion.geometric_sum hp k

/-- Section 2.3, successive differences of the geometric term. -/
theorem torsionGeometricStep (hp : 2 ≤ p) (k : ℕ) :
    geometric p (k+1) = geometric p k + (p+1)*p^k :=
  Ducci.Grid.Torsion.geometric_step hp k

/-- Section 2.3, number of entries at equal levels. -/
theorem torsionTowerWidth (hp : 2 ≤ p) (k : ℕ) (c : Option ℕ) :
    (towerList p k c).length = p^k :=
  Ducci.Grid.Torsion.tower_width hp k c

/-- Section 2.3, free rank at equal levels. -/
theorem torsionTowerRank (p k : ℕ) (c : Option ℕ) :
    freeRank (towerList p k c) = if c = none then 1 else 0 :=
  Ducci.Grid.Torsion.tower_rank p k c

/-- Section 2.3, equal levels with the terminal entry. -/
theorem torsionTowerLength (hp : 2 ≤ p) (k : ℕ) (c : Option ℕ) :
    torsionLength (towerList p k c) + 2*k * freeRank (towerList p k c) =
      geometric p k + c.getD 0 :=
  Ducci.Grid.Torsion.tower_length hp k c

/-- Section 2.3, level sum in terms of the minimum and the gap. -/
theorem torsionGapBalance (s r : ℕ) : 2*min s r + gap s r = s+r :=
  Ducci.Grid.Torsion.gap_balance s r

/-- Section 2.3, one free summand exactly at infinite depth. -/
theorem torsionLocalRank (p s r : ℕ) (c : Option ℕ) :
    freeRank (localEntries p s r c) = if c = none then 1 else 0 :=
  Ducci.Grid.Torsion.local_rank p s r c

/-- Section 2.3, unsigned identity with free rank correction. -/
theorem torsionLocalBalance (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    torsionLength (localEntries p s r c) + (s+r)*freeRank (localEntries p s r c) =
      geometric p (min s r) + gap s r * p^min s r + c.getD 0 :=
  Ducci.Grid.Torsion.local_balance hp s r c

/-- Section 2.3, finite depth and zero free rank. -/
theorem torsionLocalFinite (hp : 2 ≤ p) (s r c : ℕ) :
    torsionLength (localEntries p s r (some c)) =
      geometric p (min s r) + gap s r * p^min s r + c ∧
    freeRank (localEntries p s r (some c)) = 0 :=
  Ducci.Grid.Torsion.local_finite hp s r c

/-- Section 2.3, infinite depth and one free summand. -/
theorem torsionLocalInfinite (hp : 2 ≤ p) (s r : ℕ) :
    torsionLength (localEntries p s r none) + (s+r) =
      geometric p (min s r) + gap s r * p^min s r ∧
    freeRank (localEntries p s r none) = 1 :=
  Ducci.Grid.Torsion.local_infinite hp s r

/-- Section 2.3, the signed length formula at a single residue zero. -/
theorem torsionLocalFormula (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    (torsionLength (localEntries p s r c) : ℤ) =
      ↑((p+1)*(p^min s r-1)/(p-1)) + ↑((max s r - min s r) * p^min s r) +
      (match c with
       | some n => (n : ℤ)
       | none => -(↑(s+r) : ℤ)) :=
  Ducci.Grid.Torsion.local_formula hp s r c

/-- Section 2.3, either level zero including the origin. -/
theorem torsionAxes (hp : 2 ≤ p) {s r : ℕ} (h : s = 0 ∨ r = 0) (c : Option ℕ) :
    torsionLength (localEntries p s r c) = (c.map (· + (s+r))).getD 0 ∧
    freeRank (localEntries p s r c) = if c = none then 1 else 0 :=
  Ducci.Grid.Torsion.axes hp h c

/-- Section 2.3, positivity and translation of each intermediate exponent. -/
theorem torsionRowShift {s r i : ℕ} (hi : i < min s r) :
    0 < min s r + min s r + 1 - 2*(i+1) ∧
    s+r+1-2*(i+1) = min s r + min s r + 1 - 2*(i+1) + gap s r :=
  Ducci.Grid.Torsion.row_shift hi

/-- Section 2.3, absence of free summands among intermediate rows. -/
theorem torsionMiddleRank (p s r count k : ℕ) :
    freeRank (middleRow p s r count k) = 0 :=
  Ducci.Grid.Torsion.middle_rank p s r count k

/-- Section 2.3, weighted sum over intermediate rows. -/
theorem torsionMiddleSum (p s r count k : ℕ) :
    torsionLength (middleRow p s r count k) =
      count * ∑ i ∈ range k, (p-1)*p^i*(s+r+1-2*(i+1)) :=
  Ducci.Grid.Torsion.middle_sum p s r count k

/-- Section 2.3, permutation into intermediate rows and a terminal entry. -/
theorem torsionLocalRows (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    (shiftEntries (gap s r) (towerList p (min s r) c)).Perm
      (middleRow p s r 1 (min s r) ++ [c.map (· + (s+r))]) :=
  Ducci.Grid.Torsion.local_rows hp s r c

/-- Section 2.3, the exact contribution of the terminal depth. -/
theorem torsionLocalDecomposition (hp : 2 ≤ p) (s r : ℕ) (c : Option ℕ) :
    torsionLength (localEntries p s r c) =
      torsionLength (middleRow p s r 1 (min s r)) + (c.map (· + (s+r))).getD 0 :=
  Ducci.Grid.Torsion.local_decomposition hp s r c

/-- Section 2.3, equal levels before subtraction. -/
theorem torsionMiddleEqual (hp : 2 ≤ p) (k : ℕ) :
    torsionLength (middleRow p k k 1 k) + 2*k = geometric p k :=
  Ducci.Grid.Torsion.middle_equal hp k

/-- Section 2.3, length of the intermediate rows at equal levels. -/
theorem torsionMiddleEqualSub (hp : 2 ≤ p) (k : ℕ) :
    torsionLength (middleRow p k k 1 k) = (p+1)*(p^k-1)/(p-1) - 2*k :=
  Ducci.Grid.Torsion.middle_equal_sub hp k

/-- Section 2.3, correction at unequal levels. -/
theorem torsionMiddleUnequal (hp : 2 ≤ p) (s r : ℕ) :
    torsionLength (middleRow p s r 1 (min s r)) =
      torsionLength (middleRow p (min s r) (min s r) 1 (min s r)) +
      gap s r * (p^min s r - 1) :=
  Ducci.Grid.Torsion.middle_unequal hp s r

section Global

variable {b t : ℕ}

/-- Section 2.3, both quantities summed over residue zeros. -/
theorem torsionEntriesInvariants (p s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    torsionLength (entries p s r m Z depth) =
      ∑ u ∈ Z, torsionLength (localEntries p s r (depth u)) ∧
    freeRank (entries p s r m Z depth) =
      ∑ u ∈ Z, freeRank (localEntries p s r (depth u)) :=
  Ducci.Grid.Torsion.entries_invariants p s r m Z depth

/-- Section 2.3, cardinality of the subset of infinite depths. -/
theorem torsionEntriesRank (p s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    freeRank (entries p s r m Z depth) = (Z.filter fun u => depth u = none).card :=
  Ducci.Grid.Torsion.entries_rank p s r m Z depth

/-- Section 2.3, full table including units and free entries. -/
theorem torsionEntriesBalance (hp : 2 ≤ p) (s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    torsionLength (entries p s r m Z depth) + (s+r)*freeRank (entries p s r m Z depth) =
      Z.card * (geometric p (min s r) + gap s r * p^min s r) +
      ∑ u ∈ Z, (depth u).getD 0 :=
  Ducci.Grid.Torsion.entries_balance hp s r m Z depth

/-- Section 2.3, explicit length of the full table. -/
theorem torsionEntriesLengthFormula (hp : 2 ≤ p) (s r m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) :
    torsionLength (entries p s r m Z depth) =
      Z.card * (geometric p (min s r) + gap s r * p^min s r) +
      (∑ u ∈ Z, (depth u).getD 0) - (s+r)*(Z.filter fun u => depth u = none).card :=
  Ducci.Grid.Torsion.entries_length_formula hp s r m Z depth

end Global

section Cokernel

/-- Section 2.3, number of coordinates contributing to the free part. -/
theorem torsionZeroSlots (xs : List (Option ℕ)) :
    Fintype.card (ZeroSlot xs) = freeRank xs :=
  Ducci.Grid.Torsion.zero_slots xs

/-- Section 2.3, sum indexed by the cyclic quotient factors. -/
theorem torsionFiniteSlots (xs : List (Option ℕ)) :
    (∑ i : FiniteSlot xs, (xs.get i.val).getD 0) = torsionLength xs :=
  Ducci.Grid.Torsion.finite_slots xs

variable (R : Type*) [CommRing R]

/-- Section 2.3, annihilation of the finite part by the indicated power. -/
theorem torsionFiniteAnnihilator (p : ℕ) (xs : List (Option ℕ)) (z : FinitePart R p xs) :
    (p:R)^torsionLength xs • z = 0 :=
  Ducci.Grid.Torsion.finite_annihilator R p xs z

variable {R} {V : Type*} [AddCommGroup V] [Module R V]

/-- Section 2.3, cokernel splitting from linear Smith coordinates. -/
theorem torsionDiagonalCokernel {xs : List (Option ℕ)} (p : ℕ) (T : V → V)
    (u v : V ≃ₗ[R] (Fin xs.length → R))
    (diag : ∀ x i, v (T x) i = limitEntry R p (xs.get i) * u x i) :
    ∃ f : V →ₗ[R] V, (∀ x, f x = T x) ∧
      Nonempty ((V ⧸ f.range) ≃ₗ[R] ((Fin (freeRank xs) → R) × FinitePart R p xs)) :=
  Ducci.Grid.Torsion.diagonal_cokernel p T u v diag

end Cokernel

section Determinant

/-- Section 2.3, product of the Smith entries. -/
theorem torsionDiagonalProduct (R : Type*) [CommRing R] (p : ℕ) (xs : List (Option ℕ)) :
    (xs.map (limitEntry R p)).prod =
      if freeRank xs = 0 then (p:R)^torsionLength xs else 0 :=
  Ducci.Grid.Torsion.diagonal_product R p xs

/-- Section 2.3, determinant in diagonal coordinates. -/
theorem torsionDiagonalDet (R : Type*) [CommRing R] (p : ℕ) (xs : List (Option ℕ)) :
    (Matrix.diagonal (fun i => limitEntry R p (xs.get i))).det =
      if freeRank xs = 0 then (p:R)^torsionLength xs else 0 :=
  Ducci.Grid.Torsion.diagonal_det R p xs

/-- Section 2.3, nonvanishing of powers in the inverse limit. -/
theorem torsionIntegralPowerNe (hp : 2 ≤ p) (n : ℕ) : (p : Integral p)^n ≠ 0 :=
  Ducci.Grid.Torsion.integral_power_ne hp n

/-- Section 2.3, vanishing of the Smith determinant and positive free rank. -/
theorem torsionDiagonalDetZero (hp : 2 ≤ p) (xs : List (Option ℕ)) :
    (Matrix.diagonal (fun i => limitEntry (Integral p) p (xs.get i))).det = 0 ↔
      0 < freeRank xs :=
  Ducci.Grid.Torsion.diagonal_det_zero hp xs

end Determinant

/-- Section 2.3, integral grid theorem with both invariants and the cokernel. -/
theorem integralGridTorsion {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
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
                ((Fin (freeRank xs) → Integral p) × FinitePart (Integral p) p xs)) :=
  Ducci.Grid.Torsion.integral_torsion hp hb ht

end DucciClaims
