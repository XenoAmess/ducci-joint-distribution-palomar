module
public import FourExamples

@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Ducci.FourExamples Polynomial Function

/-- Compare lists after truncation at s+r+N, with infinity attaining the cap. -/
def fourCapAgreement (s r N : ℕ) (xs ys : List (Option ℕ)) : Prop :=
  let truncate := fun e : Option ℕ => some (min (s+r+N) (e.getD (s+r+N)))
  (xs.map truncate).Perm (ys.map truncate)

theorem fourCyclotomic (x : ℤ) :
    (x^3-2*x^2-3*x-1)*(x^3+3*x^2+2*x-1) =
      x^6+x^5+x^4+x^3+x^2+x+1-8*(x^4+2*x^3+x^2) := Ducci.seven_factorization x

theorem fourSignedEvaluation {R : Type*} [CommRing R] (u : R) (hu : u^3 = 1+3*u+2*u^2)
    (k : ℕ) (e : ℤ) (cs : List ℤ) :
    coord u (signedValue k e cs) = (poly R cs).eval ((e:R)*u^k) := Ducci.FourExamples.signed_eval u hu k e cs

theorem fourDivisibility (cs : List ℤ) (k l : ℕ) (e d : ℤ)
    (n : ℕ) (hn : n = 1 ∨ n = 2) :
    test (difference cs k l e d) (2^(n+1)) ↔ n+1 ≤ contactAt8 cs k l e d := test_depth cs k l e d n hn

theorem fourSignedChecks (i : Fin 6) :
    (signedChecks (row i) 1 3, signedChecks (row i) 6 2) = table i := checked i

theorem fourOrbitCycles : pairs.Nodup ∧
    pairs.map frobenius = [(2,6),(4,5),(1,3),(5,4),(3,1),(6,2)] := rotations

theorem fourCommonReduction (i : Fin 6) : spatialLevels (P i) 1 = ducciP (ZMod (2 ^ 1)) := same_reduction i

theorem fourThreshold : ∀ (x y u v : Bool),
    aboveLevel 1 (signs (comparison x y).1 u v) =
      aboveLevel 1 (signs (comparison x y).2 u v) ↔ (u,v) ≠ (x,y) := threshold_two

theorem fourTerminalComparison : ∀ (x y u v : Bool),
    (signs (comparison x y).1 u v).Perm (signs (comparison x y).2 u v) ↔
      (u,v) ≠ (x,y) := finite_comparison

theorem fourAllOrders (i : Fin 6) (s r : ℕ) : diagram i s r (listing i s r) := all_orders i s r

theorem fourScalarCounts (i : Fin 6) (s r a : ℕ) :
    Nat.card {x : ZMod (7*2^s) → ZMod (2^a) // action i (7*2^r) x = 0} =
      2 ^ truncMass a (listing i s r) := by
  rw [← scalar_count i (7*2^s) (7*2^r) a]
  simpa only [one_mul] using (all_orders i s r).1.2 a

theorem fourLinearSmith (i : Fin 6) (s r : ℕ) :
    LinearDiagonal.Presentation 2 (listing i s r)
      (fun a (x : ZMod (7*2^s) → ZMod (2^a)) => action i (7*2^r) x) := (all_orders i s r).smith

theorem fourSmithAt (i : Fin 6) (s r a : ℕ) :
    LinearSmithCoordinates 2 a (listing i s r)
      (fun x : ZMod (7*2^s) → ZMod (2^a) => action i (7*2^r) x) := (fourLinearSmith i s r).level a

theorem fourIntegralSmith (i : Fin 6) (s r : ℕ) : integralList i s r (listing i s r) := (all_orders i s r).integral

theorem fourCompareRows (i j : Fin 6) (s r : ℕ) :
    ((listing i s r).Perm (listing j s r) ↔
      (signs i (decide (0<s)) (decide (0<r))).Perm
        (signs j (decide (0<s)) (decide (0<r)))) ∧
    ∀ N, 2 ≤ N →
      (fourCapAgreement s r N (listing i s r) (listing j s r) ↔
        (listing i s r).Perm (listing j s r)) := by
  have h := Ducci.FourExamples.compare (all_orders i s r) (all_orders j s r)
  exact ⟨h,fun _ hN => (compare_truncated (all_orders i s r) (all_orders j s r) hN).trans h.symm⟩

theorem fourExplicitWitnesses (x y : Bool) (s r : ℕ) :
    let xs := listing (comparison x y).1 s r
    let ys := listing (comparison x y).2 s r
    (xs.Perm ys ↔ (decide (0<s),decide (0<r)) ≠ (x,y)) ∧
    ∀ N, 2 ≤ N → (fourCapAgreement s r N xs ys ↔ (decide (0<s),decide (0<r)) ≠ (x,y)) := by
  obtain ⟨h,hN⟩ := fourCompareRows (comparison x y).1 (comparison x y).2 s r
  have eq := h.trans (finite_comparison x y _ _)
  exact ⟨eq,fun N le => (hN N le).trans eq⟩

theorem fourIndependentClasses (x y : Bool) :
    ∃ i j : Fin 6,
      spatialLevels (P i) 1 = ducciP (ZMod (2 ^ 1)) ∧
      spatialLevels (P j) 1 = ducciP (ZMod (2 ^ 1)) ∧
      ∀ s r : ℕ,
        integralList i s r (listing i s r) ∧ integralList j s r (listing j s r) ∧
        ((listing i s r).Perm (listing j s r) ↔ (decide (0<s),decide (0<r)) ≠ (x,y)) ∧
        ∀ N, 2 ≤ N → (fourCapAgreement s r N (listing i s r) (listing j s r) ↔
          (decide (0<s),decide (0<r)) ≠ (x,y)) := integral_four_classes x y

end DucciClaims
