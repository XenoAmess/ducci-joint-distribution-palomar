module
public import SplitDegree
@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Ducci.Grid.MonicExtension Polynomial Function
variable {p b t d : ℕ} (T : Tower p)

theorem degreeSplitting (hp : p.Prime) (hd : 0 < d) [NeZero b] [NeZero t] :
    (∃ S : Tower p, S.f = d ∧
      Nonempty (Roots (S.R 1) b) ∧ Nonempty (Roots (S.R 1) t)) ↔
      orderOf (p : ZMod b) ∣ d ∧ orderOf (p : ZMod t) ∣ d := by
  exact Ducci.Grid.Tower.splitting_degree hp hd

theorem degreePrescribed (hp : p.Prime) (hd : 0 < d) :
    ∃ S : Tower p, S.f = d := by
  exact Ducci.Grid.Tower.prescribed_degree hp hd

theorem degreeResidueSize (hp : p.Prime) : Nat.card (T.R 1) = p^T.f := by
  exact Ducci.Grid.Tower.residue_size T hp

theorem degreeRootsIff (hp : p.Prime) [NeZero b] :
    Nonempty (Roots (T.R 1) b) ↔ b ∣ p^T.f - 1 := by
  exact Ducci.Grid.Tower.roots_iff_degree T hp

theorem degreeTwoOrders (hp : p.Prime) [NeZero b] [NeZero t] :
    (Nonempty (Roots (T.R 1) b) ∧ Nonempty (Roots (T.R 1) t)) ↔
      b ∣ p^T.f - 1 ∧ t ∣ p^T.f - 1 := by
  exact Ducci.Grid.Tower.two_orders T hp

theorem degreeOrderCondition (hp : p.Prime) (d b : ℕ) :
    b ∣ p^d - 1 ↔ orderOf (p : ZMod b) ∣ d := by
  exact Ducci.Grid.Tower.order_condition hp d b

theorem degreeCriterion (hp : p.Prime) [NeZero b] [NeZero t] :
    (Nonempty (Roots (T.R 1) b) ∧ Nonempty (Roots (T.R 1) t)) ↔
      orderOf (p : ZMod b) ∣ T.f ∧ orderOf (p : ZMod t) ∣ T.f := by
  exact Ducci.Grid.Tower.degree_criterion T hp

theorem degreeOne (hp : p.Prime) :
    Nonempty (Roots (T.R 1) 1) ∧ orderOf (p : ZMod 1) = 1 := by
  exact Ducci.Grid.Tower.degree_one T hp

theorem degreeCommon (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, orderOf (p : ZMod b) ∣ S.f ∧ orderOf (p : ZMod t) ∣ S.f ∧
      Nonempty (Roots (S.R 1) b) ∧ Nonempty (Roots (S.R 1) t) := by
  exact Ducci.Grid.Tower.common_degree hp hb ht

section
variable {K : Type} [Field K]

theorem degreeRootBound {P : K[X]} (nz : P ≠ 0) (v : Fin b → K)
    (inj : Injective v) (roots : ∀ i, P.eval (v i) = 0) : b ≤ P.natDegree := by
  exact Ducci.Grid.Tower.root_bound nz v inj roots

theorem degreeDivisorRoots (F P : K[X]) (nz : F ≠ 0) (dvd : P ∣ F)
    (v : Fin F.natDegree → K) (inj : Injective v) (roots : ∀ i, F.eval (v i) = 0) :
    ∃ z : Fin P.natDegree → K, Injective z ∧ ∀ i, P.eval (z i) = 0 := by
  exact Ducci.Grid.Tower.divisor_roots F P nz dvd v inj roots

theorem degreeRootsInField [Finite K] [NeZero b] :
    Nonempty (Roots K b) ↔ b ∣ Nat.card K - 1 := by
  exact Ducci.Grid.Tower.roots_in_field (K := K)

theorem degreeAvoidingPolynomial (hp : p.Prime) (n : ℕ) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree < p^(n+1)-1 ∧
      ∀ i : ℕ, 0 < i → i ≤ n → ∀ x : K, x^(p^i-1) = 1 → P.eval x = 0 := by
  exact Ducci.Grid.Tower.avoiding_polynomial (K := K) hp n

theorem degreeFullOrbit (hp : p.Prime) (hz : (p:K) = 0) (hd : 0 < d)
    (z : Roots K (p^d-1)) :
    ∃ x : K, x^(p^d) = x ∧ Injective (fun i : Fin d => x^(p^i.val)) := by
  exact Ducci.Grid.Tower.full_orbit hp hz hd z

theorem degreeOrbitPolynomial (hp : p.Prime) (hz : (p:K) = 0) (hd : 0 < d)
    (x : K) (close : x^(p^d) = x) :
    ∃ P : K[X], P.Monic ∧ P.natDegree = d ∧ P.IsRoot x ∧
      ∀ j, P.coeff j = P.coeff j ^ p := by
  exact Ducci.Grid.Tower.orbit_polynomial hp hz hd x close

variable {F : Type} [Field F]

theorem degreeOrbitIrreducible (hp : p.Prime) (hz : (p:K) = 0)
    (φ : F →+* K) (fixed : ∀ c, φ c = (φ c)^p)
    (hd : 0 < d) (x : K) (inj : Injective (fun i : Fin d => x^(p^i.val)))
    (P : F[X]) (deg : P.natDegree = d) (root : (P.map φ).IsRoot x) : Irreducible P := by
  exact Ducci.Grid.Tower.orbit_irreducible hp hz φ fixed hd x inj P deg root

end

theorem degreeIrreducible (hp : p.Prime) (hd : 0 < d) :
    ∃ c : Fin d → ZMod (p^1), Irreducible (relation c) := by
  exact Ducci.Grid.Tower.irreducible_degree hp hd

end DucciClaims
