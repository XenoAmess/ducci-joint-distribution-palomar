module
public import GridTower
public import LinearDiagonal
public import ReturnGrid
@[expose] public section

namespace Ducci.Grid
noncomputable section

/-- A single integral matrix polynomial, with no given extension. The numerical
Smith profile and an integral linear diagonalization have the same table. -/
theorem integral_smith {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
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
            ∃ u v : (I → Array2 (Integral p) (b*p^s) (t*p^r)) ≃ₗ[Integral p]
                (Fin xs.length → Integral p),
              ∀ x i, v (matrixAct A x) i = limitEntry (Integral p) p (xs.get i) * u x i := by
  obtain ⟨S,z,w,cz,cw,grid⟩ := integral_grid hp hb ht
  refine ⟨S,z,w,cz,cw,?_⟩
  intro I _ _ _ A reg
  obtain ⟨Z,W,hz,hw,cZ,cW,H⟩ := grid A reg
  refine ⟨Z,W,hz,hw,cZ,cW,fun s r => ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨depth,hd,prof⟩ := H s r
  refine ⟨depth,hd,prof,?_⟩
  exact matrixAct_limit_smith (projection p) (fun a x => x.2 a)
    (fun _ _ h => Subtype.ext (funext h))
    (fun x hx => ⟨⟨x,hx⟩,fun _ => rfl⟩) hp A prof

/-- Apply the grid theorem to YI-P(X), with the same integral coefficients.
The return list is determined including its multiplicity of unit entries. -/
theorem integral_return {p n d : ℕ} (hp : p.Prime) [NeZero n] [NeZero d]
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I (Polynomial (Integral p)))
    {xs : List (Option ℕ)}
    (grid : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (levels (timeSymbol P) a)) xs) :
    ∃ ys, KernelProfile p 1 (Fintype.card I*n)
        (fun a => returnCount n d (spatialLevels P a)) ys ∧
      xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++ ys) := by
  have level (a : ℕ) : levels (timeSymbol P) a = timeSymbol (spatialLevels P a) :=
    map_timeSymbol (projection p a) P
  simp only [level] at grid
  exact ⟨_, return_profile hp (spatialLevels P) grid⟩

end
end Ducci.Grid

namespace Ducci
theorem cube_symmetry (a s r : ℕ) (hs : 0 < s) (hr : 0 < r) :
    cubeExponent a s r = cubeExponent a r s := by
  simp only [cubeExponent, ite_eq_right hs.ne', ite_eq_right hr.ne',
    Nat.add_comm s r, Nat.min_comm s r]
end Ducci
