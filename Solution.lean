module
public import SharpPrecision
@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Ducci.LiftRealization Function
open scoped Classical
noncomputable section
/-- Projection to precision a. -/
def scalarProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
/-- Reduce the entries of an integral matrix polynomial at each precision. -/
def coeffLevels {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Symbol2 (Integral p))) (a : ℕ) := (mapSymbol (scalarProjection p a)).mapMatrix A

/-- Coefficient reduction for the one-variable return family. -/
def lineLevels {p : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (P : Matrix J J (Polynomial (Integral p))) (a : ℕ) :=
  (Polynomial.mapRingHom (scalarProjection p a)).mapMatrix P
end
/-- The determinant extended to the coefficient ring using its scalar map.
The additive coordinates imply that the scalar map factors through ZMod (p^a). -/
noncomputable def gridDet {R : Type*} [CommRing R] {p f a : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (e : R ≃+ (Fin f → ZMod (p^a)))
    (A : Matrix I I (Symbol2 (ZMod (p^a)))) : Symbol2 R :=
  mapSymbol (ZMod.castHom (ringChar.dvd (show ((p^a : ℕ) : R) = 0 by
    have h : (p^a : ℕ) • (1:R) = 0 := by
      apply e.injective
      rw [map_nsmul,map_zero]
      funext i
      simp only [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]
    simpa [nsmul_eq_mul] using h)) R) A.det

/-- N is the cap on the terminal depth. None keeps the full list. -/
def cap (shift : ℕ) (N e : Option ℕ) : Option ℕ :=
  N.elim e (fun k => some (min (shift+k) (e.getD (shift+k))))
/-- Equality up to permutation after truncation at s+r+N. -/
def agree (s r : ℕ) (N : Option ℕ) (xs ys : List (Option ℕ)) : Prop :=
  (xs.map (cap (s+r) N)).Perm (ys.map (cap (s+r) N))


variable {p b t : ℕ} {J I : Type} [Fintype J] [DecidableEq J]

/-- Project a compatible tower element directly to its a-th component. -/
noncomputable def projectionAt (T : Tower p) (a : ℕ) : T.Limit →+* T.R a where
  toFun z := z.val a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

/-- The representative lifts must follow all Frobenius orbits, with exact
periods, and include only zeros on the specified residue grid. -/
def zeroOrbits (T : Tower p) (b t : ℕ) (G : Symbol2 (T.R 1))
    (x y : I → T.Limit) (d : I → ℕ) : Prop :=
  (∀ i, x i ^ b = 1 ∧ y i ^ t = 1 ∧ value G (projectionAt T 1 (x i)) (projectionAt T 1 (y i)) = 0) ∧
  (∀ i, 0 < d i ∧ projectionAt T 1 (x i) ^ (p^d i) = projectionAt T 1 (x i) ∧
      projectionAt T 1 (y i) ^ (p^d i) = projectionAt T 1 (y i)) ∧
  (∀ i j (k : Fin (d j)), projectionAt T 1 (x i) = projectionAt T 1 (x j) ^ (p^k.val) →
      projectionAt T 1 (y i) = projectionAt T 1 (y j) ^ (p^k.val) → i = j ∧ k.val = 0) ∧
  (∀ a c, a^b = 1 → c^t = 1 → value G a c = 0 →
      ∃ i, ∃ k : Fin (d i), projectionAt T 1 (x i)^(p^k.val) = a ∧ projectionAt T 1 (y i)^(p^k.val) = c)

/-- A missing cap exceeds every finite bound. -/
def within (N : Option ℕ) (k : ℕ) := N.getD (k+1) ≤ k

/-- At h=1 the nonempty all-size-two grid at positive dyadic orders
forces the second digit. At h≥2 a finite restriction is needed precisely
when an admitted determinant vanishes at precision h. -/
def sharpBound (T : Tower p) (A : Matrix J J (Symbol2 (Integral p)))
    (x y : I → T.Limit) (d : I → ℕ) (h s r : ℕ) (N : Option ℕ) : Prop :=
  (h = 1 → Nonempty I →
    within N (if p = 2 ∧ 0 < s ∧ 0 < r ∧ ∀ i, d i = 2 then 2 else 1)) ∧
  (2 ≤ h → (∃ i, signedValueZero p s r (gridDet (T.e h) (coeffLevels A h))
    (projectionAt T h (x i)) (projectionAt T h (y i))) → within N h)

/-- Compare the kernel profiles on all pairs of symbols in C. -/
def matrixAgreement (b t s r : ℕ) (C : Matrix J J (Symbol2 (Integral p)) → Prop)
    (N : Option ℕ) :=
  ∀ A, C A → ∀ B, C B → ∀ xs ys,
    KernelProfile p 1 (Fintype.card J * (b*p^s) * (t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (coeffLevels A a)) xs →
    KernelProfile p 1 (Fintype.card J * (b*p^s) * (t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (coeffLevels B a)) ys →
    agree s r N xs ys

/-- Compare the profiles on the actual spatial return matrices. -/
def lineAgreement (b t s r : ℕ) (C : Matrix J J (Polynomial (Integral p)) → Prop)
    (N : Option ℕ) :=
  ∀ P, C P → ∀ Q, C Q → ∀ xs ys,
    KernelProfile p 1 (Fintype.card J * (b*p^s))
      (fun a => returnCount (b*p^s) (t*p^r) (lineLevels P a)) xs →
    KernelProfile p 1 (Fintype.card J * (b*p^s))
      (fun a => returnCount (b*p^s) (t*p^r) (lineLevels Q a)) ys →
    agree s r N xs ys

/-- Intermediate families may contain any lifts within the class, provided
they contain all bounded perturbations of the base polynomial. -/
def allPrecisionFamilies (T : Tower p) (b t : ℕ) (A : Matrix J J (Symbol2 (Integral p)))
    (x y : I → T.Limit) (d : I → ℕ) :=
  ∀ h, 0 < h → ∀ s r N,
    let bound := sharpBound T A x y d h s r N
    (∀ C : Matrix J J (Symbol2 (Integral p)) → Prop,
      (∀ B, C B → coeffLevels B h = coeffLevels A h) →
      (∀ B : Rectangle b t J (Integral p), C (A + (p^h:ℕ) • Signed.expandBox B)) →
      (matrixAgreement b t s r C N ↔ bound)) ∧
    (∀ P : Matrix J J (Polynomial (Integral p)), A = timeSymbol P →
      ∀ C : Matrix J J (Polynomial (Integral p)) → Prop,
      (∀ Q, C Q → lineLevels Q h = lineLevels P h) →
      (∀ B : Strip b J (Integral p), C (P + (p^h:ℕ) • Signed.expandLine B)) →
      (lineAgreement b t s r C N ↔ bound))

/-- The splitting-grid statement includes existence of actual profiles,
so comparisons at suppressed and at unrestricted caps use the same lists. -/
def precisionOnGrid (T : Tower p) (b t : ℕ) :=
  ∀ {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
      (A : Matrix K K (Symbol2 (Integral p))),
    let G := gridDet (T.e 1) (coeffLevels A 1)
    (∀ a c : T.R 1, a^b = 1 → c^t = 1 → independentAt p G a c) →
    (∀ s r, ∃ xs, KernelProfile p 1 (Fintype.card K * (b*p^s) * (t*p^r))
      (fun j => globalCount (b*p^s) (t*p^r) (coeffLevels A j)) xs) ∧
    (∀ P : Matrix K K (Polynomial (Integral p)), A = timeSymbol P →
      ∀ s r, ∃ xs, KernelProfile p 1 (Fintype.card K * (b*p^s))
        (fun j => returnCount (b*p^s) (t*p^r) (lineLevels P j)) xs) ∧
    ∃ (I : Type) (_ : Fintype I) (x y : I → T.Limit) (d : I → ℕ),
      zeroOrbits T b t G x y d ∧ allPrecisionFamilies T b t A x y d

open Ducci.Grid.Orbit Ducci.Grid.Orbit.Precision
attribute [local instance] Representatives.instField Representatives.instChar Representatives.instFinite

private theorem cap_eq (s : ℕ) (N : Option ℕ) : cap s N = observe s N := by
  funext e
  cases N <;> rfl

private theorem matrix_eq (b t s r : ℕ) (C : SymbolMatrix p J → Prop) (N : Option ℕ) :
    matrixAgreement b t s r C N = AllAgree b t s r C N := by
  simp only [matrixAgreement,AllAgree,agree,agrees,cap_eq]
  rfl

private theorem line_eq (b t s r : ℕ) (C : Spatial p J → Prop) (N : Option ℕ) :
    lineAgreement b t s r C N = ReturnAgree b t s r C N := by
  simp only [lineAgreement,ReturnAgree,agree,agrees,cap_eq]
  rfl

private theorem exposed (hp : p.Prime) (T : Tower p) (A : SymbolMatrix p J) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    ∀ g : Representatives p b t I T.Limit (T.R 1), g.red = T.red →
      Covers g (detAt T.co hp (levels A) 1) →
      zeroOrbits T b t (gridDet (T.e 1) (coeffLevels A 1)) g.x g.y g.d := by
  intro _ _ g red cover
  unfold zeroOrbits
  have red' : g.red = projectionAt T 1 := red
  rw [← red']
  exact ⟨fun i => ⟨g.hx i,g.hy i,cover.1 i⟩,
    fun i => ⟨g.pos i,g.fx i,g.fy i⟩,g.distinct,cover.2⟩

private theorem reads [NeZero b] [NeZero t] (hp : p.Prime) (T : Tower p) (A : SymbolMatrix p J)
    {S : Type} (z : Signs p S) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain hp
    ∀ g : Representatives p b t I T.Limit (T.R 1), g.incl = T.incl hp →
    ∀ h s r N, sharpBound T A g.x g.y g.d h s r N =
      Guaranteed p h s r g.d (z.ok s r) (dets g z A) N := by
  intro _ _ _ _ _ g inc h s r N
  have es (i : I) :
      signedValueZero p s r (gridDet (T.e h) (coeffLevels A h))
        (projectionAt T h (g.x i)) (projectionAt T h (g.y i)) ↔
      Hit p (z.ok s r) (dets g z A) i h := by
    change signedValueZero p s r (detAt T.co hp (levels A) h)
      (T.proj h (g.x i)) (T.proj h (g.y i)) ↔ _
    simp only [signs_iff z.u z.v z.hu z.hv z.all,Hit,Signs.ok,dets,det_levels,
      g.value_threshold z.u z.v z.hu z.hv A i _ (T.proj h) h (T.proj_kernel hp h),inc]
  simp only [sharpBound,Guaranteed,es,within,atMost]
  by_cases e : p = 2 ∧ 0 < s ∧ 0 < r ∧ ∀ i, g.d i = 2
  · have e' : Exceptional p s r g.d := e
    simp only [ite_eq_left e,ite_eq_left e']
  · have e' : ¬ Exceptional p s r g.d := e
    simp only [ite_eq_right e,ite_eq_right e']

/-- Uniform criterion for both complete congruence classes. -/
theorem sharpPrecision [Nonempty J] (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) :
    ∃ T : Tower p, ∀ A : Matrix J J (Symbol2 (Integral p)),
      let G := gridDet (T.e 1) (coeffLevels A 1)
      (∀ a c : T.R 1, a^b = 1 → c^t = 1 → independentAt p G a c) →
      ∃ (I : Type) (_ : Fintype I) (x y : I → T.Limit) (d : I → ℕ),
        zeroOrbits T b t G x y d ∧
        ∀ h, 0 < h → ∀ s r N,
          let bound := sharpBound T A x y d h s r N
          (matrixAgreement b t s r (fun B => coeffLevels B h = coeffLevels A h) N ↔ bound) ∧
          (∀ P : Matrix J J (Polynomial (Integral p)), A = timeSymbol P →
            (lineAgreement b t s r (fun Q => lineLevels Q h = lineLevels P h) N ↔ bound)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,table⟩ := Ducci.Grid.Orbit.Precision.sharp_precision (J := J) hp hb ht
  refine ⟨T,?_⟩
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain hp
  intro A G slope
  have test : T.logarithmicTest hp b t (detAt T.co hp (levels A) 1) := by
    intro x y hx hy he
    exact (T.slope_iff hp _ _).mpr (slope x y hx hy he)
  obtain ⟨I,S,fi,fs,ne,g,z,red,inc,cv,eq⟩ := table A test
  refine ⟨I,fi,g.x,g.y,g.d,exposed hp T A g red cv,?_⟩
  intro h hh s r N
  simp only [reads hp T A z g inc,matrix_eq,line_eq]
  exact eq h hh s r N

/-- At every splitting grid, all intermediate families have the sharp
criterion at every cap and the full profiles exist. -/
theorem precisionAt (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) (T : Tower p)
    (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t) :
    precisionOnGrid T b t := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain hp
  intro K _ _ _ A G slope
  have test : T.logarithmicTest hp b t (detAt T.co hp (levels A) 1) := by
    intro x y hx hy he
    exact (T.slope_iff hp _ _).mpr (slope x y hx hy he)
  have ex (s r : ℕ) : ∃ xs, Profile b t s r A xs := by
    obtain ⟨_,_,pr⟩ := profile_exists hp T hb ht Z W A test s r
    exact ⟨_,pr⟩
  refine ⟨ex,?_,?_⟩
  · intro P eq s r
    obtain ⟨xs,hx⟩ := ex s r
    rw [eq,← return_eq] at hx
    obtain ⟨ys,hy,_⟩ := return_remove_units hp s r P hx
    exact ⟨ys,hy⟩
  obtain ⟨I,fi,g,red,inc,mem,full⟩ := Ducci.Grid.Orbit.system T hp hb ht Z W
    (fun x y => value G x y = 0)
  obtain ⟨S,fs,ne,⟨z⟩⟩ := signs_exist p
  have cv : Covers g G := by rw [Covers,red]; exact ⟨mem,full⟩
  refine ⟨I,fi,g.x,g.y,g.d,exposed hp T A g red cv,?_⟩
  intro h hh s r N
  simp only [reads hp T A z g inc,matrix_eq,line_eq]
  obtain ⟨box,line⟩ := Ducci.Grid.Orbit.Precision.precision_at hp T Z W A test z g red inc cv
    h hh s r N
  exact ⟨box,fun P eq => line P (eq.trans (return_eq P).symm)⟩

/-- Supply a single splitting tower, independent of the matrix size and
of the polynomial, witnessing the full intermediate-family result. -/
theorem precisionSplit (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) :
    ∃ (T : Tower p) (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t),
      (∀ a, a^b = 1 ↔ ∃ i, Z.val i = a) ∧
      (∀ c, c^t = 1 ↔ ∃ j, W.val j = c) ∧ precisionOnGrid T b t := by
  obtain ⟨T,⟨Z⟩,⟨W⟩⟩ := Tower.exists_grid hp hb ht
  exact ⟨T,Z,W,T.complete Z,T.complete W,precisionAt hp hb ht T Z W⟩

end DucciClaims