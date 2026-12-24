module

public import BoundaryTest

@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Ducci.SlopeTest PowerSeries Matrix
noncomputable section

/-- A diagonal form with linear changes of coordinates over the coefficient ring. -/
def linearForm {R : Type*} [CommRing R] {I : Type*} [Fintype I]
    (p n d : ℕ) (A : Matrix I I (Symbol2 R)) (xs : List (Option ℕ)) :=
  ∃ u v : (I → Array2 R n d) ≃ₗ[R] (Fin xs.length → R),
    ∀ x i, v (matrixAct A x) i = limitEntry R p (xs.get i) * u x i

/-- The ring for the full diagonalization is the inverse limit of the scalar rings. -/
def integralForm {p : ℕ} {I : Type*} [Fintype I]
    (n d : ℕ) (A : Matrix I I (Symbol2 (Integral p))) (xs : List (Option ℕ)) :=
  linearForm p n d A xs

/-- The two possible signs of the time coordinate on the time axis. -/
def axisZero {K : Type*} [CommRing K] (p : ℕ) (G : Polynomial (PowerSeries K)) : Prop :=
  if p = 2 then X ∣ G.eval 1 ∨ X ∣ G.eval (-1) else X ∣ G.eval 1

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)]

/-- First nonzero digit of p times the prescribed family, with infinity allowed. -/
def startDepth (p : ℕ) (b : ∀ a, R a) : Option ℕ := by
  classical
  exact if h : ∃ n, (p:R (n+1))*b (n+1) ≠ 0 then some (Nat.find h) else none

def pairedDepth (b y : ∀ a, R a) : Option ℕ :=
  (startDepth 2 b).bind (fun i => (startDepth 2 y).map (max i))

def timeDepth (p : ℕ) (b : ∀ a, R a) :=
  if p = 2 then pairedDepth b (fun i => 1+b i) else startDepth p b

/-- The scalar kernel in the spatial cyclic quotient for a time branch. -/
def seedCount (p s r : ℕ) (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a) (a : ℕ) :=
  let u := c a * X + (p : PowerSeries (R a))*PowerSeries.C (b a)
  let h := cycleRel (R a) (p^s)
  Nat.card {x : SeriesBlock h // blockMap h ((1+u)^(p^r)-1)*x = 0}
end

section
variable {p b t : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p)
    (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p)))

def scalar (a : ℕ) : ZMod (p^a) →+* S.R a :=
  ZMod.castHom (ringChar.dvd (show ((p^a : ℕ) : S.R a) = 0 by
    have h : (p^a : ℕ) • (1:S.R a) = 0 := by
      apply (S.e a).injective
      rw [map_nsmul,map_zero]
      funext i
      simp only [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]
    simpa [nsmul_eq_mul] using h)) _

def primeMap : ZMod p →+* S.R 1 :=
  ZMod.castHom (ringChar.dvd (show (p : S.R 1) = 0 by
    have h : ((p^1 : ℕ) : S.R 1) = 0 := by
      rw [← map_natCast (scalar S 1),ZMod.natCast_self,map_zero]
    simpa only [pow_one] using h)) _

def extension (a : ℕ) := (mapSymbol (scalar S a)).mapMatrix (levels A a)
def levelDet (a : ℕ) := mapSymbol (scalar S a) (levels A a).det

/-- Linear independence of the two logarithmic partials over the prime field. -/
def logTest (b t : ℕ) (G : Symbol2 (S.R 1)) :=
  ∀ x y : S.R 1, x^b = 1 → y^t = 1 → value G x y = 0 →
    ∀ u v : ZMod p,
      primeMap S u * (x * (G.eval (Polynomial.C y)).derivative.eval x) +
      primeMap S v * (y * value G.derivative x y) = 0 → u = 0 ∧ v = 0

/-- The table includes compatible lifts and all allowed sign pairs at two. -/
def signedTable (s r : ℕ) (xs : List (Option ℕ)) :=
  ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t) (depth : Charts b t → Option ℕ),
    Z 1 = z ∧ W 1 = w ∧
    (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
    (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
    (∀ u ∈ zeroGrid (levelDet S A 1) z w, ∀ a : ℕ,
      signedValueZero p s r (levelDet S A (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
        ↔ a+1 ≤ (depth u).getD (a+1)) ∧
    xs.Perm (entries p s r (Fintype.card I) (zeroGrid (levelDet S A 1) z w) depth)

/-- The three equivalent tests, the unconditional bound, the lower
threshold for positive exponents and the exact contact deficit. -/
def interior (s r : ℕ) (xs : List (Option ℕ)) :=
  let P := levelDet S A 1
  let Z := zeroGrid P z w
  let q := p^min s r
  let v := p^(min s r-1)
  let h := max s r-min s r
  let N := aboveLevel 0 xs
  let J := xs.count (some (h+1))
  let table := signedTable S z w A s r xs
  let test := N = Z.card*q ∧ J = Z.card*(q-v)
  Z.card*q ≤ N ∧
  (logTest S b t P ↔ table) ∧ (table ↔ test) ∧
  (N = Z.card*q →
    J ≤ Z.card*(q-v) ∧
    (∀ a, 0 < a → a ≤ h → some a ∉ xs) ∧
    ∃ e : Charts b t → ℕ, (∀ u ∈ Z,
      pointContact p s r P (z.val u.1) (w.val u.2) (e u) ∧ 1 ≤ e u ∧ e u ≤ p ∧
        (e u = 1 ↔ independentAt p P (z.val u.1) (w.val u.2))) ∧
      Z.card*(q-v)-J = v * ∑ u ∈ Z, (e u-1))

/-- At the origin use corank. On an open axis use its partial derivative. -/
def edgeTest (s r : ℕ) :=
  let P := levelDet S A 1
  ∀ u ∈ zeroGrid P z w,
    let x := z.val u.1
    let y := w.val u.2
    match s,r with
    | 0,0 => corank (residual (extension S A 1) x y) = 1
    | 0,_+1 => value P.derivative x y ≠ 0
    | _+1,_ => (P.eval (Polynomial.C y)).derivative.eval x ≠ 0

end

theorem boundaryEdges {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))) (s r : ℕ), s = 0 ∨ r = 0 →
        ∃ xs : List (Option ℕ),
          GridLinearSmith p (b*p^s) (t*p^r) (levels A) xs ∧
          KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
            (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
          integralForm (b*p^s) (t*p^r) A xs ∧
          (edgeTest S z w A s r ↔ signedTable S z w A s r xs) ∧
          (signedTable S z w A s r xs ↔
            aboveLevel 0 xs = (zeroGrid (levelDet S A 1) z w).card) := by
  exact Ducci.Boundary.integral_boundary hp hb ht

theorem boundaryInterior {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        let P := levelDet S A 1
        let M := (zeroGrid P z w).card
        (logTest S b t P ↔
          globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
          globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1))) ∧
        ∀ s r, 0 < s → 0 < r → ∃ xs : List (Option ℕ),
          GridLinearSmith p (b*p^s) (t*p^r) (levels A) xs ∧
          KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
            (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
          integralForm (b*p^s) (t*p^r) A xs ∧
          interior S z w A s r xs := by
  exact Ducci.Grid.integral_test hp hb ht

theorem boundaryDiagonal {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hp : p.Prime) (A : Matrix I I (Symbol2 (Integral p))) (n d : ℕ) [NeZero n] [NeZero d] :
    ∃ xs : List (Option ℕ),
      GridLinearSmith p n d (levels A) xs ∧
      KernelProfile p 1 (Fintype.card I*n*d)
        (fun a => globalCount n d (levels A a)) xs ∧
      integralForm n d A xs := by
  exact Ducci.Grid.integral_diagonal hp A n d

theorem boundaryEquivalence {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {s r : ℕ} {xs : List (Option ℕ)} (edge : s = 0 ∨ r = 0)
    (profile : KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs) :
    let regular := edgeTest S z w A s r
    let table := signedTable S z w A s r xs
    let minimal := aboveLevel 0 xs = (zeroGrid (levelDet S A 1) z w).card
    (regular ↔ table) ∧ (table ↔ minimal) := by
  obtain ⟨e,h⟩ := Ducci.Boundary.boundary_equivalence S hp z w A hb ht edge profile
  exact ⟨(Ducci.Boundary.criterion_iff S hp z w A s r).trans e,h⟩

theorem boundaryPositive {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {s r : ℕ} (hs : 0 < s) (hr : 0 < r) {xs : List (Option ℕ)}
    (prof : KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs) :
    interior S z w A s r xs := by
  exact Ducci.Grid.integral_verdict S hp z w A hb ht hs hr prof

theorem boundaryTwoCounts {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    let P := levelDet S A 1
    let M := (zeroGrid P z w).card
    logTest S b t P ↔
      globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
      globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1)) := by
  exact Ducci.Grid.logarithmic_iff_two_counts S hp z w A hb ht

theorem boundaryCorank {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I]
    (S : Tower p) (hp : p.Prime)
    (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (s r : ℕ) (A : Matrix I I (Symbol2 (Integral p))) {N : ℕ}
    (first : globalCount (b*p^s) (t*p^r) (levels A 1) = p^N) :
    let P := levelDet S A 1
    let Z := zeroGrid P z w
    let M := extension S A 1
    let c := fun u : Charts b t => corank (residual M (z.val u.1) (w.val u.2))
    (∑ u ∈ Z, c u) * p^min s r ≤ N ∧
    (N = Z.card*p^min s r → ∀ u ∈ Z, c u = 1) := by
  exact Ducci.Grid.grid_corank S hp z w hb ht s r A first

theorem boundaryOrigin {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I*(b*p^0)*(t*p^0))
      (fun a => globalCount (b*p^0) (t*p^0) (levels A a)) xs) :
    let P := levelDet S A 1
    (∀ u ∈ zeroGrid P z w,
      corank (residual (extension S A 1) (z.val u.1) (w.val u.2)) = 1) ↔
      signedTable S z w A 0 0 xs := by
  exact (boundaryEquivalence S hp z w A hb ht (s := 0) (r := 0)
    (Or.inl rfl) profile).1

theorem boundaryVertical {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (j : ℕ) {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I*(b*p^0)*(t*p^(j+1)))
      (fun a => globalCount (b*p^0) (t*p^(j+1)) (levels A a)) xs) :
    let P := levelDet S A 1
    (∀ u ∈ zeroGrid P z w,
      value P.derivative (z.val u.1) (w.val u.2) ≠ 0) ↔
      signedTable S z w A 0 (j+1) xs := by
  exact (boundaryEquivalence S hp z w A hb ht (s := 0) (r := (j+1))
    (Or.inl rfl) profile).1

theorem boundaryHorizontal {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (S : Tower p) (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (j : ℕ) {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I*(b*p^(j+1))*(t*p^0))
      (fun a => globalCount (b*p^(j+1)) (t*p^0) (levels A a)) xs) :
    let P := levelDet S A 1
    (∀ u ∈ zeroGrid P z w,
      (P.eval (Polynomial.C (w.val u.2))).derivative.eval (z.val u.1) ≠ 0) ↔
      signedTable S z w A (j+1) 0 xs := by
  exact (boundaryEquivalence S hp z w A hb ht (s := (j+1)) (r := 0)
    (Or.inr rfl) profile).1

theorem boundaryKernel {K I : Type*} [Field K] [Finite K] [Fintype I]
    (M : Matrix I I K) :
    Nat.card {x // M *ᵥ x = 0} = Nat.card K ^ corank M := by
  exact Ducci.Grid.corank_card M

theorem boundaryPositiveCorank {K I : Type*} [Field K] [Finite K] [Fintype I]
    [DecidableEq I] (M : Matrix I I K) (zero : M.det = 0) :
    1 ≤ corank M := by
  exact Ducci.Grid.positive_corank M zero

theorem boundaryBlockCorank {K I : Type*} [Field K] [Finite K] [Fintype I]
    {p : ℕ} [DecidableEq I] (hp : p.Prime) (hz : (p:K) = 0)
    (s r : ℕ) (A : Matrix I I (Symbol2 K)) (z w : K) :
    Nat.card K ^ (corank (residual A z w)*p^min s r) ≤
      shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) := by
  exact Ducci.Grid.block_corank hp hz s r A z w

theorem boundarySingular {K I : Type*} [Field K] [Finite K] [Fintype I] [DecidableEq I]
    {p s r : ℕ} (hp : p.Prime) (hz : (p:K) = 0)
    (A : Matrix I I (Symbol2 K)) (z w : K)
    (zero : value A.det z w = 0) (dy : value A.det.derivative z w = 0)
    (sr : s ≤ r) (dx : s = r → (A.det.eval (Polynomial.C w)).derivative.eval z = 0) :
    Nat.card K ^ (if s = r then 2*p^s-1 else 2*p^s) ≤
      shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) := by
  exact Ducci.Boundary.singular_bound hp hz A z w zero dy sr dx

theorem boundaryAtOne {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    {p a : ℕ} (hp : p.Prime) (nil : (p:K)^a = 0)
    (A : Matrix I I (Symbol2 K)) (z w : K) :
    shiftBlockCount 1 1 ((normalize z w).mapMatrix A) =
      Nat.card {x // residual A z w *ᵥ x = 0} := by
  exact Ducci.Boundary.origin_count hp nil A z w

theorem boundaryPivot {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (unit : ∃ i j, IsUnit (M.adjugate i j)) :
    Nat.card {x // M *ᵥ x = 0} = Nat.card {x : K // M.det * x = 0} := by
  exact Ducci.Boundary.pivot_count M unit

theorem boundaryAxisNecessary {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    [Finite K] [Nontrivial K] {p : ℕ} (hp : p.Prime) (hz : (p:K) = 0)
    (field : ∀ x : K, x ≠ 0 → IsUnit x)
    (A : Matrix I I (Polynomial (PowerSeries K))) (j : ℕ)
    (zero : constantCoeff (A.det.eval 1) = 0)
    (minimal : shiftBlockCount 1 (p^(j+1)) A = Nat.card K) :
    constantCoeff (A.det.derivative.eval 1) ≠ 0 := by
  exact Ducci.Boundary.vertical_necessary hp hz field A j zero minimal

theorem boundaryAxisProfile {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))}
    {I : Type*} [Fintype I] [DecidableEq I]
    (co : DigitCoordinates p d π e) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) (j : ℕ) :
    ∃ z, (∀ a, axisZero p (A (a+1)).det ↔ a+1 ≤ Option.getD z (a+1)) ∧
      ∀ a, shiftBlockCount 1 (p^(j+1)) (A (a+1)) =
        p^(d*truncMass (a+1) (shiftEntries (j+1) [z])) := by
  exact Ducci.Boundary.axis_matrix co hp hd field A comp zero simple j

theorem boundaryContactCount {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (M : ∀ a, Matrix I I (Symbol2 (S.R a))) (z w : ∀ a, S.R a)
    (cm : ∀ a, (mapSymbol (S.π a)).mapMatrix (M (a+1)) = M a)
    (hz : ∀ a, S.π a (z (a+1)) = z a) (hw : ∀ a, S.π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)
    {e : ℕ}
    (simple : simpleY (normalize (z 1) (w 1) (M 1).det))
    (cap : DeterminantContact p (normalize (z 1) (w 1) (M 1).det) e) :
    shiftBlockCount p p ((normalize (z 2) (w 2)).mapMatrix (M 2)) = p^(S.f*(p+e)) := by
  exact Ducci.Boundary.contact_count S hp M z w cm hz hw zero simple cap

theorem boundaryExchange {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (M : ∀ a, Matrix I I (Symbol2 (S.R a))) (z w : ∀ a, S.R a)
    (cm : ∀ a, (mapSymbol (S.π a)).mapMatrix (M (a+1)) = M a)
    (hz : ∀ a, S.π a (z (a+1)) = z a) (hw : ∀ a, S.π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)
    {e f : ℕ}
    (y : simpleY (normalize (z 1) (w 1) (M 1).det))
    (x : simpleY (normalize (w 1) (z 1) (exchange _ (M 1).det)))
    (e₁ : DeterminantContact p (normalize (z 1) (w 1) (M 1).det) e)
    (e₂ : DeterminantContact p (normalize (w 1) (z 1) (exchange _ (M 1).det)) f) : e = f := by
  exact Ducci.Boundary.contact_exchange S hp M z w cm hz hw zero y x e₁ e₂

theorem boundaryMass {b t s r : ℕ} (p a m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) (edge : s = 0 ∨ r = 0) :
    truncMass a (entries p s r m Z depth) =
      ∑ u ∈ Z, truncMass a (shiftEntries (s+r) [depth u]) := by
  exact Ducci.Boundary.entries_boundary p a m Z depth edge

theorem boundaryChoose {p k : ℕ} (hp : p.Prime) (j : ℕ) (lt : j < p^k) :
    ¬p ∣ (p^k-1).choose j ∧
      (0 < j → ((p^k).choose j).factorization p = k - j.factorization p) := by
  exact Ducci.Boundary.choose_valuation hp j lt

theorem boundarySurvivors {p k j : ℕ} (hp : p.Prime) (pos : 0 < j) (lt : j < p^(k+1)) :
    p ∣ (p^(k+1)).choose j ∧
      (¬ p^2 ∣ (p^(k+1)).choose j ↔ p^k ∣ j) := by
  exact Ducci.Boundary.surviving_indices hp pos lt

theorem boundaryBinary {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {d : ℕ} {b : ∀ a, R a} (drop : ∀ a, DigitDrop 2 a d (π a))
    (hb : ∀ a, π a (b (a+1)) = b a)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (y : ∀ a, R a)
    (hy : ∀ a, π a (y (a+1)) = y a)
    (hunit : ∀ a, IsUnit (b (a+1)-y (a+1))) :
    KernelProfile 2 d 1 (fun a => Nat.card {x : R a // (2*(2*(b a*y a)))*x = 0})
      (shiftEntries 1 [pairedDepth b y]) := by
  exact Ducci.Boundary.binary_first drop hb field y hy hunit

theorem boundaryStep {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}
    {i j : ℕ} (drop : ∀ a, DigitDrop p a d (π a))
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (hb : ∀ a, π a (b (a+1)) = b a) (hp : p.Prime)
    (le : i ≤ j) (hj : p = 2 → 0 < j) (a : ℕ) :
    seedCount p i (j+1) c b (a+1) = p^(d*p^i)*seedCount p i j c b a := by
  exact Ducci.Boundary.axis_step drop hc hb hp le hj a

theorem boundaryScalar {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}
    (drop : ∀ a, DigitDrop p a d (π a)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (hb : ∀ a, π a (b (a+1)) = b a) (j : ℕ) :
    KernelProfile p d 1 (seedCount p 0 (j+1) c b)
      (shiftEntries (j+1) [timeDepth p b]) := by
  exact Ducci.Boundary.axis_profile drop hp field hc hb j

theorem boundaryPoint {p s r : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (M : ∀ a, Matrix I I (Symbol2 (S.R a))) (z w : ∀ a, S.R a)
    (cm : ∀ a, (mapSymbol (S.π a)).mapMatrix (M (a+1)) = M a)
    (hz : ∀ a, S.π a (z (a+1)) = z a) (hw : ∀ a, S.π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)
    (edge : s = 0 ∨ r = 0) :
    let count := fun a => shiftBlockCount (p^s) (p^r)
      ((normalize (z a) (w a)).mapMatrix (M a))
    let good := if s = 0 then
        if r = 0 then corank (residual (M 1) (z 1) (w 1)) = 1
        else w 1 * value (M 1).det.derivative (z 1) (w 1) ≠ 0
      else z 1 * ((M 1).det.eval (Polynomial.C (w 1))).derivative.eval (z 1) ≠ 0
    p^S.f ≤ count 1 ∧ (count 1 = p^S.f → good) ∧
    (good → ∃ d : Option ℕ,
      (∀ a, signedValueZero p s r (M (a+1)).det (z (a+1)) (w (a+1)) ↔
        a+1 ≤ d.getD (a+1)) ∧
      ∀ a, count (a+1) = p^(S.f*truncMass (a+1) (shiftEntries (s+r) [d]))) := by
  have h := Ducci.Boundary.point_law S hp M z w cm hz hw zero edge
  exact ⟨h.lower,h.necessary,h.sufficient⟩

theorem boundaryAllOrders {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        let P := levelDet S A 1
        let M := (zeroGrid P z w).card
        (logTest S b t P ↔
          globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
          globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1))) ∧
        ∀ s r, ∃ xs : List (Option ℕ),
          GridLinearSmith p (b*p^s) (t*p^r) (levels A) xs ∧
          KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
            (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
          integralForm (b*p^s) (t*p^r) A xs ∧
          (let Z := zeroGrid P z w
           let c := fun u : Charts b t =>
             corank (residual (extension S A 1) (z.val u.1) (w.val u.2))
           (∑ u ∈ Z, c u) * p^min s r ≤ aboveLevel 0 xs ∧
             (aboveLevel 0 xs = M*p^min s r → ∀ u ∈ Z, c u = 1)) ∧
          (s = 0 ∨ r = 0 →
            (edgeTest S z w A s r ↔ signedTable S z w A s r xs) ∧
            (signedTable S z w A s r xs ↔ aboveLevel 0 xs = M)) ∧
          (0 < s → 0 < r → interior S z w A s r xs) := by
  obtain ⟨S,⟨z⟩,⟨w⟩⟩ := Tower.exists_grid hp hb ht
  refine ⟨S,z,w,S.complete z,S.complete w,?_⟩
  intro I _ _ _ A
  refine ⟨boundaryTwoCounts S hp z w A hb ht,?_⟩
  intro s r
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨xs,diag,prof,lim⟩ := boundaryDiagonal hp A (b*p^s) (t*p^r)
  refine ⟨xs,diag,prof,lim,?_,fun edge => boundaryEquivalence S hp z w A hb ht edge prof,
    fun hs hr => boundaryPositive S hp z w A hb ht hs hr prof⟩
  apply boundaryCorank S hp z w hb ht s r A
  simpa only [one_mul,mass_start] using prof.2 1

end
end DucciClaims
