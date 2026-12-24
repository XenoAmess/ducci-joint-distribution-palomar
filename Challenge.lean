module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
/-!
# Recovering signed record tables from Smith heights
An infinite exponent is represented by none. At precision m+2 a nonempty
record (a,k) gives sign a and depth k+2, with the last depth capped.
-/
@[expose] public section
namespace Ducci
open Function PowerSeries
/-- Sum of exponents cut off at a, with none representing infinity. -/
def truncMass (a : ℕ) (es : List (Option ℕ)) := (es.map fun e => min a (e.getD a)).sum
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
namespace Grid
noncomputable section
/-- A complete set of b-th roots of unity separated by unit differences. -/
structure Roots (R : Type*) [CommRing R] (b : ℕ) where
  val : Fin b → R
  pow_eq_one : ∀ i, val i ^ b = 1
  separated : ∀ i j, i ≠ j → IsUnit (val i - val j)
/-- Two cyclic coordinates, time followed by space. -/
abbrev Array2.{u_2} (R : Type u_2) (n d : ℕ) := ZMod d → ZMod n → R
/-- Inner polynomial in space, outer polynomial in time. -/
abbrev Symbol2.{u_2} (R : Type u_2) [CommRing R] := Polynomial (Polynomial R)
/-- Pairs of indices of the two root systems. -/
abbrev Charts (b t : ℕ) := Fin b × Fin t
variable {R : Type*} [CommRing R] {b t : ℕ}
/-- Forward translation by the two exponents of each monomial. -/
def act {n d : ℕ} (P : Symbol2 R) (x : Array2 R n d) : Array2 R n d :=
  P.sum fun j f => f.sum fun i c => fun t a => c * x (t+j) (a+i)
/-- Apply a coefficient homomorphism in both polynomial variables. -/
def mapSymbol {S : Type*} [CommRing S] (φ : R →+* S) : Symbol2 R →+* Symbol2 S :=
  Polynomial.mapRingHom (Polynomial.mapRingHom φ)
variable {I : Type*} [Fintype I]
/-- Matrix polynomial acting on an array for each component. -/
def matrixAct {n d : ℕ} (A : Matrix I I (Symbol2 R)) (x : I → Array2 R n d) :
    I → Array2 R n d := fun i => ∑ j, act (A i j) (x j)
/-- Number of arrays killed by the original matrix action. -/
def globalCount (n d : ℕ) (A : Matrix I I (Symbol2 R)) :=
  Nat.card {x : I → Array2 R n d // matrixAct A x = 0}
/-- Evaluate at the spatial root ζ and time root η. -/
def value (P : Symbol2 R) (ζ η : R) := (P.eval (Polynomial.C η)).eval ζ
/-- Test the admissible sign pairs at precision a, allowing a minus sign
only at two and only along an axis with positive valuation. -/
def signedValueZero (p s r : ℕ) (P : Symbol2 R) (ζ η : R) : Prop :=
  (value P ζ η = 0) ∨ (p = 2 ∧ 0 < r ∧ value P ζ (-η) = 0) ∨
    (p = 2 ∧ 0 < s ∧ value P (-ζ) η = 0) ∨ (p = 2 ∧ 0 < s ∧ 0 < r ∧ value P (-ζ) (-η) = 0)
/-- At each zero the logarithmic derivatives are independent over the prime field. -/
def independentAt (p : ℕ) (P : Symbol2 R) (ζ η : R) : Prop :=
  value P ζ η = 0 →
    η * value P.derivative ζ η ≠ 0 ∧ ∀ c : R, c = c^p →
      ζ * (P.eval (Polynomial.C η)).derivative.eval ζ + c * (η * value P.derivative ζ η) ≠ 0
/-- Residue zeros on the rectangular root grid. -/
def zeroGrid.{u_4} {S : Type u_4} [CommRing S] (P : Symbol2 S) (z : Roots S b) (w : Roots S t) :
    Finset (Charts b t) := by
  classical
  exact Finset.univ.filter (fun u => value P (z.val u.1) (w.val u.2) = 0)
/-- The finite intermediate exponents with their multiplicities. -/
def middleRow (p s r count k : ℕ) :=
  (List.range k).flatMap (fun i =>
    List.replicate (count * ((p-1)*p^i)) (some (s+r+1-2*(i+1))))
/-- Full proposed list, with units, intermediate entries and one terminal entry per zero. -/
def entries (p s r m : ℕ) (Z : Finset (Charts b t)) (depth : Charts b t → Option ℕ) :=
  List.replicate (m*(b*p^s)*(t*p^r) - Z.card*p^min s r) (some 0) ++
  middleRow p s r Z.card (min s r) ++ Z.toList.map (fun u => (depth u).map (fun c => c+(s+r)))
end
end Grid

/-- Rank and kernel sizes prescribed by an exponent list at every precision. -/
def KernelProfile (p d w : ℕ) (N : ℕ → ℕ) (xs : List (Option ℕ)) : Prop :=
  xs.length = w ∧ ∀ a, N a = p^(d*truncMass a xs)
/-- Reduction by one digit, including ring sizes and the p-annihilator. -/
def DigitDrop {R S : Type*} [CommRing R] [CommRing S] (p a d : ℕ) (π : R →+* S) : Prop :=
  Function.Surjective π ∧ (∀ z, (p:R)*z = 0 ↔ π z = 0) ∧
  (p:R)^(a+1) = 0 ∧ Nat.card R = (p^(a+1))^d ∧ Nat.card S = (p^a)^d
section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a}

def DigitCoordinates (p d : ℕ) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))) : Prop :=
  ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j)
end

namespace Grid
noncomputable section
/-- Finite residue extension with compatible lifts at every precision. -/
structure Tower (p : ℕ) where
  f : ℕ
  hf : 0 < f
  R : ℕ → Type
  [ring : ∀ a, CommRing (R a)]
  π : ∀ a, R (a+1) →+* R a
  e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))
  co : DigitCoordinates p f π e
  field : IsField (R 1)
attribute [instance] Tower.ring
/-- The inverse limit of the prime power residue rings. -/
def integralSubring (p : ℕ) : Subring (∀ a, ZMod (p^a)) where
  carrier := {x | ∀ a, primeDrop p a (x (a+1)) = x a}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' {x y} hx hy a := by
    change primeDrop p a (x (a+1) + y (a+1)) = x a + y a
    rw [map_add,hx a,hy a]
  neg_mem' {x} hx a := by
    change primeDrop p a (-x (a+1)) = -x a
    rw [map_neg,hx a]
  mul_mem' {x y} hx hy a := by
    change primeDrop p a (x (a+1) * y (a+1)) = x a * y a
    rw [map_mul,hx a,hy a]
/-- Ring of p-adic integers represented by compatible residues. -/
abbrev Integral (p : ℕ) := ↥(integralSubring p)

namespace Tower
variable {p : ℕ} (T : Tower p)

/-- The ring of compatible elements of the finite free coefficient tower. -/
def limitSubring : Subring (∀ a, T.R a) where
  carrier := {x | ∀ a, T.π a (x (a+1)) = x a}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' {x y} hx hy a := by
    change T.π a (x (a+1) + y (a+1)) = x a + y a
    rw [map_add,hx a,hy a]
  neg_mem' {x} hx a := by
    change T.π a (-x (a+1)) = -x a
    rw [map_neg,hx a]
  mul_mem' {x y} hx hy a := by
    change T.π a (x (a+1) * y (a+1)) = x a * y a
    rw [map_mul,hx a,hy a]

abbrev Limit := ↥T.limitSubring

def proj (a : ℕ) : T.Limit →+* T.R a where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

abbrev red : T.Limit →+* T.R 1 := T.proj 1
end Tower
end
end Grid
namespace LiftRealization
open Polynomial
noncomputable section
/-- Reduction of scalars to a field of characteristic p. -/
def scalarMap.{u_2} (p : ℕ) (L : Type u_2) [CommRing L] [CharP L p] : ZMod p →+* L :=
  ZMod.castHom (dvd_refl p) L
/-- Coefficients with spatial degree below b and time degree below t. -/
abbrev Rectangle.{u_5,u_6} (b t : ℕ) (N : Type u_5) (R : Type u_6) := Matrix N N (Fin b × Fin t → R)
abbrev Strip.{u_5,u_6} (b : ℕ) (N : Type u_5) (R : Type u_6) := Matrix N N (Fin b → R)
section
variable {R K C N : Type*} [CommRing R] [Field K] [CommRing C] [Fintype N] [DecidableEq N]
def signAt (x : R) (s : Bool) := if s then -x else x
def asY (φ : C →+* R) (x : R) : Polynomial (Polynomial C) →+* Polynomial R :=
  mapRingHom (eval₂RingHom φ x)

def asX (φ : C →+* R) (y : R) : Polynomial (Polynomial C) →+* Polynomial R :=
  eval₂RingHom (mapRingHom φ) (Polynomial.C y)

def atPair (φ : C →+* R) (x y : R) : Polynomial (Polynomial C) →+* R :=
  (evalRingHom y).comp (asY φ x)
end
namespace Signed
section
variable {b t : ℕ} {I L S N C : Type*} [CommRing C] [Fintype N] [DecidableEq N]
/-- The monic time symbol YI-P(X). -/
def returnSymbol (P : Matrix N N (Polynomial C)) : Matrix N N (Polynomial (Polynomial C)) :=
  (Polynomial.X : Polynomial (Polynomial C)) • (1 : Matrix N N (Polynomial (Polynomial C))) -
    (Polynomial.C (R := Polynomial C)).mapMatrix P
/-- Expand the bounded array using monomials X^i Y^j with i < b and j < t. -/
def expandBox (B : Rectangle b t N C) : Matrix N N (Polynomial (Polynomial C)) :=
  Matrix.of fun r u => ∑ e : Fin b × Fin t,
    monomial e.2.val (monomial e.1.val (B r u e))

def expandLine (B : Strip b N C) : Matrix N N (Polynomial C) :=
  Matrix.of fun r u => ∑ e : Fin b, monomial e.val (B r u e)
end
end Signed
end
end LiftRealization
namespace Grid.Orbit
open LiftRealization
noncomputable section

section
variable {R L : Type} [CommRing R] [Field L] {p : ℕ}

/-- The subring approximable at each p-adic precision by the same generators. -/
def completed (p : ℕ) (A : Subring R) : Subring R where
  carrier := {u | ∀ n : ℕ, ∃ v ∈ A, (p:R)^n ∣ u-v}
  one_mem' n := ⟨1,A.one_mem,by simp⟩
  zero_mem' n := ⟨0,A.zero_mem,by simp⟩
  add_mem' := by
    intro a b ha hb n
    obtain ⟨x,hx,u⟩ := ha n
    obtain ⟨y,hy,v⟩ := hb n
    refine ⟨x+y,A.add_mem hx hy,?_⟩
    rw [show a+b-(x+y) = a-x+(b-y) by ring]
    exact dvd_add u v
  neg_mem' := by
    intro a ha n
    obtain ⟨x,hx,u⟩ := ha n
    refine ⟨-x,A.neg_mem hx,?_⟩
    rwa [show -a- -x = -(a-x) by ring, dvd_neg]
  mul_mem' := by
    intro a b ha hb n
    obtain ⟨x,hx,u⟩ := ha n
    obtain ⟨y,hy,v⟩ := hb n
    refine ⟨x*y,A.mul_mem hx hy,?_⟩
    rw [show a*b-x*y = (a-x)*b+(b-y)*x by ring]
    exact dvd_add (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_left v _)
/-- The generated field inside the finite residue field. -/
def small (x y : L) : Subring L := Subring.closure {x,y}
/-- The complete ring generated by a lifted pair. -/
def ring (p : ℕ) (x y : R) : Subring R := completed p (Subring.closure {x,y})
end
end
end Grid.Orbit
end Ducci
namespace Ducci
/-- Number of consecutive zero digits starting at the leading digit. -/
def zeroRun {K : Type*} [Field K] [DecidableEq K] : (n : ℕ) → (Fin n → K) → ℕ
  | 0, _ => 0
  | n+1, z => if z 0 = 0 then zeroRun n (Fin.tail z) + 1 else 0
/-- Empty record or a sign with additional zero count k, capped at m for precision m+2. -/
abbrev LiftChoice (S : Type*) (m : ℕ) := Option (S × Fin (m+1))
/-- A digit string realizes the chosen record. The first digit selects a sign by cancellation. -/
def liftEvent {K S : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (f : S → K) (r : LiftChoice S m) (z : Fin (m+1) → K) : Prop :=
  match r with
  | none => ¬∃ s, f s + z 0 = 0
  | some (s,k) => f s + z 0 = 0 ∧ zeroRun m (Fin.tail z) = k.val
/-- Single-orbit factor for field size Q and e signs. -/
def liftMultiplicity.{u_2} {S : Type u_2} {m : ℕ} (Q e : ℕ) (r : LiftChoice S m) : ℕ :=
  match r with
  | none => (Q-e)*Q^m
  | some (_,k) => if k.val = m then 1 else (Q-1)*Q^(m-k.val-1)
namespace LiftRealization
/-- Assemble p-adic coefficients from a finite digit string. -/
def assemble {n : ℕ} {V W : Type*} [AddCommGroup W] (p : ℕ) (lift : V → W) (x : Fin n → V) : W :=
  ∑ k, p^k.val • lift (x k)
end LiftRealization
end Ducci

namespace Ducci
def aboveLevel (a : ℕ) (es : List (Option ℕ)) : ℕ :=
  (es.map fun e => if a < e.getD (a+1) then 1 else 0).sum
open scoped Classical in
noncomputable def LiftRealization.Family.table.{u_1,u_5,u_10} {m : ℕ} {S : Type u_1} {I : Type u_5}
    [Fintype I] {O : Type u_10} (w : I → ℕ) (allowed : O → S → Prop)
    (r : I → LiftChoice S m) (o : O) (n : ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i => ∃ s k, r i = some (s,k) ∧ allowed o s ∧ n ≤ k.val), w i
end Ducci
namespace Ducci.LiftRealization
noncomputable section
section

variable {N R F : Type*} [Fintype N] [DecidableEq N] [CommRing R] [CommRing F]

/-- Trace of the product with the adjugate, with the varied entry first. -/
def jac (A : Matrix N N R) : Matrix N N R →+ R where
  toFun B := ∑ i, (B * A.adjugate) i i
  map_zero' := by simp
  map_add' B C := by simp [add_mul,Finset.sum_add_distrib]
end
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
variable {p m : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] (f : Family p S N V W K R)

def value (h : ℕ) (w : W) (i : I) (s : S) :=
  (f.A i s + (p^h : ℕ) • f.B i s w).det
/-- Orbit events written directly in terms of divisibility of the lifted
determinants. The cap is m+2, as in Ducci.liftEvent. -/
def observed (w : W) (i : I) (r : LiftChoice S m) : Prop :=
  match r with
  | none => ¬∃ s, (p : R i)^2 ∣ f.value 1 w i s
  | some (a,k) =>
    (p : R i)^2 ∣ f.value 1 w i a ∧
    ∀ n ≤ m, (p : R i)^(2+n) ∣ f.value 1 w i a ↔ n ≤ k.val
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

def frequency (E : (I → LiftChoice S m) → Prop) :=
  Nat.card {x : Fin (m+1) → V // ∃ r, P.outcome x r ∧ E r}
end Sampling
end Family
end
end Ducci.LiftRealization
namespace Ducci.CoefficientLaw

open LiftRealization
noncomputable section

/-! We index the cap by m+2. A nonempty choice (s,k) means sign s
and depth k+2. The event probability is the actual sample count
divided by the number of coefficient digit vectors. -/

variable {S I O : Type*} {m : ℕ}

def mass (Q : ℕ) [Fintype S] (a : LiftChoice S m) : ℚ :=
  (liftMultiplicity Q (Fintype.card S) a : ℚ) / (Q : ℚ)^(m+1)
section Distribution
variable {p m : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]

def probability (E : (I → LiftChoice S m) → Prop) : ℚ :=
  (P.frequency E : ℚ) / Nat.card (Fin (m+1) → V)
open MvPolynomial

variable {T : Type*}

/-- A record may mark a particular sign and depth or just a coarser statistic. -/
def generating (Q : I → ℕ) (mark : I → LiftChoice S m → T →₀ ℕ) : MvPolynomial T ℚ :=
  ∏ i, ∑ a, monomial (mark i a) (mass (Q i) a)
end Distribution
section Tables
open MvPolynomial

abbrev Bin (S : Type*) (m : ℕ) := S × Fin (m+1)
abbrev Counts (S : Type*) (m : ℕ) := Bin S m →₀ ℕ

def recordMark (w : I → ℕ) (i : I) (a : LiftChoice S m) : Counts S m :=
  match a with
  | none => 0
  | some b => Finsupp.single b (w i)

variable [Fintype S]
variable [Fintype I]

def totals (w : I → ℕ) (r : I → LiftChoice S m) : Counts S m :=
  ∑ i, recordMark w i (r i)
open scoped Classical in
def tail (n : Counts S m) (s : S) (j : ℕ) : ℕ :=
  ∑ k : Fin (m+1), if j ≤ k.val then n (s,k) else 0

open scoped Classical in
def read (allowed : O → S → Prop) (n : Counts S m) (o : O) (j : ℕ) : ℕ :=
  ∑ s : S, if allowed o s then tail n s j else 0
end Tables
section Recovery

variable [Fintype S]

open scoped Classical in
/-- Inversion of the admission sums at a single threshold. -/
def Inverts (allowed : O → S → Prop) (inv : (O → ℕ) → S → ℤ) : Prop :=
  ∀ (v : S → ℕ) (s : S), inv (fun o => ∑ a, if allowed o a then v a else 0) s = v s

def allSigns (_ : O) (_ : S) : Prop := True
abbrev Signs := Bool × Bool

def admits (o a : Signs) : Prop := (a.1 = true → o.1 = true) ∧ (a.2 = true → o.2 = true)

def binaryWeight (H : Signs → ℕ) : Signs → ℤ
  | (false,false) => H (false,false)
  | (true,false) => (H (true,false) : ℤ) - H (false,false)
  | (false,true) => (H (false,true) : ℤ) - H (false,false)
  | (true,true) => (H (true,true) : ℤ) - H (true,false) - H (false,true) + H (false,false)
abbrev Observation (O : Type*) (m : ℕ) := O → Fin (m+1) → ℕ

def weights (inv : (O → ℕ) → S → ℤ) (H : Observation O m) (s : S) (j : ℕ) : ℤ :=
  if h : j < m+1 then inv (fun o => H o ⟨j,h⟩) s else 0

def differences (inv : (O → ℕ) → S → ℤ) (H : Observation O m) (s : S) (k : Fin (m+1)) : ℤ :=
  weights inv H s k.val - weights inv H s (k.val+1)

def extract (inv : (O → ℕ) → S → ℤ) (H : Observation O m) : Counts S m :=
  Finsupp.equivFunOnFinite.symm fun b => (differences inv H b.1 b.2).toNat

def fits (allowed : O → S → Prop) (H : Observation O m) (n : Counts S m) : Prop :=
  ∀ o k, read allowed n o k.val = H o k
variable [Fintype I]

def tableEvent (w : I → ℕ) (allowed : O → S → Prop) (H : Observation O m)
    (r : I → LiftChoice S m) : Prop :=
  ∀ o k, Family.table w allowed r o k.val = H o k
end Recovery
abbrev Triple := ZMod 5 × ZMod 5 × ZMod 5

def diagonal (B : Triple) := B.1 = B.2.2 ∧ B.2.1 = B.2.2

variable {A : Type*} [Field A] [CharP A 5]

def evalFive (B : Triple) (z : A) : A :=
  scalarMap 5 A B.1 + scalarMap 5 A B.2.1 * z + scalarMap 5 A B.2.2 * z^2
open scoped Classical in
def fiveRecord (B : Triple) : Unit → LiftChoice Unit 0 :=
  fun _ => if diagonal B then some ((),0) else none

def fiveTable (B : Triple) (o : Signs) :=
  Family.table (fun _ => 2) allSigns (fiveRecord B) o 0
end
end Ducci.CoefficientLaw

namespace DucciClaims
open Ducci Ducci.Grid Ducci.Grid.Orbit Ducci.LiftRealization Function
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
/-- Reduction of the inverse-limit coefficient ring to its first digit. -/
def residueMap (p : ℕ) : Integral p →+* ZMod p :=
  (ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)).comp (scalarProjection p 1)

/-- A choice of one pair of roots per orbit. Only equations in the ambient
ring and its residue field are required, with no smaller fields supplied. -/
structure LiftData (p b t : ℕ) (I R L : Type) [CommRing R] [Field L]
    [CharP L p] where
  hb : Nat.Coprime b p
  ht : Nat.Coprime t p
  red : R →+* L
  ker : ∀ z, red z = 0 ↔ (p:R) ∣ z
  nz : (p:R) ≠ 0
  sep : ∀ z : R, (∀ a : ℕ, (p:R)^a ∣ z) → z = 0
  incl : Integral p →+* R
  residual : ∀ z, red (incl z) = scalarMap p L (residueMap p z)
  approx : ∀ z a, ∃ n : ℕ, (p:R)^a ∣ incl z - n
  x : I → R
  y : I → R
  hx : ∀ i, x i ^ b = 1
  hy : ∀ i, y i ^ t = 1
  d : I → ℕ
  pos : ∀ i, 0 < d i
  fx : ∀ i, red (x i) ^ (p^d i) = red (x i)
  fy : ∀ i, red (y i) ^ (p^d i) = red (y i)
  distinct : ∀ i j (k : Fin (d j)),
    red (x i) = red (x j) ^ (p^k.val) →
    red (y i) = red (y j) ^ (p^k.val) → i = j ∧ k.val = 0
namespace LiftData
variable {p b t : ℕ} {I R L : Type} [CommRing R] [Field L] [CharP L p] (g : LiftData p b t I R L)
abbrev K (i : I) := ↥(small (g.red (g.x i)) (g.red (g.y i)))
abbrev O (i : I) := ↥(ring p (g.x i) (g.y i))
variable {N : Type} [Fintype N] [DecidableEq N]
/-- Zero and slope hypotheses at the selected representatives. -/

def good (A : Matrix N N (Symbol2 (Integral p))) :=
  ∀ i, let G := mapSymbol (g.red.comp g.incl) A.det
       value G (g.red (g.x i)) (g.red (g.y i)) = 0 ∧
       independentAt p G (g.red (g.x i)) (g.red (g.y i))
end LiftData

variable {p b t : ℕ} {I R L : Type} [CommRing R] [Field L] [CharP L p]
  (g : LiftData p b t I R L)
/-- Integral scalars in the completed ring of a particular orbit. -/
def embedAt (i : I) : Integral p →+* g.O i :=
  g.incl.codRestrict _ fun z a => by
    obtain ⟨n,hn⟩ := g.approx z a
    let A := Subring.closure ({g.x i,g.y i} : Set R)
    exact ⟨n,show (n:R) ∈ A by rw [← A.coe_natCast]; exact Subtype.property _,hn⟩
/-- Spatial lift as an element of its orbit ring. -/
def rootX (i : I) : g.O i :=
  ⟨g.x i,fun _ => ⟨g.x i,Subring.subset_closure (Or.inl rfl),by simp⟩⟩
/-- Temporal lift as an element of its orbit ring. -/
def rootY (i : I) : g.O i :=
  ⟨g.y i,fun _ => ⟨g.y i,Subring.subset_closure (Or.inr rfl),by simp⟩⟩
/-- Evaluate at the two signed roots and take the determinant. -/
def pairedDet {N S : Type} [Fintype N] [DecidableEq N] (u v : S → Bool)
    (A : Matrix N N (Symbol2 (Integral p))) (i : I) (s : S) : g.O i :=
  ((atPair (embedAt g i) (signAt (rootX g i) (u s))
    (signAt (rootY g i) (v s))).mapMatrix A).det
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

/-- The four signed pairs at two and the positive pair at every odd prime.
A true coordinate indicates a minus sign. -/
abbrev Signs (p : ℕ) := {s : Bool × Bool // p = 2 ∨ s = (false,false)}
def xSign {p : ℕ} (s : Signs p) := s.val.1
def ySign {p : ℕ} (s : Signs p) := s.val.2
/-- The signed determinant record at precision m+2. -/
def measured {R S : Type} [CommRing R] {m : ℕ}
    (p : ℕ) (D : S → R) (r : LiftChoice S m) : Prop :=
  r.elim (¬∃ s, (p:R)^2 ∣ D s)
    (fun q => (p:R)^2 ∣ D q.1 ∧ ∀ n ≤ m, (p:R)^(2+n) ∣ D q.1 ↔ n ≤ q.2.val)
/-- A negative sign in either direction needs positive order in that direction. -/
def canUse {S : Type} (u v : S → Bool) (o : ℕ × ℕ) (a : S) :=
  (u a = true → 0 < o.1) ∧ (v a = true → 0 < o.2)
/-- Include every signed pair at two and the positive pair elsewhere. -/
def completeSigns {S : Type} (p : ℕ) (u v : S → Bool) :=
  ∀ e δ : Bool, (p ≠ 2 → e = false ∧ δ = false) → ∃ a, u a = e ∧ v a = δ
/-- The given list, after restoring any removed units, accounts for the kernel at every precision. -/
def profile {p : ℕ} (b t : ℕ) {N : Type} [Fintype N] [DecidableEq N]
    (A : Matrix N N (Symbol2 (Integral p))) (s r : ℕ) (L : List (Option ℕ)) (removed : ℕ) :=
  KernelProfile p 1 (Fintype.card N * (b*p^s) * (t*p^r))
    (fun a => globalCount (b*p^s) (t*p^r) (coeffLevels A a))
    (List.replicate removed (some 0) ++ L)
open scoped Classical
open Ducci.CoefficientLaw MvPolynomial
/-- The measured height on an array of signed determinants, with no record tuple supplied. -/
noncomputable def tally {S O I : Type} [Fintype I] {R : I → Type} [∀ i, CommRing (R i)]
    (p : ℕ) (D : ∀ i, S → R i) (w : I → ℕ) (allowed : O → S → Prop) (o : O) (n : ℕ) :=
  ∑ i, w i * (if ∃ a, allowed o a ∧ (p:R i)^(n+2) ∣ D i a then 1 else 0)

theorem heightRecovery {b t : ℕ} (p s r m : ℕ) (N : Option ℕ) (Z : Finset (Charts b t))
    (d e : Charts b t → Option ℕ) (hd : ∀ x ∈ Z, 1 ≤ (d x).getD 1)
    (he : ∀ x ∈ Z, 1 ≤ (e x).getD 1) :
    agree s r N (entries p s r m Z d) (entries p s r m Z e) ↔
    ∀ n : ℕ, n+1 < N.getD (n+2) →
      aboveLevel (s+r+1+n) (entries p s r m Z d) =
      aboveLevel (s+r+1+n) (entries p s r m Z e) := by sorry

theorem orbitHeight {p b t : ℕ} {I : Type} [Fintype I] [NeZero b] [NeZero t]
    (hp : p.Prime) (T : Tower p) {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    (A : Matrix N N (Symbol2 (Integral p))) (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (s r n : ℕ) (L : List (Option ℕ)) (removed : ℕ)
    (counts : profile b t A s r L removed)
    {S : Type} (u v : S → Bool)
    (hu : ∀ a, p ≠ 2 → u a = false) (hv : ∀ a, p ≠ 2 → v a = false)
    (all : completeSigns p u v) :
    let _ := T.field.toField
    let G := gridDet (T.e 1) (coeffLevels A 1)
    ∀ [CharP (T.R 1) p] (g : LiftData p b t I T.Limit (T.R 1)),
      g.red = T.red → (∀ z a, T.proj a (g.incl z) = ((scalarProjection p a z).val : T.R a)) →
      (∀ x y : T.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
      (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) →
      (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
        ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧ g.red (g.y i)^(p^k.val) = y) →
      aboveLevel (s+r+1+n) L =
        ∑ i, g.d i * (if ∃ a, canUse u v (s,r) a ∧
          (p:g.O i)^(n+2) ∣ pairedDet g u v A i a then 1 else 0) := by sorry

theorem measuredTable {p m : ℕ} {I S O : Type} [Fintype I] {R : I → Type}
    [∀ i, CommRing (R i)] (D : ∀ i, S → R i) (w : I → ℕ)
    (allowed : O → S → Prop) (o : O) (r : I → LiftChoice S m)
    (obs : ∀ i, measured p (D i) (r i))
    (unique : ∀ i a b, (p:R i)^2 ∣ D i a → (p:R i)^2 ∣ D i b → a = b)
    (n : ℕ) (hn : n ≤ m) :
    (∑ i, w i * (if ∃ a, allowed o a ∧ (p:R i)^(n+2) ∣ D i a then 1 else 0)) =
      Family.table w allowed r o n := by sorry

theorem recordTable {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I]
    (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A)
    (inj : Injective fun a => (u a,v a)) (m : ℕ) :
    ∃! q : I → LiftChoice S m, (∀ i, measured p (pairedDet g u v A i) (q i)) ∧
      ∀ s r n : ℕ, n ≤ m →
        (∑ i, g.d i * (if ∃ a, canUse u v (s,r) a ∧
            (p:g.O i)^(n+2) ∣ pairedDet g u v A i a then 1 else 0)) =
          Family.table g.d (canUse u v) q (s,r) n := by sorry

theorem integralTable {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) :
    ∃ (T : Tower p) (_ : Roots (T.R 1) b) (_ : Roots (T.R 1) t),
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) p),
        ∀ {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
          (A : Matrix N N (Symbol2 (Integral p))),
          let G := gridDet (T.e 1) (coeffLevels A 1)
          (∀ x y : T.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
          ∃ (I : Type) (_ : Fintype I) (g : LiftData p b t I T.Limit (T.R 1)),
            g.red = T.red ∧ (∀ z a, T.proj a (g.incl z) = ((scalarProjection p a z).val : T.R a)) ∧
            g.good A ∧ (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
              ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧ g.red (g.y i)^(p^k.val) = y) ∧
            ∀ m : ℕ, ∃ q : I → LiftChoice (Signs p) m,
              (∀ i, measured p (pairedDet g xSign ySign A i) (q i)) ∧
              ∀ s r n : ℕ, n ≤ m → ∀ (L : List (Option ℕ)) (removed : ℕ),
                profile b t A s r L removed →
                aboveLevel (s+r+1+n) L =
                  Family.table g.d (canUse xSign ySign) q (s,r) n := by sorry

theorem emptyMass {S : Type} {m : ℕ} [Fintype S] {Q : ℕ} (pos : 0 < Q) (le : Fintype.card S ≤ Q) :
    mass Q (none : LiftChoice S m) = 1 - (Fintype.card S : ℚ) / Q := by sorry

theorem cappedMass {S : Type} {m : ℕ} [Fintype S] (Q : ℕ) (a : S) :
    mass Q (some (a, Fin.last m) : LiftChoice S m) = 1 / (Q : ℚ)^(m+1) := by sorry

theorem interiorMass {S : Type} {m : ℕ} [Fintype S] {Q : ℕ} (pos : 0 < Q)
    (a : S) (k : Fin (m+1)) (lt : k.val < m) :
    mass Q (some (a,k) : LiftChoice S m) = ((Q : ℚ)-1) / (Q : ℚ)^(k.val+2) := by sorry

theorem totalMass {S : Type} {A : Type} [Field A] [Fintype A] [Fintype S] (m : ℕ)
    (a : S → A) (inj : Function.Injective a) :
    (∑ r : LiftChoice S m, mass (Fintype.card A) r) = 1 := by sorry

theorem orbitFactor {I S : Type} {m : ℕ} [Fintype S] {Q : ℕ} (pos : 0 < Q) (le : Fintype.card S ≤ Q) (w : I → ℕ) (i : I) :
    (∑ a : LiftChoice S m, monomial (recordMark w i a) (mass Q a)) =
      MvPolynomial.C (1 - (Fintype.card S : ℚ) / Q) +
      ∑ s : S, ∑ k : Fin (m+1),
        MvPolynomial.C (mass Q (some (s,k) : LiftChoice S m)) * X (s,k) ^ w i := by sorry

theorem readTail {S O I : Type} {m : ℕ} [Fintype S] [Fintype I] (w : I → ℕ) (allowed : O → S → Prop) (r : I → LiftChoice S m)
    (o : O) (j : ℕ) :
    read allowed (totals w r) o j = Family.table w allowed r o j := by sorry

theorem tailDifference {S : Type} {m : ℕ} (n : Counts S m) (s : S) (k : Fin (m+1)) :
    tail n s k.val = n (s,k) + tail n s (k.val+1) := by sorry

theorem tableFit {S O I : Type} {m : ℕ} [Fintype S] [Fintype I] (w : I → ℕ) (allowed : O → S → Prop) (H : Observation O m)
    (r : I → LiftChoice S m) :
    tableEvent w allowed H r ↔ fits allowed H (totals w r) := by sorry

theorem oddInverse {S O : Type} [Fintype S] [Unique S] (o : O) :
    Inverts (CoefficientLaw.allSigns : O → S → Prop) (fun H _ => H o) := by sorry

theorem binaryInverse : Inverts admits binaryWeight := by sorry

theorem oddCheck {S O : Type} {m : ℕ} [Fintype S] [Unique S] (H : Observation O m) (base : O)
    (consistent : ∀ o k, H o k = H base k)
    (ok : ∀ (s : S) k, 0 ≤ differences (fun h _ => h base) H s k) :
    fits CoefficientLaw.allSigns H (extract (fun h (_ : S) => h base) H) := by sorry

theorem binaryCheck {m : ℕ} (H : Observation CoefficientLaw.Signs m)
    (ok : ∀ s k, 0 ≤ differences binaryWeight H s k) :
    fits admits H (extract binaryWeight H) := by sorry

theorem fitWeights {S O : Type} {m : ℕ} [Fintype S] {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) {H : Observation O m} {n : Counts S m}
    (h : fits allowed H n) (s : S) (j : ℕ) (hj : j ≤ m+1) :
    weights inv H s j = tail n s j := by sorry

theorem fitDifferences {S O : Type} {m : ℕ} [Fintype S] {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) {H : Observation O m} {n : Counts S m}
    (h : fits allowed H n) (s : S) (k : Fin (m+1)) :
    differences inv H s k = n (s,k) := by sorry

theorem fitUnique {S O : Type} {m : ℕ} [Fintype S] {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) {H : Observation O m} {n : Counts S m}
    (h : fits allowed H n) : extract inv H = n := by sorry

theorem markedCoefficient {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)] {T : Type}
    (sur : Function.Surjective f.F)
    (mark : I → LiftChoice S m → T →₀ ℕ) (n : T →₀ ℕ) :
    probability P (fun r => n = ∑ i, mark i (r i)) =
      (generating (fun i => Fintype.card (K i)) mark).coeff n := by sorry

theorem tableCoefficient {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (check : fits allowed H (extract inv H)) :
    probability P (tableEvent w allowed H) =
      (generating (fun i => Fintype.card (K i)) (recordMark w)).coeff (extract inv H) := by sorry

theorem expandedCoefficient {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (check : fits allowed H (extract inv H)) :
    probability P (tableEvent w allowed H) =
      (∏ i, (MvPolynomial.C (1 - (Fintype.card S : ℚ) / Fintype.card (K i)) +
        ∑ s : S, ∑ k : Fin (m+1),
          MvPolynomial.C (mass (Fintype.card (K i)) (some (s,k) : LiftChoice S m)) *
            MvPolynomial.X (s,k) ^ w i)).coeff (extract inv H) := by sorry

theorem positiveCoefficient {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (check : fits allowed H (extract inv H)) :
    0 < (generating (fun i => Fintype.card (K i)) (recordMark w)).coeff (extract inv H) ↔
      ∃ x r, P.outcome x r ∧ tableEvent w allowed H r := by sorry

theorem rejectMismatch {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (bad : ¬ fits allowed H (extract inv H)) :
    probability P (tableEvent w allowed H) = 0 := by sorry

theorem rejectNegative {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (s : S) (k : Fin (m+1)) (bad : weights inv H s k.val < 0 ∨ differences inv H s k < 0) :
    probability P (tableEvent w allowed H) = 0 := by sorry

theorem rejectOdd {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] {O : Type}
    (w : I → ℕ) (H : Observation O m) (o o' : O)
    (k : Fin (m+1)) (bad : H o k ≠ H o' k) :
    probability P (tableEvent w CoefficientLaw.allSigns H) = 0 := by sorry

theorem binarySeven {p : ℕ} {S N V W : Type} {K R : Bool → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    (sur : Function.Surjective f.F)
    (size : Fintype.card S = 4) (fields : ∀ i, Fintype.card (K i) = 8) (m j : ℕ) :
    probability P (m := m) (fun r => Family.table (fun _ => 3) CoefficientLaw.allSigns r () 0 = j) =
      (if j = 0 then 1/4 else if j = 3 then 1/2 else if j = 6 then 1/4 else 0) := by sorry

theorem binaryThree {p m : ℕ} {S N V W : Type} {K R : Unit → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype S] [∀ i, Fintype (K i)]
    (size : Fintype.card S = 4) (field : Fintype.card (K ()) = 4)
    (w : W) (r : Unit → LiftChoice S m) (obs : ∀ i, f.observed w i (r i)) :
    Family.table (fun _ => 2) CoefficientLaw.allSigns r () 0 = 2 := by sorry

theorem cubeFormula {A : Type} [CommRing A] [IsDomain A] {z : A}
    (cube : z^3 = 1) (nontrivial : z ≠ 1) : 1 + z = -z^2 ∧ (1+z)^6 = 1 := by sorry

theorem fiveOrbit {A : Type} [Field A] [CharP A 5] {z : A} (cube : z^3 = 1) (nz : z ≠ 1) :
    z^5 = z^2 ∧ z^5 ≠ z ∧ (z^2)^5 = z := by sorry

theorem fiveKernel {A : Type} [Field A] [CharP A 5] {z : A} (cube : z^3 = 1) (nz : z ≠ 1) (B : Triple) :
    evalFive B z = 0 ↔ diagonal B := by sorry

theorem fiveDepth {A : Type} [Field A] [CharP A 5] {R : Type} [CommRing R] [IsDomain R] (π : R →+* A)
    (ker : ∀ v, π v = 0 ↔ (5 : R) ∣ v) (nz : (5 : R) ≠ 0)
    (z : R) (cube : z^3 = 1) (nontrivial : π z ≠ 1)
    (B : Triple) (b : R) (evaluation : π b = evalFive B (π z)) :
    (5 : R)^2 ∣ (-z^2) - (1 + z + 5*b) ↔ diagonal B := by sorry

theorem fiveCounts :
    Nat.card Triple = 125 ∧ Nat.card {B // diagonal B} = 5 ∧
      Nat.card {B // ¬ diagonal B} = 120 ∧ (Nat.card {B // diagonal B} : ℚ) / Nat.card Triple = 1/25 := by sorry

theorem fiveResidueGrid {A : Type} [Field A] [CharP A 5] {z : A} (cube : z^3 = 1) (nz : z ≠ 1) (x : A) :
    x^3 = 1 ∧ (1+x)^6 = 1 ↔ x = z ∨ x = z^2 := by sorry

theorem fiveSlope {A : Type} [Field A] [CharP A 5] {z : A} (cube : z^3 = 1) (nz : z ≠ 1) (a : ZMod 5) :
    z / (1+z) ≠ scalarMap 5 A a := by sorry

theorem fiveTableValues (B : Triple) (o : CoefficientLaw.Signs) :
    fiveTable B o = if diagonal B then 2 else 0 := by sorry

theorem fiveHistogram :
    Nat.card {B // ∀ o, fiveTable B o = 2} = 5 ∧
    Nat.card {B // ∀ o, fiveTable B o = 0} = 120 ∧
    Nat.card {B // fiveTable B (false,false) = 2 ∧ fiveTable B (true,false) = 0 ∧
      fiveTable B (false,true) = 0 ∧ fiveTable B (true,true) = 0} = 0 ∧
    (Nat.card {B // fiveTable B (false,false) = 2} : ℚ) / Nat.card Triple = 1/25 := by sorry

theorem heightProbability {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m) :
    ((Nat.card {x : Fin (m+1) → V // ∀ o (k : Fin (m+1)),
        tally p (f.value 1 (assemble p P.lift x)) w allowed o k.val = H o k} : ℚ) /
      Nat.card (Fin (m+1) → V)) =
      if fits allowed H (extract inv H) then
        (generating (fun i => Fintype.card (K i)) (recordMark w)).coeff (extract inv H)
      else 0 := by sorry

theorem boxHeightLaw {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A)
    (inj : Injective fun s => (u s,v s)) (m : ℕ)
    (lift : Rectangle b t N (ZMod p) → Rectangle b t N (Integral p))
    (hl : ∀ x i j e, residueMap p (lift x i j e) = x i j e)
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) (H : Observation O m) :
    ((Nat.card {x : Fin (m+1) → Rectangle b t N (ZMod p) // ∀ o (k : Fin (m+1)),
        tally p (pairedDet g u v (A + p • Signed.expandBox (assemble p lift x)))
          g.d allowed o k.val = H o k} : ℚ) / Nat.card (Fin (m+1) → Rectangle b t N (ZMod p))) =
      if fits allowed H (extract inv H) then
        (generating (fun i => p^g.d i) (recordMark g.d)).coeff (extract inv H)
      else 0 := by sorry

theorem stripHeightLaw {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (P : Matrix N N (Polynomial (Integral p))) (h : g.good (Signed.returnSymbol P))
    (inj : Injective fun s => (u s,v s)) (m : ℕ)
    (lift : Strip b N (ZMod p) → Strip b N (Integral p))
    (hl : ∀ x i j e, residueMap p (lift x i j e) = x i j e)
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) (H : Observation O m) :
    ((Nat.card {x : Fin (m+1) → Strip b N (ZMod p) // ∀ o (k : Fin (m+1)),
        tally p (pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine (assemble p lift x))))
          g.d allowed o k.val = H o k} : ℚ) / Nat.card (Fin (m+1) → Strip b N (ZMod p))) =
      if fits allowed H (extract inv H) then
        (generating (fun i => p^g.d i) (recordMark g.d)).coeff (extract inv H)
      else 0 := by sorry
end DucciClaims
