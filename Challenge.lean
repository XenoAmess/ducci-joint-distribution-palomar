module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
/-!
# Unequal orbit sizes and a six-by-six return array
The degree is the length of a Frobenius orbit. A signed record specifies
a sign pair and a further depth. A missing inner index means exact zero.
The second example compares the integral kernel count with the depths
of the Fourier eigenvalues.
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
namespace Family
/-- A depth of infinity is realized by the actual zero. -/
def requested.{u_8} {T : Type u_8} [CommRing T] (p : ℕ) (d : Option ℕ) : T :=
  match d with
  | none => 0
  | some n => (p : T)^(2+n)
/-- The exact target at the selected sign and the exclusions at all other signs. -/
def matchesRecord.{u_1,u_8} {S : Type u_1} (p : ℕ) {T : Type u_8} [CommRing T] (r : Option (S × Option ℕ)) (D : S → T) :=
  match r with
  | none => ∀ s, ¬ (p : T)^2 ∣ D s
  | some (a,d) => D a = requested p d ∧ ∀ s, s ≠ a → ¬ (p : T)^2 ∣ D s
end Family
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
abbrev Word (m n : ℕ) := ZMod n → ZMod m
/-- Simultaneous addition of each letter and its right neighbour. -/
def step {m n : ℕ} (x : Word m n) : Word m n := fun j => x j + x (j+1)
/-- First periodic iterate h, with least positive return time d there. -/
def HasPair {m n : ℕ} (x : Word m n) (h d : ℕ) : Prop :=
  0 < d ∧ IsPeriodicPt step d (step^[h] x) ∧
  (∀ t < h, ∀ e : ℕ, 0 < e → ¬IsPeriodicPt step e (step^[t] x)) ∧
  (∀ e : ℕ, 0 < e → e < d → ¬IsPeriodicPt step e (step^[h] x))
/-- Number of labelled starts with the specified pair. -/
noncomputable def jointCount (m n h d : ℕ) := Nat.card {x : Word m n // HasPair x h d}
/-- Number of words killed by time h. -/
noncomputable def kernelCount (m n h : ℕ) := Nat.card {x : Word m n // step^[h] x = 0}
/-- Number of fixed points of the d-th iterate. -/
noncomputable def fixedCount (m n d : ℕ) := Nat.card {x : Word m n // IsPeriodicPt step d x}
inductive ViewKind
  | common | first | second | total
/-- Orbit sign sets A and B, and orbits reaching depth j+2 at each level j. -/
structure SignedLayers (ι : Type*) where
  A : Finset ι
  B : Finset ι
  live : ℕ → Finset ι
section
variable {ι : Type*} [DecidableEq ι]
open ViewKind
/-- Total weight of a set of orbits. -/
def orbitMass (w : ι → ℕ) (S : Finset ι) := ∑ i ∈ S, w i
/-- The sign sets are live at depth two, all weight-two orbits reach it and the sets decrease. -/
def SignedLayers.valid (x : SignedLayers ι) (w : ι → ℕ) : Prop :=
  x.A ⊆ x.live 0 ∧ x.B ⊆ x.live 0 ∧
    (∀ i, w i = 2 → i ∈ x.live 0) ∧ ∀ j k, j ≤ k → x.live k ⊆ x.live j
/-- Orbits visible at the selected level and observation type. -/
def SignedLayers.visible (x : SignedLayers ι) (j : ℕ) : ViewKind → Finset ι
  | common => (x.A ∩ x.live j) ∩ (x.B ∩ x.live j)
  | first => x.A ∩ x.live j
  | second => x.B ∩ x.live j
  | total => x.live j
/-- Equality of observed weights at the indicated levels and types. -/
def readLayers (w : ι → ℕ) (J : ℕ → Prop) (M : ViewKind → Prop) (x y : SignedLayers ι) : Prop :=
  ∀ k, M k → ∀ j, J j → orbitMass w (x.visible j k) = orbitMass w (y.visible j k)
def determinesLayers (w : ι → ℕ) (J : ℕ → Prop) (M : ViewKind → Prop) : Prop :=
  ∀ x y : SignedLayers ι, x.valid w → y.valid w →
    readLayers w J M x y → readLayers w J (fun _ => True) x y
end
namespace Grid
noncomputable section
section
variable {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def timeSymbol (P : Matrix I I (Polynomial R)) : Matrix I I (Symbol2 R) :=
  Matrix.diagonal (fun _ => Polynomial.X) - Polynomial.C.mapMatrix P
/-- The one by one symbol Y-P(X). -/
def scalarTime (P : Polynomial R) : Symbol2 R := Polynomial.X - Polynomial.C P

def ducciP (R : Type*) [CommRing R] : Matrix (Fin 1) (Fin 1) (Polynomial R) :=
  Matrix.of fun _ _ => 1 + Polynomial.X
end
end
end Grid
namespace BinaryReturn
open Grid Polynomial

noncomputable section

def symbol (R : Type*) [CommRing R] : Symbol2 R :=
  Polynomial.X - Polynomial.C (1 + Polynomial.X)

def matrix (R : Type*) [CommRing R] : Matrix (Fin 1) (Fin 1) (Symbol2 R) :=
  timeSymbol (ducciP R)
end
end BinaryReturn
noncomputable def scalarDepth {R : ℕ → Type*} [∀ i, CommRing (R i)] (x : ∀ a, R a) : Option ℕ := by
  classical
  exact if h : ∃ n, x (n+1) ≠ 0 then some (Nat.find h) else none
end Ducci
namespace Ducci.UnequalSizes
open Function Polynomial Grid Grid.Orbit LiftRealization
noncomputable section


variable {b : ℕ} {I K : Type} [Field K] {d : I → ℕ}

/-- The degrees, the tame order and the disjointness of the degrees. -/
structure Orders (b : ℕ) (d : I → ℕ) : Prop where
  odd : Nat.Coprime b 2
  prime : ∀ i, (d i).Prime
  divides : ∀ i, 2^(d i)-1 ∣ b
  distinct : Injective d
def square (x : K) := x^2
structure Choice (K : Type) [Field K] (b : ℕ) (d : I → ℕ) where
  orders : Orders b d
  x : I → K
  root : ∀ i, (x i)^(2^(d i)-1) = 1
  different : ∀ i, x i ≠ 1
namespace Choice
variable (c : Choice K b d)
abbrev Index (d : I → ℕ) := Σ i, Fin (d i)

def point (q : Index d) : K := c.x q.1 ^ (2^q.2.val)
variable [Fintype I] [CharP K 2]

/-- Inverse Fourier interpolation on the tame roots gives the Chinese
remainder idempotent of the union of precisely the selected orbits. -/
def fourier (e : Fin b) : K :=
  (∑ q : Index d, ((c.point q)⁻¹)^e.val) / (b:K)
def Selects (H : (ZMod 2)[X]) : Prop :=
  ∀ x : K, x^b = 1 →
    ((x ∈ Set.range c.point → (H.map (scalarMap 2 K)).eval x = 1) ∧
     (x ∉ Set.range c.point → (H.map (scalarMap 2 K)).eval x = 0))
end Choice
def rule (H : (ZMod 2)[X]) : (ZMod 2)[X] := (1+X)*H^2
def reduction (K : Type) [Field K] [CharP K 2] (H : (ZMod 2)[X]) :=
  (rule H).map (scalarMap 2 K)
abbrev Signs := Bool × Bool
abbrev Scalar := Matrix (Fin 1) (Fin 1) (Polynomial (Integral 2))
def degrees21 (i : Bool) : ℕ := if i then 3 else 2
def degrees651 (i : Fin 3) : ℕ := ![2,3,5] i
end
end Ducci.UnequalSizes
namespace Ducci.FourierSix
noncomputable section
open Grid Function
section Wild
variable {R K : Type*} [CommRing R] [Field K] {n d p : ℕ}
def integralFourier [NeZero n] [NeZero d] (z : Fin n → R) (w : Fin d → R)
    (u : Array2 R n d) (c : Charts n d) : R :=
  ∑ t : ZMod d, w c.2 ^ t.val * ∑ i : ZMod n, z c.1 ^ i.val * u (-t) (-i)
end Wild
abbrev Site := Fin 3 × Bool
abbrev Pair := Charts 3 3 × (Bool × Bool)

structure System where
  T : Tower 2
  z : Roots (T.R 1) 3
  u : Fin 3 → T.Limit
  projects : ∀ i, T.red (u i) = z.val i
  cube : ∀ i, u i ^ 3 = 1
namespace System
variable (A : System)
local instance field (A : System) : Field (A.T.R 1) := A.T.field.toField
def root (i : Site) : A.T.Limit := if i.2 then -A.u i.1 else A.u i.1
def exceptional := zeroGrid (BinaryReturn.symbol (A.T.R 1)) A.z A.z
def valueAt (c : Charts 3 3) (s : Bool × Bool) : A.T.Limit :=
  A.root (c.2,s.2) - 1 - A.root (c.1,s.1)

def depth (c : Charts 3 3) (s : Bool × Bool) :=
  scalarDepth (fun a => A.T.proj a (A.valueAt c s))
def multiplicity (v : Option ℕ) :=
  (Finset.univ.filter (fun i : Pair => A.depth i.1 i.2 = v)).card
end System
end
end Ducci.FourierSix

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


open Ducci.UnequalSizes Ducci.ViewKind Polynomial
open Ducci.UnequalSizes.Choice
open Ducci.FourierSix

theorem nontrivialRoot {K : Type} [Field K] {b : ℕ} [NeZero b] (Z : Roots K b) {m : ℕ} (h : 1 < m) (div : m ∣ b) :
    ∃ x : K, x^m = 1 ∧ x ≠ 1 := by sorry

theorem choosePrimeOrbits {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [NeZero b] (Z : Roots K b) (o : Orders b d) :
    Nonempty (Choice K b d) := by sorry

theorem primeOrbitPeriod {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) (i : I) : minimalPeriod UnequalSizes.square (c.x i) = d i := by sorry

theorem conjugatePeriod {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) (q : Choice.Index d) : minimalPeriod UnequalSizes.square (c.point q) = d q.1 := by sorry

theorem conjugatesDistinct {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) : Injective c.point := by sorry

theorem translatedRoot {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) [CharP K 2] (q : Choice.Index d) : (1+c.point q)^b = 1 := by sorry

theorem interpolationFixed {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) [Fintype I] [CharP K 2] (e : Fin b) : c.fourier e ^ 2 = c.fourier e := by sorry

theorem orbitSelector {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) [Fintype I] [CharP K 2] [NeZero b] : ∃ H : (ZMod 2)[X], c.Selects H := by sorry

theorem selectedDerivative {K : Type} [Field K] [CharP K 2] (H : (ZMod 2)[X]) :
    (reduction K H).derivative = (H.map (scalarMap 2 K))^2 := by sorry

theorem selectedValue {K : Type} [Field K] [CharP K 2] (H : (ZMod 2)[X]) (x : K) :
    (reduction K H).eval x = (1+x)*((H.map (scalarMap 2 K)).eval x)^2 := by sorry

theorem slopeNotFixed {K : Type} [Field K] {x : K} (nx : x ≠ 0) (nn : 1+x ≠ 0) :
    x/(1+x) ≠ (x/(1+x))^2 := by sorry

theorem selectorOnOrbit {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [CharP K 2] {H : (ZMod 2)[X]}
    {c : Choice K b d} (sel : c.Selects H) (q : Choice.Index d) :
    (reduction K H).eval (c.point q) = 1+c.point q ∧
    (reduction K H).derivative.eval (c.point q) = 1 := by sorry

theorem selectorZeros {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [CharP K 2] {H : (ZMod 2)[X]}
    {c : Choice K b d} (sel : c.Selects H) [NeZero b] (x y : K) :
    (x^b = 1 ∧ y^b = 1 ∧ value (scalarTime (reduction K H)) x y = 0) ↔
      ∃ q : Choice.Index d, c.point q = x ∧ 1+c.point q = y := by sorry

theorem selectorSlope {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [CharP K 2] {H : (ZMod 2)[X]}
    {c : Choice K b d} (sel : c.Selects H) [NeZero b] (q : Choice.Index d) :
    let x := c.point q
    let P := reduction K H
    x * P.derivative.eval x / P.eval x ∉ Set.range (scalarMap 2 K) := by sorry

theorem selectorRegular {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [CharP K 2] {H : (ZMod 2)[X]}
    {c : Choice K b d} (sel : c.Selects H) [NeZero b] (x y : K) (hx : x^b = 1) (hy : y^b = 1) :
    independentAt 2 (scalarTime (reduction K H)) x y := by sorry

theorem liftSelector (H : (ZMod 2)[X]) :
    ∃ P : Scalar, (P 0 0).map (residueMap 2) = rule H := by sorry

theorem degreeProducts :
    21 = ∏ i : Bool, (2^degrees21 i - 1) ∧
    651 = ∏ i : Fin 3, (2^degrees651 i - 1) := by sorry

theorem subsetSums21 : Injective (orbitMass degrees21) := by sorry

theorem subsetSums651 : ¬Injective (orbitMass degrees651) := by sorry

theorem unequalConstruction {I : Type} [Fintype I] {b : ℕ} [NeZero b] {d : I → ℕ} (o : Orders b d) :
    ∃ T : Tower 2,
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) 2) (Z : Roots (T.R 1) b) (c : Choice (T.R 1) b d)
        (H : (ZMod 2)[X]) (P : Scalar) (g : LiftData 2 b b I T.Limit (T.R 1)),
        let G := gridDet (T.e 1) (coeffLevels (Signed.returnSymbol P) 1)
        c.Selects H ∧ (P 0 0).map (residueMap 2) = rule H ∧
        g.red = T.red ∧ (∀ z a, T.proj a (g.incl z) = ((scalarProjection 2 a z).val : T.R a)) ∧
        g.d = d ∧ (∀ i, g.red (g.x i) = c.x i) ∧ (∀ i, g.red (g.y i) = 1+c.x i) ∧
        G = scalarTime (reduction (T.R 1) H) ∧
        (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
        (∀ x y, x^b = 1 → y^b = 1 → value G x y = 0 →
          ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(2^k.val) = x ∧ g.red (g.y i)^(2^k.val) = y) ∧
        (∀ i j, independentAt 2 G (Z.val i) (Z.val j)) ∧
        (∀ x y, x^b = 1 → y^b = 1 → independentAt 2 G x y) ∧
        g.good (Signed.returnSymbol P) ∧
        ∀ r : I → Option (Signs × Option ℕ),
          (∃ B : Strip b (Fin 1) (Integral 2), ∀ i, Family.matchesRecord 2 (r i)
            (pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (P + 2 • Signed.expandLine B)) i)) ↔
          ∀ i, r i = none → 4 < 2^d i := by sorry

theorem exampleTwentyOne :
    (∃ T : Tower 2,
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) 2) (Z : Roots (T.R 1) 21) (c : Choice (T.R 1) 21 degrees21)
        (H : (ZMod 2)[X]) (P : Scalar) (g : LiftData 2 21 21 Bool T.Limit (T.R 1)),
        let G := gridDet (T.e 1) (coeffLevels (Signed.returnSymbol P) 1)
        c.Selects H ∧ (P 0 0).map (residueMap 2) = rule H ∧
        g.red = T.red ∧ (∀ z a, T.proj a (g.incl z) = ((scalarProjection 2 a z).val : T.R a)) ∧
        g.d = degrees21 ∧ (∀ i, g.red (g.x i) = c.x i) ∧ (∀ i, g.red (g.y i) = 1+c.x i) ∧
        G = scalarTime (reduction (T.R 1) H) ∧
        (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
        (∀ x y, x^21 = 1 → y^21 = 1 → value G x y = 0 →
          ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(2^k.val) = x ∧ g.red (g.y i)^(2^k.val) = y) ∧
        (∀ i j, independentAt 2 G (Z.val i) (Z.val j)) ∧
        (∀ x y, x^21 = 1 → y^21 = 1 → independentAt 2 G x y) ∧
        g.good (Signed.returnSymbol P) ∧
        ∀ r : Bool → Option (Signs × Option ℕ),
          (∃ B : Strip 21 (Fin 1) (Integral 2), ∀ i, Family.matchesRecord 2 (r i)
            (pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (P + 2 • Signed.expandLine B)) i)) ↔
          ∀ i, r i = none → 4 < 2^degrees21 i) ∧
    ∀ (J : ℕ → Prop), J 0 → ∀ M, determinesLayers degrees21 J M ↔
      M first ∧ M second ∧ M total := by sorry

theorem exampleSixFiftyOne :
    (∃ T : Tower 2,
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) 2) (Z : Roots (T.R 1) 651) (c : Choice (T.R 1) 651 degrees651)
        (H : (ZMod 2)[X]) (P : Scalar) (g : LiftData 2 651 651 (Fin 3) T.Limit (T.R 1)),
        let G := gridDet (T.e 1) (coeffLevels (Signed.returnSymbol P) 1)
        c.Selects H ∧ (P 0 0).map (residueMap 2) = rule H ∧
        g.red = T.red ∧ (∀ z a, T.proj a (g.incl z) = ((scalarProjection 2 a z).val : T.R a)) ∧
        g.d = degrees651 ∧ (∀ i, g.red (g.x i) = c.x i) ∧ (∀ i, g.red (g.y i) = 1+c.x i) ∧
        G = scalarTime (reduction (T.R 1) H) ∧
        (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
        (∀ x y, x^651 = 1 → y^651 = 1 → value G x y = 0 →
          ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(2^k.val) = x ∧ g.red (g.y i)^(2^k.val) = y) ∧
        (∀ i j, independentAt 2 G (Z.val i) (Z.val j)) ∧
        (∀ x y, x^651 = 1 → y^651 = 1 → independentAt 2 G x y) ∧
        g.good (Signed.returnSymbol P) ∧
        ∀ r : (Fin 3) → Option (Signs × Option ℕ),
          (∃ B : Strip 651 (Fin 1) (Integral 2), ∀ i, Family.matchesRecord 2 (r i)
            (pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (P + 2 • Signed.expandLine B)) i)) ↔
          ∀ i, r i = none → 4 < 2^degrees651 i) ∧
    ∀ (J : ℕ → Prop), J 0 → ∀ M, determinesLayers degrees651 J M ↔
      M first ∧ M second ∧ M total ∧ M common := by sorry

theorem arrayKernel {m n d : ℕ} (u : Array2 (ZMod m) n d) :
    matrixAct (BinaryReturn.matrix (ZMod m)) (fun _ => u) = 0 ↔
      ∀ t, u (t+1) = step (u t) := by sorry

theorem recordTime (m n d : ℕ) [NeZero d] :
    ∃ E : {x : Word m n // IsPeriodicPt step d x} ≃
      {u : Array2 (ZMod m) n d // matrixAct (BinaryReturn.matrix (ZMod m)) (fun _ => u) = 0},
      ∀ x (t : ZMod d), (E x).val t = step^[t.val] x.val := by sorry

theorem wildCollision {R K : Type} [CommRing R] [Field K] {n p : ℕ} (π : R →+* K) (hp : p.Prime) [CharP K p] [NeZero n]
    (hd : p ∣ n) (z : Fin n → R) (hz : ∀ i, z i ^ n = 1) :
    ∃ i j, i ≠ j ∧ π (z i) = π (z j) := by sorry

theorem wildFailure {R K : Type} [CommRing R] [Field K] {n d p : ℕ} (π : R →+* K) (hp : p.Prime) [CharP K p] [NeZero n] [NeZero d]
    (hd : p ∣ n ∨ p ∣ d) (z : Fin n → R) (w : Fin d → R)
    (hz : ∀ i, z i ^ n = 1) (hw : ∀ j, w j ^ d = 1) :
    ¬ Surjective (integralFourier z w) := by sorry

theorem tameOrders {n d p : ℕ} [NeZero n] [NeZero d] (hp : p.Prime) (hn : Nat.Coprime n p) (hd : Nat.Coprime d p) :
    ∃ (T : Tower p) (z : Roots T.Limit n) (w : Roots T.Limit d)
      (L : Array2 T.Limit n d ≃ₗ[T.Limit] (Charts n d → T.Limit)),
      (∀ u, L u = integralFourier z.val w.val u) ∧
      ∀ u i j, L (fun t a => u t (a+1)) (i,j) = z.val i * L u (i,j) ∧
        L (fun t => u (t+1)) (i,j) = w.val j * L u (i,j) := by sorry

theorem sixVanishing {K : Type} [Field K] [CharZero K] {x : K} (hx : x^6 = 1) :
    (∃ y : K, y^6 = 1 ∧ y-1-x = 0) ↔ x^3 = 1 ∧ x ≠ 1 := by sorry

theorem sixSystemExists : Nonempty FourierSix.System := by sorry

theorem sixRootResidue (A : FourierSix.System) (i : Site) : A.T.red (A.root i) = A.z.val i.1 := by sorry

theorem sixRoots (A : FourierSix.System) (i : Site) : A.root i ^ 6 = 1 := by sorry

theorem sixDistinct (A : FourierSix.System) : Injective A.root := by sorry

theorem sixExceptions (A : FourierSix.System) : A.exceptional.card = 2 := by sorry

theorem sixLiftPair (A : FourierSix.System) {c : Charts 3 3} (h : c ∈ A.exceptional) : A.u c.2 = -(1+A.u c.1) := by sorry

theorem sixUnitDepth (A : FourierSix.System) {x : A.T.Limit} (hx : IsUnit x) :
    scalarDepth (fun a => A.T.proj a x) = some 0 := by sorry

theorem sixTwiceDepth (A : FourierSix.System) {x : A.T.Limit} (hx : IsUnit x) :
    scalarDepth (fun a => A.T.proj a (2*x)) = some 1 := by sorry

theorem sixDepths (A : FourierSix.System) (c : Charts 3 3) (s : Bool × Bool) :
    A.depth c s = if c ∈ A.exceptional then
      (if s = (false,true) then none else some 1) else some 0 := by sorry

theorem sixSpectrum (A : FourierSix.System) :
    A.multiplicity (some 0) = 28 ∧ A.multiplicity (some 1) = 6 ∧ A.multiplicity none = 2 := by sorry

theorem sixComparison (A : FourierSix.System) :
    let smith := List.replicate 32 (some 0) ++ [some 1,some 1,none,none]
    let spectrum := List.replicate (A.multiplicity (some 0)) (some 0) ++
      List.replicate (A.multiplicity (some 1)) (some 1) ++ List.replicate (A.multiplicity none) none
    globalCount 6 6 (BinaryReturn.matrix (ZMod 4)) = 2^(truncMass 2 smith) ∧
      2^(truncMass 2 smith) = 64 ∧ 2^(truncMass 2 spectrum) = 1024 ∧
      fixedCount 4 6 6 = 64 ∧ jointCount 4 6 2 6 = 192 := by sorry

theorem sixDiagonal (A : FourierSix.System) :
    ∃ (K : Type) (_ : Field K) (ι : A.T.Limit →+* K) (z : Roots K 6)
      (e : Fin 6 ≃ FourierSix.Site) (L : Array2 K 6 6 ≃ₗ[K] (Charts 6 6 → K)),
      Injective ι ∧ (∀ j, z.val j = ι (A.root (e j))) ∧
      (∀ u, L u = integralFourier z.val z.val u) ∧
      (∀ (x : Fin 1 → Array2 K 6 6) (c : Charts 3 3) (s : Bool × Bool),
        let j : Charts 6 6 := (e.symm (c.1,s.1), e.symm (c.2,s.2))
        L (matrixAct (BinaryReturn.matrix K) x 0) j =
          ι (A.valueAt c s) * L (x 0) j) ∧
      ∀ (c : Charts 3 3) (s : Bool × Bool),
        ι (A.valueAt c s) = 0 ↔ c ∈ A.exceptional ∧ s = (false,true) := by sorry

theorem sixWitness :
    ∃ A : FourierSix.System,
      (∀ e : Fin 6 ≃ FourierSix.Site,
        ¬Surjective (integralFourier (A.root ∘ e) (A.root ∘ e))) ∧
      (∃ (K : Type) (_ : Field K) (ι : A.T.Limit →+* K) (z : Roots K 6)
          (e : Fin 6 ≃ FourierSix.Site) (L : Array2 K 6 6 ≃ₗ[K] (Charts 6 6 → K)),
          Injective ι ∧ (∀ j, z.val j = ι (A.root (e j))) ∧
          (∀ u, L u = integralFourier z.val z.val u) ∧
          (∀ (x : Fin 1 → Array2 K 6 6) (c : Charts 3 3) (s : Bool × Bool),
            let j : Charts 6 6 := (e.symm (c.1,s.1), e.symm (c.2,s.2))
            L (matrixAct (BinaryReturn.matrix K) x 0) j =
              ι (A.valueAt c s) * L (x 0) j) ∧
          ∀ (c : Charts 3 3) (s : Bool × Bool),
            ι (A.valueAt c s) = 0 ↔ c ∈ A.exceptional ∧ s = (false,true)) ∧
      (A.multiplicity (some 0) = 28 ∧ A.multiplicity (some 1) = 6 ∧ A.multiplicity none = 2) ∧
      let smith := List.replicate 32 (some 0) ++ [some 1,some 1,none,none]
      let spectrum := List.replicate (A.multiplicity (some 0)) (some 0) ++
        List.replicate (A.multiplicity (some 1)) (some 1) ++ List.replicate (A.multiplicity none) none
      KernelProfile 2 1 36 (fun a => globalCount 6 6 (BinaryReturn.matrix (ZMod (2^a)))) smith ∧
      globalCount 6 6 (BinaryReturn.matrix (ZMod 4)) = 2^(truncMass 2 smith) ∧
        2^(truncMass 2 smith) = 64 ∧ 2^(truncMass 2 spectrum) = 1024 ∧
        fixedCount 4 6 6 = 64 ∧ jointCount 4 6 2 6 = 192 := by sorry
end DucciClaims
