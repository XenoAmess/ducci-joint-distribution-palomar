module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# How many lists are necessary?

This batch treats Theorem 4.4 for the matrix and return families. It covers
full lists and truncation at a common depth of at least two. Threshold j
tests divisibility by the power j+2. A true sign bit indicates a minus sign.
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

/-! Observing signed orbit records. Level j denotes depth at least j+2.
The two sets encode the signs admitted by types 10 and 01. -/
inductive ViewKind
  | common | first | second | total

structure SignedLayers (ι : Type*) where
  A : Finset ι
  B : Finset ι
  live : ℕ → Finset ι

section
open ViewKind
variable {ι : Type*} [DecidableEq ι]

def orbitMass (w : ι → ℕ) (S : Finset ι) := ∑ i ∈ S, w i

def SignedLayers.valid (x : SignedLayers ι) (w : ι → ℕ) : Prop :=
  x.A ⊆ x.live 0 ∧ x.B ⊆ x.live 0 ∧
    (∀ i, w i = 2 → i ∈ x.live 0) ∧ ∀ j k, j ≤ k → x.live k ⊆ x.live j

def SignedLayers.visible (x : SignedLayers ι) (j : ℕ) : ViewKind → Finset ι
  | common => (x.A ∩ x.live j) ∩ (x.B ∩ x.live j)
  | first => x.A ∩ x.live j
  | second => x.B ∩ x.live j
  | total => x.live j

def readLayers (w : ι → ℕ) (J : ℕ → Prop) (M : ViewKind → Prop)
    (x y : SignedLayers ι) : Prop :=
  ∀ k, M k → ∀ j, J j → orbitMass w (x.visible j k) = orbitMass w (y.visible j k)

def determinesLayers (w : ι → ℕ) (J : ℕ → Prop) (M : ViewKind → Prop) : Prop :=
  ∀ x y : SignedLayers ι, x.valid w → y.valid w →
    readLayers w J M x y → readLayers w J (fun _ => True) x y

variable [Fintype ι]

def atTwo (A B : Finset ι) : SignedLayers ι :=
  ⟨A,B,fun j => if j = 0 then Finset.univ else ∅⟩
/-- Finite height h counts the thresholds 2,...,h+1 reached.
Zero represents an empty record. None represents infinite depth. -/
def reachesDepth (h : Option ℕ) (j : ℕ) : Prop := j < h.getD (j+1)
end

def aboveLevel (a : ℕ) (es : List (Option ℕ)) : ℕ :=
  (es.map fun e => if a < e.getD (a+1) then 1 else 0).sum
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

end Family
end
end Ducci.LiftRealization

namespace Ducci.Grid.Orbit
def allowed (s r : ℕ) (e δ : Bool) : Prop :=
  (e = true → 0 < s) ∧ (δ = true → 0 < r)

open LiftRealization ViewKind Finset
open scoped Classical
noncomputable section
abbrev PairSign := Bool × Bool
variable {I : Type*} [Fintype I] {R : I → Type*} [∀ i, CommRing (R i)]
  {S : Type*} {p : ℕ}

def thresholdSum (p : ℕ) (w : I → ℕ) (H : ∀ i, S → R i)
    (allow : S → Prop) (j : ℕ) :=
  ∑ i, w i * (if ∃ a, allow a ∧ (p:R i)^(j+2) ∣ H i a then 1 else 0)

def prescription (a : S) : Option ℕ → Option (S × Option ℕ)
  | none => some (a,none)
  | some 0 => none
  | some (n+1) => some (a,some n)

def signOf (x : SignedLayers I) (i : I) : PairSign :=
  (decide (i ∉ x.B),decide (i ∉ x.A))

def kind (s r : ℕ) : ViewKind :=
  if 0 < s then (if 0 < r then total else first)
  else if 0 < r then second else common

def realizes (p : ℕ) (x : SignedLayers I) (H : ∀ i, PairSign → R i) : Prop :=
  ∀ i a j, (p:R i)^(j+2) ∣ H i a ↔ a = signOf x i ∧ i ∈ x.live j

def monotoneDepth (L : ℕ → Finset I) := ∀ j k, j ≤ k → L k ⊆ L j
end
end Ducci.Grid.Orbit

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
open Ducci.ViewKind Finset

section Layers
variable {ι : Type*} [DecidableEq ι]
variable [Fintype ι]
omit [DecidableEq ι] in
/-- Theorem 4.4, validity of the depth two test configurations. -/
theorem minimumAtTwoValid (w : ι → ℕ) (A B : Finset ι) : (atTwo A B).valid w := by sorry

/-- Theorem 4.4, counts distinguishing the depth two configurations. -/
theorem minimumAtTwoRead (w : ι → ℕ) {J : ℕ → Prop} (base : J 0)
    (M : ViewKind → Prop) (A B C D : Finset ι) :
    readLayers w J M (atTwo A B) (atTwo C D) ↔
      (M first → orbitMass w A = orbitMass w C) ∧
      (M second → orbitMass w B = orbitMass w D) ∧
      (M common → orbitMass w (A ∩ B) = orbitMass w (C ∩ D)) := by sorry

/-- Theorem 4.4, the exceptional case for the total weight. -/
theorem minimumTotalForced (w : ι → ℕ) [Nonempty ι] (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w → x.A = ∅ → x.B = ∅ →
      y.A = ∅ → y.B = ∅ → ∀ j, J j → orbitMass w (x.live j) = orbitMass w (y.live j)) ↔
    (∀ j, J j → j = 0) ∧ ∀ i, w i = 2 := by sorry

/-- Theorem 4.4, necessary and sufficient binary observation types. -/
theorem minimumSignedMinimum (w : ι → ℕ) [Nonempty ι] (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    determinesLayers w J M ↔ M first ∧ M second ∧
      (M total ∨ ((∀ j, J j → j = 0) ∧ ∀ i, w i = 2)) ∧
      (M common ∨ Function.Injective (orbitMass w)) := by sorry

/-- Theorem 4.4, recovery of individual binary orbit records. -/
theorem minimumSignedIdentifies (w : ι → ℕ) {J : ℕ → Prop} (base : J 0) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w →
      readLayers w J (fun _ => True) x y →
        x.A = y.A ∧ x.B = y.B ∧ ∀ j, J j → x.live j = y.live j) ↔
    Function.Injective (orbitMass w) := by sorry

omit [Fintype ι] in
/-- Theorem 4.4, the empty zero set. -/
theorem minimumSignedEmpty (w : ι → ℕ) [IsEmpty ι] (J : ℕ → Prop) (M : ViewKind → Prop) :
    determinesLayers w J M := by sorry

omit [Fintype ι] [DecidableEq ι] in
/-- Theorem 4.4, a single observation at odd primes. -/
theorem minimumOddMinimum (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) →
       (∀ j k, j ≤ k → y k ⊆ y j) →
       (∀ k, M k → ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) →
        ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) ↔
    (IsEmpty ι ∨ ∃ k, M k) := by sorry

omit [Fintype ι] [DecidableEq ι] in
/-- Theorem 4.4, recovery of individual positive records. -/
theorem minimumOddIdentifies (w : ι → ℕ) {J : ℕ → Prop} (base : J 0) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) →
       (∀ j k, j ≤ k → y k ⊆ y j) →
       (∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) →
        ∀ j, J j → x j = y j) ↔ Function.Injective (orbitMass w) := by sorry

omit [Fintype ι] [DecidableEq ι] in
/-- Theorem 4.4, unique depths for nested live sets. -/
theorem minimumLayersToDepths (L : ℕ → Finset ι) :
    (∀ j k, j ≤ k → L k ⊆ L j) ↔
    ∃! d : ι → Option ℕ, ∀ i j, i ∈ L j ↔ reachesDepth (d i) j := by sorry

/-- Theorem 4.4, retained thresholds and equality of capped depths. -/
theorem minimumReachesTruncated (c : ℕ) (a b : Option ℕ) :
    (∀ j, j < c → (reachesDepth a j ↔ reachesDepth b j)) ↔
    min c (a.getD c) = min c (b.getD c) := by sorry

end Layers

section Determinants
variable {I : Type*} [Fintype I] {R : I → Type*} [∀ i, CommRing (R i)]
  {S : Type*} {p : ℕ}

/-- Theorem 4.4, prescribed signs and exact depths at each threshold. -/
theorem minimumPrescribedIff {T : Type*} [CommRing T] (a : S) (h : Option ℕ)
    (D : S → T) (realized : Family.matchesRecord p (prescription a h) D)
    (exactly : ∀ n : ℕ, ¬ (p:T)^(2+n+1) ∣ Family.requested p (some n))
    (s : S) (j : ℕ) :
    (p:T)^(j+2) ∣ D s ↔ s = a ∧ reachesDepth h j := by sorry

omit [Fintype I] in
/-- Theorem 4.4, visibility of a sign at the given orders. -/
theorem minimumSignVisible (x : SignedLayers I) (i : I) (s r j : ℕ) :
    i ∈ x.visible j (kind s r) ↔
    allowed s r (signOf x i).1 (signOf x i).2 ∧ i ∈ x.live j := by sorry

/-- Theorem 4.4, weighted counts for all four types. -/
theorem minimumBinaryCount (w : I → ℕ) (x : SignedLayers I) (H : ∀ i, PairSign → R i)
    (real : realizes 2 x H) (s r j : ℕ) :
    thresholdSum 2 w H (fun a => allowed s r a.1 a.2) j =
    orbitMass w (x.visible j (kind s r)) := by sorry

variable {W : Type*}
omit [Fintype I] in
/-- Theorem 4.4, realization of every valid signed record. -/
theorem minimumBinaryLift (w : I → ℕ) (hw : ∀ i, 2 ≤ w i)
    (H : W → ∀ i, PairSign → R i)
    (attain : ∀ r : I → Option (PairSign × Option ℕ),
      (∀ i, r i = none → Fintype.card PairSign < 2^w i) →
      ∃ z, ∀ i, Family.matchesRecord 2 (r i) (H z i))
    (exactly : ∀ i (n : ℕ), ¬ ((2:ℕ):R i)^(2+n+1) ∣ Family.requested 2 (some n))
    (x : SignedLayers I) (valid : x.valid w) : ∃ z, realizes 2 x (H z) := by sorry

/-- Theorem 4.4, extraction of valid signed records from a lift. -/
theorem minimumBinaryLayers (w : I → ℕ) (H : ∀ i, PairSign → R i)
    (unique : ∀ i a b, ((2:ℕ):R i)^2 ∣ H i a → ((2:ℕ):R i)^2 ∣ H i b → a = b)
    (force : ∀ i, w i = 2 → ∃ a, ((2:ℕ):R i)^2 ∣ H i a) :
    ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x H := by sorry

section
variable {N V : Type*} {K : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, IsDomain (R i)]
    (f : Family 2 PairSign N V W K R)

/-- Theorem 4.4, both directions for a signed family. -/
theorem minimumBinaryCorrespondence (w : I → ℕ) (sz : ∀ i, Fintype.card (K i) = 2^w i)
    (P : f.Sampling) (H : W → ∀ i, PairSign → R i)
    (ev : ∀ z i a, H z i a = f.value 1 z i a)
    (attain : ∀ r : I → Option (PairSign × Option ℕ),
      (∀ i, r i = none → Fintype.card PairSign < 2^w i) →
      ∃ z, ∀ i, Family.matchesRecord 2 (r i) (H z i)) :
    (∀ z, ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x (H z)) ∧
    (∀ x : SignedLayers I, x.valid w → ∃ z, realizes 2 x (H z)) := by sorry

end

/-- Theorem 4.4, transport to another equivalent list comparison. -/
theorem minimumBinaryMinimal [Nonempty I] (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (H : W → ∀ i, PairSign → R i)
    (corr : (∀ z, ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x (H z)) ∧
      (∀ x : SignedLayers I, x.valid w → ∃ z, realizes 2 x (H z)))
    (J : ℕ → Prop) (base : J 0) (M : ViewKind → Prop)
    (eqList : W → W → ViewKind → Prop)
    (read : ∀ z y x t, realizes 2 x (H z) → realizes 2 t (H y) → ∀ k,
      eqList z y k ↔ ∀ j, J j → orbitMass w (x.visible j k) = orbitMass w (t.visible j k)) :
    (∀ z y, (∀ k, M k → eqList z y k) → ∀ k, eqList z y k) ↔ M first ∧ M second ∧
      (M total ∨ ((∀ j, J j → j = 0) ∧ ∀ i, w i = 2)) ∧
      (M common ∨ Function.Injective (orbitMass w)) := by sorry

/-- Theorem 4.4, both directions for a positive family. -/
theorem minimumSingleCorrespondence (w : I → ℕ) (hw : ∀ i, 1 < p^w i)
    (H : W → ∀ i, Unit → R i)
    (attain : ∀ r : I → Option (Unit × Option ℕ),
      (∀ i, r i = none → Fintype.card Unit < p^w i) →
      ∃ z, ∀ i, Family.matchesRecord p (r i) (H z i))
    (exactly : ∀ i (n : ℕ), ¬ (p:R i)^(2+n+1) ∣ Family.requested p (some n)) :
    (∀ z, ∃ L : ℕ → Finset I, monotoneDepth L ∧
      ∀ i j, (p:R i)^(j+2) ∣ H z i () ↔ i ∈ L j) ∧
    (∀ L : ℕ → Finset I, monotoneDepth L → ∃ z,
      ∀ i j, (p:R i)^(j+2) ∣ H z i () ↔ i ∈ L j) := by sorry

/-- Theorem 4.4, order independence for the positive sign. -/
theorem minimumSingleCount (w : I → ℕ) (H : ∀ i, Unit → R i) (L : ℕ → Finset I)
    (real : ∀ i j, (p:R i)^(j+2) ∣ H i () ↔ i ∈ L j) (s r j : ℕ) :
    thresholdSum p w H (fun _ => allowed s r false false) j = orbitMass w (L j) := by sorry

end Determinants

/-- Theorem 4.4, full or capped grid lists from their heights. -/
theorem minimumGridHeights {b t : ℕ} (p s r m : ℕ) (N : Option ℕ) (Z : Finset (Charts b t))
    (d e : Charts b t → Option ℕ) (hd : ∀ x ∈ Z, 1 ≤ (d x).getD 1)
    (he : ∀ x ∈ Z, 1 ≤ (e x).getD 1) :
    agree s r N (entries p s r m Z d) (entries p s r m Z e) ↔
    ∀ n : ℕ, n+1 < N.getD (n+2) →
      aboveLevel (s+r+1+n) (entries p s r m Z d) =
      aboveLevel (s+r+1+n) (entries p s r m Z e) := by sorry

/-- Theorem 4.4, heights of the Smith lists from the actual determinants. -/
theorem minimumOrbitHeights {p b t : ℕ} {I : Type} [Fintype I] [NeZero b] [NeZero t]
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
        thresholdSum p g.d (pairedDet g u v A) (fun a => allowed s r (u a) (v a)) n := by sorry

section
variable {b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L 2]
    (g : LiftData 2 b t I' B L)
/-- Theorem 4.4, binary record correspondence for the matrix rectangle. -/
theorem minimumBinaryBox (A : Matrix N N (Symbol2 (Integral 2))) (good : g.good A) :
    let H := fun z : Rectangle b t N (Integral 2) => fun i a =>
      pairedDet g Prod.fst Prod.snd (A + 2 • Signed.expandBox z) i a
    (∀ z, ∃ x : SignedLayers I', x.valid g.d ∧ realizes 2 x (H z)) ∧
    (∀ x : SignedLayers I', x.valid g.d → ∃ z, realizes 2 x (H z)) := by sorry

/-- Theorem 4.4, binary record correspondence for the return strip. -/
theorem minimumBinaryStrip (P : Matrix N N (Polynomial (Integral 2))) (good : g.good (Signed.returnSymbol P)) :
    let H := fun z : Strip b N (Integral 2) => fun i a =>
      pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (P + 2 • Signed.expandLine z)) i a
    (∀ z, ∃ x : SignedLayers I', x.valid g.d ∧ realizes 2 x (H z)) ∧
    (∀ x : SignedLayers I', x.valid g.d → ∃ z, realizes 2 x (H z)) := by sorry

end

section
variable {b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L p] [Fact p.Prime]
    (g : LiftData p b t I' B L)
/-- Theorem 4.4, positive record realization for the matrix rectangle. -/
theorem minimumPositiveBox (A : Matrix N N (Symbol2 (Integral p)))
    (good : g.good A) (l : ℕ → Finset I') (h : monotoneDepth l) :
    ∃ z : Rectangle b t N (Integral p), ∀ i j,
      (p:g.O i)^(j+2) ∣ pairedDet g (S := Unit) (fun _ => false) (fun _ => false)
        (A + p • Signed.expandBox z) i () ↔ i ∈ l j := by sorry

/-- Theorem 4.4, positive record realization for the return strip. -/
theorem minimumPositiveStrip (A : Matrix N N (Polynomial (Integral p)))
    (good : g.good (Signed.returnSymbol A)) (l : ℕ → Finset I') (h : monotoneDepth l) :
    ∃ z : Strip b N (Integral p), ∀ i j,
      (p:g.O i)^(j+2) ∣ pairedDet g (S := Unit) (fun _ => false) (fun _ => false)
        (Signed.returnSymbol (A + p • Signed.expandLine z)) i () ↔ i ∈ l j := by sorry

end


/-- A recorded threshold j corresponds to depth at least j+2. -/
def retained (C : Option ℕ) (j : ℕ) := j+1 < C.getD (j+2)

/-- An arbitrary set of order pairs induces a set of observation types. -/
def seen (O : ℕ → ℕ → Prop) (k : ViewKind) := ∃ s r, O s r ∧ kind s r = k

section Criteria
variable {I S W : Type*} [Fintype I] {R : I → Type*} [∀ i, CommRing (R i)]

/-- Compare all retained heights at this pair of orders. -/
def sameHeights (p : ℕ) (w : I → ℕ) (u v : S → Bool) (C : Option ℕ)
    (D E : ∀ i, S → R i) (s r : ℕ) : Prop :=
  ∀ j, retained C j →
    thresholdSum p w D (fun a => allowed s r (u a) (v a)) j =
    thresholdSum p w E (fun a => allowed s r (u a) (v a)) j

/-- A determining collection recovers the heights at every pair of orders. -/
def determining (p : ℕ) (w : I → ℕ) (u v : S → Bool) (C : Option ℕ)
    (D : W → ∀ i, S → R i) (O : ℕ → ℕ → Prop) : Prop :=
  ∀ z y, (∀ s r, O s r → sameHeights p w u v C (D z) (D y) s r) →
    ∀ s r, sameHeights p w u v C (D z) (D y) s r

/-- Full observations identify the divisibility record of each individual
orbit and sign through the cap. -/
def identifying (p : ℕ) (w : I → ℕ) (u v : S → Bool) (C : Option ℕ)
    (D : W → ∀ i, S → R i) : Prop :=
  ∀ z y, (∀ s r, sameHeights p w u v C (D z) (D y) s r) →
    ∀ i a j, retained C j → ((p:R i)^(j+2) ∣ D z i a ↔ (p:R i)^(j+2) ∣ D y i a)

def binaryCriterion (w : I → ℕ) (C : Option ℕ)
    (D : W → ∀ i, PairSign → R i) (O : ℕ → ℕ → Prop) : Prop :=
  (determining 2 w Prod.fst Prod.snd C D O ↔ IsEmpty I ∨
    seen O first ∧ seen O second ∧ (seen O total ∨ (C = some 2 ∧ ∀ i, w i = 2)) ∧
    (seen O common ∨ Injective (orbitMass w))) ∧
  (identifying 2 w Prod.fst Prod.snd C D ↔ Injective (orbitMass w))

def positiveCriterion (p : ℕ) (w : I → ℕ) (C : Option ℕ)
    (D : W → ∀ i, Unit → R i) (O : ℕ → ℕ → Prop) : Prop :=
  (determining p w (fun _ => false) (fun _ => false) C D O ↔
    IsEmpty I ∨ ∃ s r, O s r) ∧
  (identifying p w (fun _ => false) (fun _ => false) C D ↔ Injective (orbitMass w))

/-- Theorem 4.4, classification and identification for every realized binary family. -/
theorem minimumBinaryCriterion (w : I → ℕ) (hw : ∀ i, 0 < w i) (C : Option ℕ)
    (base : retained C 0) (O : ℕ → ℕ → Prop) (H : W → ∀ i, PairSign → R i)
    (corr : (∀ z, ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x (H z)) ∧
      (∀ x : SignedLayers I, x.valid w → ∃ z, realizes 2 x (H z))) :
    binaryCriterion w C H O := by sorry

/-- Theorem 4.4, classification and identification for the positive sign. -/
theorem minimumPositiveCriterion (p : ℕ) (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) (H : W → ∀ i, Unit → R i)
    (realize : ∀ l : ℕ → Finset I, monotoneDepth l → ∃ z, ∀ i j,
      (p:R i)^(j+2) ∣ H z i () ↔ i ∈ l j) :
    positiveCriterion p w C H O := by sorry

end Criteria

section
variable {b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L 2]
    (g : LiftData 2 b t I' B L)
/-- Theorem 4.4, binary classification and identification for the matrix family. -/
theorem minimumBinaryBoxTest (A : Matrix N N (Symbol2 (Integral 2))) (good : g.good A)
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) :
    binaryCriterion g.d C (fun z : Rectangle b t N (Integral 2) =>
      pairedDet g Prod.fst Prod.snd (A + 2 • Signed.expandBox z)) O := by sorry

/-- Theorem 4.4, binary classification and identification for the return family. -/
theorem minimumBinaryStripTest (A : Matrix N N (Polynomial (Integral 2))) (good : g.good (Signed.returnSymbol A))
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) :
    binaryCriterion g.d C (fun z : Strip b N (Integral 2) =>
      pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (A + 2 • Signed.expandLine z))) O := by sorry

end

section
variable {p b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L p] [Fact p.Prime]
    (g : LiftData p b t I' B L)
/-- Theorem 4.4, positive-sign classification and identification for the matrix family. -/
theorem minimumPositiveBoxTest (A : Matrix N N (Symbol2 (Integral p))) (good : g.good A)
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) :
    positiveCriterion p g.d C (fun z : Rectangle b t N (Integral p) =>
      pairedDet g (S := Unit) (fun _ => false) (fun _ => false) (A + p • Signed.expandBox z)) O := by sorry

/-- Theorem 4.4, positive-sign classification and identification for the return family. -/
theorem minimumPositiveStripTest (A : Matrix N N (Polynomial (Integral p))) (good : g.good (Signed.returnSymbol A))
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) :
    positiveCriterion p g.d C (fun z : Strip b N (Integral p) =>
      pairedDet g (S := Unit) (fun _ => false) (fun _ => false) (Signed.returnSymbol (A + p • Signed.expandLine z))) O := by sorry

end

/-- Theorem 4.4, transfer of both criteria to Smith lists with common unit deletions. -/
theorem minimumSmithLists {p b t : ℕ} {I V : Type} [Fintype I] [NeZero b] [NeZero t]
    (hp : p.Prime) (T : Tower p) {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    (A : V → Matrix N N (Symbol2 (Integral p))) (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (G : Symbol2 (T.R 1)) (fixed : ∀ z, gridDet (T.e 1) (coeffLevels (A z) 1) = G)
    (L : V → ℕ → ℕ → List (Option ℕ)) (removed : ℕ → ℕ → ℕ)
    (counts : ∀ z s r, profile b t (A z) s r (L z s r) (removed s r))
    {S : Type} (u v : S → Bool)
    (hu : ∀ a, p ≠ 2 → u a = false) (hv : ∀ a, p ≠ 2 → v a = false)
    (all : completeSigns p u v) (C : Option ℕ) (O : ℕ → ℕ → Prop) :
    let _ := T.field.toField
    ∀ [CharP (T.R 1) p] (g : LiftData p b t I T.Limit (T.R 1)),
      g.red = T.red → (∀ z a, T.proj a (g.incl z) = ((scalarProjection p a z).val : T.R a)) →
      ((∀ x y : T.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) ∧
        (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
        (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
          ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧
            g.red (g.y i)^(p^k.val) = y)) →
      let H := fun z => pairedDet g u v (A z)
      ((∀ z y, (∀ s r, O s r → agree s r C (L z s r) (L y s r)) →
        ∀ s r, agree s r C (L z s r) (L y s r)) ↔ determining p g.d u v C H O) ∧
      ((∀ z y, (∀ s r, agree s r C (L z s r) (L y s r)) →
        ∀ i a j, retained C j → ((p:g.O i)^(j+2) ∣ H z i a ↔
          (p:g.O i)^(j+2) ∣ H y i a)) ↔ identifying p g.d u v C H) := by sorry

end DucciClaims
