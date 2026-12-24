module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Local Smith forms for two cyclic shifts and modular Ducci systems

For any odd prime this file gives the Smith exponents and the kernel sizes
of every Ducci return in terms of the positive exponents of the return
at orders coprime to that prime. Here `none` denotes an infinite exponent
and `some 0` denotes a unit.
-/
@[expose] public section

namespace Ducci
open Function

/-- A word of length n modulo m, with sites labelled cyclically. -/
abbrev Word (m n : ℕ) := ZMod n → ZMod m
/-- Simultaneous addition of each letter and its right neighbour. -/
def step {m n : ℕ} (x : Word m n) : Word m n := fun j => x j + x (j+1)
/-- Number of fixed points of the d-th iterate. -/
noncomputable def fixedCount (m n d : ℕ) := Nat.card {x : Word m n // IsPeriodicPt step d x}
/-- Sum of exponents cut off at a, with none representing infinity. -/
def truncMass (a : ℕ) (es : List (Option ℕ)) := (es.map fun e => min a (e.getD a)).sum
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
/-- Modular image of a diagonal entry of given exponent. Infinity evaluates to zero. -/
def diagEntry (p a : ℕ) (e : Option ℕ) : ZMod (p^a) := (p : ZMod (p^a))^(e.getD a)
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
end
end Grid

/-- Rank and kernel sizes prescribed by an exponent list at every precision. -/
def KernelProfile (p d w : ℕ) (N : ℕ → ℕ) (xs : List (Option ℕ)) : Prop :=
  xs.length = w ∧ ∀ a, N a = p^(d*truncMass a xs)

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
section
open PowerSeries
variable {R : Type*} [CommRing R] {b q : ℕ}

/-- Substitute X = ζ(1+x) and Y = ηT, keeping T as a polynomial variable. -/
def normalize (ζ η : R) : Symbol2 R →+* Polynomial (PowerSeries R) :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C ζ * (1+X))))
    (Polynomial.C (PowerSeries.C η) * Polynomial.X)
section
variable {t : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
def chartMatrix (z : Roots R b) (w : Roots R t) (A : Matrix I I (Symbol2 R)) (u : Charts b t) :=
  (normalize (z.val u.1) (w.val u.2)).mapMatrix A
end
end
section
variable {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def timeSymbol (P : Matrix I I (Polynomial R)) : Matrix I I (Symbol2 R) :=
  Matrix.diagonal (fun _ => Polynomial.X) - Polynomial.C.mapMatrix P
/-- The one by one symbol Y-P(X). -/
def scalarTime (P : Polynomial R) : Symbol2 R := Polynomial.X - Polynomial.C P

def ducciP (R : Type*) [CommRing R] : Matrix (Fin 1) (Fin 1) (Polynomial R) :=
  Matrix.of fun _ _ => 1 + Polynomial.X
end

/-- A zero entry is encoded by `none`, including over the inverse limit. -/
def limitEntry.{u_3} (R : Type u_3) [CommRing R] (p : ℕ) (e : Option ℕ) : R :=
  match e with
  | none => 0
  | some k => p^k
end
end Grid
noncomputable section
def LinearSmithCoordinates {V : Type*} [AddCommGroup V] (p a : ℕ)
    [Module (ZMod (p^a)) V] (es : List (Option ℕ)) (T : V → V) : Prop :=
  ∃ u v : V ≃ₗ[ZMod (p^a)] (Fin es.length → ZMod (p^a)),
    ∀ x i, v (T x) i = diagEntry p a (es.get i) * (u x) i

section Towers

variable {V : ℕ → Type*} [∀ a, AddCommGroup (V a)]

def LinearSmithTower (p : ℕ) [∀ a, Module (ZMod (p^a)) (V a)]
    (drop : ∀ a, V (a+1) → V a) (es : List (Option ℕ)) (T : ∀ a, V a → V a) : Prop :=
  ∃ u v : ∀ a, V a ≃ₗ[ZMod (p^a)] (Fin es.length → ZMod (p^a)),
    (∀ a x i, primeDrop p a (u (a+1) x i) = u a (drop a x) i) ∧
    (∀ a x i, primeDrop p a (v (a+1) x i) = v a (drop a x) i) ∧
    ∀ a x i, v a (T a x) i = diagEntry p a (es.get i) * u a x i

end Towers

namespace Diagonal
abbrev Level (p a : ℕ) := ZMod (p^a)
end Diagonal

namespace LinearDiagonal
open Diagonal
variable {I : Type*}
def reduce (p : ℕ) (I : Type*) (a : ℕ) (x : I → Level p (a+1)) : I → Level p a :=
  fun i => primeDrop p a (x i)

abbrev Presentation (p : ℕ) (es : List (Option ℕ))
    (T : ∀ a, (I → Level p a) → I → Level p a) :=
  LinearSmithTower (V := fun a => I → Level p a) p (reduce p I) es T
end LinearDiagonal
namespace BinaryReturn
open Grid
def integralStep {p n : ℕ} (x : ZMod n → Integral p) : ZMod n → Integral p :=
  fun i => x i + x (i+1)
end BinaryReturn
end

def raiseEntries (xs : List (Option ℕ)) := xs.map (Option.map Nat.succ)

def towerList (p k : ℕ) (e : Option ℕ) : List (Option ℕ) :=
  (List.range k).flatMap (fun j =>
    List.replicate ((p-1)*p^(k-(j+1))) (some (2*j+1))) ++ [e.map (fun v => v+2*k)]

def shiftEntries (n : ℕ) (xs : List (Option ℕ)) := xs.map (Option.map fun v => v+n)

def contactStep (a b q : ℕ) (xs : List (Option ℕ)) :=
  List.replicate (q-b) (some 1) ++ List.replicate (b-a) (some 2) ++
    raiseEntries (raiseEntries xs)

def contactIterations (p A B j : ℕ) (xs : List (Option ℕ)) : ℕ → List (Option ℕ)
  | 0 => xs
  | n+1 => contactStep (A*p^(j+n)) (B*p^(j+n)) (A*p^(j+n+1))
      (contactIterations p A B j xs n)


def localEntries (p s r : ℕ) (z : Option ℕ) :=
  List.replicate (p^s - p^min s r) (some 0) ++
    shiftEntries (max s r-min s r) (towerList p (min s r) z)

section
open PowerSeries
variable {R : Type*} [CommRing R]
abbrev SeriesBlock (h : PowerSeries R) := PowerSeries R ⧸ Ideal.span {h}

noncomputable def blockMap (h : PowerSeries R) : PowerSeries R →+* SeriesBlock h :=
  Ideal.Quotient.mk (Ideal.span {h})

noncomputable def iterLift (p : ℕ) (z : R) (i : ℕ) := (1+z)^(p^i)-1

noncomputable def blockCount (h l : PowerSeries R) :=
  Nat.card {x : SeriesBlock h // blockMap h l*x = 0}

noncomputable def constantIn (h : PowerSeries R) : R →+* SeriesBlock h :=
  (blockMap h).comp PowerSeries.C

noncomputable def cycleRel (R : Type*) [CommRing R] (q : ℕ) : PowerSeries R := (1+X)^q-1

noncomputable def cycleRoot (R : Type*) [CommRing R] (q : ℕ) :=
  blockMap (cycleRel R q) (1+X)

noncomputable def timeEval (R : Type*) [CommRing R] (q : ℕ) :
    Polynomial R →+* SeriesBlock (cycleRel R q) :=
  Polynomial.eval₂RingHom (constantIn (cycleRel R q)) (cycleRoot R q)

abbrev CyclicBlock (R : Type*) [CommRing R] (q : ℕ) :=
  SeriesBlock (cycleRel R q)

noncomputable def spatialEval (R : Type*) [CommRing R] (q : ℕ) :
    Polynomial (PowerSeries R) →+* Polynomial (CyclicBlock R q) :=
  Polynomial.mapRingHom (blockMap (cycleRel R q))

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def shiftBlockCount (n d : ℕ) (A : Matrix I I (Polynomial (PowerSeries R))) :=
  Nat.card {x // ((timeEval (CyclicBlock R n) d).mapMatrix
    ((spatialEval R n).mapMatrix A)).mulVec x = 0}
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)]
noncomputable def scalarDepth (x : ∀ a, R a) : Option ℕ := by
  classical
  exact if h : ∃ n, x (n+1) ≠ 0 then some (Nat.find h) else none
end

theorem prime_one_field {p : ℕ} (hp : p.Prime) (x : ZMod (p^1)) (hx : x ≠ 0) :
    IsUnit x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have unit (i : ℕ) (hi : (i : ZMod (p^1)) ≠ 0) : IsUnit (i : ZMod (p^1)) := by
    rw [ZMod.isUnit_iff_coprime,pow_one,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    rw [Ne,ZMod.natCast_eq_zero_iff,pow_one] at hi
    exact hi
  simpa only [ZMod.natCast_zmod_val] using unit x.val (by rwa [ZMod.natCast_zmod_val])

namespace Grid.Tower
variable {p : ℕ}
theorem scalar_unit (hp : p.Prime) (x : ZMod p) (hx : x ≠ 0) : IsUnit x := by
  have h := prime_one_field hp
  rw [pow_one] at h
  exact h x hx


end Grid.Tower

namespace Grid.OddContact
noncomputable section
open PowerSeries
variable {R : Type*} [CommRing R] {p : ℕ}

/-- Solve y T = 1 + x(1+X), with v the inverse of y. -/
def branch (x v : R) : PowerSeries R :=
  PowerSeries.C ((1+x)*v) + PowerSeries.C (x*v)*X

def contact (U : PowerSeries R) (k : ℕ) : PowerSeries R :=
  U * invOfUnit ((1+X)^k) 1 - 1

def weighted (x y : R) : Matrix (Fin 1) (Fin 1) (Symbol2 R) :=
  Matrix.of fun _ _ =>
    Polynomial.C (Polynomial.C y) * Polynomial.X -
      Polynomial.C (1 + Polynomial.C x * Polynomial.X)

def oneRoot (R : Type*) [CommRing R] : Roots R 1 where
  val _ := 1
  pow_eq_one _ := one_pow 1
  separated i j h := (h (Subsingleton.elim i j)).elim

end
end Grid.OddContact

namespace OddReturn
noncomputable section
open Grid Polynomial

abbrev Exponents := List (Option ℕ)

def localRat (p s r : ℕ) (c : Option ℕ) : Exponents :=
  shiftEntries (max s r-min s r)
    (if p=3 ∧ 0<min s r then contactIterations p 1 2 1 [some 1,none,none] (min s r-1)
      else contactIterations p 1 2 0 [c] (min s r))

def mass (p s r a : ℕ) (c : Option ℕ) (rational : Prop) : ℕ := by
  classical
  exact if rational then truncMass a (localRat p s r c)
    else truncMass a (localEntries p s r c)

def row (p s r h count : ℕ) : Exponents :=
  (List.range (min s r)).flatMap (fun i =>
    List.replicate (count*p^i) (some (s+r+h-2*(i+1))))

def ordinary (p b s r M R : ℕ) (C : Exponents) : Exponents :=
  List.replicate (b*p^s-M*p^min s r) (some 0) ++
    row p s r 1 ((p-1)*M-R) ++ row p s r 2 R ++ shiftEntries (s+r) C

def entries (p b t s r M R : ℕ) (C : Exponents) : Exponents :=
  let l := ordinary p b s r M R C
  if p=3 ∧ 0<min s r ∧ Even t then
    none :: none :: ((l.erase (some (s+r))).erase (some (s+r+1)))
  else l

def weight (p total a h k : ℕ) :=
  ∑ i ∈ Finset.range k, p^i * min a (total+h-2*(i+1))

def term (total a : ℕ) (c : Option ℕ) := min a ((c.map fun v => v+total).getD a)

def exceptionCount (p t s r : ℕ) : ℕ :=
  if p=3 ∧ 0<min s r ∧ Even t then 1 else 0

section Gathering
variable {ι : Type*} (Z : Finset ι) (rat : ι → Prop) [DecidablePred rat] (c : ι → Option ℕ)

def baseList (Z : Finset ι) (c : ι → Option ℕ) : Exponents := Z.toList.map c
end Gathering

section Counting
variable {p b t : ℕ}

abbrev primeField (hp : p.Prime) : Field (ZMod p) :=
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  Field.ofIsUnitOrEqZero (fun x => or_iff_not_imp_right.mpr (Tower.scalar_unit hp x))

def H (hp : p.Prime) (b t : ℕ) : Polynomial (ZMod p) :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := primeField hp
  EuclideanDomain.gcd (X^b-1) ((1+X)^t-1)

def M (hp : p.Prime) (b t : ℕ) : ℕ := (H hp b t).natDegree

def R (hp : p.Prime) (b t : ℕ) : ℕ :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := primeField hp
  (EuclideanDomain.gcd (H hp b t) (X^(p-1)-1)).natDegree

def symbol (K : Type) [CommRing K] : Symbol2 K := scalarTime (1+Polynomial.X)
def pairs {K : Type} [CommRing K] (z : Roots K b) (w : Roots K t) :=
  zeroGrid (symbol K) z w

end Counting

section Geometry
variable {p b t : ℕ}

def A (K : Type) [CommRing K] := timeSymbol (ducciP K)

variable (S : Tower p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def depth (u : Charts b t) :=
  scalarDepth (fun a => (W a).val u.2 - (1 + (Z a).val u.1))

def atChart (u : Charts b t) (a : ℕ) :=
  chartMatrix (Z a) (W a) (A (S.R a)) u
end Geometry

section Assembly
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def rational (u : Charts b t) := (Z 1).val u.1 = (Z 1).val u.1 ^ p

def localMass (s r a : ℕ) (u : Charts b t) :=
  mass p s r a (depth S Z W u) (rational S Z u)

def base := baseList (pairs (Z 1) (W 1)) (depth S Z W)

end Assembly

/-- The positive entries of a base Smith list, retaining infinities. -/
def IsBase (p b t : ℕ) (C : Exponents) : Prop :=
  some 0 ∉ C ∧ ∀ a, fixedCount (p^a) b t = p^truncMass a C

section Orbits
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def adjacent (u v : ↥(pairs (Z 1) (W 1))) : Prop :=
  (Z 1).val u.val.1 ^ p = (Z 1).val v.val.1 ∧
  (W 1).val u.val.2 ^ p = (W 1).val v.val.2

abbrev orbitRelation := Relation.EqvGen.setoid (adjacent S Z W)

def orbitMass (s r a : ℕ) : ℕ :=
  let E := orbitRelation S Z W
  let _ := Fintype.ofFinite (Quotient E)
  ∑ q : Quotient E,
    Nat.card {u // Quotient.mk E u = q} * localMass S Z W s r a q.out.val
end Orbits
end
end OddReturn
end Ducci

namespace DucciClaims
open Ducci Ducci.Grid

section Return
open OddReturn

/-- Theorem 5.2, integral return at all positive lengths and times. -/
theorem integralOddReturn {p n d : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (hn : 0 < n) (hd : 0 < d) :
    let s := n.factorization p
    let r := d.factorization p
    let b := n / p^s
    let t := d / p^r
    (∃ C, IsBase p b t C) ∧
    ∀ C, IsBase p b t C →
      let xs := OddReturn.entries p b t s r (M hp b t) (R hp b t) C
      C.length = M hp b t ∧
      KernelProfile p 1 n (fun a => fixedCount (p^a) n d) xs ∧
      ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
        ∀ x i, v (BinaryReturn.integralStep^[d] x - x) i =
          limitEntry (Integral p) p (xs.get i) * u x i := by sorry

/-- Theorem 5.2, compatible linear coordinates at every precision. -/
theorem oddSmith {p b t : ℕ} [NeZero b] [NeZero t]
    (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    (∃ C, IsBase p b t C) ∧
    ∀ C, IsBase p b t C → C.length = M hp b t ∧
      ∀ s r,
        let xs := OddReturn.entries p b t s r (M hp b t) (R hp b t) C
        KernelProfile p 1 (b*p^s) (fun a => fixedCount (p^a) (b*p^s) (t*p^r)) xs ∧
        LinearDiagonal.Presentation p xs
          (fun a (x : Word (p^a) (b*p^s)) => step^[t*p^r] x - x) := by sorry

/-- Theorem 5.2, positive Smith list at the base orders. -/
theorem oddPositiveBase {p b t : ℕ} (hp : p.Prime) {xs : Exponents}
    (h : LinearDiagonal.Presentation p xs (fun a (x : Word (p^a) b) => step^[t] x - x)) :
    IsBase p b t (xs.filter (· != some 0)) := by sorry

/-- Theorem 5.2, uniqueness of the positive multiset. -/
theorem oddBaseUnique {p b t : ℕ} (hp : p.Prime) {C D : Exponents}
    (h : IsBase p b t C) (g : IsBase p b t D) : C.Perm D := by sorry

/-- Theorem 5.2, independence of the ordering of the base list. -/
theorem oddTablePermutation {C D : Exponents} (h : C.Perm D) (p b t s r M R : ℕ) :
    (OddReturn.entries p b t s r M R C).Perm (OddReturn.entries p b t s r M R D) := by sorry

/-- Theorem 5.2, base list from the lifted pairs. -/
theorem oddBaseFromRoots {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
    (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j) :
    IsBase p b t (base S Z W) := by sorry

section Counting
open Polynomial
variable {p b t : ℕ} {K : Type} [Field K] (z : Roots K b) (w : Roots K t)

/-- Theorem 5.2, equation for a residue pair. -/
theorem oddZeroPair (u : Charts b t) : u ∈ pairs z w ↔ w.val u.2 = 1+z.val u.1 := by sorry

/-- Theorem 5.2, distinctness of the listed roots. -/
theorem oddRootInjective (z : Roots K b) : Function.Injective z.val := by sorry

/-- Theorem 5.2, uniqueness above a shared root. -/
theorem oddPairProjection {u v : Charts b t} (hu : u ∈ pairs z w) (hv : v ∈ pairs z w)
    (h : z.val u.1 = z.val v.1) : u = v := by sorry

/-- Theorem 5.2, bound on the number of shared roots. -/
theorem oddZeroBound : (pairs z w).card ≤ b := by sorry

variable [NeZero b] [NeZero t]

/-- Theorem 5.2, degree of a selected divisor. -/
theorem oddCountGcd (hp : p.Prime) (φ : ZMod p →+* K)
    (P : Polynomial (ZMod p)) (dv : P ∣ X^b-1) (Q : K → Prop) [DecidablePred Q]
    (test : ∀ x, P.eval₂ φ x = 0 ↔ x^b = 1 ∧ (1+x)^t = 1 ∧ Q x) :
    ((pairs z w).filter fun u => Q (z.val u.1)).card = P.natDegree := by sorry

/-- Theorem 5.2, degree formula for all shared roots. -/
theorem oddSharedRoots (hp : p.Prime) (φ : ZMod p →+* K) : (pairs z w).card = M hp b t := by sorry

/-- Theorem 5.2, degree formula for the rational roots. -/
theorem oddRationalRoots (hp : p.Prime) (φ : ZMod p →+* K) [DecidableEq K] :
    ((pairs z w).filter fun u => z.val u.1 = z.val u.1 ^ p).card = R hp b t := by sorry

end Counting

section Third
variable {b t : ℕ} [NeZero b] [NeZero t]

/-- Theorem 5.2, nonvanishing of the listed roots. -/
theorem oddRootNonzero {K : Type} [CommRing K] [Nontrivial K] (z : Roots K b) (i : Fin b) :
    z.val i ≠ 0 := by sorry

/-- Theorem 5.2, the only possible rational pair at three. -/
theorem ternaryPair {K : Type} [Field K] (three : (3:K) = 0)
    (z : Roots K b) (w : Roots K t) (u : Charts b t)
    (hu : u ∈ pairs z w) (fixed : z.val u.1 = z.val u.1 ^ 3) :
    z.val u.1 = 1 ∧ w.val u.2 = -1 ∧ Even t := by sorry

/-- Theorem 5.2, parity test at three. -/
theorem ternaryPairCount {K : Type} [Field K] [DecidableEq K] (three : (3:K) = 0)
    (z : Roots K b) (w : Roots K t) :
    ((pairs z w).filter fun u => z.val u.1 = z.val u.1 ^ 3).card =
      if Even t then 1 else 0 := by sorry

/-- Theorem 5.2, base depth one at the ternary pair. -/
theorem ternaryBaseDepth (S : Tower 3) (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
    (hb : Nat.Coprime b 3) (ht : Nat.Coprime t 3)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
    (u : Charts b t) (hu : u ∈ pairs (Z 1) (W 1))
    (fixed : (Z 1).val u.1 = (Z 1).val u.1 ^ 3)
    (c : Option ℕ) (hd : ∀ a : ℕ, (W (a+1)).val u.2 = 1+(Z (a+1)).val u.1 ↔
      a+1 ≤ c.getD (a+1)) : c = some 1 := by sorry

end Third

section Geometry
variable {p b t : ℕ}

/-- Theorem 5.2, change of coefficients for the time symbol. -/
theorem oddMapSymbol {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) :
    (mapSymbol φ).mapMatrix (A K) = A L := by sorry

/-- Theorem 5.2, determinant of the return symbol. -/
theorem oddSymbolDet (K : Type) [CommRing K] : (A K).det = OddReturn.symbol K := by sorry

/-- Theorem 5.2, independence at nonrational zeros. -/
theorem oddRegular {K : Type} [Field K] (hp : p.Prime) (hzero : (p:K) = 0)
    {x y : K} (hy : y ≠ 0) (hx : y = 1+x → x ≠ x^p) :
    independentAt p (OddReturn.symbol K) x y := by sorry

variable (S : Tower p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

include cz cw in
/-- Theorem 5.2, zero test for the base depth. -/
theorem oddDepthTest (hp : p.Prime) (u : Charts b t) (a : ℕ) :
    (W a).val u.2 = 1 + (Z a).val u.1 ↔ a ≤ (depth S Z W u).getD a := by sorry

/-- Theorem 5.2, determinant at a lifted pair. -/
theorem oddChartDet (u : Charts b t) (a : ℕ) :
    (atChart S Z W u a).det =
      Grid.normalize ((Z a).val u.1) ((W a).val u.2) (OddReturn.symbol (S.R a)) := by sorry

include cz cw in
/-- Theorem 5.2, reduction of the chart determinants. -/
theorem oddChartCompatibility (u : Charts b t) (a : ℕ) :
    (atChart S Z W u (a+1)).det.map (PowerSeries.map (S.π a)) =
      (atChart S Z W u a).det := by sorry

/-- Theorem 5.2, vanishing at the origin. -/
theorem oddChartOrigin (u : Charts b t) :
    PowerSeries.constantCoeff ((atChart S Z W u 1).det.eval 1) = 0 ↔
      u ∈ pairs (Z 1) (W 1) := by sorry

variable [NeZero t]

include cz cw in
/-- Theorem 5.2, local count away from rational zeros. -/
theorem oddNonrational (hp : p.Prime) (odd : p ≠ 2) (s r a : ℕ) (u : Charts b t)
    (limit : u ∈ pairs (Z 1) (W 1) → (Z 1).val u.1 ≠ (Z 1).val u.1 ^ p) :
    shiftBlockCount (p^s) (p^r) (atChart S Z W u (a+1)) =
      p^(S.f * (if u ∈ pairs (Z 1) (W 1) then
        truncMass (a+1) (localEntries p s r (depth S Z W u)) else 0)) := by sorry

end Geometry

section Assembly
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
include hp odd hb ht cz cw

/-- Theorem 5.2, all local counts. -/
theorem oddChartMass (s r a : ℕ) (u : Charts b t) :
    shiftBlockCount (p^s) (p^r) (atChart S Z W u (a+1)) =
    p^(S.f * (if u ∈ pairs (Z 1) (W 1) then localMass S Z W s r (a+1) u else 0)) := by sorry

/-- Theorem 5.2, fixed points from the sum over pairs. -/
theorem oddFixedPerPair (s r a : ℕ) :
    fixedCount (p^(a+1)) (b*p^s) (t*p^r) =
      p^(∑ u ∈ pairs (Z 1) (W 1), localMass S Z W s r (a+1) u) := by sorry

/-- Theorem 5.2, complete list on a given splitting tower. -/
theorem oddSplitProfile (s r : ℕ) :
    KernelProfile p 1 (b*p^s)
      (fun a => fixedCount (p^a) (b*p^s) (t*p^r))
      (OddReturn.entries p b t s r (M hp b t) (R hp b t) (base S Z W)) := by sorry

end Assembly

section Orbits
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
include hp hb ht cz cw

/-- Theorem 5.2, constancy of the local contribution under Frobenius. -/
theorem oddOrbitMassConstant (s r a : ℕ) {u v : ↥(pairs (Z 1) (W 1))}
    (h : adjacent S Z W u v) :
    localMass S Z W s r a u.val = localMass S Z W s r a v.val := by sorry

include odd in
/-- Theorem 5.2, sum over Frobenius orbits with multiplicity. -/
theorem oddFixedPerOrbit (s r a : ℕ) :
    fixedCount (p^(a+1)) (b*p^s) (t*p^r) = p^(orbitMass S Z W s r (a+1)) := by sorry

end Orbits

/-- Theorem 5.2, one quadratic contact step. -/
theorem oddStepMass (a u i p : ℕ) (xs : Exponents) :
    truncMass a (shiftEntries u (contactStep (1*p^i) (2*p^i) (1*p^(i+1)) xs)) =
      ((p-2)*p^i)*min a (1+u) + p^i*min a (2+u) + truncMass a (shiftEntries (u+2) xs) := by sorry

/-- Theorem 5.2, ordinary contact layers. -/
theorem oddContactMass (a u p k : ℕ) (c : Option ℕ) :
    truncMass a (shiftEntries u (contactIterations p 1 2 0 [c] k)) =
      (p-2) * weight p (u+2*k) a 1 k + weight p (u+2*k) a 2 k + term (u+2*k) a c := by sorry

/-- Theorem 5.2, correction propagated through later layers. -/
theorem ternaryMass (a u k : ℕ) :
    truncMass a (shiftEntries u (contactIterations 3 1 2 1 [some 1,none,none] k)) +
      min a (u+2*(k+1)) + min a (u+2*(k+1)+1) =
    truncMass a (shiftEntries u (contactIterations 3 1 2 0 [some 1] (k+1))) + 2*a := by sorry

/-- Theorem 5.2, rational contribution outside the ternary case. -/
theorem oddRationalMass (p s r a : ℕ) (c : Option ℕ) (h : ¬(p=3 ∧ 0<min s r)) :
    truncMass a (localRat p s r c) =
      (p-2) * weight p (s+r) a 1 (min s r) + weight p (s+r) a 2 (min s r) +
      term (s+r) a c := by sorry

/-- Theorem 5.2, the two infinite entries at three. -/
theorem ternaryReplacement (s r a : ℕ) (h : 0<min s r) :
    truncMass a (localRat 3 s r (some 1)) + min a (s+r) + min a (s+r+1) =
      (3-2) * weight 3 (s+r) a 1 (min s r) + weight 3 (s+r) a 2 (min s r) +
      term (s+r) a (some 1) + 2*a := by sorry

/-- Theorem 5.2, nonrational contribution. -/
theorem oddNonrationalMass (p s r a : ℕ) (c : Option ℕ) :
    truncMass a (localEntries p s r c) =
      (p-1) * weight p (s+r) a 1 (min s r) + term (s+r) a c := by sorry

/-- Theorem 5.2, truncated sum for a middle row. -/
theorem oddRowMass (p s r a h count : ℕ) :
    truncMass a (row p s r h count) = count * weight p (s+r) a h (min s r) := by sorry

/-- Theorem 5.2, sum for the four rows before correction. -/
theorem oddOrdinaryMass (p b s r a M R : ℕ) (C : Exponents) :
    truncMass a (ordinary p b s r M R C) =
      ((p-1)*M-R)*weight p (s+r) a 1 (min s r) + R*weight p (s+r) a 2 (min s r) +
      truncMass a (shiftEntries (s+r) C) := by sorry

/-- Theorem 5.2, multiplicity in a middle row. -/
theorem oddRowLength (p s r h count : ℕ) :
    (row p s r h count).length = count * ∑ i ∈ Finset.range (min s r), p^i := by sorry

/-- Theorem 5.2, geometric sum for the multiplicities. -/
theorem oddRowsSum {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (p-1) * (∑ i ∈ Finset.range k, p^i) + 1 = p^k := by sorry

/-- Theorem 5.2, return width before correction. -/
theorem oddTableLength {p b s r M R : ℕ} {C : Exponents} (hp : 2 ≤ p)
    (low : R ≤ M) (high : M ≤ b) (len : C.length = M) :
    (ordinary p b s r M R C).length = b*p^s := by sorry

/-- Theorem 5.2, width and truncated sum after correction. -/
theorem ternaryTable {p b t s r M R : ℕ} {C : Exponents}
    (has : p=3 → 0<min s r → Even t → 0<R ∧ some 1 ∈ C) :
    let xs := ordinary p b s r M R C
    let ys := OddReturn.entries p b t s r M R C
    ys.length = xs.length ∧ ∀ a, truncMass a ys +
      exceptionCount p t s r * (min a (s+r)+min a (s+r+1)) =
      truncMass a xs + exceptionCount p t s r * (2*a) := by sorry

section Gathering
variable {ι : Type*} (Z : Finset ι) (rat : ι → Prop) [DecidablePred rat] (c : ι → Option ℕ)

/-- Theorem 5.2, one base exponent per root. -/
theorem oddBaseCard : (baseList Z c).length = Z.card := by sorry

/-- Theorem 5.2, shifted sum over the base list. -/
theorem oddBaseMass (u a : ℕ) :
    truncMass a (shiftEntries u (baseList Z c)) = ∑ i ∈ Z, term u a (c i) := by sorry

/-- Theorem 5.2, aggregation without labels. -/
theorem oddGather {p b t : ℕ} (hp : 2 ≤ p) (s r a : ℕ)
    (third : p=3 → (Z.filter rat).card = if Even t then 1 else 0)
    (one : p=3 → ∀ i ∈ Z, rat i → c i = some 1) :
    (∑ i ∈ Z, mass p s r a (c i) (rat i)) =
      truncMass a (OddReturn.entries p b t s r Z.card (Z.filter rat).card (baseList Z c)) := by sorry

end Gathering
end Return

section Contact
open PowerSeries OddContact
section Series
variable {R : Type*} [CommRing R] {p a : ℕ}

/-- Theorem 5.2, affine equation in the normalized coordinates. -/
theorem oddNormalize (x y : R) :
    ((normalize x y).mapMatrix (timeSymbol (ducciP R))).det =
      Polynomial.C (PowerSeries.C y) * Polynomial.X -
        Polynomial.C (1+PowerSeries.C x * (1+X)) := by sorry

/-- Theorem 5.2, solution of the affine equation. -/
theorem oddBranchRoot (x y v : R) (inv : y*v = 1) :
    ((normalize x y).mapMatrix (timeSymbol (ducciP R))).det.IsRoot (branch x v) := by sorry

/-- Theorem 5.2, unit derivative of the equation. -/
theorem oddBranchSimple (x y : R) (hy : IsUnit y) :
    IsUnit (constantCoeff
      (((normalize x y).mapMatrix (timeSymbol (ducciP R))).det.derivative.eval 1)) := by sorry

/-- Theorem 5.2, constant term of the branch. -/
theorem oddBranchOrigin (x v : R) : constantCoeff (branch x v) = (1+x)*v := by sorry

/-- Theorem 5.2, removal of the matching power. -/
theorem oddContactFactor (U : PowerSeries R) (k : ℕ) :
    (1+X)^k * (1 + contact U k) = U := by sorry

/-- Theorem 5.2, difference after clearing the unit. -/
theorem oddContactDifference (U : PowerSeries R) (k : ℕ) :
    (1+X)^k * contact U k = U - (1+X)^k := by sorry

/-- Theorem 5.2, constant term after removing the power. -/
theorem oddContactOrigin (U : PowerSeries R) (k : ℕ) :
    constantCoeff (contact U k) = constantCoeff U - 1 := by sorry

/-- Theorem 5.2, reduction of the contact series. -/
theorem oddContactReduction {T : Type*} [CommRing T] (π : R →+* T) (U : PowerSeries R) (k : ℕ) :
    PowerSeries.map π (contact U k) = contact (PowerSeries.map π U) k := by sorry

/-- Theorem 5.2, linear coefficient of the matching power. -/
theorem oddLinearTerm (k : ℕ) :
    coeff 1 ((1+X : PowerSeries R)^k) = (k : R) := by sorry

/-- Theorem 5.2, twice the quadratic coefficient of the matching power. -/
theorem oddQuadraticTerm (k : ℕ) :
    2 * coeff 2 ((1+X : PowerSeries R)^k) = (k : R) * (k-1) := by sorry

/-- Theorem 5.2, exact order two at a rational tangent. -/
theorem oddQuadraticContact [IsDomain R] (x v : R) (k : ℕ)
    (h0 : (1+x)*v = 1) (h1 : (k:R) = x*v) (nz : x*v ≠ 0) (ne : x*v ≠ 1) :
    coeff 2 (contact (branch x v) k) ≠ 0 ∧
    ∀ i < 2, coeff i (contact (branch x v) k) = 0 := by sorry

/-- Theorem 5.2, divisibility of the first cycle relation. -/
theorem ternaryDivisor :
    contact (branch (1 : R) (-1)) 2 ∣ iterLift 3 X 1 := by sorry

/-- Theorem 5.2, uniqueness from all precision tests. -/
theorem oddDepthUnique {c d : Option ℕ} (h : ∀ a : ℕ, a+1 ≤ c.getD (a+1) ↔ a+1 ≤ d.getD (a+1)) :
    c = d := by sorry

/-- Theorem 5.2, exceptional first layer and subsequent layers. -/
theorem ternaryLayers {S : Tower 3} (hp : Nat.Prime 3)
    (h : ∀ a, PowerSeries (S.R a))
    (coh : ∀ a, PowerSeries.map (S.π a) (h (a+1)) = h a)
    (top : coeff 2 (h 1) ≠ 0) (small : ∀ i < 2, coeff i (h 1) = 0)
    (div : ∀ a, h a ∣ iterLift 3 X 1)
    (s j : ℕ) (le : s+1 ≤ j) :
    KernelProfile 3 S.f (3^(s+1))
      (fun i => blockCount (iterLift 3 X (s+1)) (((1+X)^2*(1+h i))^(3^j)-1))
      (shiftEntries (j-(s+1)) (contactIterations 3 1 2 1 [some 1,none,none] s)) := by sorry

/-- Theorem 5.2, one-root realization of the local symbol. -/
theorem oddWeightedChart (x y : R) (u : Charts 1 1) :
    chartMatrix (oneRoot R) (oneRoot R) (weighted x y) u =
      (normalize x y).mapMatrix (timeSymbol (ducciP R)) := by sorry

/-- Theorem 5.2, local count on the one-root grid. -/
theorem oddWeightedCount [Finite R] (hp : p.Prime) (nil : (p:R)^a = 0) (s r : ℕ) (x y : R) :
    globalCount (p^s) (p^r) (weighted x y) =
      shiftBlockCount (p^s) (p^r) ((normalize x y).mapMatrix (timeSymbol (ducciP R))) := by sorry

/-- Theorem 5.2, weighted action on the labelled array. -/
theorem oddWeightedAction {q l : ℕ} (x y : R) (u : Fin 1 → Array2 R q l)
    (i : Fin 1) (t : ZMod l) (j : ZMod q) :
    matrixAct (weighted x y) u i t j = y * u i (t+1) j - (u i t j + x * u i t (j+1)) := by sorry

/-- Theorem 5.2, interchange of spatial and time coordinates. -/
theorem oddWeightedSwap (q l : ℕ) (x y : R) :
    globalCount q l (weighted x y) = globalCount l q (weighted (-y) (-x)) := by sorry

/-- Theorem 5.2, interchange of local block counts. -/
theorem oddShiftSwap [Finite R] (hp : p.Prime) (nil : (p:R)^a = 0) (s r : ℕ) (x y : R) :
    shiftBlockCount (p^s) (p^r) ((normalize x y).mapMatrix (timeSymbol (ducciP R))) =
      shiftBlockCount (p^r) (p^s) ((normalize (-y) (-x)).mapMatrix (timeSymbol (ducciP R))) := by sorry

end Series

section Lifts
variable {p : ℕ} (S : Tower p) (hp : p.Prime)
include hp

/-- Theorem 5.2, unique compatible lifts of the ternary pair. -/
theorem ternaryLifts {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ t = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1) (three : p = 3) :
    ∀ a, x a = 1 ∧ y a = -1 := by sorry

/-- Theorem 5.2, nonzero matching slope different from one. -/
theorem oddAffineDigit
    (x y v : S.R 1) (nx : IsUnit x) (inv : y*v = 1)
    (fixed : x = x^p) (res : y = 1+x) :
    ∃ k : ℕ, (k:S.R 1) = x*v ∧ x*v ≠ 0 ∧ x*v ≠ 1 := by sorry

/-- Theorem 5.2, initial layer at the base depth. -/
theorem oddContactSeed (h : ∀ a, PowerSeries (S.R a))
    (coh : ∀ i, PowerSeries.map (S.π i) (h (i+1)) = h i)
    (c : Option ℕ) (hd : ∀ a : ℕ, constantCoeff (h (a+1)) = 0 ↔ a+1 ≤ c.getD (a+1)) :
    KernelProfile p S.f (p^0) (fun i => blockCount (iterLift p X 0) (h i)) [c] := by sorry

/-- Theorem 5.2, rational branch with ordered lengths. -/
theorem oddBranchProfile (odd : p ≠ 2) (x y v : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cv : ∀ a, S.π a (v (a+1)) = v a)
    (nx : IsUnit (x 1)) (inv : ∀ a, y a * v a = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (three : p = 3 → ∀ a, x a = 1 ∧ y a = -1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s j : ℕ) (le : s ≤ j) :
    KernelProfile p S.f (p^s)
      (fun i => blockCount (iterLift p X s) ((branch (x i) (v i))^(p^j)-1))
      (shiftEntries (j-s) (if p = 3 ∧ 0 < s then
        contactIterations p 1 2 1 [some 1,none,none] (s-1)
        else contactIterations p 1 2 0 [c] s)) := by sorry

/-- Theorem 5.2, rational local count in one orientation. -/
theorem oddOrderedContact (odd : p ≠ 2)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (nx : IsUnit (x 1)) (ny : ∀ i, IsUnit (y i))
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (three : p = 3 → ∀ a, x a = 1 ∧ y a = -1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s j a : ℕ) (le : s ≤ j) :
    shiftBlockCount (p^s) (p^j) ((normalize (x (a+1)) (y (a+1))).mapMatrix
      (timeSymbol (ducciP (S.R (a+1))))) =
    p^(S.f * truncMass (a+1)
      (shiftEntries (j-s) (if p = 3 ∧ 0 < s then
        contactIterations p 1 2 1 [some 1,none,none] (s-1)
        else contactIterations p 1 2 0 [c] s))) := by sorry

end Lifts

/-- Theorem 5.2, rational local count in either orientation. -/
theorem oddLocalContact {p : ℕ} (S : Tower p) (hp : p.Prime) (odd : p ≠ 2)
    {b t : ℕ} [NeZero b] [NeZero t] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ t = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s r a : ℕ) :
    shiftBlockCount (p^s) (p^r) ((normalize (x (a+1)) (y (a+1))).mapMatrix
      (timeSymbol (ducciP (S.R (a+1))))) =
    p^(S.f * truncMass (a+1)
      (shiftEntries (max s r-min s r) (if p = 3 ∧ 0 < min s r then
        contactIterations p 1 2 1 [some 1,none,none] (min s r-1)
        else contactIterations p 1 2 0 [c] (min s r)))) := by sorry

end Contact

end DucciClaims
