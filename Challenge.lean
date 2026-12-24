module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Local Smith exponents in explicit cyclic systems

The operator acts on labelled arrays by forward shifts. An exponent of
zero denotes a unit, and none denotes an infinite exponent. A profile
specifies the dimension and every prime-power kernel count.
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

section
open PowerSeries
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {p a d q w : ℕ} {π : R →+* S} {σ : S →+* T}

/-- A surjection from precision a+1 to a. The target may be the zero ring. -/
def DigitDrop (p a d : ℕ) (π : R →+* S) : Prop :=
  Function.Surjective π ∧ (∀ z, (p:R)*z = 0 ↔ π z = 0) ∧
  (p:R)^(a+1) = 0 ∧ Nat.card R = (p^(a+1))^d ∧ Nat.card S = (p^a)^d

theorem DigitDrop.nil (r : DigitDrop p a d π) : (p:S)^a = 0 := by
  rw [← map_natCast π,← map_pow,← r.2.1,← pow_succ']
  exact r.2.2.1
end

theorem primeDrop_surj (p a : ℕ) : Function.Surjective (primeDrop p a) :=
  ZMod.castHom_surjective _

theorem primeDrop_ann {p : ℕ} (hp : 0 < p) (a : ℕ) (x : ZMod (p^(a+1))) :
    (p:ZMod (p^(a+1)))*x = 0 ↔ primeDrop p a x = 0 := by
  have : NeZero p := ⟨hp.ne'⟩
  have key (i : ℕ) : (p:ZMod (p^(a+1)))*i = 0 ↔
      primeDrop p a (i:ZMod (p^(a+1))) = 0 := by
    rw [map_natCast,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
    rw [pow_succ']
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hp, Nat.mul_dvd_mul_left _⟩
  simpa only [ZMod.natCast_zmod_val] using key x.val
section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a}

def DigitCoordinates (p d : ℕ) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))) : Prop :=
  ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j)

theorem digit_card (hp : 0 < p) (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))) (a : ℕ) :
    Nat.card (R a) = (p^a)^d := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [Nat.card_congr (e a).toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]

theorem DigitCoordinates.drop {e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))}
    (co : DigitCoordinates p d π e) (hp : 0 < p) (a : ℕ) :
    DigitDrop p a d (π a) := by
  refine ⟨?_,?_,?_,digit_card hp e _,digit_card hp e _⟩
  · intro x
    choose y hy using fun j => primeDrop_surj p a (e a x j)
    refine ⟨(e (a+1)).symm y,?_⟩
    apply (e a).injective
    funext j
    rw [co a _ j,AddEquiv.apply_symm_apply,hy]
  · intro x
    rw [← (e (a+1)).injective.eq_iff (a := _*x),map_zero,
      ← (e a).injective.eq_iff (a := π a x),map_zero,funext_iff,funext_iff]
    apply forall_congr'
    intro j
    rw [← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul,co,Pi.zero_apply,Pi.zero_apply]
    exact primeDrop_ann hp _ _
  · have z : (↑(p^(a+1)) : ZMod (p^(a+1))) = 0 := ZMod.natCast_self _
    apply (e (a+1)).injective
    rw [← Nat.cast_pow,← mul_one (↑(p^(a+1)) : R (a+1)),← nsmul_eq_mul,map_nsmul,map_zero]
    funext j
    rw [Pi.smul_apply,nsmul_eq_mul,z,zero_mul]
    rfl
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
/-- Projection to precision a. -/
def projection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
/-- Reduce the entries of an integral matrix polynomial at each precision. -/
def levels {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Symbol2 (Integral p))) (a : ℕ) := (mapSymbol (projection p a)).mapMatrix A

section
variable {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Projection of the spatial polynomial alone. -/
def spatialLevels (P : Matrix I I (Polynomial (Integral p))) (a : ℕ) :=
  (Polynomial.mapRingHom (projection p a)).mapMatrix P
end

namespace Tower
variable {p : ℕ} (T : Tower p)
theorem residue_p_zero (hp : p.Prime) : (p:T.R 1) = 0 := by
  simpa only [pow_one] using (T.co.drop hp.pos 1).nil

def residueScalar (hp : p.Prime) : ZMod p →+* T.R 1 :=
  ZMod.castHom (ringChar.dvd (T.residue_p_zero hp)) _

/-- Independence over the prime field stated directly with two scalar coefficients. -/
def independent (hp : p.Prime) (u v : T.R 1) : Prop :=
  ∀ a b : ZMod p,
    T.residueScalar hp a * u + T.residueScalar hp b * v = 0 → a = 0 ∧ b = 0

def logarithmicTest (hp : p.Prime) (b t : ℕ) (G : Symbol2 (T.R 1)) : Prop :=
  ∀ x y : T.R 1, x^b = 1 → y^t = 1 → value G x y = 0 →
    T.independent hp (x * (G.eval (Polynomial.C y)).derivative.eval x)
      (y * value G.derivative x y)
end Tower
section
variable {R : Type*} [CommRing R]
def scalarIn {p a : ℕ} (nil : (p:R)^a = 0) : ZMod (p^a) →+* R :=
  ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow,nil] : ((p^a:ℕ):R) = 0)) R
end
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

section Profile
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f t : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I]

def baseChart {S : Type*} [CommRing S] {a : ℕ} (nil : (p:S)^a = 0)
    (z : Roots S b) (w : Roots S t) (A : Matrix I I (Symbol2 (ZMod (p^a))))
    (u : Charts b t) :=
  chartMatrix z w ((mapSymbol (scalarIn nil)).mapMatrix A) u
variable (co : DigitCoordinates p f π e) (hp : p.Prime)
  (z : ∀ a, Roots (R a) b) (w : ∀ a, Roots (R a) t)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))

def charts (a : ℕ) (u : Charts b t) :=
  baseChart (co.drop hp.pos a).nil (z a) (w a) (A a) u
end Profile

section Theorem
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f t : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I]
  (co : DigitCoordinates p f π e) (hp : p.Prime)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))

def detAt (a : ℕ) := mapSymbol (scalarIn (co.drop hp.pos a).nil) (A a).det
end Theorem
end
section
variable {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def timeSymbol (P : Matrix I I (Polynomial R)) : Matrix I I (Symbol2 R) :=
  Matrix.diagonal (fun _ => Polynomial.X) - Polynomial.C.mapMatrix P

/-- P evaluated on the forward spatial shift. -/
def spatialAct (P : Matrix I I (Polynomial R)) (x : I → ZMod n → R) : I → ZMod n → R :=
  fun i => ∑ j, (P i j).sum fun k c => fun a => c * x j (a+k)

/-- P(S_n)^d - I on the original labelled states. -/
def returnAct (d : ℕ) (P : Matrix I I (Polynomial R)) (x : I → ZMod n → R) :
    I → ZMod n → R :=
  (spatialAct P)^[d] x - x

def returnCount (n d : ℕ) (P : Matrix I I (Polynomial R)) :=
  Nat.card {x : I → ZMod n → R // returnAct d P x = 0}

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
end
def towerList (p k : ℕ) (e : Option ℕ) : List (Option ℕ) :=
  (List.range k).flatMap (fun j =>
    List.replicate ((p-1)*p^(k-(j+1))) (some (2*j+1))) ++ [e.map (fun v => v+2*k)]

def shiftEntries (n : ℕ) (xs : List (Option ℕ)) := xs.map (Option.map fun v => v+n)
def localEntries (p s r : ℕ) (z : Option ℕ) :=
  List.replicate (p^s - p^min s r) (some 0) ++
    shiftEntries (max s r-min s r) (towerList p (min s r) z)
def aboveLevel (a : ℕ) (es : List (Option ℕ)) : ℕ :=
  (es.map fun e => if a < e.getD (a+1) then 1 else 0).sum
abbrev LiftChoice (S : Type*) (m : ℕ) := Option (S × Fin (m+1))
namespace Grid
noncomputable section
section
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
theorem scalarIn_comp {p a : ℕ} (hp : 0 < p) (src : (p:R)^(a+1) = 0) (dst : (p:S)^a = 0)
    (f : R →+* S) :
    f.comp (scalarIn src) = (scalarIn dst).comp (primeDrop p a) := by
  have _ : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne'⟩
  ext1 x
  rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
end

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
theorem limit_ext {x y : T.Limit} (eq : ∀ a, T.proj a x = T.proj a y) : x = y :=
  Subtype.ext (funext eq)

end Tower
open Polynomial
namespace MonicExtension
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

def low (x : Fin n → R) : R[X] := ∑ i, Polynomial.C (x i) * X ^ i.val
end MonicExtension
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

noncomputable section
namespace LiftRealization
def scalarMap.{u_2} (p : ℕ) (L : Type u_2) [CommRing L] [CharP L p] : ZMod p →+* L :=
  ZMod.castHom (dvd_refl p) L
namespace Family
variable {m : ℕ} {S : Type u_1} {I : Type u_5} [Fintype I] {O : Type u_10}
open scoped Classical in
def table (w : I → ℕ) (allowed : O → S → Prop) (r : I → LiftChoice S m)
    (o : O) (n : ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i => ∃ s k, r i = some (s,k) ∧ allowed o s ∧ n ≤ k.val), w i
end Family
end LiftRealization
namespace CoefficientLaw
open LiftRealization
def allSigns.{u_1,u_3} {S : Type u_1} {O : Type u_3} (_ : O) (_ : S) : Prop := True
abbrev Signs := Bool × Bool
abbrev Triple := ZMod 5 × ZMod 5 × ZMod 5

def diagonal (B : Triple) := B.1 = B.2.2 ∧ B.2.1 = B.2.2

variable {A : Type u_4} [Field A] [CharP A 5]

def evalFive (B : Triple) (z : A) : A :=
  scalarMap 5 A B.1 + scalarMap 5 A B.2.1 * z + scalarMap 5 A B.2.2 * z^2
open scoped Classical in
def fiveRecord (B : Triple) : Unit → LiftChoice Unit 0 :=
  fun _ => if diagonal B then some ((),0) else none

def fiveTable (B : Triple) (o : Signs) :=
  Family.table (fun _ => 2) allSigns (fiveRecord B) o 0
end CoefficientLaw
end

namespace MatrixCases
noncomputable section
open Grid Function

def base (R : Type*) [CommRing R] : Symbol2 R :=
  (1 + Polynomial.C Polynomial.X) * (1 + Polynomial.X^2) +
    Polynomial.X * (Polynomial.C Polynomial.X)^2
section Count
variable {K : Type*} [Field K] (z w : Roots K 3)
def nontrivialRoots (z : Roots K 3) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter (fun i => z.val i ≠ 1)

end Count
/-- All orders, including s=0 or r=0. -/
def table (s r h : ℕ) : List (Option ℕ) :=
  List.replicate (2*(3*2^s)*(3*2^r) - 4*2^min s r) (some 0) ++
  middleRow 2 s r 4 (min s r) ++
  [some (s+r+h),some (s+r+h),none,none]

end
end MatrixCases

namespace FiveCases
noncomputable section
open Grid CoefficientLaw Polynomial Function
def basic (K : Type*) [CommRing K] : Symbol2 K := scalarTime (1 + Polynomial.X)
abbrev Ring5 := Integral 5

def poly (B : Ring5[X]) := 1 + X + Polynomial.C (5:Ring5)*B

def rule (B : Ring5[X]) : Matrix (Fin 1) (Fin 1) Ring5[X] :=
  Matrix.of fun _ _ => poly B

def array (B : Ring5[X]) := timeSymbol (rule B)

def table (w s r : ℕ) (c : Option ℕ) : List (Option ℕ) :=
  List.replicate (w-2*5^min s r) (some 0) ++ middleRow 5 s r 2 (min s r) ++
    List.replicate 2 (c.map (fun k => s+r+k))

def GridProfile (B : Ring5[X]) (s r : ℕ) (c : Option ℕ) : Prop :=
  KernelProfile 5 1 (3*5^s*(6*5^r))
    (fun a => globalCount (3*5^s) (6*5^r) (levels (array B) a))
    (table (3*5^s*(6*5^r)) s r c)

def ReturnProfile (B : Ring5[X]) (s r : ℕ) (c : Option ℕ) : Prop :=
  KernelProfile 5 1 (3*5^s)
    (fun a => returnCount (3*5^s) (6*5^r) (spatialLevels (rule B) a))
    (table (3*5^s) s r c)
def perturb (h : ℕ) : Ring5[X] := Polynomial.C (5^(h-1))
namespace Scalar
variable {R K : Type} [CommRing R] [CommRing K] {n : ℕ}

/-- Evaluation on the spatial shift, with unrestricted polynomial support. -/
def spatial (P : R[X]) : (ZMod n → R) →+ (ZMod n → R) where
  toFun x i := ∑ k ∈ P.support, P.coeff k * x (i+k)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]

def action (P : R[X]) (d : ℕ) : (ZMod n → R) →+ (ZMod n → R) where
  toFun x := (spatial P)^[d] x - x
  map_zero' := by
    have hz : (spatial P)^[d] (0 : ZMod n → R) = 0 := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ_apply',ih,map_zero]
    rw [hz,sub_self]
  map_add' x y := by
    have eq : (spatial P)^[d] (x+y) = (spatial P)^[d] x + (spatial P)^[d] y := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ_apply',ih,map_add,iterate_succ_apply',iterate_succ_apply']
    rw [eq,add_sub_add_comm]

end Scalar

def sample (t : Triple) : Ring5[X] :=
  MonicExtension.low (n:=3) ![(t.1.val:Ring5),(t.2.1.val:Ring5),(t.2.2.val:Ring5)]

/-- Compute H_sr(2) without referring to a chosen list, by differencing
the kernel lengths of the original return operators. -/
def H (B : Ring5[X]) (s r : ℕ) : ℕ :=
  let N a := returnCount (3*5^s) (6*5^r) (spatialLevels (rule B) a)
  Nat.log 5 (N (s+r+2)) - Nat.log 5 (N (s+r+1))

end
end FiveCases
end Ducci

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Function
section MatrixExamples
open Polynomial

def mxSymbol (R : Type*) [CommRing R] (h : ℕ) : Matrix (Fin 2) (Fin 2) (Symbol2 R) :=
  !![1 + (1+2^h)*Polynomial.C Polynomial.X - 2^h * Polynomial.X, Polynomial.X;
     (Polynomial.C Polynomial.X)^2, 1 + Polynomial.X^2]

def mxDetPoly (R : Type*) [CommRing R] (h : ℕ) : Symbol2 R :=
  (1 + (1+2^h)*Polynomial.C Polynomial.X - 2^h * Polynomial.X) *
    (1 + Polynomial.X^2) - Polynomial.X * (Polynomial.C Polynomial.X)^2
open Ducci.MatrixCases
theorem mxRationalPoint {K : Type*} [Field K] (h3 : (3:K) = 0) (x y : K) :
    (x^1 = 1 ∧ y^2 = 1 ∧ value (scalarTime (1 + Polynomial.X)) x y = 0) ↔
    x = 1 ∧ y = -1 := by sorry
theorem mxRationalSlope {K : Type*} [Field K] (h3 : (3:K) = 0) :
    value ((scalarTime (1 + Polynomial.X)).derivative) (1:K) (-1) = 1 ∧
    (1:K) * ((1 + Polynomial.X : Polynomial K).derivative.eval 1) /
      ((1 + Polynomial.X : Polynomial K).eval 1) = -1 ∧
    ¬ independentAt 3 (scalarTime (1 + Polynomial.X)) (1:K) (-1) := by sorry
theorem mxTernaryDepth (k : ℕ) :
    value (scalarTime (1 + Polynomial.X)) (1 : ZMod (3^k)) (-1) = 0 ↔ k ≤ 1 := by sorry
theorem mxTernaryContact {K : Type*} [Field K] (h3 : (3:K) = 0) :
    (-(1+(1+Polynomial.X)) - (1+Polynomial.X)^2 : Polynomial K) =
      -(Polynomial.X^2) := by sorry
theorem mxTernaryCritical {K : Type*} [Field K] (ξ : K) (hc : ξ^3 = 1) (hne : ξ ≠ 1) :
    -(1 + (1 + (ξ - 1))) / (1 + (ξ - 1))^2 = 1 := by sorry
theorem mxCyclicIdentity {R : Type*} [CommRing R] (x : R) (hx : x^3 = 1) :
    (1+x)^6 - 1 = 21*(1+x+x^2) := by sorry
theorem mxSixSteps {m : ℕ} (x : Word m 3) (i : ZMod 3) :
    step^[6] x i - x i = 21 * (x i + x (i+1) + x (i+1+1)) := by sorry
theorem mxTernaryFixed {a : ℕ} (x : Word (3^a) 3) :
    IsPeriodicPt step 6 x ↔ (3:ZMod (3^a)) * (x 0 + x 1 + x 2) = 0 := by sorry
theorem mxTernaryProfile :
    KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) [some 1,none,none] := by sorry
theorem mxTernaryCounterexample :
    ¬ KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) [some 1,some 1,some 3] := by sorry
theorem mxDetSymbol (R : Type*) [CommRing R] (h : ℕ) : (mxSymbol R h).det = mxDetPoly R h := by sorry
theorem mxMapDet {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (h : ℕ) :
    mapSymbol φ (mxDetPoly R h) = mxDetPoly S h := by sorry
theorem mxTowerDet (S : Tower 2) (h a : ℕ) :
    detAt S.co Nat.prime_two (levels (mxSymbol (Integral 2) h)) a = mxDetPoly (S.R a) h := by sorry
theorem mxReduction {R : Type*} [CommRing R] (h2 : (2:R) = 0) {h : ℕ} (hh : 0 < h) :
    mxDetPoly R h = base R := by sorry
theorem mxFixedReduction {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    levels (mxSymbol (Integral 2) h) 1 = levels (mxSymbol (Integral 2) k) 1 := by sorry
theorem mxEvalDet {R : Type*} [CommRing R] (h : ℕ) (x y : R) :
    value (mxDetPoly R h) x y =
      (1+(1+2^h)*x-2^h*y)*(1+y^2) - y*x^2 := by sorry
theorem mxAtCube {R : Type*} [CommRing R] (h : ℕ) {x y : R}
    (cx : x^2 + x + 1 = 0) (cy : y^2 + y + 1 = 0) :
    value (mxDetPoly R h) x y = -(2^h) * y * (x-y) := by sorry
theorem mxCubeEq {R : Type*} [CommRing R] {x : R} (hx : x^3 = 1)
    (ux : IsUnit (x-1)) : x^2 + x + 1 = 0 := by sorry
section Residue
variable {K : Type*} [Field K]
theorem mxCubeNe {x : K} (hx : x^3 = 1) : x ≠ 0 := by sorry
theorem mxCubeEqField {x : K} (hx : x^3 = 1) (ne : x ≠ 1) : x^2 + x + 1 = 0 := by sorry
theorem mxResidueZeros (h2 : (2:K) = 0) {x y : K} (hx : x^3=1) (hy : y^3=1) :
    value (base K) x y = 0 ↔ x ≠ 1 ∧ y ≠ 1 := by sorry
theorem mxPartials (h2 : (2:K) = 0) {x y : K} (cy : y^2 + y + 1 = 0) :
    x * ((base K).eval (Polynomial.C y)).derivative.eval x = x*y ∧
    y * value (base K).derivative x y = x^2*y := by sorry
theorem mxRegular (h2 : (2:K) = 0) {x y : K} (hx : x^3 = 1) (hy : y^3 = 1) :
    independentAt 2 (base K) x y := by sorry
end Residue
theorem mxSignedFactors {R : Type*} [CommRing R] {n h : ℕ} (nil : (2:R)^n = 0)
    (hh : 2 ≤ h) {x y : R} (ux : IsUnit x) (uy : IsUnit y)
    (cx : x^2+x+1=0) (cy : y^2+y+1=0) :
    (∃ a : R, IsUnit a ∧ value (mxDetPoly R h) x (-y) = 2*a) ∧
    (∃ b : R, IsUnit b ∧ value (mxDetPoly R h) (-x) y = 2*b) ∧
    (∃ c : R, IsUnit c ∧ value (mxDetPoly R h) (-x) (-y) = 2*c) := by sorry
theorem mxSignedChanges {R : Type*} [CommRing R] {n h : ℕ} (nil : (2:R)^n = 0)
    (hh : 2 ≤ h) {x y : R} (ux : IsUnit x) (uy : IsUnit y)
    (cx : x^2+x+1=0) (cy : y^2+y+1=0) :
    let D := value (mxDetPoly R h)
    (∃ a : R, IsUnit a ∧ D x (-y) - D x y = 2*a) ∧
    (∃ b : R, IsUnit b ∧ D (-x) y - D x y = 2*b) ∧
    (∃ c : R, IsUnit c ∧ D (-x) (-y) - D x y = 2*c) := by sorry
theorem mxExactPower (S : Tower 2) (n h : ℕ) :
    (2 : S.R (n+1))^h = 0 ↔ n+1 ≤ h := by sorry
theorem mxResolvedDepth (S : Tower 2) {h : ℕ} (hh : 2 ≤ h) (s r : ℕ)
    (x y : ∀ i, S.R i)
    (cx : ∀ i, S.π i (x (i+1)) = x i) (cy : ∀ i, S.π i (y (i+1)) = y i)
    (hx : ∀ i, x i ^ 3 = 1) (hy : ∀ i, y i ^ 3 = 1)
    (nx : x 1 ≠ 1) (ny : y 1 ≠ 1) (d : Option ℕ)
    (test : ∀ a : ℕ, signedValueZero 2 s r (mxDetPoly (S.R (a+1)) h)
      (x (a+1)) (y (a+1)) ↔ a+1 ≤ d.getD (a+1)) :
    (d = none ↔ x 1 = y 1) ∧ (d = none ∨ d = some h) := by sorry
section Count
variable {K : Type*} [Field K] (z w : Roots K 3)
theorem mxInjectiveRoots : Injective z.val := by sorry
theorem mxMemNontrivialRoots (i : Fin 3) : i ∈ nontrivialRoots z ↔ z.val i ≠ 1 := by sorry
theorem mxNontrivialCard : (nontrivialRoots z).card = 2 := by sorry
theorem mxGridDescription (h2 : (2:K) = 0) :
    zeroGrid (base K) z w = (nontrivialRoots z) ×ˢ (nontrivialRoots w) := by sorry
theorem mxGridCard (h2 : (2:K) = 0) : (zeroGrid (base K) z w).card = 4 := by sorry
theorem mxDiagonalCard (h2 : (2:K) = 0) (depth : Charts 3 3 → Option ℕ)
    (hd : ∀ u ∈ zeroGrid (base K) z w, depth u = none ↔ z.val u.1 = w.val u.2) :
    ((zeroGrid (base K) z w).filter (fun u => depth u = none)).card = 2 := by sorry
end Count
theorem mxTableMass (s r h a : ℕ) (Z : Finset (Charts 3 3)) (d : Charts 3 3 → Option ℕ)
    (hz : Z.card = 4) (hn : (Z.filter fun u => d u = none).card = 2)
    (hd : ∀ u ∈ Z, d u = none ∨ d u = some h) :
    truncMass a (entries 2 s r 2 Z d) = truncMass a (table s r h) := by sorry
theorem mxTableLength (s r h : ℕ) (Z : Finset (Charts 3 3)) (d : Charts 3 3 → Option ℕ)
    (hz : Z.card = 4) :
    (table s r h).length = (entries 2 s r 2 Z d).length := by sorry
theorem mxBinaryProfile (s r h : ℕ) (hh : 2 ≤ h) :
    KernelProfile 2 1 (2*(3*2^s)*(3*2^r))
      (fun a => globalCount (3*2^s) (3*2^r) (levels (mxSymbol (Integral 2) h) a))
      (table s r h) := by sorry
theorem mxBinarySmith (s r h : ℕ) (hh : 2 ≤ h) :
    ∃ u v : (Fin 2 → Array2 (Integral 2) (3*2^s) (3*2^r)) ≃ₗ[Integral 2]
        (Fin (table s r h).length → Integral 2),
      ∀ x i, v (matrixAct (mxSymbol (Integral 2) h) x) i =
        limitEntry (Integral 2) 2 ((table s r h).get i) * u x i := by sorry
theorem mxOrder72 (h : ℕ) (hh : 2 ≤ h) :
    KernelProfile 2 1 72
      (fun a => globalCount 6 6 (levels (mxSymbol (Integral 2) h) a))
      (List.replicate 64 (some 0) ++ List.replicate 4 (some 1) ++
        [some (h+2),some (h+2),none,none]) := by sorry
theorem mxUnbounded (bound : ℕ) :
    ∃ h : ℕ, 2 ≤ h ∧ bound < h+2 ∧
      levels (mxSymbol (Integral 2) h) 1 = levels (mxSymbol (Integral 2) 2) 1 ∧
      KernelProfile 2 1 72
        (fun a => globalCount 6 6 (levels (mxSymbol (Integral 2) h) a))
        (List.replicate 64 (some 0) ++ List.replicate 4 (some 1) ++
          [some (h+2),some (h+2),none,none]) := by sorry
theorem mxTernaryPrediction :
    localEntries 3 1 1 (some 1) = [some 1,some 1,some 3] ∧
    ¬ KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) (localEntries 3 1 1 (some 1)) := by sorry
theorem mxTernaryGrid :
    KernelProfile 3 1 18
      (fun a => globalCount 3 6 (timeSymbol (ducciP (ZMod (3^a)))))
      (List.replicate 15 (some 0) ++ [some 1,none,none]) := by sorry
theorem mxTernaryReturn :
    KernelProfile 3 1 3 (fun a => returnCount 3 6 (ducciP (ZMod (3^a))))
      [some 1,none,none] := by sorry
theorem mxTernarySmith :
    LinearDiagonal.Presentation 3 [some 1,none,none]
      (fun a (x : Word (3^a) 3) => step^[6] x - x) := by sorry
end MatrixExamples
section FiveExamples
open Ducci.FiveCases Ducci.CoefficientLaw Polynomial

/-- Scalar maps and the Ducci operator on compatible systems of residues. -/
def fvCoordinate (P : Σ p, Tower p) (hp : P.1.Prime) (a : ℕ) : Integral P.1 →+* P.2.R a :=
  (scalarIn (P.2.co.drop hp.pos a).nil).comp (projection P.1 a)

def fvIncl (P : Σ p, Tower p) (hp : P.1.Prime) : Integral P.1 →+* P.2.Limit where
  toFun z := ⟨fun a => fvCoordinate P hp a z, by
    intro a
    have eq := scalarIn_comp hp.pos (P.2.co.drop hp.pos (a+1)).nil
      (P.2.co.drop hp.pos a).nil (P.2.π a)
    have e := DFunLike.congr_fun eq (projection P.1 (a+1) z)
    rw [RingHom.comp_apply, RingHom.comp_apply, show primeDrop P.1 a (projection P.1 (a+1) z)
      = projection P.1 a z from z.2 a] at e
    exact e⟩
  map_zero' := by apply Subtype.ext; funext a; simp
  map_one' := by apply Subtype.ext; funext a; simp
  map_add' x y := by apply Subtype.ext; funext a; simp
  map_mul' x y := by apply Subtype.ext; funext a; simp

def fvStep (p : {q : ℕ // q.Prime}) {n : ℕ} (x : ZMod n → Integral p.val) :
    ZMod n → Integral p.val := fun i => x i + x (i+1)

def fvRed (p : {q : ℕ // q.Prime}) : Integral p.val →+* ZMod p.val :=
  (ZMod.castHom (show p.val ∣ p.val^1 by simp) (ZMod p.val)).comp (projection p.val 1)

def fvResidual (p : {q : ℕ // q.Prime}) (S : Tower p.val) (x : S.Limit)
    (B : (Integral p.val)[X]) :=
  (p.val : S.Limit) * B.eval₂ (fvIncl ⟨p.val,S⟩ p.property) x

/-- A depth measured in the integral splitting tower, independently of both shift orders. -/
def fvReads (p : {q : ℕ // q.Prime}) (B : (Integral p.val)[X]) (c : Option ℕ) : Prop :=
  ∃ (S : Tower p.val) (x : S.Limit), x^3 = 1 ∧ S.red x ≠ 1 ∧
    ∀ a, (p.val:S.Limit)^a ∣ fvResidual p S x B ↔ a ≤ c.getD a

def fvDigits (p : {q : ℕ // q.Prime}) (B : (Integral p.val)[X]) :
    ZMod p.val × ZMod p.val × ZMod p.val :=
  (fvRed p (B.coeff 0),fvRed p (B.coeff 1),fvRed p (B.coeff 2))

theorem fvExcludesOne {K : Type*} [Field K] [CharP K 5] :
    (1+(1:K))^6 ≠ 1 := by sorry
theorem fvSixthOrder {K : Type*} [Field K] [CharP K 5] {x : K} (hx : x^3 = 1)
    (nx : x ≠ 1) : orderOf (1+x) = 6 := by sorry
section Residue
variable {K : Type*} [Field K] [CharP K 5] (z : Roots K 3) (w : Roots K 6)
theorem fvGoodPoint {y x : K} (hy : y^6=1) (e : value (basic K) x y = 0) :
    x ≠ 1 ∧ y = 1+x := by sorry
theorem fvPointCount : (zeroGrid (basic K) z w).card = 2 := by sorry
theorem fvRegularAt (i : Fin 3) (j : Fin 6) :
    independentAt 5 (basic K) (z.val i) (w.val j) := by sorry
theorem fvOneOrbit {u v : Charts 3 6} (hu : u ∈ zeroGrid (basic K) z w)
    (hv : v ∈ zeroGrid (basic K) z w) :
    v = u ∨ (z.val u.1)^5 = z.val v.1 ∧ (w.val u.2)^5 = w.val v.2 := by sorry
end Residue
theorem fvProjectedDet (S : Tower 5) (B : Ring5[X]) (a : ℕ) :
    detAt S.co Nat.prime_five (levels (array B)) a =
      scalarTime ((poly B).map ((S.proj a).comp (fvIncl ⟨5,S⟩ Nat.prime_five))) := by sorry
theorem fvResidueDet (S : Tower 5) (B : Ring5[X]) :
    detAt S.co Nat.prime_five (levels (array B)) 1 = basic (S.R 1) := by sorry
theorem fvRegular (S : Tower 5) (B : Ring5[X]) (z : Roots (S.R 1) 3) (w : Roots (S.R 1) 6) :
    S.logarithmicTest Nat.prime_five 3 6 (detAt S.co Nat.prime_five (levels (array B)) 1) := by sorry
theorem fvLiftedPair (S : Tower 5) (x y : S.Limit) (hx : x^3=1) (hy : y^6=1)
    (nx : S.red x ≠ 1) (e : S.red y = 1+S.red x) : y = 1+x := by sorry
theorem fvLiftedTest (S : Tower 5) (B : Ring5[X]) (x : S.Limit) (s r a : ℕ) :
    signedValueZero 5 s r (detAt S.co Nat.prime_five (levels (array B)) a)
      (S.proj a x) (S.proj a (1+x)) ↔ (5:S.Limit)^a ∣ fvResidual ⟨5,Nat.prime_five⟩ S x B := by sorry
theorem fvTableEq (s r : ℕ) (U : Finset (Charts 3 6)) (d : Charts 3 6 → Option ℕ)
    (c : Option ℕ) (card : U.card = 2) (e : ∀ u ∈ U, d u = c) :
    entries 5 s r 1 U d = table (3*5^s*(6*5^r)) s r c := by sorry
theorem fvGridData (B : Ring5[X]) : ∃ c, fvReads ⟨5,Nat.prime_five⟩ B c ∧ ∀ s r, GridProfile B s r c := by sorry
theorem fvTableWidth (s r : ℕ) (c : Option ℕ) :
    (table (3*5^s) s r c).length = 3*5^s := by sorry
theorem fvReturnOfGrid {B : Ring5[X]} {s r : ℕ} {c : Option ℕ}
    (grid : GridProfile B s r c) : ReturnProfile B s r c := by sorry
theorem fvGridSmith {B : Ring5[X]} {s r : ℕ} {c : Option ℕ} (grid : GridProfile B s r c) :
    let xs := table (3*5^s*(6*5^r)) s r c
    ∃ u v : (Fin 1 → Array2 Ring5 (3*5^s) (6*5^r)) ≃ₗ[Ring5] (Fin xs.length → Ring5),
      ∀ x i, v (matrixAct (array B) x) i = limitEntry Ring5 5 (xs.get i) * u x i := by sorry
theorem fvLiteralRule (h : ℕ) (hh : 1 ≤ h) : poly (perturb h) = 1+X+5^h := by sorry
theorem fvDepthZero {c : Option ℕ} (hd : fvReads ⟨5,Nat.prime_five⟩ 0 c) : c = none := by sorry
theorem fvDepthFinite {c : Option ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hd : fvReads ⟨5,Nat.prime_five⟩ (perturb h) c) : c = some h := by sorry
theorem fvBothOrders (s r h : ℕ) (hh : 1 ≤ h) :
    GridProfile 0 s r none ∧ ReturnProfile 0 s r none ∧
    GridProfile (perturb h) s r (some h) ∧ ReturnProfile (perturb h) s r (some h) := by sorry
theorem fvFiveFixed (s r : ℕ) :
    KernelProfile 5 1 (3*5^s) (fun a => fixedCount (5^a) (3*5^s) (6*5^r))
      (table (3*5^s) s r none) := by sorry
theorem fvIntegralDucci (s r : ℕ) :
    let xs := table (3*5^s) s r none
    ∃ u v : (ZMod (3*5^s) → Ring5) ≃ₗ[Ring5] (Fin xs.length → Ring5),
      ∀ x i, v ((fvStep ⟨5,Nat.prime_five⟩)^[6*5^r] x - x) i =
        limitEntry Ring5 5 (xs.get i) * u x i := by sorry
theorem fvOrder450 :
    KernelProfile 5 1 450 (fun a => globalCount 15 30 (levels (array 0) a))
      (List.replicate 440 (some 0) ++ List.replicate 8 (some 1) ++ [none,none]) ∧
    KernelProfile 5 1 15 (fun a => fixedCount (5^a) 15 30)
      (List.replicate 5 (some 0) ++ List.replicate 8 (some 1) ++ [none,none]) := by sorry
theorem fvFiniteOrder450 (h : ℕ) (hh : 1 ≤ h) :
    KernelProfile 5 1 450 (fun a => globalCount 15 30 (levels (array (perturb h)) a))
      (List.replicate 440 (some 0) ++ List.replicate 8 (some 1) ++ [some (2+h),some (2+h)]) ∧
    KernelProfile 5 1 15 (fun a => returnCount 15 30 (spatialLevels (rule (perturb h)) a))
      (List.replicate 5 (some 0) ++ List.replicate 8 (some 1) ++ [some (2+h),some (2+h)]) := by sorry
section ScalarExamples
open Ducci.FiveCases.Scalar
variable {R K : Type} [CommRing R] [CommRing K] {n : ℕ}
theorem fvReduction (φ : R →+* K) (P : R[X]) (d : ℕ) (x : ZMod n → R) (j : ZMod n) :
    φ (action P d x j) = action (P.map φ) d (fun i => φ (x i)) j := by sorry
theorem fvScalarCount (Q : Matrix (Fin 1) (Fin 1) R[X]) (n d : ℕ) :
    returnCount n d Q =
      Nat.card {x : ZMod n → R // action (Q default default) d x = 0} := by sorry
theorem fvIntegralOfProfile {p n d : ℕ} [NeZero n] (hp : p.Prime)
    (Q : Matrix (Fin 1) (Fin 1) (Integral p)[X]) {xs : List (Option ℕ)}
    (prof : KernelProfile p 1 n (fun a => returnCount n d (spatialLevels Q a)) xs) :
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (action (Q default default) d x) i =
        limitEntry (Integral p) p (xs.get i) * u x i := by sorry
end ScalarExamples
theorem fvIntegralPerturbed (s r h : ℕ) (hh : 1 ≤ h) :
    let xs := table (3*5^s) s r (some h)
    ∃ u v : (ZMod (3*5^s) → Ring5) ≃ₗ[Ring5] (Fin xs.length → Ring5),
      ∀ x i, v (Scalar.action (1+X+5^h) (6*5^r) x) i =
        limitEntry Ring5 5 (xs.get i) * u x i := by sorry
theorem fvSampleSpec (t : Triple) : (sample t).degree < 3 ∧ fvDigits ⟨5,Nat.prime_five⟩ (sample t) = t := by sorry
theorem fvResidueEvaluation (S : Tower 5) [CharP (S.R 1) 5] (x : S.Limit)
    (B : Ring5[X]) (hB : B.degree < 3) :
    let _ := S.field.toField
    S.red (B.eval₂ (fvIncl ⟨5,S⟩ Nat.prime_five) x) = evalFive (fvDigits ⟨5,Nat.prime_five⟩ B) (S.red x) := by sorry
theorem fvDepthTwo {B : Ring5[X]} (hB : B.degree < 3) {c : Option ℕ} (hc : fvReads ⟨5,Nat.prime_five⟩ B c) :
    2 ≤ c.getD 2 ↔ diagonal (fvDigits ⟨5,Nat.prime_five⟩ B) := by sorry
theorem fvMiddleCapped (s r k : ℕ) :
    aboveLevel (s+r+1) (middleRow 5 s r 2 k) = 0 := by sorry
theorem fvTableCapped (w s r : ℕ) (c : Option ℕ) :
    aboveLevel (s+r+1) (table w s r c) = if 2 ≤ c.getD 2 then 2 else 0 := by sorry
theorem fvHEq {B : Ring5[X]} {s r : ℕ} {c : Option ℕ} (g : ReturnProfile B s r c) :
    H B s r = aboveLevel (s+r+1) (table (3*5^s) s r c) := by sorry
open scoped Classical in
theorem fvHDigits (B : Ring5[X]) (hB : B.degree < 3) (s r : ℕ) :
    H B s r = if diagonal (fvDigits ⟨5,Nat.prime_five⟩ B) then 2 else 0 := by sorry
theorem fvSampleObservation (B : Triple) (s r : ℕ) (o : Signs) :
    H (sample B) s r = fiveTable B o := by sorry
theorem fvHistogram :
    Nat.card {t // ∀ s r, H (sample t) s r = 2} = 5 ∧
    Nat.card {t // ∀ s r, H (sample t) s r = 0} = 120 ∧
    Nat.card {t // H (sample t) 0 0 = 2 ∧ H (sample t) 1 0 = 0 ∧
      H (sample t) 0 1 = 0 ∧ H (sample t) 1 1 = 0} = 0 ∧
    (Nat.card {t // H (sample t) 0 0 = 2} : ℚ) / Nat.card Triple = 1/25 := by sorry
section SixExamples
theorem sxCubeSites {K : Type*} [Field K] (h2 : (2:K)=0) (z : Roots K 3) :
    (zeroGrid (BinaryReturn.symbol K) z z).card = 2 := by sorry
theorem sxSixProfile :
    KernelProfile 2 1 36 (fun a => globalCount 6 6 (BinaryReturn.matrix (ZMod (2^a))))
      (List.replicate 32 (some 0) ++ [some 1,some 1,none,none]) := by sorry
theorem sxSixSmith :
    let xs := List.replicate 32 (some 0) ++ [some 1,some 1,none,none]
    ∃ u v : (Fin 1 → Array2 (Integral 2) 6 6) ≃ₗ[Integral 2] (Fin xs.length → Integral 2),
      ∀ x i, v (matrixAct (BinaryReturn.matrix (Integral 2)) x) i =
        limitEntry (Integral 2) 2 (xs.get i) * u x i := by sorry
variable {K : Type*} [Field K] {b : ℕ}
theorem sxTransformShift [NeZero b] (z : Roots K b) :
    ∃ L : (ZMod b → K) ≃ₗ[K] (Fin b → K),
      (∀ x j, L x j = ∑ i : ZMod b, z.val j ^ i.val * x (-i)) ∧
      ∀ x j, L (fun i => x (i+1)) j = z.val j * L x j := by sorry
theorem sxSpatial (x : Fin 1 → ZMod b → K) :
    spatialAct (ducciP K) x 0 = x 0 + (fun i => x 0 (i+1)) := by sorry
theorem sxEigenvalues [NeZero b] (z : Roots K b) :
    ∃ F : Array2 K b b ≃ₗ[K] (Charts b b → K),
      (∀ x i j, F x (i,j) = ∑ t : ZMod b, z.val j ^ t.val *
          ∑ a : ZMod b, z.val i ^ a.val * x (-t) (-a)) ∧
      ∀ (x : Fin 1 → Array2 K b b) (i j : Fin b),
        F (matrixAct (BinaryReturn.matrix K) x 0) (i,j) =
          (z.val j - 1 - z.val i) * F (x 0) (i,j) := by sorry
end SixExamples
end FiveExamples
end
end DucciClaims
