module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Uniform large finite Smith exponents for modular Ducci returns

For every prime p at least five, one sequence of squarefree polynomials
counts the finite exponents of D^d-I at least v_p(nd)+j for every j at
least two. Words have length n and D adds each site to its successor.
An infinite exponent is encoded by none and contributes zero to the
large finite count. The integral coefficient ring is the inverse limit
of the rings of residues modulo powers of p.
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
namespace Grid
noncomputable section
/-- A complete set of b-th roots of unity separated by unit differences. -/
structure Roots (R : Type*) [CommRing R] (b : ℕ) where
  val : Fin b → R
  pow_eq_one : ∀ i, val i ^ b = 1
  separated : ∀ i j, i ≠ j → IsUnit (val i - val j)
/-- Inner polynomial in space, outer polynomial in time. -/
abbrev Symbol2.{u_2} (R : Type u_2) [CommRing R] := Polynomial (Polynomial R)
/-- Pairs of indices of the two root systems. -/
abbrev Charts (b t : ℕ) := Fin b × Fin t
variable {R : Type*} [CommRing R] {b t : ℕ}
/-- Evaluate at the spatial root ζ and time root η. -/
def value (P : Symbol2 R) (ζ η : R) := (P.eval (Polynomial.C η)).eval ζ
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
variable {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The one by one symbol Y-P(X). -/
def scalarTime (P : Polynomial R) : Symbol2 R := Polynomial.X - Polynomial.C P
end
/-- A zero entry is encoded by `none`, including over the inverse limit. -/
def limitEntry.{u_3} (R : Type u_3) [CommRing R] (p : ℕ) (e : Option ℕ) : R :=
  match e with
  | none => 0
  | some k => p^k
end
end Grid
noncomputable section

end
def shiftEntries (n : ℕ) (xs : List (Option ℕ)) := xs.map (Option.map fun v => v+n)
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
namespace OddReturn
noncomputable section
open Grid Polynomial

abbrev Exponents := List (Option ℕ)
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
variable (S : Tower p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def depth (u : Charts b t) :=
  scalarDepth (fun a => (W a).val u.2 - (1 + (Z a).val u.1))

end Geometry
section Assembly
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
def base := baseList (pairs (Z 1) (W 1)) (depth S Z W)
end Assembly
end
end OddReturn

namespace Grid
noncomputable section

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

section
variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
def scalarIn {p a : ℕ} (nil : (p:R)^a = 0) : ZMod (p^a) →+* R :=
  ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow,nil] : ((p^a:ℕ):R) = 0)) R

theorem scalarIn_comp {p a : ℕ} (hp : 0 < p) (src : (p:R)^(a+1) = 0) (dst : (p:S)^a = 0)
    (f : R →+* S) :
    f.comp (scalarIn src) = (scalarIn dst).comp (primeDrop p a) := by
  have _ : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne'⟩
  ext1 x
  rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]
end
end
end Grid

open Polynomial

namespace Uniform

noncomputable section
section Orders
variable {K : Type*} [Field K] [DecidableEq K] (S : Finset K)

def hits (n d : ℕ) : ℕ :=
  (S.filter fun x => x ^ n = 1 ∧ (1+x) ^ d = 1).card

def spaceOrder := S.lcm orderOf

def timeOrder := S.lcm fun x => orderOf (1+x)
end Orders
section Gcd
variable {K F : Type*} [Field K] [Field F] (S : Finset K)

def simplePoly := ∏ x ∈ S, (X - Polynomial.C x)
variable [DecidableEq F] [DecidableEq K]

def jointGcd (B : F[X]) (n d : ℕ) :=
  EuclideanDomain.gcd (EuclideanDomain.gcd B (X^n - 1)) ((1+X)^d - 1)
end Gcd
section Correction
variable {p : ℕ}

def correction (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, Polynomial.C ((p.choose i / p : ℕ) : ℤ) * X ^ i

def E (K : Type*) [CommRing K] (p : ℕ) : K[X] :=
  (correction p).map (Int.castRingHom K)
end Correction
section Repeated
variable {p : ℕ} {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
def validPoints (F : Type*) [Field F] [Fintype F] [DecidableEq F] :=
  ((Finset.univ : Finset F).erase 0).erase (-1)

def rho (F : Type*) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) :=
  ((validPoints F).filter fun x => (E F p).eval x = 0).card
end Repeated
structure Unramified (p : ℕ) (K O : Type*) [Field K] [CommRing O] where
  red : O →+* K
  lift : K → O
  section_eq : ∀ x, red (lift x) = x
  kernel : ∀ u, red u = 0 ↔ (p : O) ∣ u
  separated : ∀ u, (∀ j : ℕ, (p : O)^j ∣ u) → u = 0
  σ : O ≃+* O
  frob : ∀ x, σ (lift x) = (lift x)^p

namespace Unramified
variable {K O : Type*} [Field K] [CommRing O] {p : ℕ} (A : Unramified p K O)
def delta (x : K) : O := 1 + A.lift x - A.lift (1+x)
end Unramified
namespace Unramified
open scoped Classical

variable {K O : Type*} [Field K] [Fintype K] [DecidableEq K] [CommRing O]
  {p : ℕ} (A : Unramified p K O)

def level (j : ℕ) : Finset K :=
  (validPoints K).filter fun x => A.delta x ≠ 0 ∧ (p:O)^j ∣ A.delta x
end Unramified
def lowerRows (p n s r M R : ℕ) : Multiset ℕ :=
  Multiset.replicate (n-M*p^(min s r)) 0 +
  (Finset.range (min s r)).val.bind fun i =>
    Multiset.replicate (((p-1)*M-R)*p^i) (s+r+1-2*(i+1)) +
    Multiset.replicate (R*p^i) (s+r+2-2*(i+1))
namespace Unramified
open scoped Classical
variable {K O : Type*} [Field K] [Fintype K] [DecidableEq K] [CommRing O]
  {p : ℕ} (A : Unramified p K O)

def depth (x : K) : ℕ :=
  if h : ∃ i : ℕ, ¬ (p:O)^(i+1) ∣ A.delta x then Nat.find h else 0
def basePoints (K : Type*) [Field K] [Fintype K] [DecidableEq K] (p n d : ℕ) :=
  (validPoints K).filter fun x =>
    x^(n / p^(n.factorization p)) = 1 ∧ (1+x)^(d / p^(d.factorization p)) = 1

def finiteTable (n d : ℕ) : Multiset ℕ :=
  let s := n.factorization p
  let r := d.factorization p
  let S := basePoints K p n d
  let R := (S.filter fun x => x^(p-1) = 1).card
  lowerRows p n s r S.card R +
    ((S.filter fun x => A.delta x ≠ 0).val.map fun x => s+r+A.depth x)

def U (j n d : ℕ) :=
  ((A.finiteTable n d).filter (fun k => (n*d).factorization p + j ≤ k)).card
end Unramified
namespace Unramified
variable {K K' O O' : Type*} [Field K] [Field K'] [CommRing O] [CommRing O']
  {p : ℕ} (A : Unramified p K O) (D : Unramified p K' O')

structure Extension (ι : K →+* K') (f : O →+* O') : Prop where
  residual : ∀ a, D.red (f a) = ι (A.red a)
  intertwine : ∀ a, D.σ (f a) = f (A.σ a)

end Unramified
namespace Unramified
variable {K O : Type*} [Field K] [CommRing O] {p : ℕ} (A : Unramified p K O)
def numerator (O : Type*) [CommRing O] (p i : ℕ) (H : O[X]) :=
  ((E O p).comp (X^(p^i))) %ₘ H
end Unramified
end
end Uniform

namespace UniformReturn
noncomputable section
open Grid Uniform Polynomial

variable {p : ℕ}

local instance residueField (T : Tower p) : Field (T.R 1) := T.field.toField

section Lift
variable (T : Tower p)

abbrev finiteResidue (hp : p.Prime) : Fintype (T.R 1) := by
  let _ : NeZero (p^1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact Fintype.ofEquiv _ (T.e 1).toEquiv.symm
end Lift
structure SectionLift (T : Tower p) where
  val : T.R 1 → T.Limit
  section_eq : ∀ x, T.red (val x) = x
  zero : val 0 = 0
  torsion : ∀ x, x ≠ 0 → val x ^ (p^T.f - 1) = 1
open OddReturn

def finiteAbove (k : ℕ) (xs : Exponents) : ℕ :=
  ((xs : Multiset (Option ℕ)).filter fun x => k ≤ x.getD 0).card
def Profile (p n d : ℕ) (xs : Exponents) :=
  KernelProfile p 1 n (fun a => fixedCount (p^a) n d) xs

end
end UniformReturn
end Ducci

namespace DucciClaims
noncomputable section

open Ducci Ducci.Grid Ducci.Uniform Ducci.UniformReturn Polynomial
attribute [local instance] Ducci.UniformReturn.residueField

variable {p : ℕ}

open Ducci.OddReturn

def urStep {p n : ℕ} (x : ZMod n → Integral p) : ZMod n → Integral p :=
  fun i => x i + x (i+1)

def urProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

def urReductionMap (p : ℕ) : Integral p →+* ZMod p :=
  (ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)).comp (urProjection p 1)

def urActual (p n d : ℕ) (xs : Exponents) : Prop :=
  Profile p n d xs ∧
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (urStep^[d] x - x) i =
        limitEntry (Integral p) p (xs.get i) * u x i

open scoped Classical in
def urSmithList (p n d : ℕ) : Exponents :=
  if h : ∃ xs, urActual p n d xs then h.choose else []
def urStatistic (p j n d : ℕ) := finiteAbove ((n*d).factorization p + j) (urSmithList p n d)
def urRecurrence (p : ℕ) (B : ℕ → (ZMod p)[X]) : Prop :=
  ∀ j, 2 ≤ j → B j ≠ 1 →
    ∀ H : (Integral p)[X], H.Monic → H.map (urReductionMap p) = B j →
      ∃ q : (Integral p)[X],
        Unramified.numerator (Integral p) p (j-1) H = Polynomial.C ((p:Integral p)^(j-1)) * q ∧
        ∀ b : (ZMod p)[X], b ∣ B (j+1) ↔ b ∣ B j ∧ b ∣ q.map (urReductionMap p)

section Towers
variable (T : Tower p)

theorem urScalarNil (hp : p.Prime) (a : ℕ) : (p:T.R a)^a = 0 := by sorry

theorem urResidueZero (hp : p.Prime) : (p:T.R 1) = 0 := by sorry

theorem urKernel (hp : p.Prime) (z : T.Limit) : T.red z = 0 ↔ (p:T.Limit) ∣ z := by sorry

theorem urSeparated (hp : p.Prime) (z : T.Limit) (h : ∀ i : ℕ, (p:T.Limit)^i ∣ z) : z = 0 := by sorry

def urScalar (hp : p.Prime) : ZMod p →+* T.R 1 :=
  ZMod.castHom (ringChar.dvd (urResidueZero T hp)) _

/-- The scalar map into each ring of the chosen tower. -/
def urCoordinate (P : Σ p, Tower p) (hp : P.1.Prime) (a : ℕ) : Integral P.1 →+* P.2.R a :=
  (scalarIn (urScalarNil P.2 hp a)).comp (urProjection P.1 a)

/-- The compatible scalar map into the inverse limit. -/
def urIncl (P : Σ p, Tower p) (hp : P.1.Prime) : Integral P.1 →+* P.2.Limit where
  toFun z := ⟨fun a => urCoordinate P hp a z, by
    intro a
    have eq := scalarIn_comp hp.pos (urScalarNil P.2 hp (a+1)) (urScalarNil P.2 hp a) (P.2.π a)
    have e := DFunLike.congr_fun eq (urProjection P.1 (a+1) z)
    rw [RingHom.comp_apply, RingHom.comp_apply, show primeDrop P.1 a (urProjection P.1 (a+1) z)
      = urProjection P.1 a z from z.2 a] at e
    exact e⟩
  map_zero' := by apply Subtype.ext; funext a; simp
  map_one' := by apply Subtype.ext; funext a; simp
  map_add' x y := by apply Subtype.ext; funext a; simp
  map_mul' x y := by apply Subtype.ext; funext a; simp
end Towers

section Lift
variable (T : Tower p)

theorem urResidueSize (hp : p.Prime) [Fintype (T.R 1)] :
    Fintype.card (T.R 1) = p^T.f := by sorry

theorem urLimitChar (hp : p.Prime) : CharZero T.Limit := by sorry

theorem urRootLift (hp : p.Prime) {m : ℕ} [NeZero m] (hm : m.Coprime p) (x : T.R 1)
    (hx : x^m = 1) : ∃ z : T.Limit, T.red z = x ∧ z^m = 1 := by sorry

end Lift
section Compare
variable {R : Type} [CommRing R] {α : Type} (σ : α → α) (G : Set (α → R))
  (hp : p.Prime) (gen : ∀ v ∈ G, ∀ i, v (σ i) = v i ^ p)

include gen hp in
theorem urNextDigit (T : Tower p) (f : R →+* T.Limit) (v : α → R)
    (hv : v ∈ Subring.closure G) (i : α) :
    T.red (f (v (σ i))) = 0 ↔ T.red (f (v i)) = 0 := by sorry

theorem urStepTest (T : Tower p) (hp : p.Prime) (n : ℕ) (x y : T.Limit)
    (h : (p:T.Limit)^(n+1) ∣ x^p + p*y ↔ (p:T.Limit)^(n+1) ∣ x) :
    (p:T.Limit)^(n+2) ∣ x^p + p*y ↔
    (p:T.Limit)^(n+1) ∣ x ∧ (p:T.Limit)^(n+1) ∣ y := by sorry

include hp gen in
theorem urCompare (surj : Function.Surjective σ) (n : ℕ)
    (T S : Tower p) (f : R →+* T.Limit) (g : R →+* S.Limit) (i l : α)
    (match0 : ∀ v ∈ Subring.closure G, T.red (f (v i)) = 0 ↔ S.red (g (v l)) = 0)
    (v : α → R) (hv : v ∈ Subring.closure G) :
    (p:T.Limit)^n ∣ f (v i) ↔ (p:S.Limit)^n ∣ g (v l) := by sorry

end Compare
section Graph
variable {T S : Tower p} {B : Type} [CommRing B]
  (left : B →+* T.Limit) (right : B →+* S.Limit)

theorem urApproximate (hp : p.Prime) (sur : Function.Surjective (T.red.comp left))
    (n : ℕ) (x : T.Limit) : ∃ b, T.proj n (left b) = T.proj n x := by sorry

theorem urExtendMap (hp : p.Prime) (sur : Function.Surjective (T.red.comp left))
    (match0 : ∀ n b, T.proj n (left b) = 0 ↔ S.proj n (right b) = 0) :
    ∃ f : T.Limit →+* S.Limit, ∀ b, f (left b) = right b := by sorry

end Graph
section SectionLift
variable (T : Tower p)

theorem urOrder (hp : p.Prime) : 0 < p^T.f-1 ∧ (p^T.f-1).Coprime p := by sorry

theorem urSection (hp : p.Prime) : Nonempty (SectionLift T) := by sorry

variable {T} {S : Tower p} (X : SectionLift T) (Y : SectionLift S)

theorem urUnique (hp : p.Prime) {m : ℕ} [NeZero m] (hm : m.Coprime p)
    (u : T.Limit) (hu : u^m = 1) : X.val (T.red u) = u := by sorry

theorem urPower (hp : p.Prime) (x : T.R 1) :
    X.val (x^p) = (X.val x)^p := by sorry

theorem urDetermine (hp : p.Prime) (f g : T.Limit →+* S.Limit)
    (eq : ∀ x, f (X.val x) = g (X.val x)) (u : T.Limit) : f u = g u := by sorry

theorem urMap (hp : p.Prime) (φ : T.R 1 →+* S.R 1) :
    ∃ f : T.Limit →+* S.Limit, ∀ x, f (X.val x) = Y.val (φ x) := by sorry

theorem urFrobenius (hp : p.Prime) :
    ∃ F : T.Limit ≃+* T.Limit, ∀ x, F (X.val x) = (X.val x)^p := by sorry

def urModel (P : Σ p, Tower p) (Y : SectionLift P.2) (hp : P.1.Prime) : Unramified P.1 (P.2.R 1) P.2.Limit where
  red := P.2.red
  lift := Y.val
  section_eq := Y.section_eq
  kernel := urKernel P.2 hp
  separated := urSeparated P.2 hp
  σ := (urFrobenius Y hp).choose
  frob := (urFrobenius Y hp).choose_spec

theorem urExtension (hp : p.Prime) (φ : T.R 1 →+* S.R 1) :
    ∃ f : T.Limit →+* S.Limit, (urModel ⟨p,T⟩ X hp).Extension (urModel ⟨p,S⟩ Y hp) φ f := by sorry

end SectionLift

theorem urSplit (hp : p.Prime) :
    ∃ T : Tower p, (E (T.R 1) p).roots.card = (E (T.R 1) p).natDegree := by sorry

open Ducci.OddReturn

theorem urRowBound (p s r h count : ℕ) (hh : h ≤ 2) {x : Option ℕ} (hx : x ∈ row p s r h count) :
    x.getD 0 ≤ s+r := by sorry

theorem urFiniteEntries {p : ℕ} (large : 5 ≤ p) (b t s r m q j : ℕ) (hj : 2 ≤ j)
    {ι : Type} (Z : Finset ι) (c : ι → Option ℕ) :
    finiteAbove (s+r+j) (entries p b t s r m q (baseList Z c)) =
      (Z.filter fun i => j ≤ (c i).getD 0).card := by sorry

section GridCount
variable {b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (X : SectionLift S)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

include hp hb cz in
theorem urProject (i : Fin b) (a : ℕ) :
    S.proj a (X.val ((Z 1).val i)) = (Z a).val i := by sorry

include hb ht cz cw in
theorem urDelta (u : Charts b t) (hu : u ∈ pairs (Z 1) (W 1)) (a : ℕ) :
    (p:S.Limit)^a ∣ (urModel ⟨p,S⟩ X hp).delta ((Z 1).val u.1) ↔
      a ≤ (depth S Z W u).getD a := by sorry

include hb ht cz cw in
theorem urDepthLevel [Fintype (S.R 1)] [DecidableEq (S.R 1)]
    (u : Charts b t) (hu : u ∈ pairs (Z 1) (W 1)) {j : ℕ} (hj : 2 ≤ j) :
    (Z 1).val u.1 ∈ (urModel ⟨p,S⟩ X hp).level j ↔ j ≤ (depth S Z W u).getD 0 := by sorry

include hb ht cz cw in
theorem urGridHits [Fintype (S.R 1)] [DecidableEq (S.R 1)]
    (large : 5 ≤ p) (s r : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    finiteAbove (s+r+j) (OddReturn.entries p b t s r (M hp b t) (OddReturn.R hp b t) (base S Z W)) =
      hits ((urModel ⟨p,S⟩ X hp).level j) b t := by sorry

end GridCount

theorem urProfileCount (hp : p.Prime) (large : 5 ≤ p)
    {n d j : ℕ} (hn : 0 < n) (hd : 0 < d) (hj : 2 ≤ j)
    (T : Tower p) [Fintype (T.R 1)] [DecidableEq (T.R 1)]
    (X : SectionLift T) (split : (E (T.R 1) p).roots.card = (E (T.R 1) p).natDegree)
    {xs : Exponents} (hx : Profile p n d xs) :
    finiteAbove ((n*d).factorization p+j) xs = (urModel ⟨p,T⟩ X hp).U j n d := by sorry

theorem urTable (hp : p.Prime) (large : 5 ≤ p) {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    urActual p n d (urSmithList p n d) := by sorry

theorem urChoice (hp : p.Prime) (large : 5 ≤ p) {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (xs : Exponents) (h : Profile p n d xs) (j : ℕ) :
    urStatistic p j n d = finiteAbove ((n*d).factorization p + j) xs := by sorry

theorem urReflect (hp : p.Prime) (T : Tower p) (i : ℕ) (H : (Integral p)[X])
    (h : Polynomial.C ((p:T.Limit)^i) ∣ H.map (urIncl ⟨p,T⟩ hp)) :
    Polynomial.C ((p:Integral p)^i) ∣ H := by sorry

theorem urReduction (hp : p.Prime) (T : Tower p) [CharP (T.R 1) p] :
    T.red.comp (urIncl ⟨p,T⟩ hp) = (urScalar T hp).comp (urReductionMap p) := by sorry

theorem urNextIntegral (hp : p.Prime) (T : Tower p) [Fintype (T.R 1)] [DecidableEq (T.R 1)]
    [CharP (T.R 1) p] (X : SectionLift T) (i : ℕ) (B C : (ZMod p)[X])
    (hb : B.map (urScalar T hp) = simplePoly ((urModel ⟨p,T⟩ X hp).level (i+1)))
    (hc : C.map (urScalar T hp) = simplePoly ((urModel ⟨p,T⟩ X hp).level (i+2)))
    (h1 : B ≠ 1) (H : (Integral p)[X]) (hm : H.Monic) (lifted : H.map (urReductionMap p) = B) :
    ∃ q : (Integral p)[X],
      Unramified.numerator (Integral p) p i H = Polynomial.C ((p:Integral p)^i) * q ∧
      ∀ b : (ZMod p)[X], b ∣ C ↔ b ∣ B ∧ b ∣ q.map (urReductionMap p) := by sorry

theorem urMonicInput (hp : p.Prime) (B : (ZMod p)[X]) (h : B.Monic) :
    ∃ H : (Integral p)[X], H.Monic ∧ H.map (urReductionMap p) = B ∧ H.natDegree = B.natDegree := by sorry

/-- Theorem 5.3, with one tower and one sequence for all lengths, times and levels. -/
theorem urUniformReturn (hp : p.Prime) (large : 5 ≤ p) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ := primeField hp
    (∀ n d, 0 < n → 0 < d → urActual p n d (urSmithList p n d)) ∧
    ∃ (T : Tower p) (X : SectionLift T) (B : ℕ → (ZMod p)[X]),
      let _ := finiteResidue T hp
      let _ := Classical.typeDecidableEq (T.R 1)
      let A := urModel ⟨p,T⟩ X hp
      (E (T.R 1) p).roots.card = (E (T.R 1) p).natDegree ∧
      A.level 2 = (((E (T.R 1) p).roots.toFinset.erase 0).erase (-1)).filter
        (fun x => x^2+x+1 ≠ 0) ∧
      (B 2).natDegree = p - 5 - rho (ZMod p) p ∧
      (∃ m, ∀ j ≥ m, B j = 1) ∧
      urRecurrence p B ∧
      ∀ j, 2 ≤ j →
        let S := A.level j
        let L := spaceOrder S
        let D := timeOrder S
        (B j).map (urScalar T hp) = simplePoly S ∧
        (B j).Monic ∧ Squarefree (B j) ∧ B (j+1) ∣ B j ∧
        (B j).natDegree ≤ p - 5 - rho (ZMod p) p ∧
        (∃ H : (Integral p)[X], H.Monic ∧ H.map (urReductionMap p) = B j ∧
          H.natDegree = (B j).natDegree) ∧
        0 < L ∧ 0 < D ∧
        (∀ n d, 0 < n → 0 < d →
          urStatistic p j n d = (jointGcd (B j) n d).natDegree ∧
          urStatistic p j n d ≤ (B j).natDegree ∧
          (urStatistic p j n d = (B j).natDegree ↔ L ∣ n ∧ D ∣ d)) ∧
        urStatistic p j (spaceOrder (A.level 2)) (timeOrder (A.level 2)) = (B j).natDegree ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → urStatistic p j (n+k) d = urStatistic p j n d) ↔ L ∣ k) ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → urStatistic p j n (d+k) = urStatistic p j n d) ↔ D ∣ k) := by sorry

end
end DucciClaims
