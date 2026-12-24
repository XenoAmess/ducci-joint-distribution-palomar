module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Orbit parameters for the four exhaustive lift experiments

The sample space consists of coefficient digits in the actual return
polynomial. Records are determined by divisibility at pairs of signed
roots. Their depths are capped at precision m+2. The last row has two
orbits sharing a spatial root.
-/
@[expose] public section
namespace Ducci
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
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
/-- Inner polynomial in space, outer polynomial in time. -/
abbrev Symbol2.{u_2} (R : Type u_2) [CommRing R] := Polynomial (Polynomial R)
section
variable {R : Type*} [CommRing R] {b t : ℕ}
/-- Apply a coefficient homomorphism in both polynomial variables. -/
def mapSymbol {S : Type*} [CommRing S] (φ : R →+* S) : Symbol2 R →+* Symbol2 S :=
  Polynomial.mapRingHom (Polynomial.mapRingHom φ)
/-- Evaluate at the spatial root ζ and time root η. -/
def value (P : Symbol2 R) (ζ η : R) := (P.eval (Polynomial.C η)).eval ζ
/-- At each zero the logarithmic derivatives are independent over the prime field. -/
def independentAt (p : ℕ) (P : Symbol2 R) (ζ η : R) : Prop :=
  value P ζ η = 0 →
    η * value P.derivative ζ η ≠ 0 ∧ ∀ c : R, c = c^p →
      ζ * (P.eval (Polynomial.C η)).derivative.eval ζ + c * (η * value P.derivative ζ η) ≠ 0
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

end Tower
/-- A complete set of b-th roots of unity separated by unit differences. -/
structure Roots (R : Type*) [CommRing R] (b : ℕ) where
  val : Fin b → R
  pow_eq_one : ∀ i, val i ^ b = 1
  separated : ∀ i j, i ≠ j → IsUnit (val i - val j)
section
variable {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def timeSymbol (P : Matrix I I (Polynomial R)) : Matrix I I (Symbol2 R) :=
  Matrix.diagonal (fun _ => Polynomial.X) - Polynomial.C.mapMatrix P
/-- The one by one symbol Y-P(X). -/
def scalarTime (P : Polynomial R) : Symbol2 R := Polynomial.X - Polynomial.C P
end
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

namespace Ducci.LiftRealization
noncomputable section
section Coordinates

abbrev Position (N E : Type*) := N × N × E

variable {N E T : Type*} [DecidableEq N] [DecidableEq E] [AddCommGroup T]
    {p D : ℕ} [Fact p.Prime]

/-- Free coordinates indexed by one monomial and two matrix indices. -/
def place {A : Type*} [AddCommGroup A] (U : Finset (Position N E)) :
    (U → A) →+ Matrix N N (E → A) where
  toFun x := Matrix.of fun i j e => if h : (i,j,e) ∈ U then x ⟨(i,j,e),h⟩ else 0
  map_zero' := by ext; simp
  map_add' x y := by
    ext i j e
    by_cases h : (i,j,e) ∈ U <;> simp [h]

def columns (F : Matrix N N (E → ZMod p) →+ T) (U : Finset (Position N E)) :=
  F.comp (place U)
end Coordinates
section
variable {N R F : Type*} [Fintype N] [DecidableEq N] [CommRing R] [CommRing F]
def jac (A : Matrix N N R) : Matrix N N R →+ R where
  toFun B := ∑ i, (B * A.adjugate) i i
  map_zero' := by simp
  map_add' B C := by simp [add_mul,Finset.sum_add_distrib]
end
section
variable {b t : ℕ}
def lineEval.{u_5,u_6} {R : Type u_5} {F : Type u_6} [CommRing R] [CommRing F] (φ : R →+* F) (x : F)
    (a : Fin b → R) : F :=
  ∑ e, φ (a e) * x^e.val
end
end
end Ducci.LiftRealization
namespace Ducci.LiftTable
open LiftRealization Function

abbrev Bit := ZMod 2
abbrev Digit := Bit × Bit
abbrev Output := Digit × Digit
abbrev Pos := Position (Fin 2) (Fin 3)
abbrev Input := Strip 3 (Fin 2) Bit

def raw (v : Fin 3 → Bit) : Digit := (v 0 + v 2, v 1 + v 2)
def rotated (v : Fin 3 → Bit) : Digit := (v 1 + v 2, v 0 + v 1)

def digit : Input →+ Output where
  toFun B := (rotated (B 0 0) + raw (B 1 0), rotated (B 1 1) + raw (B 1 0))
  map_zero' := by simp [rotated,raw]
  map_add' B C := by
    ext <;> simp [rotated,raw] <;> ring
section Residue
variable {K : Type*} [Field K] [CharP K 2]

def pointMatrix (x : K) : Matrix (Fin 2) (Fin 2) K := !![1+x,1;0,x+x^2]

def block (x y : K) := y • (1 : Matrix (Fin 2) (Fin 2) K) - pointMatrix x
def variation (x y : K) (B : Input) :=
  jac (block x y) (-(B.map (lineEval (scalarMap 2 K) x)))
end Residue
abbrev Sign := Bool × Bool
abbrev Rec (m : ℕ) := LiftChoice Sign m

def signs : List Sign := [(false,false),(true,false),(false,true),(true,true)]

def choices (m Q : ℕ) (sg : List Sign) : List (Rec m) :=
  (none :: ((sg ×ˢ List.finRange (m+1)).map some)).filter
    fun r => decide (0 < liftMultiplicity Q sg.length r)

def oneRow (m Q : ℕ) (sg : List Sign) := (choices m Q sg).map (fun r => [r])
def twoRow (m Q : ℕ) :=
  ((choices m Q signs) ×ˢ (choices m Q signs)).map fun p => [p.1,p.2]

def depth {m : ℕ} (o : Sign) (r : Rec m) : ℕ :=
  match r with
  | none => 1
  | some (a,j) =>
    if (a.1 = true → o.1 = true) ∧ (a.2 = true → o.2 = true) then j.val+2 else 1

/-- The varying rows in each list, sorted for each of the four observations.
Repeated entries retain their common orbit multiplicity. -/
def tails {m : ℕ} (w : ℕ) (rs : List (Rec m)) (o : Sign) :=
  let ds := rs.map (depth o)
  let sorted := match ds with
    | [a,b] => [min a b,max a b]
    | _ => ds
  sorted.flatMap (List.replicate w)

def frame {m : ℕ} (w : ℕ) (rs : List (Rec m)) := signs.map (tails w rs)

def rowTotals {m : ℕ} (w Q e free : ℕ) (records : List (List (Rec m))) :=
  let total := (records.map fun rs =>
    free^(m+1) * (rs.map (liftMultiplicity Q e)).prod).sum
  (total,records.dedup.length,(records.map (frame w)).dedup.length)
def admitsSign (o a : Sign) : Prop := (a.1 = true → o.1 = true) ∧ (a.2 = true → o.2 = true)
end Ducci.LiftTable

namespace Ducci.LiftParameters
open Grid Grid.Orbit Function LiftRealization Polynomial LiftTable
noncomputable section
variable {p b t w : ℕ} {I S L R N : Type} [Field L] [CommRing R] [Fintype N] [DecidableEq N]

/-- Residue representatives, with no unramified lifting choices supplied. -/
structure Seed (p b t w : ℕ) (I L : Type) [Field L] (G : Symbol2 L) where
  x : I → L
  y : I → L
  hx : ∀ i, x i ^ b = 1
  hy : ∀ i, y i ^ t = 1
  fx : ∀ i, x i ^ (p^w) = x i
  fy : ∀ i, y i ^ (p^w) = y i
  disjoint : ∀ i j (k : Fin w), x i = x j ^ (p^k.val) → y i = y j ^ (p^k.val) →
    i = j ∧ k.val = 0
  zero : ∀ i, value G (x i) (y i) = 0
  reg : ∀ x y, x ^ b = 1 → y ^ t = 1 → independentAt p G x y
  cover : ∀ X Y, X^b = 1 → Y^t = 1 → value G X Y = 0 →
    ∃ i, ∃ k : Fin w, x i^(p^k.val) = X ∧ y i^(p^k.val) = Y

variable [NeZero b] [NeZero t] [Fact p.Prime]

structure Powers (b w : ℕ) (I : Type) where
  e : I → ℕ
  gap : ∀ i, e i % b ≠ 0
  disjoint : ∀ i j (k : Fin w), e i % b = (e j * 2^k.val)%b → i = j ∧ k.val = 0
  cover : ∀ j : Fin b, j.val ≠ 0 → ∃ i, ∃ k : Fin w, (e i * 2^k.val)%b = j.val

def thirdPoly (K : Type) [CommRing K] : K[X] := (X^2-1)*(1+X)
def fourthPoly (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) K[X] :=
  !![1+X,1;0,X+X^2]

def fourthDet (K : Type) [CommRing K] : Symbol2 K :=
  scalarTime (1+X) * scalarTime (X+X^2)

abbrev binaryX : ∀ s : Sign, 2 ≠ 2 → s.1 = false := fun _ h => (h rfl).elim
abbrev binaryY : ∀ s : Sign, 2 ≠ 2 → s.2 = false := fun _ h => (h rfl).elim
abbrev plain : Unit → Bool := fun _ => false
abbrev plain3 : ∀ s, 3 ≠ 2 → plain s = false := fun _ _ => rfl
section Reports
variable [Fintype I] [Fintype S] {m Q : ℕ}

def mass (Q : ℕ) (r : I → LiftChoice S m) :=
  ∏ i, liftMultiplicity Q (Fintype.card S) (r i)

/-- An injective encoding of ordered records, with exactly the support
generated by the table calculation. -/
def Chart (Q : ℕ) (encode : (I → LiftChoice S m) → List (Rec m))
    (records : List (List (Rec m))) :=
  Injective encode ∧ ∀ l, l ∈ records ↔ ∃ r, encode r = l ∧ 0 < mass Q r

def firstCode (r : Unit → Rec m) := [r ()]
def pairCode (r : Bool → Rec m) := [r false,r true]
def plainSign (v : LiftChoice Unit m) : Rec m :=
  v.map fun q => ((false,false),q.2)
def thirdCode (r : Unit → LiftChoice Unit m) := [plainSign (r ())]
end Reports
end
end Ducci.LiftParameters

namespace DucciClaims
noncomputable section
namespace Parameters
open Ducci.Grid Ducci.LiftParameters
abbrev lpBase (p : ℕ) (N : Type) := Matrix N N (Polynomial (Integral p))
def lpFirstP : lpBase 2 (Fin 1) := fun _ _ => 1+Polynomial.X
def lpThirdP : lpBase 3 (Fin 1) := fun _ _ => thirdPoly _
def lpFourthP : lpBase 2 (Fin 2) := fourthPoly _
def lpProjection {p : ℕ} (T : Tower p) (a : ℕ) : T.Limit →+* T.R a where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
open Ducci Ducci.Grid Ducci.Grid.Orbit Ducci.LiftRealization Function
section
open Ducci Ducci.Grid Ducci.Grid.Orbit Ducci.LiftRealization Function
/-- Projection to precision a. -/
def scalarProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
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
/-- The signed determinant record at precision m+2. -/
def measured {R S : Type} [CommRing R] {m : ℕ}
    (p : ℕ) (D : S → R) (r : LiftChoice S m) : Prop :=
  r.elim (¬∃ s, (p:R)^2 ∣ D s)
    (fun q => (p:R)^2 ∣ D q.1 ∧ ∀ n ≤ m, (p:R)^(2+n) ∣ D q.1 ↔ n ≤ q.2.val)
section
variable {p m b t : ℕ} {N E I S R L : Type} [CommRing R] [Field L] [CharP L p]
  [DecidableEq N] [DecidableEq E]
/-- Insert the free coefficients and fill every other position with zero. -/
def insertFree {A : Type} [Zero A] (U : Finset (N × N × E)) (x : U → A) :
    Matrix N N (E → A) :=
  Matrix.of fun i j e => if h : (i,j,e) ∈ U then x ⟨(i,j,e),h⟩ else 0
/-- Reduction of each coefficient to the first digit. -/
noncomputable def firstDigit (p : ℕ) (B : Matrix N N (E → Integral p)) : Matrix N N (E → ZMod p) :=
  Matrix.of fun i j e => residueMap p (B i j e)
/-- Independent digits on U added to a fixed coefficient array. -/
noncomputable def freeDraw (p m : ℕ) (U : Finset (N × N × E))
    (fixed : Matrix N N (E → Integral p)) (x : Fin (m+1) → U → ZMod p) :=
  fixed + insertFree U (assemble p (fun d j => ((d j).val : Integral p)) x)
/-- A count of digit strings using the actual determinant function. -/
noncomputable def frequency (g : LiftData p b t I R L) (m : ℕ)
    (D : Matrix N N (E → Integral p) → ∀ i, S → g.O i)
    {X : Type} (draw : X → Matrix N N (E → Integral p)) (event : (I → LiftChoice S m) → Prop) :=
  Nat.card {x : X // ∃ r, (∀ i, measured p (D (draw x) i) (r i)) ∧ event r}
open scoped Classical in
/-- The number of entries at or beyond each admitted depth, weighted by orbit size. -/
noncomputable def tailTable {J : Type} [Fintype I] (w : I → ℕ)
    (allowed : J → S → Prop) (r : I → LiftChoice S m) (o : J) (n : ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i => ∃ s k, r i = some (s,k) ∧ allowed o s ∧ n ≤ k.val), w i
end
open Ducci.LiftTable Ducci.LiftParameters
variable {p b t w : ℕ} {I S L R N : Type} [Field L] [CommRing R] [Fintype N] [DecidableEq N]

section
variable [CharP L p] (g : LiftData p b t I R L)
  (P : lpBase p N) (u v : S → Bool)

/-- Direct evaluation of the determinant of YI-(P+pB). -/
def D (B : Strip b N (Integral p)) : ∀ i, S → g.O i :=
  pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine B))

def outcome (lift : Strip b N (ZMod p) → Strip b N (Integral p)) {m : ℕ}
    (x : Fin (m+1) → Strip b N (ZMod p)) (r : I → LiftChoice S m) :=
  ∀ i, measured p (D g P u v (assemble p lift x) i) (r i)

/-- The additive first variation is linked to the integral determinants. -/
def variationMap (F : Strip b N (ZMod p) →+ (∀ i, g.K i)) :=
  ∀ B i s, ∃ q : g.O i, D g P u v B i s = D g P u v 0 i s + p*q ∧
    g.red q.val = (F (firstDigit p B) i).val

def law [Fintype I] [Fintype S] (w free : ℕ) :=
  (∃ F : Strip b N (ZMod p) →+ (∀ i, g.K i),
    Surjective F ∧ Nat.card F.ker = free ∧ variationMap g P u v F) ∧
  (∀ i, Nat.card (g.K i) = p^w) ∧
  ∃ lift : Strip b N (ZMod p) → Strip b N (Integral p),
    (∀ x, firstDigit p (lift x) = x) ∧
    ∀ m : ℕ, ∀ r : I → LiftChoice S m,
      Nat.card {x // outcome g P u v lift x r} =
        free^(m+1) * ∏ i, liftMultiplicity (p^w) (Fintype.card S) (r i)
end

/-- The ambient finite free tower, compatible scalars, and one pair per orbit. -/
def setup (p b t w : ℕ) (I : Type) (P : lpBase p N)
    (test : ∀ T : Tower p, [Field (T.R 1)] → [CharP (T.R 1) p] →
      LiftData p b t I T.Limit (T.R 1) → Prop) : Prop :=
  ∃ T : Tower p,
    let _ := T.field.toField
    ∃ (_ : CharP (T.R 1) p) (_ : Finite (T.R 1)) (_ : IsDomain T.Limit)
      (g : LiftData p b t I T.Limit (T.R 1)),
      g.red = (lpProjection T 1) ∧
      (∀ a z (n : ℕ), scalarProjection p a z = n → lpProjection T a (g.incl z) = n) ∧
      g.d = (fun _ => w) ∧
      (∀ x y, x^b = 1 → y^t = 1 →
        value (mapSymbol (g.red.comp g.incl) (Signed.returnSymbol P).det) x y = 0 →
        ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧ g.red (g.y i)^(p^k.val) = y) ∧
      g.good (Signed.returnSymbol P) ∧ test T g

def slopes [CharP L p] (g : LiftData p b t I R L) (P : lpBase p N) :=
  ∀ x y : L, x^b = 1 → y^t = 1 → independentAt p (mapSymbol (g.red.comp g.incl) (Signed.returnSymbol P).det) x y

def row (p b t w free : ℕ) (I : Type) [Fintype I] [Fintype S]
    (P : lpBase p N) (u v : S → Bool)
    (extra : ∀ L : Type, [Field L] → (I → L) → (I → L) → Prop) : Prop :=
  setup p b t w I P fun _ _ _ g =>
    slopes g P ∧
    law g P u v w free ∧ extra _ (g.red ∘ g.x) (g.red ∘ g.y)

def shows (p b t w : ℕ) {m : ℕ} (P : lpBase p N) (u v : S → Bool)
    (encode : (I → LiftChoice S m) → List (Rec m)) (total ordered frames : ℕ) : Prop :=
  setup p b t w I P fun _ _ _ g =>
    ∃ lift : Strip b N (ZMod p) → Strip b N (Integral p),
      (∀ x, firstDigit p (lift x) = x) ∧
      Nat.card (Fin (m+1) → Strip b N (ZMod p)) = total ∧ Injective encode ∧
      Nat.card {l // ∃ r, encode r = l ∧ ∃ x, outcome g P u v lift x r} = ordered ∧
      Nat.card {l // ∃ r, frame w (encode r) = l ∧ ∃ x, outcome g P u v lift x r} = frames

section Fourth
variable [CharP L 2] (g : LiftData 2 3 3 Bool R L)

def preserves (lift : Input → Strip 3 (Fin 2) (Integral 2))
    (m : ℕ) (fixed : Strip 3 (Fin 2) (Integral 2)) (U : Finset Pos) :=
  ∀ E : (Sign → ℕ → ℕ) → Prop,
    frequency g m (D g lpFourthP Prod.fst Prod.snd) (freeDraw 2 m U fixed)
      (E ∘ tailTable (fun _ => 2) admitsSign) * Nat.card (Fin (m+1) → Input) =
    frequency g m (D g lpFourthP Prod.fst Prod.snd)
      (fun x : Fin (m+1) → Input => assemble 2 lift x)
      (E ∘ tailTable (fun _ => 2) admitsSign) * Nat.card (Fin (m+1) → U → Bit)

def fourthResult : Prop :=
  ∃ lift : Input → Strip 3 (Fin 2) (Integral 2),
    (∀ x, firstDigit 2 (lift x) = x) ∧
    (∀ r : Bool → Sign, Nat.card {v : Fin 1 → Input // outcome g lpFourthP Prod.fst Prod.snd lift v
      (fun i => (some (r i,0) : LiftChoice Sign 0))} = 256) ∧
    ∀ m : ℕ, ∀ fixed : Strip 3 (Fin 2) (Integral 2),
      (∀ U : Finset Pos, frequency g m (D g lpFourthP Prod.fst Prod.snd) (freeDraw 2 m U fixed)
        (fun r => ∀ i, ∃ k, r i = some ((false,false),k)) * 16 =
        Nat.card (Fin (m+1) → U → Bit) ↔ preserves g lift m fixed U) ∧
      Nat.card {U : Finset Pos // U.card = 4 ∧ preserves g lift m fixed U} = 81
end Fourth

end Parameters
open Ducci Ducci.Grid Ducci.LiftRealization Ducci.LiftTable Ducci.LiftParameters Parameters Function Polynomial
variable {p b t w : ℕ} {I S L R N : Type} [Field L] [CommRing R] [Fintype N] [DecidableEq N]

theorem lpTimeEq (P : lpBase p N) : Signed.returnSymbol P = timeSymbol P := by sorry

section Towers

theorem lpMaterialize [NeZero b] [NeZero t] (hp : p.Prime) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (hw : 0 < w) (T : Tower p) (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (P : lpBase p N) :
    let _ := T.field.toField
    ∃ (_ : CharP (T.R 1) p) (φ : Integral p →+* T.Limit),
      (∀ a z (n : ℕ), scalarProjection p a z = n → lpProjection T a (φ z) = n) ∧
      ∀ s : Seed p b t w I (T.R 1) (mapSymbol ((lpProjection T 1).comp φ) (Signed.returnSymbol P).det),
        ∃ g : LiftData p b t I T.Limit (T.R 1),
          g.red = (lpProjection T 1) ∧ g.incl = φ ∧ g.d = (fun _ => w) ∧
          (∀ i, g.red (g.x i) = s.x i) ∧ (∀ i, g.red (g.y i) = s.y i) ∧
          g.good (Signed.returnSymbol P) := by sorry

variable [Fact p.Prime] [NeZero b] [NeZero t] [CharP L p] [Finite L] [IsDomain R]
    [Fintype I] [Fintype S] [Nonempty S]

theorem lpActualLaw (g : LiftData p b t I R L) (P : lpBase p N)
    (u v : S → Bool) (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    (deg : g.d = fun _ => w) (good : g.good (Signed.returnSymbol P))
    (inj : Injective fun s => (u s,v s)) (free : ℕ)
    (size : p^(b*Fintype.card N*Fintype.card N) = free * (p^w)^Fintype.card I) :
    law g P u v w free := by sorry

end Towers
section Powers

theorem lpPowerEq {a : L} (nz : a ≠ 0) (ord : orderOf a = b) (m n : ℕ) :
    a^m = a^n ↔ m%b = n%b := by sorry

variable [NeZero b]

theorem lpPowerCover {a : L} (nz : a ≠ 0) (ord : orderOf a = b) (x : L) (hx : x^b = 1) :
    ∃ j : Fin b, a^j.val = x := by sorry

theorem lpPlusRegular {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    independentAt 2 (scalarTime (1+X)) x y := by sorry

variable [CharP L 2]

theorem lpPlusSeed (prime : b.Prime) (exp : b+1 = 2^w)
    (Z : Roots L b) (r : Powers b w I) :
    Nonempty (Seed 2 b b w I L (scalarTime (1+X))) := by sorry

theorem lpExponents3 : ∃ e : Powers 3 2 Unit, e.e = fun _ => 1 := by sorry

theorem lpExponents7 : ∃ e : Powers 7 3 Bool, e.e = fun i => if i then 3 else 1 := by sorry

end Powers
section Third

theorem lpPrimitive4 (Z : Roots L 4) : ∃ a : L, a^2 = -1 := by sorry

variable [CharP L 3]

theorem lpThreeEq : (3:L) = 0 := by sorry

theorem lpQuartic {a : L} (ha : a^2 = -1) :
    a^4 = 1 ∧ a^3 = -a ∧ a^3 ≠ a ∧ (1+a)^8 = 1 ∧ (1+a)^9 = 1+a := by sorry

theorem lpThirdEval {a : L} (ha : a^2 = -1) :
    (thirdPoly L).eval a = 1+a ∧
    a * (thirdPoly L).derivative.eval a / (thirdPoly L).eval a = -a := by sorry

theorem lpThirdZero {x y : L} (hx : x^4 = 1) (hy : y^8 = 1) :
    value (scalarTime (thirdPoly L)) x y = 0 ↔ x^2 = -1 ∧ y = 1+x := by sorry

theorem lpThirdSeed (Z : Roots L 4) :
    Nonempty (Seed 3 4 8 2 Unit L (scalarTime (thirdPoly L))) := by sorry

end Third
section BinaryMatrix

theorem lpFourthValue (x y : L) : value (fourthDet L) x y = (block x y).det := by sorry

theorem lpRegularProduct {x y : L} {F H : Symbol2 L}
    (zero : value F x y = 0) (nz : value H x y ≠ 0) (reg : independentAt p F x y) :
    independentAt p (F*H) x y := by sorry

variable [CharP L 2]

theorem lpFourthRegular {x y : L} (hx : x^3 = 1) (hy : y^3 = 1) :
    independentAt 2 (fourthDet L) x y := by sorry

theorem lpFourthSeed (Z : Roots L 3) :
    ∃ s : Seed 2 3 3 2 Bool L (fourthDet L),
      (∀ i, s.x i ≠ 1) ∧ s.y false = s.x false ^ 2 ∧ s.y true = 1 := by sorry

end BinaryMatrix

theorem lpFirstReduction (φ : Integral 2 →+* L) :
    mapSymbol φ (Signed.returnSymbol lpFirstP).det = scalarTime (1+X) := by sorry

theorem lpThirdReduction (φ : Integral 3 →+* L) :
    mapSymbol φ (Signed.returnSymbol lpThirdP).det = scalarTime (thirdPoly L) := by sorry

theorem lpFourthReduction (φ : Integral 2 →+* L) :
    mapSymbol φ (Signed.returnSymbol lpFourthP).det = fourthDet L := by sorry

section Rows
variable [Fintype I] [Fintype S] [Nonempty S]

theorem lpRealize [Fact p.Prime] [NeZero b] [NeZero t] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) (hw : 0 < w) (free : ℕ)
    (P : lpBase p N) (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    (inj : Injective fun s => (u s,v s))
    (size : p^(b*Fintype.card N*Fintype.card N) = free * (p^w)^Fintype.card I)
    (extra : ∀ L : Type, [Field L] → (I → L) → (I → L) → Prop)
    (build : ∀ (K : Type) [Field K] [CharP K p] (φ : Integral p →+* K),
      Roots K b → ∃ s : Seed p b t w I K (mapSymbol φ (Signed.returnSymbol P).det),
        extra K s.x s.y) :
    row p b t w free I P u v extra := by sorry

theorem lpBinaryRow {b w : ℕ} [NeZero b] (prime : b.Prime) (eq : b+1 = 2^w)
    (hb : Nat.Coprime b 2) (hw : 0 < w) (r : Powers b w I)
    (size : 2^b = 2*(2^w)^Fintype.card I) :
    row 2 b b w 2 I lpFirstP Prod.fst Prod.snd
      (fun _ _ x y => ∀ i, y i = 1+x i) := by sorry

theorem lpRowOne :
    row 2 3 3 2 2 Unit lpFirstP Prod.fst Prod.snd
      (fun _ _ x y => ∀ i, y i = 1+x i) := by sorry

theorem lpRowTwo :
    row 2 7 7 3 2 Bool lpFirstP Prod.fst Prod.snd
      (fun _ _ x y => ∀ i, y i = 1+x i) := by sorry

theorem lpRowThree :
    row 3 4 8 2 9 Unit lpThirdP plain plain
      (fun _ _ x y => ∀ i, x i ^ 2 = -1 ∧ y i = 1+x i) := by sorry

theorem lpRowFour :
    row 2 3 3 2 256 Bool lpFourthP Prod.fst Prod.snd
      (fun _ _ x y => (∀ i, x i ≠ 1) ∧ y false = x false ^ 2 ∧ y true = 1) := by sorry

end Rows
section Last
variable [CharP L 2] [Finite L] [IsDomain R] (g : LiftData 2 3 3 Bool R L)

theorem lpFourthDigit :
    ∃ F : Input →+ (∀ i, g.K i),
      variationMap g lpFourthP Prod.fst Prod.snd F ∧
      ∀ i, ∃ (M : Type) (e : Field M), let _ := e
        ∃ c : CharP M 2, let _ := c
          ∃ (ι : M →+* L) (x y : M), Injective ι ∧
            ι x = g.red (g.x i) ∧ ι y = g.red (g.y i) ∧
            ∀ B, (F B i).val = ι (LiftTable.variation x y B) := by sorry

theorem lpFourthColumns (deg : g.d = fun _ => 2) (ne : ∀ i, g.red (g.x i) ≠ 1)
    (a : g.red (g.y false) = g.red (g.x false)^2) (b : g.red (g.y true) = 1) :
    ∃ F : Input →+ (∀ i, g.K i),
      variationMap g lpFourthP Prod.fst Prod.snd F ∧
      ∀ U : Finset Pos, Surjective (columns F U) ↔ Surjective (columns digit U) := by sorry

theorem lpFourthResult (deg : g.d = fun _ => 2) (ne : ∀ i, g.red (g.x i) ≠ 1)
    (a : g.red (g.y false) = g.red (g.x false)^2) (b : g.red (g.y true) = 1)
    (good : g.good (Signed.returnSymbol lpFourthP)) : fourthResult g := by sorry

end Last

theorem lpFourthComplete : setup 2 3 3 2 Bool lpFourthP (fun _ _ _ g => fourthResult g) := by sorry

section Reports
variable {m Q : ℕ}

theorem lpInChoices (Q : ℕ) (r : Rec m) :
    r ∈ choices m Q signs ↔ 0 < liftMultiplicity Q 4 r := by sorry

theorem lpChartSingle : Chart Q (firstCode (m := m)) (oneRow m Q signs) := by sorry

theorem lpChartPair : Chart Q (pairCode (m := m)) (twoRow m Q) := by sorry

theorem lpChartPlain : Chart 9 (thirdCode (m := 1)) (oneRow 1 9 [(false,false)]) := by sorry

theorem lpCardList {α : Type} [DecidableEq α] (ls : List α) (pred : α → Prop)
    (h : ∀ x, x ∈ ls ↔ pred x) :
    Nat.card {x // pred x} = ls.dedup.length := by sorry

end Reports

theorem lpCalculate {m free : ℕ} [NeZero p] [Fintype I] [Fintype S] {P : lpBase p N} {u v : S → Bool}
    {extra : ∀ L : Type, [Field L] → (I → L) → (I → L) → Prop}
    {encode : (I → LiftChoice S m) → List (Rec m)} {records : List (List (Rec m))}
    {total ordered frames : ℕ}
    (h : row p b t w free I P u v extra) (chart : Chart (p^w) encode records)
    (size : Nat.card (Fin (m+1) → Strip b N (ZMod p)) = total) (pos : 0 < free)
    (count : rowTotals w (p^w) (Fintype.card S) free records = (total,ordered,frames)) :
    shows p b t w P u v encode total ordered frames := by sorry

theorem lpNumerical :
    shows 2 3 3 2 lpFirstP Prod.fst Prod.snd (firstCode (m := 2)) 512 12 12 ∧
    shows 2 7 7 3 lpFirstP Prod.fst Prod.snd (pairCode (m := 1)) 16384 81 45 ∧
    shows 3 4 8 2 lpThirdP plain plain (thirdCode (m := 1)) 6561 3 3 ∧
    shows 2 3 3 2 lpFourthP Prod.fst Prod.snd (pairCode (m := 0)) 4096 16 10 := by sorry

end
end DucciClaims
