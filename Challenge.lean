module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Complete Smith lists for coefficient lifts of return matrices

All four observations concern the original labelled spatial states.
The lists retain units, and a zero diagonal entry has infinite exponent
until the final truncation at s+r+m+2.  Each spatial coefficient runs
over the residues modulo p^(m+1).  Here m+2 is the precision N in the
table of exhaustive lifts.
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
/-- Sum of exponents cut off at a, with none representing infinity. -/
def truncMass (a : ℕ) (es : List (Option ℕ)) := (es.map fun e => min a (e.getD a)).sum
/-- Modular image of a diagonal entry of given exponent. Infinity evaluates to zero. -/
def diagEntry (p a : ℕ) (e : Option ℕ) : ZMod (p^a) := (p : ZMod (p^a))^(e.getD a)
/-- Rank and kernel sizes prescribed by an exponent list at every precision. -/
def KernelProfile (p d w : ℕ) (N : ℕ → ℕ) (xs : List (Option ℕ)) : Prop :=
  xs.length = w ∧ ∀ a, N a = p^(d*truncMass a xs)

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
def aboveLevel (a : ℕ) (es : List (Option ℕ)) : ℕ :=
  (es.map fun e => if a < e.getD (a+1) then 1 else 0).sum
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
/-- A complete set of b-th roots of unity separated by unit differences. -/
structure Roots (R : Type*) [CommRing R] (b : ℕ) where
  val : Fin b → R
  pow_eq_one : ∀ i, val i ^ b = 1
  separated : ∀ i j, i ≠ j → IsUnit (val i - val j)
/-- Pairs of indices of the two root systems. -/
abbrev Charts (b t : ℕ) := Fin b × Fin t
section
variable {R : Type*} [CommRing R] {b t : ℕ}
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
/-- None keeps the complete list. A finite N caps the terminal depth at N. -/
def observe (shift : ℕ) (N : Option ℕ) (e : Option ℕ) : Option ℕ :=
  match N with
  | none => e
  | some k => some (min (shift + k) (e.getD (shift + k)))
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
end Sampling
end Family
end
end Ducci.LiftRealization
namespace Ducci
noncomputable section
namespace LiftRealization
namespace Family
variable {m : ℕ} {S : Type u_1} {I : Type u_5} [Fintype I] {O : Type u_10}
open scoped Classical in
def table (w : I → ℕ) (allowed : O → S → Prop) (r : I → LiftChoice S m)
    (o : O) (n : ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i => ∃ s k, r i = some (s,k) ∧ allowed o s ∧ n ≤ k.val), w i
end Family
section Specialization
variable {p b t : ℕ} {I L S N C : Type*} {K R : I → Type*}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
def coeffReduce {T : Type*} (φ : C →+* ZMod p) :
    Matrix N N (T → C) →+ Matrix N N (T → ZMod p) where
  toFun M := Matrix.of fun r s u => φ (M r s u)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
end Specialization
end LiftRealization
end
end Ducci
namespace Ducci.Grid.Orbit
noncomputable section
open LiftRealization Function
def allowed (s r : ℕ) (e δ : Bool) : Prop :=
  (e = true → 0 < s) ∧ (δ = true → 0 < r)

def allSigns (p : ℕ) {S : Type} (u v : S → Bool) : Prop :=
  ∀ e δ : Bool, (p ≠ 2 → e = false ∧ δ = false) → ∃ a, u a = e ∧ v a = δ
end
end Ducci.Grid.Orbit
namespace Ducci.LiftTable
abbrev Sign := Bool × Bool
abbrev Rec (m : ℕ) := LiftChoice Sign m

def signs : List Sign := [(false,false),(true,false),(false,true),(true,true)]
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
def thirdPoly (K : Type) [CommRing K] : K[X] := (X^2-1)*(1+X)
def fourthPoly (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) K[X] :=
  !![1+X,1;0,X+X^2]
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
namespace Ducci.LiftLists
open Grid Grid.Orbit LiftRealization LiftTable LiftParameters Function
noncomputable section
variable {p b t w m : ℕ} {I S N : Type} [Fintype I] [Fintype N] [DecidableEq N]

def order (e : Bool) : ℕ := if e then 1 else 0
def allow (u v : S → Bool) (o : Sign) (a : S) :=
  allowed (order o.1) (order o.2) (u a) (v a)

def label (u v : S → Bool) (r : LiftChoice S m) : Rec m :=
  r.map fun q => ((u q.1,v q.1),q.2)
def Layout (w : ℕ) (u v : S → Bool) (encode : (I → LiftChoice S m) → List (Rec m)) :=
  ∀ r o, let xs := tails w (encode r) o
    xs.Pairwise (· ≤ ·) ∧ xs.length = Fintype.card I * w ∧
    aboveLevel 0 (xs.map some) = Fintype.card I * w ∧
    ∀ n, aboveLevel (n+1) (xs.map some) = Family.table (fun _ => w) (allow u v) r o n
variable {u v : S → Bool} {encode : (I → LiftChoice S m) → List (Rec m)}
def full (m : ℕ) (o : Sign) (xs : List (Option ℕ)) : Multiset (Option ℕ) :=
  ↑(xs.map (observe (order o.1 + order o.2) (some (m+2))))

def pad (p b t dim : ℕ) (o : Sign) :=
  List.replicate (dim * (b*p^(order o.1)) * (t*p^(order o.2)-1)) (some 0)

/-- A list for the return operator together with its grid extension and
the thresholds of its terminal rows at all visible depths. -/
def Readout (p dim w : ℕ) (u v : S → Bool) (Z : Finset (Charts b t)) (o : Sign)
    (r : I → LiftChoice S m) (xs : List (Option ℕ)) :=
  ∃ e : Charts b t → Option ℕ, (∀ a ∈ Z, 1 ≤ (e a).getD 1) ∧
    (entries p (order o.1) (order o.2) dim Z e).Perm (pad p b t dim o ++ xs) ∧
    ∀ n : ℕ, n ≤ m → aboveLevel (order o.1 + order o.2 + 1 + n) xs =
      Family.table (fun _ => w) (allow u v) r o n
variable [Fact p.Prime] [NeZero b] [NeZero t] [Nonempty N]
    {hu : ∀ a, p ≠ 2 → u a = false} {hv : ∀ a, p ≠ 2 → v a = false}

abbrev Coeff (p b : ℕ) (N : Type) := Strip b N (Integral p)
abbrev Sample (p b m : ℕ) (N : Type) := Fin (m+1) → Strip b N (ZMod p)
section Diagonal
variable {K L : Type} [CommRing K] [CommRing L] {n d : ℕ}

def flatten (n : ℕ) : (N → ZMod n → K) ≃ ((N × ZMod n) → K) where
  toFun x i := x i.1 i.2
  invFun x i j := x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
omit [DecidableEq N] [Nonempty N] in
theorem spatial_add (P : Matrix N N (Polynomial K)) (x y : N → ZMod n → K) :
    spatialAct P (x+y) = spatialAct P x + spatialAct P y := by
  funext i j
  simp only [spatialAct,Polynomial.sum_def,Finset.sum_apply,Pi.add_apply,mul_add,
    Finset.sum_add_distrib]
def flatReturn (n d : ℕ) (P : Matrix N N (Polynomial K)) :
    ((N × ZMod n) → K) →+ ((N × ZMod n) → K) :=
  AddMonoidHom.mk' (fun x => flatten n (returnAct d P ((flatten n).symm x))) (by
    intro x y
    have e (x y : N → ZMod n → K) :
        (spatialAct P)^[d] (x+y) = (spatialAct P)^[d] x + (spatialAct P)^[d] y := by
      induction d with
      | zero => rfl
      | succ d ih => simp only [Function.iterate_succ_apply',ih,spatial_add]
    change flatten n ((spatialAct P)^[d] ((flatten n).symm x + (flatten n).symm y) -
      ((flatten n).symm x + (flatten n).symm y)) = _
    rw [e,add_sub_add_comm]
    rfl)
end Diagonal
abbrev Residues (p b m : ℕ) (N : Type) := Strip b N (ZMod (p^(m+1)))

def standard (C : Residues p b m N) : Coeff p b N :=
  Matrix.of fun i j k => (C i j k).val

end
end Ducci.LiftLists

namespace DucciClaims
open Ducci Ducci.Grid Ducci.Grid.Orbit Ducci.LiftRealization Ducci.LiftTable
open Ducci.LiftParameters Ducci.LiftLists Function
noncomputable section
/-- Projection to precision a. -/
def listProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
section
variable {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Projection of the spatial polynomial alone. -/
def listSpatialLevels (P : Matrix I I (Polynomial (Integral p))) (a : ℕ) :=
  (Polynomial.mapRingHom (listProjection p a)).mapMatrix P
end
/-- Reduction of the inverse-limit coefficient ring to its first digit. -/
def listIntegralRed (p : ℕ) : Integral p →+* ZMod p :=
  (ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)).comp (listProjection p 1)
abbrev listBase (p : ℕ) (N : Type) := Matrix N N (Polynomial (Integral p))
def listFirstP : listBase 2 (Fin 1) := fun _ _ => 1+Polynomial.X
def listThirdP : listBase 3 (Fin 1) := fun _ _ => thirdPoly _
def listFourthP : listBase 2 (Fin 2) := fourthPoly _
section
variable {p b t w m : ℕ} {I S N : Type} [Fintype I] [Fintype N] [DecidableEq N]
def listLifted (P : listBase p N) (B : Coeff p b N) := P + p • Signed.expandLine B
def listSmith (n d : ℕ) (P : listBase p N) (xs : List (Option ℕ)) :=
  LinearSmithTower (V := fun a => N → ZMod n → ZMod (p^a)) p
    (fun a x i j => primeDrop p a (x i j)) xs (fun a => returnAct d (listSpatialLevels P a))
abbrev listTuple := Sign → Multiset (Option ℕ)

/-- At each of the four orders, all entries of the original return
matrix are retained, including units. The cap is s+r+(m+2). -/
def listPresents (b t m : ℕ) (P : listBase p N) (T : listTuple) :=
  ∃ xs : Sign → List (Option ℕ),
    (∀ o, listSmith (b*p^(order o.1)) (t*p^(order o.2)) P (xs o)) ∧
    T = fun o => full m o (xs o)
def listImage (b t m : ℕ) (P : listBase p N) (z : listTuple) :=
  ∃ B : Coeff p b N, listPresents b t m (listLifted P B) z

def listMatch (b t w : ℕ) (P : listBase p N)
    (f : Coeff p b N → I → LiftChoice S m → Prop)
    (encode : (I → LiftChoice S m) → List (Rec m)) :=
  (∀ B : Coeff p b N, ∃! z, listPresents b t m (listLifted P B) z) ∧
  ∀ (B C : Coeff p b N) (r q : I → LiftChoice S m) (x y : listTuple),
    (∀ i, f B i (r i)) → (∀ i, f C i (q i)) →
    listPresents b t m (listLifted P B) x → listPresents b t m (listLifted P C) y →
    (x = y ↔ frame w (encode r) = frame w (encode q))
def listTruncate (m : ℕ) (B : Coeff p b N) : Residues p b m N :=
  Matrix.of fun i j k => listProjection p (m+1) (B i j k)
def listFiniteImage (b t m : ℕ) (P : listBase p N) (z : listTuple) :=
  ∃ C : Residues p b m N, listPresents b t m (listLifted P (standard C)) z
end
variable {p b t w m : ℕ} {I S N : Type} [Fintype I] [Fintype N] [DecidableEq N]

theorem listsLabelPos (u v : S → Bool) (o : Sign) (r : LiftChoice S m) :
    0 < depth o (label u v r) := by sorry

theorem listsLabelGe (u v : S → Bool) (o : Sign) (r : LiftChoice S m) (n : ℕ) :
    n+1 < depth o (label u v r) ↔ ∃ a k, r = some (a,k) ∧ allow u v o a ∧ n ≤ k.val := by sorry

theorem listsCopies (n w a : ℕ) :
    aboveLevel n ((List.replicate w a).map some) = if n < a then w else 0 := by sorry

theorem listsSolo (u v : S → Bool) :
    Layout w u v (fun r : Unit → LiftChoice S m => [label u v (r ())]) := by sorry

theorem listsSortedTwo {a b : ℕ} :
    (List.replicate w (min a b) ++ List.replicate w (max a b)).Pairwise (· ≤ ·) := by sorry

theorem listsPairLayout : Layout w Prod.fst Prod.snd (pairCode (m := m)) := by sorry

theorem listsSingleLayout : Layout w Prod.fst Prod.snd (firstCode (m := m)) := by sorry

theorem listsThirdLayout : Layout w plain plain (thirdCode (m := m)) := by sorry

variable {u v : S → Bool} {encode : (I → LiftChoice S m) → List (Rec m)}

theorem listsAboveZero (r : I → LiftChoice S m) (o : Sign) (n : ℕ) (gt : m < n) :
    Family.table (fun _ => w) (allow u v) r o n = 0 := by sorry

theorem listsTailsIff (layout : Layout w u v encode) (r q : I → LiftChoice S m) (o : Sign) :
    tails w (encode r) o = tails w (encode q) o ↔ ∀ n : ℕ, n ≤ m →
      Family.table (fun _ => w) (allow u v) r o n =
      Family.table (fun _ => w) (allow u v) q o n := by sorry

theorem listsReadoutIff {dim : ℕ} {Z : Finset (Charts b t)} {o : Sign} {r q : I → LiftChoice S m}
    {xs ys : List (Option ℕ)} (layout : Layout w u v encode)
    (x : Readout p dim w u v Z o r xs) (y : Readout p dim w u v Z o q ys) :
    full m o xs = full m o ys ↔ tails w (encode r) o = tails w (encode q) o := by sorry

theorem listsTupleIff {dim : ℕ} {Z : Finset (Charts b t)} {r q : I → LiftChoice S m}
    {xs ys : Sign → List (Option ℕ)} (layout : Layout w u v encode)
    (x : ∀ o, Readout p dim w u v Z o r (xs o)) (y : ∀ o, Readout p dim w u v Z o q (ys o)) :
    (fun o => full m o (xs o)) = (fun o => full m o (ys o)) ↔
      frame w (encode r) = frame w (encode q) := by sorry

variable [Fact p.Prime] [NeZero b] [NeZero t] [Nonempty N]
    {hu : ∀ a, p ≠ 2 → u a = false} {hv : ∀ a, p ≠ 2 → v a = false}

section Diagonal
variable {K L : Type} [CommRing K] [CommRing L] {n d : ℕ}

omit [DecidableEq N] [Nonempty N] in

theorem listsSpatialAdd (P : Matrix N N (Polynomial K)) (x y : N → ZMod n → K) :
    spatialAct P (x+y) = spatialAct P x + spatialAct P y := by sorry

omit [Nonempty N] in

theorem listsSpatialReduce (φ : K →+* L) (P : Matrix N N (Polynomial K)) (x : N → ZMod n → K) :
    (fun i j => φ (spatialAct P x i j)) =
      spatialAct ((Polynomial.mapRingHom φ).mapMatrix P) (fun i j => φ (x i j)) := by sorry

omit [Nonempty N] in

theorem listsFlatReduce (φ : K →+* L) (P : Matrix N N (Polynomial K)) (x : (N × ZMod n) → K)
    (i : N × ZMod n) :
    φ (flatReturn n d P x i) =
      flatReturn n d ((Polynomial.mapRingHom φ).mapMatrix P) (fun k => φ (x k)) i := by sorry

omit [Nonempty N] [Fact p.Prime] in

theorem listsSmithIff (hp : p.Prime) [NeZero n] (P : listBase p N) (xs : List (Option ℕ)) :
    listSmith n d P xs ↔ KernelProfile p 1 (Fintype.card N*n)
      (fun a => returnCount n d (listSpatialLevels P a)) xs := by sorry

end Diagonal

section Digits
variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R)
    (A : f.Sampling)
omit [Fintype I] [Nonempty N] [NeZero b] [Fact p.Prime] [∀ i, IsDomain (R i)] in

theorem listsObservedCongr (B C : Coeff p b N) (i : I) (r : LiftChoice S m) :
    f.observed (B + p^(m+1) • C) i r ↔ f.observed B i r := by sorry

omit [Fintype I] [Nonempty N] [NeZero b] [∀ i, IsDomain (R i)] in

theorem listsSections (red : f.reduce = coeffReduce (listIntegralRed p)) (m : ℕ) (B : Coeff p b N) :
    ∃! x : Sample p b m N, ∃ C, B = assemble p A.lift x + p^(m+1) • C := by sorry

omit [Fintype I] [Nonempty N] [NeZero b] [∀ i, IsDomain (R i)] in

theorem listsAttainable (red : f.reduce = coeffReduce (listIntegralRed p)) (r : I → LiftChoice S m) :
    (∃ B, ∀ i, f.observed B i (r i)) ↔ ∃ x, A.outcome x r := by sorry

end Digits
omit [Fact p.Prime] [Nonempty N] [NeZero t] in

theorem listsPresentsUnique (hp : p.Prime) (P : listBase p N) {T U : listTuple}
    (x : listPresents b t m P T) (y : listPresents b t m P U) : T = U := by sorry

theorem listsSameCard {X Y Z : Type} (f : X → Y) (g : X → Z)
    (same : ∀ a b, f a = f b ↔ g a = g b) :
    Nat.card (Set.range f) = Nat.card (Set.range g) := by sorry

section Count
variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R)
    (A : f.Sampling) [Fintype S]
omit [Nonempty N] [NeZero t] in

theorem listsCountImage (P : listBase p N) {records : List (List (Rec m))} {free : ℕ}
    (red : f.reduce = coeffReduce (listIntegralRed p)) (pairing : listMatch b t w P f.observed encode)
    (chart : Chart (p^w) encode records) (pos : 0 < free)
    (freq : ∀ r : I → LiftChoice S m, Nat.card {v // A.outcome v r} = free^(m+1) * mass (p^w) r) :
    Nat.card {z // listImage b t m P z} = (records.map (frame w)).dedup.length := by sorry

end Count
omit [Fintype N] [DecidableEq N] [Nonempty N] [NeZero b] in

theorem listsRepresentatives (m : ℕ) (B : Coeff p b N) :
    ∃ C, B = standard (listTruncate m B) + p^(m+1) • C := by sorry

section Truncate
variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R)
    (A : f.Sampling)

include A in
omit [Nonempty N] [NeZero b] [NeZero t] [Fintype I] in

theorem listsBounded (P : listBase p N) (pairing : listMatch b t w P f.observed encode) (z : listTuple) :
    listImage b t m P z ↔ listFiniteImage b t m P z := by sorry
end Truncate

theorem listsAllBinary : allSigns 2 (S := Sign) Prod.fst Prod.snd := by sorry

theorem listsAllPlain : allSigns 3 plain plain := by sorry

theorem listsFullLists :
    Nat.card {z // listFiniteImage 3 3 2 listFirstP z} = 12 ∧
    Nat.card {z // listFiniteImage 7 7 1 listFirstP z} = 45 ∧
    Nat.card {z // listFiniteImage 4 8 1 listThirdP z} = 3 ∧
    Nat.card {z // listFiniteImage 3 3 0 listFourthP z} = 10 := by sorry

section ResidueInputs
omit [Fintype N] [DecidableEq N] [Nonempty N] [NeZero b] in
theorem listsStandard (C : Residues p b m N) :
    listTruncate m (standard C) = C := by sorry

omit [Fintype N] [DecidableEq N] [Nonempty N] [NeZero b] [Fact p.Prime] in
theorem listsTruncateAddition (m : ℕ) (B C : Coeff p b N) :
    listTruncate m (B + p^(m+1) • C) = listTruncate m B := by sorry

variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R) (A : f.Sampling)
omit [Fintype I] [Nonempty N] [NeZero b] in
theorem listsDigitBijection (red : f.reduce = coeffReduce (listIntegralRed p)) (m : ℕ) :
    Bijective (fun x : Sample p b m N => listTruncate m (assemble p A.lift x)) := by sorry

omit [Fintype I] [Nonempty N] [NeZero b] in
theorem listsResidueFrequency (red : f.reduce = coeffReduce (listIntegralRed p))
    (r : I → LiftChoice S m) :
    Nat.card {C : Residues p b m N // ∀ i, f.observed (standard C) i (r i)} =
      Nat.card {x // A.outcome x r} := by sorry
end ResidueInputs

section Certification
section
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
  residual : ∀ z, red (incl z) = scalarMap p L (listIntegralRed p z)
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
abbrev O (i : I) := ↥(ring p (g.x i) (g.y i))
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

/-- Each signed test is evaluated on the polynomial of the lifted return matrix. -/
def listTest {L R : Type} [Field L] [CommRing R] [CharP L p]
    (g : LiftData p b t I R L) (P : listBase p N) (u v : S → Bool)
    (B : Coeff p b N) (i : I) (r : LiftChoice S m) :=
  measured p (pairedDet g u v (Signed.returnSymbol (listLifted P B)) i) r

def listTowerProjection {p : ℕ} (T : Tower p) (a : ℕ) : T.Limit →+* T.R a where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

/-- The field, the orbit representatives, the first coefficients and
the genuine Smith lists are all recovered from the base polynomial. -/
def ListCertificate [Fintype S] (p b t w : ℕ) (P : listBase p N) (u v : S → Bool)
    (encode : (I → LiftChoice S m) → List (Rec m)) (free ordered count : ℕ) : Prop :=
  Nat.card {z // listFiniteImage b t m P z} = count ∧
  (∀ z, listImage b t m P z ↔ listFiniteImage b t m P z) ∧
  ∃ T : Tower p,
    let _ := T.field.toField
    ∃ (_ : CharP (T.R 1) p) (_ : Finite (T.R 1)) (_ : IsDomain T.Limit)
      (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t) (g : LiftData p b t I T.Limit (T.R 1)),
      g.red = listTowerProjection T 1 ∧
      (∀ a z (n : ℕ), listProjection p a z = n → listTowerProjection T a (g.incl z) = n) ∧
      g.d = (fun _ => w) ∧
      let G := mapSymbol (g.red.comp g.incl) (Signed.returnSymbol P).det
      (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
      (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
        ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧ g.red (g.y i)^(p^k.val) = y) ∧
      (∀ x y, x^b = 1 → y^t = 1 → independentAt p G x y) ∧
      (∀ B : Coeff p b N, ∃! r : I → LiftChoice S m, ∀ i, listTest g P u v B i (r i)) ∧
      (∀ B : Coeff p b N, ∀ r : I → LiftChoice S m, (∀ i, listTest g P u v B i (r i)) →
        ∀ o : Sign, ∃ xs,
          listSmith (b*p^(order o.1)) (t*p^(order o.2)) (listLifted P B) xs ∧
          Readout p (Fintype.card N) w u v (zeroGrid G Z W) o r xs) ∧
      (∀ r : I → LiftChoice S m, Nat.card {C : Residues p b m N //
        ∀ i, listTest g P u v (standard C) i (r i)} = free^(m+1) * mass (p^w) r) ∧
      Injective encode ∧
      Nat.card {l // ∃ r, encode r = l ∧ ∃ C : Residues p b m N,
        ∀ i, listTest g P u v (standard C) i (r i)} = ordered ∧
      listMatch b t w P (listTest g P u v) encode

variable [Fintype S] [Nonempty S]

theorem listsCertify (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) (hw : 0 < w)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    {free total ordered count : ℕ} (pos : 0 < free) (P : listBase p N)
    (inj : Injective fun s => (u s,v s)) (all : allSigns p u v)
    (size : p^(b*Fintype.card N*Fintype.card N) = free * (p^w)^Fintype.card I)
    {records : List (List (Rec m))} (chart : Chart (p^w) encode records)
    (layout : Layout w u v encode)
    (totals : rowTotals w (p^w) (Fintype.card S) free records = (total,ordered,count))
    (build : ∀ (K : Type) [Field K] [CharP K p] (φ : Integral p →+* K),
      Roots K b → Nonempty (Seed p b t w I K (mapSymbol φ (Signed.returnSymbol P).det))) :
    ListCertificate p b t w P u v encode free ordered count := by sorry

theorem listsFirstLists : ListCertificate 2 3 3 2 listFirstP Prod.fst Prod.snd
    (firstCode (m := 2)) 2 12 12 := by sorry

theorem listsSecondLists : ListCertificate 2 7 7 3 listFirstP Prod.fst Prod.snd
    (pairCode (m := 1)) 2 81 45 := by sorry

theorem listsThirdLists : ListCertificate 3 4 8 2 listThirdP plain plain
    (thirdCode (m := 1)) 9 3 3 := by sorry

theorem listsFourthLists : ListCertificate 2 3 3 2 listFourthP Prod.fst Prod.snd
    (pairCode (m := 0)) 256 16 10 := by sorry
end Certification

section Size
omit [NeZero b] [Nonempty N] [Fact p.Prime] in
theorem listsUnchanged (hp : p.Prime) (T : Tower p) (φ : Integral p →+* T.Limit)
    (incl : ∀ a z (n : ℕ), listProjection p a z = n → listTowerProjection T a (φ z) = n)
    (P : listBase p N) (B : Coeff p b N) :
    mapSymbol ((listTowerProjection T 1).comp φ) (Signed.returnSymbol (listLifted P B)).det =
    mapSymbol ((listTowerProjection T 1).comp φ) (Signed.returnSymbol P).det := by sorry

theorem listsInputSize (p b m : ℕ) (N : Type) [Fintype N] :
    Nat.card (Residues p b m N) = p^(Fintype.card N ^ 2 * b * (m+1)) := by sorry

def tupleSize (z : listTuple) := (signs.map fun o => (z o).card).sum

omit [NeZero t] [Nonempty N] in
theorem listsLength (P : listBase p N) {z : listTuple} (h : listPresents b t m P z) (o : Sign) :
    (z o).card = Fintype.card N * (b*p^(order o.1)) := by sorry

omit [NeZero t] [Nonempty N] in
theorem listsTupleSize (P : listBase p N) {z : listTuple} (h : listPresents b t m P z) :
    tupleSize z = 2 * Fintype.card N * b * (1+p) := by sorry

/-- Inputs, distinct complete outputs and the number of entries of each output. -/
def ListRun (b t m : ℕ) (P : listBase p N) (inputs count entries : ℕ) :=
  Nat.card (Residues p b m N) = inputs ∧
  Nat.card {z // listFiniteImage b t m P z} = count ∧
  Nat.card {z // listImage b t m P z} = count ∧
  ∀ C : Residues p b m N, ∃! z, listPresents b t m (listLifted P (standard C)) z ∧
      tupleSize z = entries

omit [NeZero t] [Nonempty N] in
theorem listsRunOfCertificate [Fintype S] (P : listBase p N) {free ordered count : ℕ}
    (cert : ListCertificate p b t w P u v encode free ordered count) :
    ListRun b t m P (p^(Fintype.card N ^ 2 * b * (m+1))) count
      (2 * Fintype.card N * b * (1+p)) := by sorry

theorem listsTable :
    ListRun 3 3 2 listFirstP 512 12 18 ∧
    ListRun 7 7 1 listFirstP 16384 45 42 ∧
    ListRun 4 8 1 listThirdP 6561 3 32 ∧
    ListRun 3 3 0 listFourthP 4096 10 36 := by sorry

theorem listsComparisonSizes :
    ∃ a b c d i j k l : ℕ,
      ListRun 3 3 2 listFirstP a 12 i ∧ ListRun 7 7 1 listFirstP b 45 j ∧
      ListRun 4 8 1 listThirdP c 3 k ∧ ListRun 3 3 0 listFourthP d 10 l ∧
      (a+b+c+d) * signs.length = 110212 ∧ a*i + b*j + c*k + d*l = 1054752 := by sorry
end Size
end
end DucciClaims
