module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
/-!
# Coefficient samples and determinant tables
Digit vectors parametrize coefficient changes. A record is empty if no
signed determinant is divisible by p². Otherwise its index counts the
additional divisible powers of p through the given cap.
-/
@[expose] public section
namespace Ducci
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
namespace Grid
noncomputable section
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
section
variable {b t : ℕ}
/-- The residue fields are embedded in a single splitting field. The
disjointness test compares each representative with all conjugates. -/
structure Grid.{u_4,u_5,u_6} (p b t : ℕ) {I : Type u_4} (K : I → Type u_5) [∀ i, Field (K i)]
    (L : Type u_6) [Field L] where
  hb : ¬ p ∣ b
  ht : ¬ p ∣ t
  d : I → ℕ
  hd : ∀ i, 0 < d i
  fixed : ∀ i (z : K i), z^(p^d i) = z
  embed : ∀ i, K i →+* L
  x : ∀ i, K i
  y : ∀ i, K i
  hx : ∀ i, x i ^ b = 1
  hy : ∀ i, y i ^ t = 1
  disjoint : ∀ i j (k : Fin (d j)),
    embed i (x i) = embed j (x j) ^ (p^k.val) →
    embed i (y i) = embed j (y j) ^ (p^k.val) → i = j ∧ k.val = 0
def boxEval.{u_4,u_5} {R : Type u_4} {F : Type u_5} [CommRing R] [CommRing F] (φ : R →+* F) (x y : F)
    (a : Fin b × Fin t → R) : F :=
  ∑ e, φ (a e) * x^e.1.val * y^e.2.val
def lineEval.{u_5,u_6} {R : Type u_5} {F : Type u_6} [CommRing R] [CommRing F] (φ : R →+* F) (x : F)
    (a : Fin b → R) : F :=
  ∑ e, φ (a e) * x^e.val
end
section Specialization
variable {p b t : ℕ} {I L S N C : Type*} {K R : I → Type*}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]

/-- Signed evaluation points over the chosen representatives. -/
structure Signed (g : Grid p b t K L) (S C : Type*) [CommRing C] (R : I → Type*)
    [∀ i, CommRing (R i)] where
  red : ∀ i, R i →+* K i
  kernel : ∀ i z, red i z = 0 ↔ (p : R i) ∣ z
  coeff : C →+* ZMod p
  incl : ∀ i, C →+* R i
  comm : ∀ i z, red i (incl i z) = scalarMap p (K i) (coeff z)
  X : ∀ i, S → R i
  Y : ∀ i, S → R i
  xred : ∀ i s, red i (X i s) = g.x i
  yred : ∀ i s, red i (Y i s) = g.y i

def coeffReduce {T : Type*} (φ : C →+* ZMod p) :
    Matrix N N (T → C) →+ Matrix N N (T → ZMod p) where
  toFun M := Matrix.of fun r s u => φ (M r s u)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
end Specialization

namespace Signed
open Polynomial
variable {p b t : ℕ} {I L S N C : Type*} {K R : I → Type*}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
    {g : Grid p b t K L} (z : Signed g S C R)

def matrixAt (A : Matrix N N (Polynomial (Polynomial C))) (i : I) (s : S) :=
  (atPair (z.incl i) (z.X i s) (z.Y i s)).mapMatrix A
end Signed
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
namespace Family
variable {p : ℕ} [NeZero p] {S N E I C : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [DecidableEq E] [CommRing C]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]

def freeReduce (U : Finset (Position N E)) (φ : C →+* ZMod p) :
    (U → C) →+ (U → ZMod p) where
  toFun x j := φ (x j)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
end Family
end
end LiftRealization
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

namespace DucciClaims
open Ducci Ducci.Grid Ducci.LiftRealization Ducci.LiftRealization.Family
open scoped Classical
noncomputable section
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

end

theorem sampleValueRecord {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    (f : Family p S N V W K R) (nz : ∀ i, (p : R i) ≠ 0)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s)))
    (w : W) (i : I) (a : S) {r : LiftChoice S m} (obs : f.observed w i r)
    (n : ℕ) (le : n ≤ m) :
    (p:R i)^(n+2) ∣ f.value 1 w i a ↔ ∃ k, r = some (a,k) ∧ n ≤ k.val := by sorry

theorem sampleActualTable {p m : ℕ} {S N V W I O : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    (f : Family p S N V W K R) (nz : ∀ i, (p : R i) ≠ 0)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s))) [Fintype I]
    (weight : I → ℕ) (admitSign : O → S → Prop)
    (w : W) (r : I → LiftChoice S m) (hr : ∀ i, f.observed w i (r i))
    (o : O) (n : ℕ) (le : n ≤ m) :
    table weight admitSign r o n = ∑ i, weight i *
      (if ∃ a, admitSign o a ∧ (p:R i)^(n+2) ∣ f.value 1 w i a then 1 else 0) := by sorry

theorem sampleTableFrequency {p m : ℕ} {S N I V W O : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W] [Fintype I]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Sampling f)
    (weight : I → ℕ) (allow : O → S → Prop)
    (D : (Fin (m+1) → V) → ∀ i, S → R i)
    (eval : ∀ x i a, D x i a = f.value 1 (assemble p P.lift x) i a)
    (E : (O → Fin (m+1) → ℕ) → Prop) :
    P.frequency (fun r : I → LiftChoice S m => E (fun o n => table weight allow r o n.val)) =
      Nat.card {x : Fin (m+1) → V // E (fun o n => ∑ i, weight i *
        (if ∃ a, allow o a ∧ (p:R i)^(n.val+2) ∣ D x i a then 1 else 0))} := by sorry

theorem sampleRestrictedValue {p : ℕ} [NeZero p] {S N E I C : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [DecidableEq E] [CommRing C]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    (f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → C)) K R)
    (φ : C →+* ZMod p) (red : f.reduce = coeffReduce φ)
    (U : Finset (Position N E)) (fixed : Matrix N N (E → C)) (x : U → C) (i : I) (a : S) :
    (f.A i a + p • f.B i a fixed + (p^1 : ℕ) • f.B i a (place U x)).det = f.value 1 (fixed + place U x) i a := by sorry

theorem sampleFreeRepresentatives {p : ℕ} {N E C : Type} [CommRing C]
    [IsDomain C] (nz : (p:C) ≠ 0)
    (φ : C →+* ZMod p) (ker : ∀ z : C, φ z = 0 → (p : C) ∣ z)
    (U : Finset (Position N E)) (lift : (U → ZMod p) → U → C)
    (hl : ∀ v, freeReduce U φ (lift v) = v) (n : ℕ) (w : U → C) :
    ∃! x : Fin n → (U → ZMod p), ∃ u, w = assemble p lift x + p^n • u := by sorry

theorem sampleRectangleValue {p b t : ℕ} [Fact p.Prime] {I L S N C : Type} {K R : I → Type}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
    {g : Grid p b t K L} (z : Signed g S C R)
    (A : Matrix N N (Polynomial (Polynomial C)))
    (B : Rectangle b t N C) (i : I) (a : S) :
    (z.matrixAt (A + p • Signed.expandBox B) i a).det = (z.matrixAt A i a +
        (p^1 : ℕ) • B.map (boxEval (z.incl i) (z.X i a) (z.Y i a))).det := by sorry

theorem sampleStripValue {p b t : ℕ} [Fact p.Prime] {I L S N C : Type} {K R : I → Type}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
    {g : Grid p b t K L} (z : Signed g S C R)
    (P : Matrix N N (Polynomial C))
    (B : Strip b N C) (i : I) (a : S) :
    (z.matrixAt (Signed.returnSymbol (P + p • Signed.expandLine B)) i a).det = (z.matrixAt (Signed.returnSymbol P) i a +
        (p^1 : ℕ) • (-(B.map (lineEval (z.incl i) (z.X i a))))).det := by sorry

theorem sampleReductionKernel {p : ℕ} (hp : p.Prime) (z : Integral p) (h : residueMap p z = 0) :
    (p : Integral p) ∣ z := by sorry

theorem sampleFreeDigits {p : ℕ} [Fact p.Prime] {S N E I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [DecidableEq E] [∀ i, Field (K i)]
    [∀ i, CommRing (R i)]
    {f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → Integral p)) K R}
    (P : Sampling f) (red : f.reduce = coeffReduce (residueMap p))
    (U : Finset (Position N E)) (fixed : Matrix N N (E → Integral p))
    (n : ℕ) (w : U → Integral p) :
    ∃! x : Fin n → (U → ZMod p), ∃ u, w = assemble p (fun v j => ((v j).val : Integral p)) x + p^n • u := by sorry

theorem sampleSquare {p : ℕ} [Fact p.Prime] {S N E I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [DecidableEq E] [∀ i, Field (K i)]
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → Integral p)) K R}
    (P : Sampling f) (red : f.reduce = coeffReduce (residueMap p))
    (U : Finset (Position N E)) (fixed : Matrix N N (E → Integral p))
    (D : ℕ) (size : Nat.card (∀ i, K i) = p^D)
    (full : Function.Surjective (columns f.F U)) (sq : D = U.card)
    (sep : ∀ i (z : R i), (∀ n : ℕ, (p : R i)^n ∣ z) → z = 0) (a : I → S) :
    ∃ T : (U → Integral p) ≃ (∀ i, R i),
      (∀ w i, f.value 1 (fixed + place U w) i (a i) = p * T w i) ∧
      ∀ n : ℕ, ∀ w v, (∀ i, (p : R i)^n ∣ T w i - T v i) ↔
        ∃ u, w = v + p^n • u := by sorry
end DucciClaims
