module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Exhaustive lifts and the binary matrix experiment

Each free position has two matrix indices and one monomial index.
The determinant variations at the two time roots of the same spatial
root form a four-bit output. The joint experiment records signed
cancellations through precision m+2 at all four choices of orders.
-/
@[expose] public section
namespace Ducci
namespace LiftRealization
open Polynomial
noncomputable section
/-- Reduction of scalars to a field of characteristic p. -/
def scalarMap.{u_2} (p : ℕ) (L : Type u_2) [CommRing L] [CharP L p] : ZMod p →+* L :=
  ZMod.castHom (dvd_refl p) L
abbrev Strip.{u_5,u_6} (b : ℕ) (N : Type u_5) (R : Type u_6) := Matrix N N (Fin b → R)
section
variable {b t : ℕ}
def lineEval.{u_5,u_6} {R : Type u_5} {F : Type u_6} [CommRing R] [CommRing F] (φ : R →+* F) (x : F)
    (a : Fin b → R) : F :=
  ∑ e, φ (a e) * x^e.val
end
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
namespace Ducci.LiftRealization.Family
noncomputable section
variable {p : ℕ} [NeZero p] {S N E I C : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [DecidableEq E] [CommRing C]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    (f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → C)) K R)
/-- First fix any coefficients at their specified values. Then vary only
the chosen coordinates. There is no dependence of the Jacobian on this fixing. -/
def restrict (φ : C →+* ZMod p) (red : f.reduce = coeffReduce φ)
    (U : Finset (Position N E)) (fixed : Matrix N N (E → C)) :
    Family p S N (U → ZMod p) (U → C) K R where
  red := f.red
  kernel := f.kernel
  reduce := freeReduce U φ
  onto v := ⟨fun j => ((v j).val : C), funext fun j =>
    (map_natCast φ _).trans (ZMod.natCast_zmod_val _)⟩
  A i s := f.A i s + p • f.B i s fixed
  B i s := (f.B i s).comp (place U)
  F := columns f.F U
  linear i s w := by
    have rm : (f.red i).mapMatrix (f.A i s + p • f.B i s fixed) =
        (f.red i).mapMatrix (f.A i s) := by
      ext a b
      change f.red i (f.A i s a b + p • f.B i s fixed a b) = _
      have z : f.red i p = 0 := (f.kernel i _).mpr dvd_rfl
      rw [nsmul_eq_mul,map_add,map_mul,z,zero_mul,add_zero]
      rfl
    have e : coeffReduce φ (place U w) = place U (freeReduce U φ w) := by
      ext a b u
      by_cases h : (a,b,u) ∈ U <;> simp [coeffReduce,place,freeReduce,h]
    rw [rm,AddMonoidHom.comp_apply,f.linear,red,e]
    rfl
end
def selected.{u_1} {m : ℕ} {S : Type u_1} (s : S) (r : LiftChoice S m) := ∃ k, r = some (s,k)
end Ducci.LiftRealization.Family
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

def positions : List Pos := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),
  (1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2)]

def basis (x : Pos) : Input := Matrix.of fun i j e => if (i,j,e) = x then 1 else 0

def col (x : Pos) := digit (basis x)

def vectors : List Output :=
  [((0,1),(0,0)),((1,1),(0,0)),((1,0),(0,0)),0,0,0,
   ((1,0),(1,0)),((0,1),(0,1)),((1,1),(1,1)),((0,0),(0,1)),((0,0),(1,1)),((0,0),(1,0))]

/-- The nonempty subset sums of a given list of binary columns. -/
def sums : List Output → List Output
  | [] => []
  | x :: l => x :: (sums l ++ (sums l).map (x + ·))

def good (l : List Output) := !(sums l).contains 0

def get (B : Input) (p : Pos) := B p.1 p.2.1 p.2.2
def accepted : List (List Pos) :=
  (positions.sublistsLen 4).filter (good ∘ List.map col)
section Residue
variable {K : Type*} [Field K] [CharP K 2]

def pointMatrix (x : K) : Matrix (Fin 2) (Fin 2) K := !![1+x,1;0,x+x^2]

def block (x y : K) := y • (1 : Matrix (Fin 2) (Fin 2) K) - pointMatrix x
def atRoot (x : K) (v : Digit) : K :=
  scalarMap 2 K v.1 + scalarMap 2 K v.2 * x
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

namespace DucciClaims
open Ducci Ducci.LiftRealization Ducci.LiftTable Function
theorem ltColumnsExact : positions.map col = vectors := by sorry
theorem ltAllPositions : positions.Nodup ∧ ∀ i : Pos, i ∈ positions := by sorry
theorem ltChecksum :
    ((List.sublistsLen 4 vectors).filter good).length = 81 := by sorry
theorem ltSumsIff (l : List Pos) (v : Output) :
    v ∈ sums (l.map col) ↔
    ∃ t : List Pos, t.Sublist l ∧ t ≠ [] ∧ digit (t.map basis).sum = v := by sorry
theorem ltReadSum {l : List Pos} (nd : l.Nodup) (p : Pos) :
    get (l.map basis).sum p = if p ∈ l then (1:Bit) else 0 := by sorry
theorem ltPlaceAt {U : Finset Pos} (v : U → Bit) (p : Pos) :
    get (place U v) p = if h : p ∈ U then v ⟨p,h⟩ else 0 := by sorry
theorem ltFromSupport {l : List Pos} (nd : l.Nodup) (v : l.toFinset → Bit) :
    ∃ t : List Pos, t.Sublist l ∧ (t.map basis).sum = place l.toFinset v := by sorry
theorem ltGoodIff {l : List Pos} (nd : l.Nodup) :
    good (l.map col) = true ↔ Injective (columns digit l.toFinset) := by sorry
theorem ltFullIff {l : List Pos} (nd : l.Nodup) (len : l.length = 4) :
    good (l.map col) = true ↔ Surjective (columns digit l.toFinset) := by sorry
theorem ltMapFour (l : List Pos) (k : ℕ) :
    (l.sublistsLen k).map (List.map col) = (l.map col).sublistsLen k := by sorry
theorem ltRestore {l t : List Pos} (nd : l.Nodup) (sub : t.Sublist l) :
    l.filter (fun x => decide (x ∈ t.toFinset)) = t := by sorry
theorem ltAcceptedLength : accepted.length = 81 := by sorry
theorem ltSetsExact :
    Nat.card {U : Finset Pos // U.card = 4 ∧ Surjective (columns digit U)} = 81 := by sorry
section Residue
variable {K : Type*} [Field K] [CharP K 2]
theorem ltDoubleZero (z : K) : z + z = 0 := by sorry
theorem ltNegative (z : K) : -z = z := by sorry
theorem ltCube {x : K} (eq : x^3 = 1) (ne : x ≠ 1) :
    x^2 = 1+x ∧ x+x^2 = 1 ∧ x ≠ 0 := by sorry
omit [CharP K 2] in
theorem ltDeterminant (x y : K) : (block x y).det = (y-(1+x))*(y-(x+x^2)) := by sorry
theorem ltResidueGrid (x y : K) (hx : x^3 = 1) (hy : y^3 = 1) :
    (block x y).det = 0 ↔ x ≠ 1 ∧ (y = x^2 ∨ y = 1) := by sorry
theorem ltSlopes {x : K} (hx : x^3 = 1) (ne : x ≠ 1) :
    let P := (1+Polynomial.X : Polynomial K)
    let Q := (Polynomial.X+Polynomial.X^2 : Polynomial K)
    P.eval x = x^2 ∧ Q.eval x = 1 ∧ x^2 ≠ 1 ∧
    x * P.derivative.eval x / P.eval x = x/(1+x) ∧
    x * Q.derivative.eval x / Q.eval x = x ∧
    x/(1+x) ∉ Set.range (scalarMap 2 K) ∧ x ∉ Set.range (scalarMap 2 K) := by sorry
theorem ltAtRootAdd (x : K) (u v : Digit) : atRoot x (u+v) = atRoot x u + atRoot x v := by sorry
theorem ltLineRaw {x : K} (h : x^2 = 1+x) (v : Fin 3 → Bit) :
    lineEval (scalarMap 2 K) x v = atRoot x (raw v) := by sorry
theorem ltLineRotated {x : K} (h : x^2 = 1+x) (v : Fin 3 → Bit) :
    x * lineEval (scalarMap 2 K) x v = atRoot x (rotated v) := by sorry
theorem ltMatrixDigit {x : K} (hx : x^3 = 1) (ne : x ≠ 1) (B : Input) :
    (variation x (x^2) B,variation x 1 B) =
      (atRoot x (digit B).1,atRoot x (digit B).2) := by sorry
theorem ltRootBijective (size : Nat.card K = 4)
    {x : K} (hx : x^3 = 1) (ne : x ≠ 1) : Bijective (atRoot x) := by sorry
theorem ltMatrixSets (size : Nat.card K = 4)
    {x : K} (hx : x^3 = 1) (ne : x ≠ 1) :
    Nat.card {U : Finset Pos // U.card = 4 ∧
      Surjective (fun v : U → Bit =>
        (variation x (x^2) (place U v),variation x 1 (place U v)))} = 81 := by sorry
end Residue
theorem ltDigitOnto : Surjective digit := by sorry
theorem ltInputSize : Nat.card Input = 4096 := by sorry
theorem ltDigitFibres (z : Output) : Nat.card {B // digit B = z} = 256 := by sorry
theorem ltEqualFibres {K : Type*} [Field K] [CharP K 2] (size : Nat.card K = 4)
    {x : K} (hx : x^3 = 1) (ne : x ≠ 1) (y : K × K) :
    Nat.card {B : Input // (variation x (x^2) B,variation x 1 B) = y} = 256 := by sorry
theorem ltDigitEvent (U : Finset Pos) (fixed : Output) :
    Nat.card {v // columns digit U v = fixed} * 16 = 2^U.card ↔
      Surjective (columns digit U) := by sorry
theorem ltSizes :
    Nat.card (Strip 3 (Fin 1) (ZMod (2^3))) = 512 ∧
    Nat.card (Strip 7 (Fin 1) (ZMod (2^2))) = 16384 ∧
    Nat.card (Strip 4 (Fin 1) (ZMod (3^2))) = 6561 ∧
    Nat.card Input = 4096 ∧ Nat.card (Pos → Option Bit) = 3^12 ∧
    Nat.card (Finset.powersetCard 4 (Finset.univ : Finset Pos)) = 495 ∧
    4*(512+16384+6561+4096) = 110212 ∧
    512*2*(3+6)+16384*2*(7+14)+6561*2*(4+12)+4096*2*(6+12) = 1054752 := by sorry
theorem ltChoicesIff (m Q : ℕ) (sg : List Sign) (r : Rec m) :
    r ∈ choices m Q sg ↔
      (r = none ∨ ∃ a ∈ sg, ∃ j, r = some (a,j)) ∧ 0 < liftMultiplicity Q sg.length r := by sorry
theorem ltDistinctChoices (m Q : ℕ) (sg : List Sign) (nd : sg.Nodup) :
    (choices m Q sg).Nodup := by sorry
theorem ltLiftRows :
    rowTotals 2 4 4 2 (oneRow 2 4 signs) = (512,12,12) ∧
    rowTotals 3 8 4 2 (twoRow 1 8) = (16384,81,45) ∧
    rowTotals 2 9 1 9 (oneRow 1 9 [(false,false)]) = (6561,3,3) ∧
    rowTotals 2 4 4 256 (twoRow 0 4) = (4096,16,10) := by sorry
theorem ltEqualPairs :
    (twoRow 0 4).length = 16 ∧
    (twoRow 0 4).all (fun rs => decide
      (256 * (rs.map (liftMultiplicity 4 4)).prod = 256)) ∧
    Nat.choose 10 2 = 45 := by sorry
section MatrixLaw
variable {K C : Type} [Field K] [CharP K 2] [CommRing C] {R : Bool → Type}
  [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
  {f : Family 2 Sign (Fin 2) Input (Strip 3 (Fin 2) C) (fun _ : Bool => K) R}
  {x : K} (size : Nat.card K = 4) (hx : x^3 = 1) (ne : x ≠ 1)
  (eval : ∀ B, (f.F B false,f.F B true) = (variation x (x^2) B,variation x 1 B))

include size hx ne eval
omit [∀ i, IsDomain (R i)] in
theorem ltActualFull : Surjective f.F := by sorry
omit [∀ i, IsDomain (R i)] in
theorem ltActualSets :
    Nat.card {U : Finset Pos // U.card = 4 ∧ Surjective (columns f.F U)} = 81 := by sorry
variable [Fintype K] (P : Family.Sampling f)
theorem ltSignCount (r : Bool → Sign) :
    Nat.card {v : Fin 1 → Input // P.outcome v
      (fun i => (some (r i,0) : LiftChoice Sign 0))} = 256 := by sorry
variable (φ : C →+* Bit) (red : f.reduce = coeffReduce φ)

section FreeDigits
variable {p : ℕ} [NeZero p]
  {g : Family p Sign (Fin 2) (Strip 3 (Fin 2) (ZMod p)) (Strip 3 (Fin 2) C) (fun _ : Bool => K) R}
  (Q : Family.Sampling g) (ψ : C →+* ZMod p) (compat : g.reduce = coeffReduce ψ)

/-- Restricted sampling written out from the fixed part and the free coefficient digits. -/
noncomputable def ltFrequency (m : ℕ) (fixed : Strip 3 (Fin 2) C) (U : Finset Pos)
    (E : (Bool → Rec m) → Prop) :=
  Nat.card {v : Fin (m+1) → U → ZMod p //
    ∃ r, (∀ i, (g.restrict ψ compat U fixed).observed
      (assemble p (fun a : U → ZMod p => fun j => ((a j).val : C)) v) i (r i)) ∧ E r}

def ltSameLaw (m : ℕ) (fixed : Strip 3 (Fin 2) C) (U : Finset Pos) :=
  ∀ E : (Sign → ℕ → ℕ) → Prop,
    ltFrequency ψ compat m fixed U (E ∘ Family.table (fun _ => 2) admitsSign) *
      Nat.card (Fin (m+1) → Strip 3 (Fin 2) (ZMod p)) =
    Q.frequency (m := m) (E ∘ Family.table (fun _ => 2) admitsSign) * Nat.card (Fin (m+1) → U → ZMod p)
end FreeDigits
theorem ltTestLaw (m : ℕ) (fixed : Strip 3 (Fin 2) C) (U : Finset Pos) :
    (ltSameLaw P φ red m fixed U ↔ Surjective (columns f.F U)) ∧
    (ltFrequency φ red m fixed U
        (fun r => ∀ i, Family.selected (false,false) (r i)) * 16 =
        Nat.card (Fin (m+1) → U → Bit) ↔ ltSameLaw P φ red m fixed U) := by sorry
theorem ltLawSets (m : ℕ) (fixed : Strip 3 (Fin 2) C) :
    Nat.card {U : Finset Pos // U.card = 4 ∧ ltSameLaw P φ red m fixed U} = 81 := by sorry
end MatrixLaw

section MatrixReductions
variable {K C : Type} [Field K] [CharP K 2] [CommRing C] {R : Bool → Type}
  [∀ i, CommRing (R i)]
  {f : Family 2 Sign (Fin 2) Input (Strip 3 (Fin 2) C) (fun _ : Bool => K) R}
  {x : K}

/-- Reduction of the displayed matrix and of its variable part at each of the two roots. -/
def ltReduces (f : Family 2 Sign (Fin 2) Input (Strip 3 (Fin 2) C) (fun _ : Bool => K) R)
    (x : K) :=
  (∀ i, (f.red i).mapMatrix (f.A i (false,false)) = block x (if i then 1 else x^2)) ∧
    ∀ i W, (f.red i).mapMatrix (f.B i (false,false) W) =
      -((f.reduce W).map (lineEval (scalarMap 2 K) x))
theorem ltExtract (h : ltReduces f x) (B : Input) :
    (f.F B false,f.F B true) = (variation x (x^2) B,variation x 1 B) := by sorry
variable [∀ i, IsDomain (R i)] [Fintype K]
theorem ltMatrixLaw (size : Nat.card K = 4) (hx : x^3 = 1) (ne : x ≠ 1)
    (h : ltReduces f x) (P : Family.Sampling f) (φ : C →+* Bit) (red : f.reduce = coeffReduce φ)
    (m : ℕ) (fixed : Strip 3 (Fin 2) C) :
    Surjective f.F ∧
    Nat.card {U : Finset Pos // U.card = 4 ∧ Surjective (columns f.F U)} = 81 ∧
    (∀ r : Bool → Sign, Nat.card {v : Fin 1 → Input // P.outcome v
      (fun i => (some (r i,0) : LiftChoice Sign 0))} = 256) ∧
    (∀ U : Finset Pos,
      (ltSameLaw P φ red m fixed U ↔ Surjective (columns f.F U)) ∧
      (ltFrequency φ red m fixed U (fun r => ∀ i, Family.selected (false,false) (r i)) * 16 =
        Nat.card (Fin (m+1) → U → Bit) ↔ ltSameLaw P φ red m fixed U)) ∧
    Nat.card {U : Finset Pos // U.card = 4 ∧ ltSameLaw P φ red m fixed U} = 81 := by sorry
end MatrixReductions
end DucciClaims
