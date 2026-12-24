module
public import SampledTables
@[expose] public section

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
    (p:R i)^(n+2) ∣ f.value 1 w i a ↔ ∃ k, r = some (a,k) ∧ n ≤ k.val :=
  Ducci.LiftRealization.Family.value_record f nz d start inj w i a obs n le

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
      (if ∃ a, admitSign o a ∧ (p:R i)^(n+2) ∣ f.value 1 w i a then 1 else 0) :=
  Ducci.LiftRealization.Family.actual_table f nz d start inj weight admitSign w r hr o n le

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
        (if ∃ a, allow o a ∧ (p:R i)^(n.val+2) ∣ D x i a then 1 else 0))} :=
  Ducci.LiftRealization.Family.Sampling.table_frequency P weight allow D eval E

theorem sampleRestrictedValue {p : ℕ} [NeZero p] {S N E I C : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [DecidableEq E] [CommRing C]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    (f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → C)) K R)
    (φ : C →+* ZMod p) (red : f.reduce = coeffReduce φ)
    (U : Finset (Position N E)) (fixed : Matrix N N (E → C)) (x : U → C) (i : I) (a : S) :
    (f.A i a + p • f.B i a fixed + (p^1 : ℕ) • f.B i a (place U x)).det = f.value 1 (fixed + place U x) i a :=
  Ducci.LiftRealization.Family.restricted_value f φ red U fixed x i a

theorem sampleFreeRepresentatives {p : ℕ} {N E C : Type} [CommRing C]
    [IsDomain C] (nz : (p:C) ≠ 0)
    (φ : C →+* ZMod p) (ker : ∀ z : C, φ z = 0 → (p : C) ∣ z)
    (U : Finset (Position N E)) (lift : (U → ZMod p) → U → C)
    (hl : ∀ v, freeReduce U φ (lift v) = v) (n : ℕ) (w : U → C) :
    ∃! x : Fin n → (U → ZMod p), ∃ u, w = assemble p lift x + p^n • u :=
  Ducci.LiftRealization.Family.free_representatives nz φ ker U lift hl n w

theorem sampleRectangleValue {p b t : ℕ} [Fact p.Prime] {I L S N C : Type} {K R : I → Type}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
    {g : Grid p b t K L} (z : Signed g S C R)
    (A : Matrix N N (Polynomial (Polynomial C)))
    (B : Rectangle b t N C) (i : I) (a : S) :
    (z.matrixAt (A + p • Signed.expandBox B) i a).det = (z.matrixAt A i a +
        (p^1 : ℕ) • B.map (boxEval (z.incl i) (z.X i a) (z.Y i a))).det :=
  Ducci.LiftRealization.Signed.rectangle_value z A B i a

theorem sampleStripValue {p b t : ℕ} [Fact p.Prime] {I L S N C : Type} {K R : I → Type}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
    {g : Grid p b t K L} (z : Signed g S C R)
    (P : Matrix N N (Polynomial C))
    (B : Strip b N C) (i : I) (a : S) :
    (z.matrixAt (Signed.returnSymbol (P + p • Signed.expandLine B)) i a).det = (z.matrixAt (Signed.returnSymbol P) i a +
        (p^1 : ℕ) • (-(B.map (lineEval (z.incl i) (z.X i a))))).det :=
  Ducci.LiftRealization.Signed.strip_value z P B i a

theorem sampleReductionKernel {p : ℕ} (hp : p.Prime) (z : Integral p) (h : residueMap p z = 0) :
    (p : Integral p) ∣ z :=
  Ducci.LiftRealization.Family.reduction_kernel hp z h

theorem sampleFreeDigits {p : ℕ} [Fact p.Prime] {S N E I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [DecidableEq E] [∀ i, Field (K i)]
    [∀ i, CommRing (R i)]
    {f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → Integral p)) K R}
    (P : Sampling f) (red : f.reduce = coeffReduce (residueMap p))
    (U : Finset (Position N E)) (fixed : Matrix N N (E → Integral p))
    (n : ℕ) (w : U → Integral p) :
    ∃! x : Fin n → (U → ZMod p), ∃ u, w = assemble p (fun v j => ((v j).val : Integral p)) x + p^n • u :=
  Ducci.LiftRealization.Family.Sampling.free_digits P red U fixed n w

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
        ∃ u, w = v + p^n • u :=
  Ducci.LiftRealization.Family.Sampling.square P red U fixed D size full sq sep a
end DucciClaims
