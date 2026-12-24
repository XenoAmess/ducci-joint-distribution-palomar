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
# Recovering Smith exponents from polynomial gcds

The words are labelled and cyclic. The symbol of the integral return is
(1+X)^d - 1 modulo X^n - 1. A finite exponent is encoded by some k,
and an infinite exponent by none. In the polynomial run, index i
corresponds to the gcd at level i+1. The input polynomials may be
arbitrary representatives at the indicated finite precisions.

The reduced resultant is the determinant of multiplication by the
second reduced polynomial on the quotient by the first, in the power
basis. Integer diagonal entries are nonnegative and the nonzero entries
are arranged in divisibility order.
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
/-- A zero entry is encoded by `none`, including over the inverse limit. -/
def limitEntry.{u_3} (R : Type u_3) [CommRing R] (p : ℕ) (e : Option ℕ) : R :=
  match e with
  | none => 0
  | some k => p^k
end
end Grid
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
section Counting
variable {p b t : ℕ}

abbrev primeField (hp : p.Prime) : Field (ZMod p) :=
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  Field.ofIsUnitOrEqZero (fun x => or_iff_not_imp_right.mpr (Tower.scalar_unit hp x))


end Counting
/-- The positive entries of a base Smith list, retaining infinities. -/
def IsBase (p b t : ℕ) (C : Exponents) : Prop :=
  some 0 ∉ C ∧ ∀ a, fixedCount (p^a) b t = p^truncMass a C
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
end
end Grid

namespace UniformReturn
noncomputable section
open Grid Polynomial
variable {p : ℕ}
local instance residueField (T : Tower p) : Field (T.R 1) := T.field.toField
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

namespace BaseRecovery
noncomputable section
open Grid Polynomial UniformReturn
variable {p b t : ℕ}
def spatial (R : Type) [CommRing R] (b : ℕ) : R[X] := X^b - 1
def temporal (R : Type) [CommRing R] (t : ℕ) : R[X] := (1+X)^t - 1
def above (j : ℕ) (C : OddReturn.Exponents) :=
  ((C : Multiset (Option ℕ)).filter (fun e => j ≤ e.getD j)).card
def singular (n d : ℕ) : Prop := 3 ∣ n ∧ 6 ∣ d
instance singularDecidable (n d : ℕ) : Decidable (singular n d) := by unfold singular; infer_instance

def common (R : Type) [CommRing R] (n d : ℕ) : R[X] :=
  if singular n d then X^2+X+1 else 1
abbrev Both (F G : ℤ[X]) := ℤ[X] ⧸ Ideal.span {F,G}
abbrev Single (F : ℤ[X]) := ℤ[X] ⧸ Ideal.span {F}
abbrev mkBoth (F G : ℤ[X]) : ℤ[X] →+* Both F G := Ideal.Quotient.mk _

variable {n d : ℕ}
def integerStep (x : ZMod n → ℤ) := fun j => x j + x (j+1)

def Diagonal (n d : ℕ) (xs : List ℕ) : Prop :=
  xs.length = n ∧
    ∃ u v : (ZMod n → ℤ) ≃+ (Fin xs.length → ℤ),
      ∀ x i, v (integerStep^[d] x - x) i = (xs.get i:ℤ) * u x i
def exponent (p m : ℕ) := if m=0 then (none : Option ℕ) else some (m.factorization p)
def sortedFinite (xs : List (Option ℕ)) : List ℕ :=
  (xs.filterMap id).mergeSort fun a b => decide (a ≤ b)

def rebuild (R k z : ℕ) (E : ℕ → List (Option ℕ)) : List ℕ :=
  (List.ofFn fun i : Fin k =>
    ∏ p ∈ R.primeFactors, p ^ ((sortedFinite (E p))[i.val]?.getD 0)) ++ List.replicate z 0
def indexDistance (i j : ℕ) := i-j+(j-i)
abbrev VectorZ (k : ℕ) := Fin k → ℤ
abbrev mkSingle (F : ℤ[X]) : ℤ[X] →+* Single F := Ideal.Quotient.mk _
def multiply (F G : ℤ[X]) : Single F →+ Single F :=
  AddMonoidHom.mk' (fun x => mkSingle F G * x) (fun _ _ => mul_add _ _ _)
def reducedF (n d : ℕ) := spatial ℤ n /ₘ common ℤ n d
def reducedG (n d : ℕ) := temporal ℤ d /ₘ common ℤ n d

end
end BaseRecovery
end Ducci

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.UniformReturn Ducci.BaseRecovery Polynomial
open Ducci.OddReturn (Exponents IsBase)
variable {p b t n d k z : ℕ}

def baseStep {p n : ℕ} (x : ZMod n → Integral p) : ZMod n → Integral p :=
  fun i => x i + x (i+1)

def baseProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

def baseReduce (p : ℕ) : Integral p →+* ZMod p :=
  (ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)).comp (baseProjection p 1)

def baseActual (p n d : ℕ) (xs : Exponents) : Prop :=
  Profile p n d xs ∧
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (baseStep^[d] x - x) i =
        limitEntry (Integral p) p (xs.get i) * u x i

open scoped Classical in
def baseSmithList (p n d : ℕ) : Exponents :=
  if h : ∃ xs, baseActual p n d xs then h.choose else []
abbrev RingAt (p b : ℕ) := (Integral p)[X] ⧸ Ideal.span {spatial (Integral p) b}

def reduce (p b : ℕ) : (Integral p)[X] →+* RingAt p b := Ideal.Quotient.mk _
def scalar (p b : ℕ) : Integral p →+* RingAt p b := (reduce p b).comp Polynomial.C
def coord (p b : ℕ) : RingAt p b := reduce p b X
def seed (p b t : ℕ) : RingAt p b := reduce p b (temporal (Integral p) t)

/-- The substituted endomorphism fixes the scalars. -/
def baseLift (φ : RingAt p b →+* RingAt p b) : Prop :=
  (∀ x, φ (scalar p b x) = scalar p b x) ∧ φ (coord p b) = (coord p b)^p

/-- The operation is specified by its integral equation. -/
def baseOperation (δ : RingAt p b → RingAt p b) : Prop :=
  ∃ φ : RingAt p b →+* RingAt p b, baseLift φ ∧ ∀ u, φ u - u^p = p * δ u

/-- Computation through level N+1, discarding one digit at each step. -/
def baseInput (δ : RingAt p b → RingAt p b) (t N : ℕ)
    (P : ℕ → (Integral p)[X]) : Prop :=
  (p:RingAt p b)^(N+1) ∣ reduce p b (P 0) - seed p b t ∧
  ∀ i < N, (p:RingAt p b)^(N-i) ∣ reduce p b (P (i+1)) - δ (reduce p b (P i))

/-- The first gcd has index zero. -/
def baseRun (hp : p.Prime) (b : ℕ) (P : ℕ → (Integral p)[X]) : ℕ → (ZMod p)[X] :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  Nat.rec (EuclideanDomain.gcd (X^b-1) ((P 0).map (baseReduce p))) (fun i H =>
    EuclideanDomain.gcd H ((P (i+1)).map (baseReduce p)))

/-- The additive power basis in the quotient by a monic polynomial. -/
def basePowerBasis {F : ℤ[X]} (e : VectorZ F.natDegree ≃+ Single F) : Prop :=
  ∀ x, e x = mkSingle F (∑ i, Polynomial.C (x i) * X ^ i.val)

/-- The determinant formula for a monic resultant. -/
def baseResultant {F : ℤ[X]} (e : VectorZ F.natDegree ≃+ Single F) (G : ℤ[X]) : ℤ :=
  (LinearMap.toMatrix' ((e.symm.toAddMonoidHom.comp (multiply F G)).comp
    e.toAddMonoidHom).toIntLinearMap).det


theorem baseFrobenius (p b : ℕ) :
    ∃! φ : RingAt p b →+* RingAt p b, baseLift φ := by sorry

theorem baseDelta (hp : p.Prime) (b : ℕ) [NeZero b] :
    Function.Injective (fun u : RingAt p b => (p:RingAt p b)*u) ∧
    ∃! δ : RingAt p b → RingAt p b, baseOperation δ := by sorry

theorem basePrecision (hp : p.Prime) [NeZero b] {δ : RingAt p b → RingAt p b}
    (h : baseOperation δ) (u v : RingAt p b) (j a : ℕ)
    (hu : (p:RingAt p b)^(a+j) ∣ u-v) :
    (p:RingAt p b)^a ∣ δ^[j] u - δ^[j] v := by sorry

theorem basePrimeProfile (hp : p.Prime) [NeZero n] [NeZero d] :
    baseActual p n d (baseSmithList p n d) := by sorry

theorem baseListExists (hp : p.Prime) [NeZero b] [NeZero t] :
    let L := (baseSmithList p b t).filter (· != some 0)
    IsBase p b t L ∧ ∀ C, IsBase p b t C → List.Perm L C := by sorry

theorem baseInputExists (hp : p.Prime) [NeZero b] {δ : RingAt p b → RingAt p b}
    (h : baseOperation δ) (t : ℕ) :
    ∃ P : ℕ → (Integral p)[X], P 0 = temporal (Integral p) t ∧
      (∀ j, reduce p b (P j) = δ^[j] (seed p b t)) ∧ ∀ N, baseInput δ t N P := by sorry

theorem baseInputIndependence (hp : p.Prime) [NeZero b] {δ : RingAt p b → RingAt p b}
    (h : baseOperation δ) (t N : ℕ) (P Q : ℕ → (Integral p)[X])
    (hP : baseInput δ t N P) (hQ : baseInput δ t N Q) :
    ∀ j ≤ N, (baseRun hp b P j).natDegree = (baseRun hp b Q j).natDegree := by sorry

theorem baseGcdDegrees (hp : p.Prime) (odd : p ≠ 2) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) {C : Exponents} (hc : IsBase p b t C)
    {δ : RingAt p b → RingAt p b} (h : baseOperation δ) (N : ℕ)
    (P : ℕ → (Integral p)[X]) (hP : baseInput δ t N P) :
    ∀ j ≤ N, above (j+1) C = (baseRun hp b P j).natDegree := by sorry

theorem baseTermination (hp : p.Prime) (odd : p ≠ 2) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) {C : Exponents} (hc : IsBase p b t C)
    {δ : RingAt p b → RingAt p b} (h : baseOperation δ) :
    let r := if singular b t then 2 else 0
    C.count none = r ∧ ∃ a, ∀ N (P : ℕ → (Integral p)[X]), baseInput δ t N P →
      ∀ i ≤ N, let H := baseRun hp b P
        above (i+1) C = (H i).natDegree ∧
        (i+1 ≤ N → C.count (some (i+1)) = (H i).natDegree - (H (i+1)).natDegree) ∧
        ((H i).natDegree = r ↔ ∀ k, some k ∈ C → k ≤ i) ∧
        (a ≤ i → (H i).natDegree = r) := by sorry

theorem baseEvaluation (hp : p.Prime) [NeZero b] (T : Tower p)
    (φ : RingAt p b →+* RingAt p b) (hφ : baseLift φ)
    {δ : RingAt p b → RingAt p b} (h : baseOperation δ) :
    Nonempty (SectionLift T) ∧ ∀ (L : SectionLift T) (x : T.R 1), x^b = 1 →
      ∃ (f : Integral p →+* T.Limit) (σ : T.Limit ≃+* T.Limit)
        (g : RingAt p b →+* T.Limit),
        Function.Injective f ∧ (∀ a, σ (f a) = f a) ∧
        (∀ y, σ (L.val y) = L.val y^p) ∧
        (∀ P, g (reduce p b P) = P.eval₂ f (L.val x)) ∧
        ∀ u, g (φ u) = σ (g u) ∧ (g u = 0 → g (δ u) = 0) ∧
          ∀ j : ℕ,
            ((p:T.Limit)^(j+1) ∣ g u ↔ (p:T.Limit) ∣ g u ∧ (p:T.Limit)^j ∣ g (δ u)) ∧
            ((p:T.Limit)^(j+1) ∣ g u ↔ (p:T.Limit)^j ∣ g u ∧ (p:T.Limit) ∣ g (δ^[j] u)) := by sorry

theorem baseTranslation (hp : p.Prime) (T : Tower p) [CharP (T.R 1) p] [NeZero t]
    (ht : t.Coprime p) (x y : T.Limit) (hy : y^t=1) (eq : T.red x = T.red y) (j : ℕ) :
    (p:T.Limit)^j ∣ x^t-1 ↔ (p:T.Limit)^j ∣ x-y := by sorry

theorem baseRootTest (hp : p.Prime) (b t : ℕ) [NeZero b] {δ : RingAt p b → RingAt p b}
    (h : baseOperation δ) :
    ∃ P : ℕ → (Integral p)[X], P 0 = temporal (Integral p) t ∧
      (∀ j, reduce p b (P j) = δ^[j] (seed p b t)) ∧
      (∀ j, baseRun hp b P j ∣ X^b - 1) ∧
      ∀ (T : Tower p) [CharP (T.R 1) p] (L : SectionLift T),
        ∃ f : ZMod p →+* T.R 1, Function.Injective f ∧
          ∀ (x : T.R 1) (j : ℕ), (baseRun hp b P j).eval₂ f x = 0 ↔
            x^b=1 ∧ (1+x)^t=1 ∧ (p:T.Limit)^(j+1) ∣ (1+L.val x)^t - 1 := by sorry

theorem baseCommonRoots {R : Type} [CommRing R] [IsDomain R] [CharZero R] (hn : 0 < n) (hd : 0 < d) (x : R) :
    (x^n=1 ∧ (1+x)^d=1 ↔ singular n d ∧ x^2+x+1=0) ∧
      (x^2+x+1=0 → orderOf x = 3 ∧ orderOf (1+x) = 6) := by sorry

theorem baseFieldGcd (K : Type) [Field K] [CharZero K] (hn : 0 < n) (hd : 0 < d) :
    (common K n d).Monic ∧
    (common K n d).natDegree = (if singular n d then 2 else 0) ∧
    ∀ P : K[X], P ∣ common K n d ↔ P ∣ spatial K n ∧ P ∣ temporal K d := by sorry

theorem baseIntegralGcd (n d : ℕ) [NeZero n] [NeZero d] :
    (common ℤ n d).Monic ∧ (reducedF n d).Monic ∧
    (common ℤ n d).natDegree = (if singular n d then 2 else 0) ∧
    spatial ℤ n = common ℤ n d * reducedF n d ∧
    temporal ℤ d = common ℤ n d * reducedG n d ∧
    ∀ P : ℤ[X], P ∣ common ℤ n d ↔ P ∣ spatial ℤ n ∧ P ∣ temporal ℤ d := by sorry

theorem baseExactSequence (F G Z : ℤ[X]) (mo : Z.Monic) :
    ∃ (i : Both F G →+ Both (Z*F) (Z*G)) (π : Both (Z*F) (Z*G) →+* Single Z),
      (∀ P, i (mkBoth F G P) = mkBoth (Z*F) (Z*G) (Z*P)) ∧
      (∀ P, π (mkBoth (Z*F) (Z*G) P) = Ideal.Quotient.mk _ P) ∧
      Function.Injective i ∧ Function.Surjective π ∧
      (∀ x, π x = 0 ↔ ∃ y, i y = x) ∧
      Nonempty (Single Z ≃+ (Fin Z.natDegree → ℤ)) := by sorry

theorem baseCyclic (n : ℕ) [NeZero n] :
    ∃ e : (ZMod n → ℤ) ≃+ Single (spatial ℤ n),
      (∀ x, e (integerStep x) = (1+mkSingle (spatial ℤ n) X) * e x) ∧
      (∀ d x, e (integerStep^[d] x - x) = multiply (spatial ℤ n) (temporal ℤ d) (e x)) := by sorry

theorem basePowerCoordinates (F : ℤ[X]) (h : F.Monic) :
    ∃! e : VectorZ F.natDegree ≃+ Single F, basePowerBasis e := by sorry

theorem baseRank [NeZero n] [NeZero d] (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0)) :
    z = (if singular n d then 2 else 0) ∧ (reducedF n d).natDegree = k := by sorry

theorem baseResultantProduct [NeZero n] [NeZero d] (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0))
    (e : VectorZ (reducedF n d).natDegree ≃+ Single (reducedF n d)) (he : basePowerBasis e) :
    (baseResultant e (reducedG n d)).natAbs = ∏ i, a i := by sorry

theorem baseDiagonalProfile (hp : p.Prime) {xs : List ℕ} (h : Diagonal n d xs) :
    Profile p n d (xs.map (exponent p)) := by sorry

theorem baseSorted (hp : p.Prime) (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (ordered : ∀ i j, i < j → a i ∣ a j)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0)) {E : Exponents}
    (he : Profile p n d E) :
    sortedFinite E = List.ofFn fun i => (a i).factorization p := by sorry

theorem baseCandidatePrimes [NeZero n] [NeZero d] (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (ordered : ∀ i j, i < j → a i ∣ a j)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0))
    (e : VectorZ (reducedF n d).natDegree ≃+ Single (reducedF n d)) (he : basePowerBasis e) :
    let R := (baseResultant e (reducedG n d)).natAbs
    R ≠ 0 ∧ ∀ E : ℕ → Exponents, (∀ p ∈ R.primeFactors, Profile p n d (E p)) →
      rebuild R (reducedF n d).natDegree (common ℤ n d).natDegree E =
        List.ofFn a ++ List.replicate z 0 := by sorry

theorem baseIntegerRecovery (n d : ℕ) [NeZero n] [NeZero d] :
    let F := reducedF n d
    let G := reducedG n d
    ∃ e : VectorZ F.natDegree ≃+ Single F, basePowerBasis e ∧
      (∀ p, p.Prime → baseActual p n d (baseSmithList p n d)) ∧
      ∀ {k z : ℕ} (a : Fin k → ℕ), (∀ i, a i ≠ 0) → (∀ i j, i < j → a i ∣ a j) →
        Diagonal n d (List.ofFn a ++ List.replicate z 0) →
        let R := (baseResultant e G).natAbs
        R ≠ 0 ∧ rebuild R F.natDegree (common ℤ n d).natDegree (fun p => baseSmithList p n d) =
          List.ofFn a ++ List.replicate z 0 := by sorry

theorem baseBinomial (x : ZMod n → ℤ) (m : ℕ) (i : ZMod n) :
    integerStep^[m] x i = ∑ k ∈ Finset.range (m+1), (m.choose k:ℤ)*x (i+k) := by sorry

theorem baseWendt [NeZero n] (i j : ZMod n) :
    let x := fun l : ZMod n => if l=j then (1:ℤ) else 0
    (integerStep^[n] x - x) i = n.choose (indexDistance i.val j.val) := by sorry

theorem baseSmithExistence (g : VectorZ n →+ VectorZ n) :
    ∃ (k z : ℕ) (a : Fin k → ℕ), (∀ i, a i ≠ 0) ∧ (∀ i j, i < j → a i ∣ a j) ∧
      let xs := List.ofFn a ++ List.replicate z 0
      xs.length = n ∧ ∃ u v : VectorZ n ≃+ VectorZ xs.length,
        ∀ x i, v (g x) i = (xs.get i:ℤ) * u x i := by sorry

theorem baseReturnSmith (n d : ℕ) [NeZero n] :
    ∃ (k z : ℕ) (a : Fin k → ℕ), (∀ i, a i ≠ 0) ∧ (∀ i j, i < j → a i ∣ a j) ∧
      Diagonal n d (List.ofFn a ++ List.replicate z 0) := by sorry

theorem baseSingularity (n d : ℕ) [NeZero n] [NeZero d] :
    Function.Injective (fun x : ZMod n → ℤ => integerStep^[d] x - x) ↔ ¬ singular n d := by sorry

theorem baseReconstructed (n d : ℕ) [NeZero n] [NeZero d] :
    let F := reducedF n d
    let G := reducedG n d
    ∃ e : VectorZ F.natDegree ≃+ Single F, basePowerBasis e ∧
      let R := (baseResultant e G).natAbs
      let z := (common ℤ n d).natDegree
      let xs := rebuild R F.natDegree z (fun p => baseSmithList p n d)
      R ≠ 0 ∧ Diagonal n d xs ∧ ∃ a : Fin F.natDegree → ℕ,
        (∀ i, a i ≠ 0) ∧ (∀ i j, i < j → a i ∣ a j) ∧ R = ∏ i, a i ∧
        xs = List.ofFn a ++ List.replicate z 0 := by sorry
def baseH (hp : p.Prime) (b t : ℕ) : Polynomial (ZMod p) :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  EuclideanDomain.gcd (X^b-1) ((1+X)^t-1)

/-- The Wendt matrix in the indicial order of the labelled sites. -/
def baseWendtMatrix (n : ℕ) : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.of fun i j => (n.choose (indexDistance i.val j.val) : ℤ)

/-- The given integral lift of the second level. -/
def baseB (R : Type) [CommRing R] : R[X] :=
  X^6+3*X^5+7*X^4+9*X^3+7*X^2+3*X+1

def baseDigit (R : Type) [CommRing R] : R[X] := 4+X+5*X^2+8*X^3+4*X^4

def baseCorrection (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, Polynomial.C ((p.choose i / p : ℕ) : ℤ) * X ^ i

def baseE (K : Type*) [CommRing K] (p : ℕ) : K[X] :=
  (baseCorrection p).map (Int.castRingHom K)

def baseNumerator (O : Type*) [CommRing O] (p i : ℕ) (H : O[X]) :=
  ((baseE O p).comp (X^(p^i))) %ₘ H
def baseStatistic (p j n d : ℕ) := finiteAbove ((n*d).factorization p + j) (baseSmithList p n d)
def baseRecurrence (p : ℕ) (B : ℕ → (ZMod p)[X]) : Prop :=
  ∀ j, 2 ≤ j → B j ≠ 1 →
    ∀ H : (Integral p)[X], H.Monic → H.map (baseReduce p) = B j →
      ∃ q : (Integral p)[X],
        baseNumerator (Integral p) p (j-1) H = Polynomial.C ((p:Integral p)^(j-1)) * q ∧
        ∀ b : (ZMod p)[X], b ∣ B (j+1) ↔ b ∣ B j ∧ b ∣ q.map (baseReduce p)

theorem baseWendtAction (n : ℕ) [NeZero n] :
    (∀ x, (baseWendtMatrix n).mulVec x = integerStep^[n] x - x) ∧
    (Function.Injective (baseWendtMatrix n).mulVec ↔ ¬ 6 ∣ n) ∧
    (6 ∣ n → (baseWendtMatrix n).det = 0) := by sorry

theorem baseCorrectionEleven (R : Type) [CommRing R] [CharP R 11] :
    baseE R 11 = (X*(1+X))*(X^2+X+1)*baseB R ∧
    ∃ A B : R[X], A * baseE R 11 + B * (X^11-X) = X*(1+X) := by sorry

theorem baseWendtFactors (hp : Nat.Prime 11) :
    (baseB (ZMod 11)).Monic ∧ (baseB (ZMod 11)).natDegree = 6 ∧
    (baseB (ZMod 11) ∣ X^60-1 ∧ baseB (ZMod 11) ∣ (1+X)^60-1) ∧
    (baseH hp 60 60).natDegree = 29 := by sorry

theorem baseWendtDigit :
    (∃ q : ℤ[X], baseNumerator ℤ 11 1 (baseB ℤ) = Polynomial.C (11:ℤ)*q ∧
      q.map (Int.castRingHom (ZMod 11)) = baseDigit (ZMod 11)) ∧
    IsCoprime (baseB (ZMod 11)) (baseDigit (ZMod 11)) := by sorry

theorem baseWendtSharp :
    ∃ B : ℕ → (ZMod 11)[X], baseRecurrence 11 B ∧ B 2 = baseB (ZMod 11) ∧ B 3 = 1 ∧
      (∀ n d, 0 < n → 0 < d → baseStatistic 11 2 n d ≤ 6 ∧ baseStatistic 11 3 n d = 0) ∧
      baseStatistic 11 2 60 60 = 6 := by sorry

theorem baseWendtSixty :
    let xs := baseSmithList 11 60 60
    (baseWendtMatrix 60).det = 0 ∧ baseActual 11 60 60 xs ∧
      xs.count (some 0) = 31 ∧ xs.count (some 1) = 21 ∧
      xs.count (some 2) = 6 ∧ xs.count none = 2 := by sorry

end
end DucciClaims
