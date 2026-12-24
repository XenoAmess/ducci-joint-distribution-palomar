module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Four independent types of observation for scalar returns

Use spatial length 7 * 2^s and return time 7 * 2^r. At each pair of orders,
the two Boolean indicators specify whether s and r are positive. Six explicit
polynomials have reduction 1 + X. For each type, exhibit a fixed pair of
polynomials whose Smith lists differ at precisely the orders of that type.

The lists include the unit entries. A finite exponent k means a diagonal
entry 2^k and none means a zero entry. A finite cap N truncates at s+r+N.
-/

@[expose] public section
namespace Ducci
open Function
/-- Sum of exponents cut off at a, with none representing infinity. -/
def truncMass (a : ℕ) (es : List (Option ℕ)) := (es.map fun e => min a (e.getD a)).sum
/-- Reduction by one digit in the scalar ring. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _
/-- Rank and kernel sizes prescribed by an exponent list at every precision. -/
def KernelProfile (p d w : ℕ) (N : ℕ → ℕ) (xs : List (Option ℕ)) : Prop :=
  xs.length = w ∧ ∀ a, N a = p^(d*truncMass a xs)

/-- The number of exponents strictly larger than a. -/
def aboveLevel (a : ℕ) (es : List (Option ℕ)) : ℕ :=
  (es.map fun e => if a < e.getD (a+1) then 1 else 0).sum
def diagEntry (p a : ℕ) (e : Option ℕ) : ZMod (p^a) := (p : ZMod (p^a))^(e.getD a)

/-! Arithmetic in the basis 1, u, u^2 with u^3 = 1+3u+2u^2 modulo eight. -/
def timesRoot (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.2.2, v.1 + 3*v.2.2, v.2.1 + 2*v.2.2)

def signedValue (k : ℕ) (e : ℤ) (cs : List ℤ) : ℤ × ℤ × ℤ :=
  cs.foldr (fun c z =>
    let w := timesRoot^[k] z
    (c+e*w.1, e*w.2.1, e*w.2.2)) (0,0,0)

def contactAt8 (cs : List ℤ) (k l : ℕ) (e d : ℤ) : ℕ :=
  let x := signedValue k e cs
  let y := timesRoot^[l] (1,0,0)
  let test := fun m : ℤ => (x.1-d*y.1)%m = 0 ∧
    (x.2.1-d*y.2.1)%m = 0 ∧ (x.2.2-d*y.2.2)%m = 0
  if test 8 then 3 else if test 4 then 2 else if test 2 then 1 else 0

def signedChecks (cs : List ℤ) (k l : ℕ) : List ℕ :=
  [(1,1),(1,-1),(-1,1),(-1,-1)].map fun s => contactAt8 cs k l s.1 s.2

namespace Grid
noncomputable section
/-- Pairs of indices of the two root systems. -/
abbrev Charts (b t : ℕ) := Fin b × Fin t

variable {b t : ℕ}
/-- The finite intermediate exponents with their multiplicities. -/
def middleRow (p s r count k : ℕ) :=
  (List.range k).flatMap (fun i =>
    List.replicate (count * ((p-1)*p^i)) (some (s+r+1-2*(i+1))))
/-- Full proposed list, with units, intermediate entries and one terminal entry per zero. -/
def entries (p s r m : ℕ) (Z : Finset (Charts b t)) (depth : Charts b t → Option ℕ) :=
  List.replicate (m*(b*p^s)*(t*p^r) - Z.card*p^min s r) (some 0) ++
  middleRow p s r Z.card (min s r) ++ Z.toList.map (fun u => (depth u).map (fun c => c+(s+r)))

/-- Restore the scalar width after time elimination. -/
def returnEntries (width : ℕ) (xs : List (Option ℕ)) : List (Option ℕ) :=
  let nonunits := xs.filter (· != some 0)
  List.replicate (width - nonunits.length) (some 0) ++ nonunits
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
section
variable {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Projection of the spatial polynomial alone. -/
def spatialLevels (P : Matrix I I (Polynomial (Integral p))) (a : ℕ) :=
  (Polynomial.mapRingHom (projection p a)).mapMatrix P
end
section
variable {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
/-- P evaluated on the forward spatial shift. -/
def spatialAct (P : Matrix I I (Polynomial R)) (x : I → ZMod n → R) : I → ZMod n → R :=
  fun i => ∑ j, (P i j).sum fun k c => fun a => c * x j (a+k)

/-- P(S_n)^d - I on the original labelled states. -/
def returnAct (d : ℕ) (P : Matrix I I (Polynomial R)) (x : I → ZMod n → R) :
    I → ZMod n → R :=
  (spatialAct P)^[d] x - x

def returnCount (n d : ℕ) (P : Matrix I I (Polynomial R)) :=
  Nat.card {x : I → ZMod n → R // returnAct d P x = 0}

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

namespace FourExamples
open Polynomial Grid Function
noncomputable section

abbrev Triple := ℤ × ℤ × ℤ

def coord {R : Type*} [CommRing R] (x : R) (v : Triple) : R :=
  (v.1:R) + (v.2.1:R)*x + (v.2.2:R)*x^2

def poly (R : Type*) [CommRing R] (cs : List ℤ) : R[X] :=
  cs.foldr (fun (c : ℤ) z => Polynomial.C (c:R) + X*z) 0

def difference (cs : List ℤ) (k l : ℕ) (e d : ℤ) : Triple :=
  let v := signedValue k e cs
  let w := timesRoot^[l] (1,0,0)
  (v.1-d*w.1, v.2.1-d*w.2.1, v.2.2-d*w.2.2)

def test (v : Triple) (m : ℤ) := m ∣ v.1 ∧ m ∣ v.2.1 ∧ m ∣ v.2.2

/-- Integer coefficients in increasing order of degree. -/
def row : Fin 6 → List ℤ := ![[1,1],[1,1,2,2],[-1,-1,2,2],[1,-1,2,2],[1,-1,2],[1,1,2]]

/-- Signed depths at (u,u^3) and (u^6,u^2), in the sign order ++,+-,-+,--. -/
def table : Fin 6 → List ℕ × List ℕ :=
  ![([1,1,1,1],[1,1,1,1]), ([1,1,1,2],[1,1,1,1]), ([1,1,2,1],[1,1,1,1]),
    ([1,2,1,1],[1,1,1,1]), ([2,1,1,1],[1,1,1,2]), ([1,1,2,1],[1,2,1,1])]

/-- A sign pair contributes when its depth reaches n and the orders allow it. -/
def admitted (s r : Bool) (n : ℕ) (D : List ℕ) : Prop :=
  n ≤ D[0]?.getD 0 ∨ r = true ∧ n ≤ D[1]?.getD 0 ∨
    s = true ∧ n ≤ D[2]?.getD 0 ∨ s = true ∧ r = true ∧ n ≤ D[3]?.getD 0

@[instance_reducible]
def admittedDecidable (s r : Bool) (n : ℕ) (D : List ℕ) : Decidable (admitted s r n D) :=
  by unfold admitted; infer_instance

attribute [local instance] admittedDecidable

def terminal (s r : Bool) (D : List ℕ) : Option ℕ :=
  some (if admitted s r 2 D then 2 else 1)
def P (i : Fin 6) : Matrix (Fin 1) (Fin 1) (Polynomial (Integral 2)) :=
  Matrix.of fun _ _ => poly _ (row i)

/-- The two consecutive triples are the two Frobenius cycles on the zero grid. -/
def pairs : List (Charts 7 7) := [(1,3),(2,6),(4,5),(6,2),(5,4),(3,1)]

def frobenius (w : Charts 7 7) : Charts 7 7 := (w.1*2,w.2*2)

def columns (x y : Option ℕ) := [x,x,x,y,y,y]

def signs (i : Fin 6) (s r : Bool) :=
  columns (terminal s r (table i).1) (terminal s r (table i).2)

def comparison (x y : Bool) : Fin 6 × Fin 6 :=
  if x then (if y then (0,1) else (1,2)) else (if y then (1,3) else (4,5))

/-- Factor out the common unit and intermediate rows. The six remaining
depths have the two multiplicities given by the signed table. -/
def diagram (i : Fin 6) (s r : ℕ) (xs : List (Option ℕ)) : Prop :=
  KernelProfile 2 1 (7*2^s)
    (fun a => returnCount (7*2^s) (7*2^r) (spatialLevels (P i) a)) xs ∧
  ∃ d : Charts 7 7 → Option ℕ,
    (pairs.toFinset.toList.map d).Perm (signs i (decide (0<s)) (decide (0<r))) ∧
    (entries 2 s r 1 pairs.toFinset d).Perm
      (List.replicate (7*2^s*(7*2^r-1)) (some 0) ++ xs)

/-- The proposed list for the original return, including every unit. -/
def listing (i : Fin 6) (s r : ℕ) :=
  returnEntries (7*2^s)
    (List.replicate (7*2^s*(7*2^r)-6*2^(min s r)) (some 0) ++
      middleRow 2 s r 6 (min s r) ++
      (signs i (decide (0<s)) (decide (0<r))).map (Option.map (· + (s+r))))

section Scalar
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Evaluation at the forward cyclic shift on scalar words. -/
def spatial (i : Fin 6) : (ZMod n → R) →+ (ZMod n → R) where
  toFun x j := ∑ k ∈ (poly R (row i)).support, (poly R (row i)).coeff k * x (j+k)
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp [mul_add,Finset.sum_add_distrib]

/-- The d-th iterate minus the identity. -/
def action (i : Fin 6) (d : ℕ) : (ZMod n → R) →+ (ZMod n → R) where
  toFun x := (spatial i)^[d] x - x
  map_zero' := by
    have e : (spatial i)^[d] (0 : ZMod n → R) = 0 := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ_apply',ih,map_zero]
    rw [e,sub_self]
  map_add' x y := by
    have e : (spatial i)^[d] (x+y) = (spatial i)^[d] x + (spatial i)^[d] y := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ_apply',ih,map_add,iterate_succ_apply',iterate_succ_apply']
    rw [e,add_sub_add_comm]

end Scalar

/-- Two changes of coordinates over the inverse limit diagonalize the return. -/
def integralList (i : Fin 6) (s r : ℕ) (xs : List (Option ℕ)) : Prop :=
  ∃ u v : (ZMod (7*2^s) → Integral 2) ≃ₗ[Integral 2] (Fin xs.length → Integral 2),
    ∀ x j, v (action i (7*2^r) x) j =
      limitEntry (Integral 2) 2 (xs.get j) * u x j

end
end FourExamples
end Ducci

namespace DucciClaims
open Ducci Ducci.Grid Ducci.FourExamples Polynomial Function

/-- Compare lists after truncation at s+r+N, with infinity attaining the cap. -/
def fourCapAgreement (s r N : ℕ) (xs ys : List (Option ℕ)) : Prop :=
  let truncate := fun e : Option ℕ => some (min (s+r+N) (e.getD (s+r+N)))
  (xs.map truncate).Perm (ys.map truncate)

theorem fourCyclotomic (x : ℤ) :
    (x^3-2*x^2-3*x-1)*(x^3+3*x^2+2*x-1) =
      x^6+x^5+x^4+x^3+x^2+x+1-8*(x^4+2*x^3+x^2) := by sorry

theorem fourSignedEvaluation {R : Type*} [CommRing R] (u : R) (hu : u^3 = 1+3*u+2*u^2)
    (k : ℕ) (e : ℤ) (cs : List ℤ) :
    coord u (signedValue k e cs) = (poly R cs).eval ((e:R)*u^k) := by sorry

theorem fourDivisibility (cs : List ℤ) (k l : ℕ) (e d : ℤ)
    (n : ℕ) (hn : n = 1 ∨ n = 2) :
    test (difference cs k l e d) (2^(n+1)) ↔ n+1 ≤ contactAt8 cs k l e d := by sorry

theorem fourSignedChecks (i : Fin 6) :
    (signedChecks (row i) 1 3, signedChecks (row i) 6 2) = table i := by sorry

theorem fourOrbitCycles : pairs.Nodup ∧
    pairs.map frobenius = [(2,6),(4,5),(1,3),(5,4),(3,1),(6,2)] := by sorry

theorem fourCommonReduction (i : Fin 6) : spatialLevels (P i) 1 = ducciP (ZMod (2 ^ 1)) := by sorry

theorem fourThreshold : ∀ (x y u v : Bool),
    aboveLevel 1 (signs (comparison x y).1 u v) =
      aboveLevel 1 (signs (comparison x y).2 u v) ↔ (u,v) ≠ (x,y) := by sorry

theorem fourTerminalComparison : ∀ (x y u v : Bool),
    (signs (comparison x y).1 u v).Perm (signs (comparison x y).2 u v) ↔
      (u,v) ≠ (x,y) := by sorry

theorem fourAllOrders (i : Fin 6) (s r : ℕ) : diagram i s r (listing i s r) := by sorry

theorem fourScalarCounts (i : Fin 6) (s r a : ℕ) :
    Nat.card {x : ZMod (7*2^s) → ZMod (2^a) // action i (7*2^r) x = 0} =
      2 ^ truncMass a (listing i s r) := by sorry

theorem fourLinearSmith (i : Fin 6) (s r : ℕ) :
    LinearDiagonal.Presentation 2 (listing i s r)
      (fun a (x : ZMod (7*2^s) → ZMod (2^a)) => action i (7*2^r) x) := by sorry

theorem fourSmithAt (i : Fin 6) (s r a : ℕ) :
    LinearSmithCoordinates 2 a (listing i s r)
      (fun x : ZMod (7*2^s) → ZMod (2^a) => action i (7*2^r) x) := by sorry

theorem fourIntegralSmith (i : Fin 6) (s r : ℕ) : integralList i s r (listing i s r) := by sorry

theorem fourCompareRows (i j : Fin 6) (s r : ℕ) :
    ((listing i s r).Perm (listing j s r) ↔
      (signs i (decide (0<s)) (decide (0<r))).Perm
        (signs j (decide (0<s)) (decide (0<r)))) ∧
    ∀ N, 2 ≤ N →
      (fourCapAgreement s r N (listing i s r) (listing j s r) ↔
        (listing i s r).Perm (listing j s r)) := by sorry

theorem fourExplicitWitnesses (x y : Bool) (s r : ℕ) :
    let xs := listing (comparison x y).1 s r
    let ys := listing (comparison x y).2 s r
    (xs.Perm ys ↔ (decide (0<s),decide (0<r)) ≠ (x,y)) ∧
    ∀ N, 2 ≤ N → (fourCapAgreement s r N xs ys ↔ (decide (0<s),decide (0<r)) ≠ (x,y)) := by sorry

theorem fourIndependentClasses (x y : Bool) :
    ∃ i j : Fin 6,
      spatialLevels (P i) 1 = ducciP (ZMod (2 ^ 1)) ∧
      spatialLevels (P j) 1 = ducciP (ZMod (2 ^ 1)) ∧
      ∀ s r : ℕ,
        integralList i s r (listing i s r) ∧ integralList j s r (listing j s r) ∧
        ((listing i s r).Perm (listing j s r) ↔ (decide (0<s),decide (0<r)) ≠ (x,y)) ∧
        ∀ N, 2 ≤ N → (fourCapAgreement s r N (listing i s r) (listing j s r) ↔
          (decide (0<s),decide (0<r)) ≠ (x,y)) := by sorry

end DucciClaims
