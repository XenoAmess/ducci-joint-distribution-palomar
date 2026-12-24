module

public import MatrixCases
public import FiveCases

@[expose] public section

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
    x = 1 ∧ y = -1 :=
  Ducci.MatrixCases.rational_point h3 x y
theorem mxRationalSlope {K : Type*} [Field K] (h3 : (3:K) = 0) :
    value ((scalarTime (1 + Polynomial.X)).derivative) (1:K) (-1) = 1 ∧
    (1:K) * ((1 + Polynomial.X : Polynomial K).derivative.eval 1) /
      ((1 + Polynomial.X : Polynomial K).eval 1) = -1 ∧
    ¬ independentAt 3 (scalarTime (1 + Polynomial.X)) (1:K) (-1) :=
  Ducci.MatrixCases.rational_slope h3
theorem mxTernaryDepth (k : ℕ) :
    value (scalarTime (1 + Polynomial.X)) (1 : ZMod (3^k)) (-1) = 0 ↔ k ≤ 1 :=
  Ducci.MatrixCases.ternary_depth k
theorem mxTernaryContact {K : Type*} [Field K] (h3 : (3:K) = 0) :
    (-(1+(1+Polynomial.X)) - (1+Polynomial.X)^2 : Polynomial K) =
      -(Polynomial.X^2) :=
  Ducci.MatrixCases.ternary_contact h3
theorem mxTernaryCritical {K : Type*} [Field K] (ξ : K) (hc : ξ^3 = 1) (hne : ξ ≠ 1) :
    -(1 + (1 + (ξ - 1))) / (1 + (ξ - 1))^2 = 1 :=
  Ducci.MatrixCases.ternary_critical ξ hc hne
theorem mxCyclicIdentity {R : Type*} [CommRing R] (x : R) (hx : x^3 = 1) :
    (1+x)^6 - 1 = 21*(1+x+x^2) :=
  Ducci.MatrixCases.cyclic_identity x hx
theorem mxSixSteps {m : ℕ} (x : Word m 3) (i : ZMod 3) :
    step^[6] x i - x i = 21 * (x i + x (i+1) + x (i+1+1)) :=
  Ducci.MatrixCases.six_steps x i
theorem mxTernaryFixed {a : ℕ} (x : Word (3^a) 3) :
    IsPeriodicPt step 6 x ↔ (3:ZMod (3^a)) * (x 0 + x 1 + x 2) = 0 :=
  Ducci.MatrixCases.ternary_fixed x
theorem mxTernaryProfile :
    KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) [some 1,none,none] :=
  Ducci.MatrixCases.ternary_profile
theorem mxTernaryCounterexample :
    ¬ KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) [some 1,some 1,some 3] :=
  Ducci.MatrixCases.ternary_counterexample
theorem mxDetSymbol (R : Type*) [CommRing R] (h : ℕ) : (mxSymbol R h).det = mxDetPoly R h :=
  Ducci.MatrixCases.det_symbol R h
theorem mxMapDet {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (h : ℕ) :
    mapSymbol φ (mxDetPoly R h) = mxDetPoly S h :=
  Ducci.MatrixCases.map_det φ h
theorem mxTowerDet (S : Tower 2) (h a : ℕ) :
    detAt S.co Nat.prime_two (levels (mxSymbol (Integral 2) h)) a = mxDetPoly (S.R a) h :=
  Ducci.MatrixCases.tower_det S h a
theorem mxReduction {R : Type*} [CommRing R] (h2 : (2:R) = 0) {h : ℕ} (hh : 0 < h) :
    mxDetPoly R h = base R :=
  Ducci.MatrixCases.reduction h2 hh
theorem mxFixedReduction {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    levels (mxSymbol (Integral 2) h) 1 = levels (mxSymbol (Integral 2) k) 1 :=
  Ducci.MatrixCases.fixed_reduction hh hk
theorem mxEvalDet {R : Type*} [CommRing R] (h : ℕ) (x y : R) :
    value (mxDetPoly R h) x y =
      (1+(1+2^h)*x-2^h*y)*(1+y^2) - y*x^2 :=
  Ducci.MatrixCases.eval_det h x y
theorem mxAtCube {R : Type*} [CommRing R] (h : ℕ) {x y : R}
    (cx : x^2 + x + 1 = 0) (cy : y^2 + y + 1 = 0) :
    value (mxDetPoly R h) x y = -(2^h) * y * (x-y) :=
  Ducci.MatrixCases.at_cube h cx cy
theorem mxCubeEq {R : Type*} [CommRing R] {x : R} (hx : x^3 = 1)
    (ux : IsUnit (x-1)) : x^2 + x + 1 = 0 :=
  Ducci.MatrixCases.cube_eq hx ux
section Residue
variable {K : Type*} [Field K]
theorem mxCubeNe {x : K} (hx : x^3 = 1) : x ≠ 0 :=
  Ducci.MatrixCases.cube_ne hx
theorem mxCubeEqField {x : K} (hx : x^3 = 1) (ne : x ≠ 1) : x^2 + x + 1 = 0 :=
  Ducci.MatrixCases.cube_eq' hx ne
theorem mxResidueZeros (h2 : (2:K) = 0) {x y : K} (hx : x^3=1) (hy : y^3=1) :
    value (base K) x y = 0 ↔ x ≠ 1 ∧ y ≠ 1 :=
  Ducci.MatrixCases.residue_zeros h2 hx hy
theorem mxPartials (h2 : (2:K) = 0) {x y : K} (cy : y^2 + y + 1 = 0) :
    x * ((base K).eval (Polynomial.C y)).derivative.eval x = x*y ∧
    y * value (base K).derivative x y = x^2*y :=
  Ducci.MatrixCases.partials h2 cy
theorem mxRegular (h2 : (2:K) = 0) {x y : K} (hx : x^3 = 1) (hy : y^3 = 1) :
    independentAt 2 (base K) x y :=
  Ducci.MatrixCases.regular h2 hx hy
end Residue
theorem mxSignedFactors {R : Type*} [CommRing R] {n h : ℕ} (nil : (2:R)^n = 0)
    (hh : 2 ≤ h) {x y : R} (ux : IsUnit x) (uy : IsUnit y)
    (cx : x^2+x+1=0) (cy : y^2+y+1=0) :
    (∃ a : R, IsUnit a ∧ value (mxDetPoly R h) x (-y) = 2*a) ∧
    (∃ b : R, IsUnit b ∧ value (mxDetPoly R h) (-x) y = 2*b) ∧
    (∃ c : R, IsUnit c ∧ value (mxDetPoly R h) (-x) (-y) = 2*c) :=
  Ducci.MatrixCases.signed_factors nil hh ux uy cx cy
theorem mxSignedChanges {R : Type*} [CommRing R] {n h : ℕ} (nil : (2:R)^n = 0)
    (hh : 2 ≤ h) {x y : R} (ux : IsUnit x) (uy : IsUnit y)
    (cx : x^2+x+1=0) (cy : y^2+y+1=0) :
    let D := value (mxDetPoly R h)
    (∃ a : R, IsUnit a ∧ D x (-y) - D x y = 2*a) ∧
    (∃ b : R, IsUnit b ∧ D (-x) y - D x y = 2*b) ∧
    (∃ c : R, IsUnit c ∧ D (-x) (-y) - D x y = 2*c) :=
  Ducci.MatrixCases.signed_changes nil hh ux uy cx cy
theorem mxExactPower (S : Tower 2) (n h : ℕ) :
    (2 : S.R (n+1))^h = 0 ↔ n+1 ≤ h :=
  Ducci.MatrixCases.exact_power S n h
theorem mxResolvedDepth (S : Tower 2) {h : ℕ} (hh : 2 ≤ h) (s r : ℕ)
    (x y : ∀ i, S.R i)
    (cx : ∀ i, S.π i (x (i+1)) = x i) (cy : ∀ i, S.π i (y (i+1)) = y i)
    (hx : ∀ i, x i ^ 3 = 1) (hy : ∀ i, y i ^ 3 = 1)
    (nx : x 1 ≠ 1) (ny : y 1 ≠ 1) (d : Option ℕ)
    (test : ∀ a : ℕ, signedValueZero 2 s r (mxDetPoly (S.R (a+1)) h)
      (x (a+1)) (y (a+1)) ↔ a+1 ≤ d.getD (a+1)) :
    (d = none ↔ x 1 = y 1) ∧ (d = none ∨ d = some h) :=
  Ducci.MatrixCases.resolved_depth S hh s r x y cx cy hx hy nx ny d test
section Count
variable {K : Type*} [Field K] (z w : Roots K 3)
theorem mxInjectiveRoots : Injective z.val :=
  Ducci.MatrixCases.injective_roots z
theorem mxMemNontrivialRoots (i : Fin 3) : i ∈ nontrivialRoots z ↔ z.val i ≠ 1 :=
  Ducci.MatrixCases.mem_nontrivialRoots z i
theorem mxNontrivialCard : (nontrivialRoots z).card = 2 :=
  Ducci.MatrixCases.nontrivial_card z
theorem mxGridDescription (h2 : (2:K) = 0) :
    zeroGrid (base K) z w = (nontrivialRoots z) ×ˢ (nontrivialRoots w) :=
  Ducci.MatrixCases.grid_description z w h2
theorem mxGridCard (h2 : (2:K) = 0) : (zeroGrid (base K) z w).card = 4 :=
  Ducci.MatrixCases.grid_card z w h2
theorem mxDiagonalCard (h2 : (2:K) = 0) (depth : Charts 3 3 → Option ℕ)
    (hd : ∀ u ∈ zeroGrid (base K) z w, depth u = none ↔ z.val u.1 = w.val u.2) :
    ((zeroGrid (base K) z w).filter (fun u => depth u = none)).card = 2 :=
  Ducci.MatrixCases.diagonal_card z w h2 depth hd
end Count
theorem mxTableMass (s r h a : ℕ) (Z : Finset (Charts 3 3)) (d : Charts 3 3 → Option ℕ)
    (hz : Z.card = 4) (hn : (Z.filter fun u => d u = none).card = 2)
    (hd : ∀ u ∈ Z, d u = none ∨ d u = some h) :
    truncMass a (entries 2 s r 2 Z d) = truncMass a (table s r h) :=
  Ducci.MatrixCases.table_mass s r h a Z d hz hn hd
theorem mxTableLength (s r h : ℕ) (Z : Finset (Charts 3 3)) (d : Charts 3 3 → Option ℕ)
    (hz : Z.card = 4) :
    (table s r h).length = (entries 2 s r 2 Z d).length :=
  Ducci.MatrixCases.table_length s r h Z d hz
theorem mxBinaryProfile (s r h : ℕ) (hh : 2 ≤ h) :
    KernelProfile 2 1 (2*(3*2^s)*(3*2^r))
      (fun a => globalCount (3*2^s) (3*2^r) (levels (mxSymbol (Integral 2) h) a))
      (table s r h) :=
  Ducci.MatrixCases.binary_profile s r h hh
theorem mxBinarySmith (s r h : ℕ) (hh : 2 ≤ h) :
    ∃ u v : (Fin 2 → Array2 (Integral 2) (3*2^s) (3*2^r)) ≃ₗ[Integral 2]
        (Fin (table s r h).length → Integral 2),
      ∀ x i, v (matrixAct (mxSymbol (Integral 2) h) x) i =
        limitEntry (Integral 2) 2 ((table s r h).get i) * u x i :=
  Ducci.MatrixCases.binary_smith s r h hh
theorem mxOrder72 (h : ℕ) (hh : 2 ≤ h) :
    KernelProfile 2 1 72
      (fun a => globalCount 6 6 (levels (mxSymbol (Integral 2) h) a))
      (List.replicate 64 (some 0) ++ List.replicate 4 (some 1) ++
        [some (h+2),some (h+2),none,none]) :=
  Ducci.MatrixCases.order_72 h hh
theorem mxUnbounded (bound : ℕ) :
    ∃ h : ℕ, 2 ≤ h ∧ bound < h+2 ∧
      levels (mxSymbol (Integral 2) h) 1 = levels (mxSymbol (Integral 2) 2) 1 ∧
      KernelProfile 2 1 72
        (fun a => globalCount 6 6 (levels (mxSymbol (Integral 2) h) a))
        (List.replicate 64 (some 0) ++ List.replicate 4 (some 1) ++
          [some (h+2),some (h+2),none,none]) :=
  Ducci.MatrixCases.unbounded bound
theorem mxTernaryPrediction :
    localEntries 3 1 1 (some 1) = [some 1,some 1,some 3] ∧
    ¬ KernelProfile 3 1 3 (fun a => fixedCount (3^a) 3 6) (localEntries 3 1 1 (some 1)) :=
  Ducci.MatrixCases.ternary_prediction
theorem mxTernaryGrid :
    KernelProfile 3 1 18
      (fun a => globalCount 3 6 (timeSymbol (ducciP (ZMod (3^a)))))
      (List.replicate 15 (some 0) ++ [some 1,none,none]) :=
  Ducci.MatrixCases.ternary_grid
theorem mxTernaryReturn :
    KernelProfile 3 1 3 (fun a => returnCount 3 6 (ducciP (ZMod (3^a))))
      [some 1,none,none] :=
  Ducci.MatrixCases.ternary_return
theorem mxTernarySmith :
    LinearDiagonal.Presentation 3 [some 1,none,none]
      (fun a (x : Word (3^a) 3) => step^[6] x - x) :=
  Ducci.MatrixCases.ternary_smith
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
    (1+(1:K))^6 ≠ 1 :=
  Ducci.FiveCases.excludes_one
theorem fvSixthOrder {K : Type*} [Field K] [CharP K 5] {x : K} (hx : x^3 = 1)
    (nx : x ≠ 1) : orderOf (1+x) = 6 :=
  Ducci.FiveCases.sixth_order hx nx
section Residue
variable {K : Type*} [Field K] [CharP K 5] (z : Roots K 3) (w : Roots K 6)
theorem fvGoodPoint {y x : K} (hy : y^6=1) (e : value (basic K) x y = 0) :
    x ≠ 1 ∧ y = 1+x :=
  Ducci.FiveCases.good_point hy e
theorem fvPointCount : (zeroGrid (basic K) z w).card = 2 :=
  Ducci.FiveCases.point_count z w
theorem fvRegularAt (i : Fin 3) (j : Fin 6) :
    independentAt 5 (basic K) (z.val i) (w.val j) :=
  Ducci.FiveCases.regular_at z w i j
theorem fvOneOrbit {u v : Charts 3 6} (hu : u ∈ zeroGrid (basic K) z w)
    (hv : v ∈ zeroGrid (basic K) z w) :
    v = u ∨ (z.val u.1)^5 = z.val v.1 ∧ (w.val u.2)^5 = w.val v.2 :=
  Ducci.FiveCases.one_orbit z w hu hv
end Residue
theorem fvProjectedDet (S : Tower 5) (B : Ring5[X]) (a : ℕ) :
    detAt S.co Nat.prime_five (levels (array B)) a =
      scalarTime ((poly B).map ((S.proj a).comp (fvIncl ⟨5,S⟩ Nat.prime_five))) :=
  Ducci.FiveCases.projected_det S B a
theorem fvResidueDet (S : Tower 5) (B : Ring5[X]) :
    detAt S.co Nat.prime_five (levels (array B)) 1 = basic (S.R 1) :=
  Ducci.FiveCases.residue_det S B
theorem fvRegular (S : Tower 5) (B : Ring5[X]) (z : Roots (S.R 1) 3) (w : Roots (S.R 1) 6) :
    S.logarithmicTest Nat.prime_five 3 6 (detAt S.co Nat.prime_five (levels (array B)) 1) :=
  Ducci.FiveCases.regular S B z w
theorem fvLiftedPair (S : Tower 5) (x y : S.Limit) (hx : x^3=1) (hy : y^6=1)
    (nx : S.red x ≠ 1) (e : S.red y = 1+S.red x) : y = 1+x :=
  Ducci.FiveCases.lifted_pair S x y hx hy nx e
theorem fvLiftedTest (S : Tower 5) (B : Ring5[X]) (x : S.Limit) (s r a : ℕ) :
    signedValueZero 5 s r (detAt S.co Nat.prime_five (levels (array B)) a)
      (S.proj a x) (S.proj a (1+x)) ↔ (5:S.Limit)^a ∣ fvResidual ⟨5,Nat.prime_five⟩ S x B :=
  Ducci.FiveCases.lifted_test S B x s r a
theorem fvTableEq (s r : ℕ) (U : Finset (Charts 3 6)) (d : Charts 3 6 → Option ℕ)
    (c : Option ℕ) (card : U.card = 2) (e : ∀ u ∈ U, d u = c) :
    entries 5 s r 1 U d = table (3*5^s*(6*5^r)) s r c :=
  Ducci.FiveCases.table_eq s r U d c card e
theorem fvGridData (B : Ring5[X]) : ∃ c, fvReads ⟨5,Nat.prime_five⟩ B c ∧ ∀ s r, GridProfile B s r c :=
  Ducci.FiveCases.grid_data B
theorem fvTableWidth (s r : ℕ) (c : Option ℕ) :
    (table (3*5^s) s r c).length = 3*5^s :=
  Ducci.FiveCases.table_width s r c
theorem fvReturnOfGrid {B : Ring5[X]} {s r : ℕ} {c : Option ℕ}
    (grid : GridProfile B s r c) : ReturnProfile B s r c :=
  Ducci.FiveCases.return_of_grid grid
theorem fvGridSmith {B : Ring5[X]} {s r : ℕ} {c : Option ℕ} (grid : GridProfile B s r c) :
    let xs := table (3*5^s*(6*5^r)) s r c
    ∃ u v : (Fin 1 → Array2 Ring5 (3*5^s) (6*5^r)) ≃ₗ[Ring5] (Fin xs.length → Ring5),
      ∀ x i, v (matrixAct (array B) x) i = limitEntry Ring5 5 (xs.get i) * u x i :=
  Ducci.FiveCases.grid_smith grid
theorem fvLiteralRule (h : ℕ) (hh : 1 ≤ h) : poly (perturb h) = 1+X+5^h :=
  Ducci.FiveCases.literal_rule h hh
theorem fvDepthZero {c : Option ℕ} (hd : fvReads ⟨5,Nat.prime_five⟩ 0 c) : c = none :=
  Ducci.FiveCases.depth_zero hd
theorem fvDepthFinite {c : Option ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hd : fvReads ⟨5,Nat.prime_five⟩ (perturb h) c) : c = some h :=
  Ducci.FiveCases.depth_finite hh hd
theorem fvBothOrders (s r h : ℕ) (hh : 1 ≤ h) :
    GridProfile 0 s r none ∧ ReturnProfile 0 s r none ∧
    GridProfile (perturb h) s r (some h) ∧ ReturnProfile (perturb h) s r (some h) :=
  Ducci.FiveCases.both_orders s r h hh
theorem fvFiveFixed (s r : ℕ) :
    KernelProfile 5 1 (3*5^s) (fun a => fixedCount (5^a) (3*5^s) (6*5^r))
      (table (3*5^s) s r none) :=
  Ducci.FiveCases.five_fixed s r
theorem fvIntegralDucci (s r : ℕ) :
    let xs := table (3*5^s) s r none
    ∃ u v : (ZMod (3*5^s) → Ring5) ≃ₗ[Ring5] (Fin xs.length → Ring5),
      ∀ x i, v ((fvStep ⟨5,Nat.prime_five⟩)^[6*5^r] x - x) i =
        limitEntry Ring5 5 (xs.get i) * u x i :=
  Ducci.FiveCases.integral_ducci s r
theorem fvOrder450 :
    KernelProfile 5 1 450 (fun a => globalCount 15 30 (levels (array 0) a))
      (List.replicate 440 (some 0) ++ List.replicate 8 (some 1) ++ [none,none]) ∧
    KernelProfile 5 1 15 (fun a => fixedCount (5^a) 15 30)
      (List.replicate 5 (some 0) ++ List.replicate 8 (some 1) ++ [none,none]) :=
  Ducci.FiveCases.order_450
theorem fvFiniteOrder450 (h : ℕ) (hh : 1 ≤ h) :
    KernelProfile 5 1 450 (fun a => globalCount 15 30 (levels (array (perturb h)) a))
      (List.replicate 440 (some 0) ++ List.replicate 8 (some 1) ++ [some (2+h),some (2+h)]) ∧
    KernelProfile 5 1 15 (fun a => returnCount 15 30 (spatialLevels (rule (perturb h)) a))
      (List.replicate 5 (some 0) ++ List.replicate 8 (some 1) ++ [some (2+h),some (2+h)]) :=
  Ducci.FiveCases.finite_order_450 h hh
section ScalarExamples
open Ducci.FiveCases.Scalar
variable {R K : Type} [CommRing R] [CommRing K] {n : ℕ}
theorem fvReduction (φ : R →+* K) (P : R[X]) (d : ℕ) (x : ZMod n → R) (j : ZMod n) :
    φ (action P d x j) = action (P.map φ) d (fun i => φ (x i)) j :=
  Ducci.FiveCases.Scalar.reduction φ P d x j
theorem fvScalarCount (Q : Matrix (Fin 1) (Fin 1) R[X]) (n d : ℕ) :
    returnCount n d Q =
      Nat.card {x : ZMod n → R // action (Q default default) d x = 0} :=
  Ducci.FiveCases.Scalar.scalar_count Q n d
theorem fvIntegralOfProfile {p n d : ℕ} [NeZero n] (hp : p.Prime)
    (Q : Matrix (Fin 1) (Fin 1) (Integral p)[X]) {xs : List (Option ℕ)}
    (prof : KernelProfile p 1 n (fun a => returnCount n d (spatialLevels Q a)) xs) :
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (action (Q default default) d x) i =
        limitEntry (Integral p) p (xs.get i) * u x i :=
  Ducci.FiveCases.Scalar.integral_of_profile hp Q prof
end ScalarExamples
theorem fvIntegralPerturbed (s r h : ℕ) (hh : 1 ≤ h) :
    let xs := table (3*5^s) s r (some h)
    ∃ u v : (ZMod (3*5^s) → Ring5) ≃ₗ[Ring5] (Fin xs.length → Ring5),
      ∀ x i, v (Scalar.action (1+X+5^h) (6*5^r) x) i =
        limitEntry Ring5 5 (xs.get i) * u x i :=
  Ducci.FiveCases.integral_perturbed s r h hh
theorem fvSampleSpec (t : Triple) : (sample t).degree < 3 ∧ fvDigits ⟨5,Nat.prime_five⟩ (sample t) = t :=
  Ducci.FiveCases.sample_spec t
theorem fvResidueEvaluation (S : Tower 5) [CharP (S.R 1) 5] (x : S.Limit)
    (B : Ring5[X]) (hB : B.degree < 3) :
    let _ := S.field.toField
    S.red (B.eval₂ (fvIncl ⟨5,S⟩ Nat.prime_five) x) = evalFive (fvDigits ⟨5,Nat.prime_five⟩ B) (S.red x) :=
  Ducci.FiveCases.residue_evaluation S x B hB
theorem fvDepthTwo {B : Ring5[X]} (hB : B.degree < 3) {c : Option ℕ} (hc : fvReads ⟨5,Nat.prime_five⟩ B c) :
    2 ≤ c.getD 2 ↔ diagonal (fvDigits ⟨5,Nat.prime_five⟩ B) :=
  Ducci.FiveCases.depth_two hB hc
theorem fvMiddleCapped (s r k : ℕ) :
    aboveLevel (s+r+1) (middleRow 5 s r 2 k) = 0 :=
  Ducci.FiveCases.middle_capped s r k
theorem fvTableCapped (w s r : ℕ) (c : Option ℕ) :
    aboveLevel (s+r+1) (table w s r c) = if 2 ≤ c.getD 2 then 2 else 0 :=
  Ducci.FiveCases.table_capped w s r c
theorem fvHEq {B : Ring5[X]} {s r : ℕ} {c : Option ℕ} (g : ReturnProfile B s r c) :
    H B s r = aboveLevel (s+r+1) (table (3*5^s) s r c) :=
  Ducci.FiveCases.H_eq g
open scoped Classical in
theorem fvHDigits (B : Ring5[X]) (hB : B.degree < 3) (s r : ℕ) :
    H B s r = if diagonal (fvDigits ⟨5,Nat.prime_five⟩ B) then 2 else 0 :=
  Ducci.FiveCases.H_digits B hB s r
theorem fvSampleObservation (B : Triple) (s r : ℕ) (o : Signs) :
    H (sample B) s r = fiveTable B o :=
  Ducci.FiveCases.sample_observation B s r o
theorem fvHistogram :
    Nat.card {t // ∀ s r, H (sample t) s r = 2} = 5 ∧
    Nat.card {t // ∀ s r, H (sample t) s r = 0} = 120 ∧
    Nat.card {t // H (sample t) 0 0 = 2 ∧ H (sample t) 1 0 = 0 ∧
      H (sample t) 0 1 = 0 ∧ H (sample t) 1 1 = 0} = 0 ∧
    (Nat.card {t // H (sample t) 0 0 = 2} : ℚ) / Nat.card Triple = 1/25 :=
  Ducci.FiveCases.histogram
section SixExamples
theorem sxCubeSites {K : Type*} [Field K] (h2 : (2:K)=0) (z : Roots K 3) :
    (zeroGrid (BinaryReturn.symbol K) z z).card = 2 :=
  Ducci.FiveCases.Six.cube_sites h2 z
theorem sxSixProfile :
    KernelProfile 2 1 36 (fun a => globalCount 6 6 (BinaryReturn.matrix (ZMod (2^a))))
      (List.replicate 32 (some 0) ++ [some 1,some 1,none,none]) :=
  Ducci.FiveCases.Six.six_profile
theorem sxSixSmith :
    let xs := List.replicate 32 (some 0) ++ [some 1,some 1,none,none]
    ∃ u v : (Fin 1 → Array2 (Integral 2) 6 6) ≃ₗ[Integral 2] (Fin xs.length → Integral 2),
      ∀ x i, v (matrixAct (BinaryReturn.matrix (Integral 2)) x) i =
        limitEntry (Integral 2) 2 (xs.get i) * u x i :=
  Ducci.FiveCases.Six.six_smith
variable {K : Type*} [Field K] {b : ℕ}
theorem sxTransformShift [NeZero b] (z : Roots K b) :
    ∃ L : (ZMod b → K) ≃ₗ[K] (Fin b → K),
      (∀ x j, L x j = ∑ i : ZMod b, z.val j ^ i.val * x (-i)) ∧
      ∀ x j, L (fun i => x (i+1)) j = z.val j * L x j :=
  ⟨Six.transform z, fun _ _ => rfl, Six.transform_shift z⟩
theorem sxSpatial (x : Fin 1 → ZMod b → K) :
    spatialAct (ducciP K) x 0 = x 0 + (fun i => x 0 (i+1)) :=
  Ducci.FiveCases.Six.spatial x
theorem sxEigenvalues [NeZero b] (z : Roots K b) :
    ∃ F : Array2 K b b ≃ₗ[K] (Charts b b → K),
      (∀ x i j, F x (i,j) = ∑ t : ZMod b, z.val j ^ t.val *
          ∑ a : ZMod b, z.val i ^ a.val * x (-t) (-a)) ∧
      ∀ (x : Fin 1 → Array2 K b b) (i j : Fin b),
        F (matrixAct (BinaryReturn.matrix K) x 0) (i,j) =
          (z.val j - 1 - z.val i) * F (x 0) (i,j) :=
  ⟨Six.fourier z, fun _ _ _ => rfl, Six.eigenvalues z⟩
end SixExamples
end FiveExamples
end
end DucciClaims
