module
public import UnequalSizes
public import FourierSix
@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Ducci.Grid.Orbit Ducci.LiftRealization Function
noncomputable section
/-- Projection to precision a. -/
def scalarProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
/-- Reduce the entries of an integral matrix polynomial at each precision. -/
def coeffLevels {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Symbol2 (Integral p))) (a : ℕ) := (mapSymbol (scalarProjection p a)).mapMatrix A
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

/-- The determinant extended to the coefficient ring using its scalar map.
The additive coordinates imply that the scalar map factors through ZMod (p^a). -/
noncomputable def gridDet {R : Type*} [CommRing R] {p f a : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (e : R ≃+ (Fin f → ZMod (p^a)))
    (A : Matrix I I (Symbol2 (ZMod (p^a)))) : Symbol2 R :=
  mapSymbol (ZMod.castHom (ringChar.dvd (show ((p^a : ℕ) : R) = 0 by
    have h : (p^a : ℕ) • (1:R) = 0 := by
      apply e.injective
      rw [map_nsmul,map_zero]
      funext i
      simp only [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]
    simpa [nsmul_eq_mul] using h)) R) A.det


open Ducci.UnequalSizes Ducci.ViewKind Polynomial
open Ducci.UnequalSizes.Choice
open Ducci.FourierSix
attribute [local instance] Ducci.Grid.Orbit.Representatives.instField
    Ducci.Grid.Orbit.Representatives.instChar Ducci.Grid.Orbit.Representatives.instFinite
private def LiftData.actual {p b t : ℕ} {I R L : Type} [CommRing R] [Field L] [CharP L p]
    (g : LiftData p b t I R L) : Representatives p b t I R L :=
  ⟨g.hb,g.ht,g.red,g.ker,g.nz,g.sep,g.incl,g.residual,g.approx,g.x,g.y,
      g.hx,g.hy,g.d,g.pos,g.fx,g.fy,g.distinct⟩
private def fromRep {p b t : ℕ} {I R L : Type} [CommRing R] [Field L] [CharP L p]
    (g : Representatives p b t I R L) : LiftData p b t I R L :=
  ⟨g.hb,g.ht,g.red,g.ker,g.nz,g.sep,g.incl,g.residual,g.approx,g.x,g.y,
      g.hx,g.hy,g.d,g.pos,g.fx,g.fy,g.distinct⟩


attribute [local instance] Ducci.FourierSix.System.dom

theorem nontrivialRoot {K : Type} [Field K] {b : ℕ} [NeZero b] (Z : Roots K b) {m : ℕ} (h : 1 < m) (div : m ∣ b) :
    ∃ x : K, x^m = 1 ∧ x ≠ 1 :=
  Ducci.UnequalSizes.nonidentity Z h div

theorem choosePrimeOrbits {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [NeZero b] (Z : Roots K b) (o : Orders b d) :
    Nonempty (Choice K b d) :=
  Ducci.UnequalSizes.choose Z o

theorem primeOrbitPeriod {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) (i : I) : minimalPeriod UnequalSizes.square (c.x i) = d i :=
  Ducci.UnequalSizes.Choice.period c i

theorem conjugatePeriod {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) (q : Choice.Index d) : minimalPeriod UnequalSizes.square (c.point q) = d q.1 :=
  Ducci.UnequalSizes.Choice.point_period c q

theorem conjugatesDistinct {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) : Injective c.point :=
  Ducci.UnequalSizes.Choice.point_injective c

theorem translatedRoot {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) [CharP K 2] (q : Choice.Index d) : (1+c.point q)^b = 1 :=
  Ducci.UnequalSizes.Choice.plus_root c q

theorem interpolationFixed {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) [Fintype I] [CharP K 2] (e : Fin b) : c.fourier e ^ 2 = c.fourier e :=
  Ducci.UnequalSizes.Choice.fourier_fixed c e

theorem orbitSelector {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} (c : Choice K b d) [Fintype I] [CharP K 2] [NeZero b] : ∃ H : (ZMod 2)[X], c.Selects H :=
  Ducci.UnequalSizes.Choice.crt c

theorem selectedDerivative {K : Type} [Field K] [CharP K 2] (H : (ZMod 2)[X]) :
    (reduction K H).derivative = (H.map (scalarMap 2 K))^2 :=
  Ducci.UnequalSizes.derivative (K := K) H

theorem selectedValue {K : Type} [Field K] [CharP K 2] (H : (ZMod 2)[X]) (x : K) :
    (reduction K H).eval x = (1+x)*((H.map (scalarMap 2 K)).eval x)^2 :=
  Ducci.UnequalSizes.evaluation H x

theorem slopeNotFixed {K : Type} [Field K] {x : K} (nx : x ≠ 0) (nn : 1+x ≠ 0) :
    x/(1+x) ≠ (x/(1+x))^2 :=
  Ducci.UnequalSizes.ratio nx nn

theorem selectorOnOrbit {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [CharP K 2] {H : (ZMod 2)[X]}
    {c : Choice K b d} (sel : c.Selects H) (q : Choice.Index d) :
    (reduction K H).eval (c.point q) = 1+c.point q ∧
    (reduction K H).derivative.eval (c.point q) = 1 :=
  Ducci.UnequalSizes.Choice.Selects.on_orbit sel q

theorem selectorZeros {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [CharP K 2] {H : (ZMod 2)[X]}
    {c : Choice K b d} (sel : c.Selects H) [NeZero b] (x y : K) :
    (x^b = 1 ∧ y^b = 1 ∧ value (scalarTime (reduction K H)) x y = 0) ↔
      ∃ q : Choice.Index d, c.point q = x ∧ 1+c.point q = y :=
  Ducci.UnequalSizes.Choice.Selects.exact_zeros sel x y

theorem selectorSlope {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [CharP K 2] {H : (ZMod 2)[X]}
    {c : Choice K b d} (sel : c.Selects H) [NeZero b] (q : Choice.Index d) :
    let x := c.point q
    let P := reduction K H
    x * P.derivative.eval x / P.eval x ∉ Set.range (scalarMap 2 K) :=
  Ducci.UnequalSizes.Choice.Selects.slope sel q

theorem selectorRegular {I K : Type} [Field K] {b : ℕ} {d : I → ℕ} [CharP K 2] {H : (ZMod 2)[X]}
    {c : Choice K b d} (sel : c.Selects H) [NeZero b] (x y : K) (hx : x^b = 1) (hy : y^b = 1) :
    independentAt 2 (scalarTime (reduction K H)) x y :=
  Ducci.UnequalSizes.Choice.Selects.regular sel x y hx hy

theorem liftSelector (H : (ZMod 2)[X]) :
    ∃ P : Scalar, (P 0 0).map (residueMap 2) = rule H :=
  Ducci.UnequalSizes.integral_rule H

theorem degreeProducts :
    21 = ∏ i : Bool, (2^degrees21 i - 1) ∧
    651 = ∏ i : Fin 3, (2^degrees651 i - 1) :=
  Ducci.UnequalSizes.products

theorem subsetSums21 : Injective (orbitMass degrees21) :=
  Ducci.UnequalSizes.separate

theorem subsetSums651 : ¬Injective (orbitMass degrees651) :=
  Ducci.UnequalSizes.collision

theorem unequalConstruction {I : Type} [Fintype I] {b : ℕ} [NeZero b] {d : I → ℕ} (o : Orders b d) :
    ∃ T : Tower 2,
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) 2) (Z : Roots (T.R 1) b) (c : Choice (T.R 1) b d)
        (H : (ZMod 2)[X]) (P : Scalar) (g : LiftData 2 b b I T.Limit (T.R 1)),
        let G := gridDet (T.e 1) (coeffLevels (Signed.returnSymbol P) 1)
        c.Selects H ∧ (P 0 0).map (residueMap 2) = rule H ∧
        g.red = T.red ∧ (∀ z a, T.proj a (g.incl z) = ((scalarProjection 2 a z).val : T.R a)) ∧
        g.d = d ∧ (∀ i, g.red (g.x i) = c.x i) ∧ (∀ i, g.red (g.y i) = 1+c.x i) ∧
        G = scalarTime (reduction (T.R 1) H) ∧
        (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
        (∀ x y, x^b = 1 → y^b = 1 → value G x y = 0 →
          ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(2^k.val) = x ∧ g.red (g.y i)^(2^k.val) = y) ∧
        (∀ i j, independentAt 2 G (Z.val i) (Z.val j)) ∧
        (∀ x y, x^b = 1 → y^b = 1 → independentAt 2 G x y) ∧
        g.good (Signed.returnSymbol P) ∧
        ∀ r : I → Option (Signs × Option ℕ),
          (∃ B : Strip b (Fin 1) (Integral 2), ∀ i, Family.matchesRecord 2 (r i)
            (pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (P + 2 • Signed.expandLine B)) i)) ↔
          ∀ i, r i = none → 4 < 2^d i := by
  obtain ⟨T,h⟩ := Ducci.UnequalSizes.construct o
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (T.residue_p_zero Nat.prime_two)
  obtain ⟨Z,c,H,P,g,sel,lift,red,inc,deg,xr,yr,det,cov,slope,reg,good,assign⟩ := h
  refine ⟨T,inferInstance,Z,c,H,P,fromRep g,sel,lift,red,?_,deg,xr,yr,det,
    cov.1,cov.2,slope,?_,good,assign⟩
  · intro z a
    change T.proj a (g.incl z) = ((projection 2 a z).val : T.R a)
    rw [inc,T.proj_incl]
    exact (congrArg (scalarIn (T.co.drop Nat.prime_two.pos a).nil)
      (ZMod.natCast_zmod_val (projection 2 a z)).symm).trans (map_natCast _ _)
  · intro x y hx hy z
    exact (T.slope_iff Nat.prime_two _ _).mp (reg x y hx hy z)

theorem exampleTwentyOne :
    (∃ T : Tower 2,
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) 2) (Z : Roots (T.R 1) 21) (c : Choice (T.R 1) 21 degrees21)
        (H : (ZMod 2)[X]) (P : Scalar) (g : LiftData 2 21 21 Bool T.Limit (T.R 1)),
        let G := gridDet (T.e 1) (coeffLevels (Signed.returnSymbol P) 1)
        c.Selects H ∧ (P 0 0).map (residueMap 2) = rule H ∧
        g.red = T.red ∧ (∀ z a, T.proj a (g.incl z) = ((scalarProjection 2 a z).val : T.R a)) ∧
        g.d = degrees21 ∧ (∀ i, g.red (g.x i) = c.x i) ∧ (∀ i, g.red (g.y i) = 1+c.x i) ∧
        G = scalarTime (reduction (T.R 1) H) ∧
        (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
        (∀ x y, x^21 = 1 → y^21 = 1 → value G x y = 0 →
          ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(2^k.val) = x ∧ g.red (g.y i)^(2^k.val) = y) ∧
        (∀ i j, independentAt 2 G (Z.val i) (Z.val j)) ∧
        (∀ x y, x^21 = 1 → y^21 = 1 → independentAt 2 G x y) ∧
        g.good (Signed.returnSymbol P) ∧
        ∀ r : Bool → Option (Signs × Option ℕ),
          (∃ B : Strip 21 (Fin 1) (Integral 2), ∀ i, Family.matchesRecord 2 (r i)
            (pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (P + 2 • Signed.expandLine B)) i)) ↔
          ∀ i, r i = none → 4 < 2^degrees21 i) ∧
    ∀ (J : ℕ → Prop), J 0 → ∀ M, determinesLayers degrees21 J M ↔
      M first ∧ M second ∧ M total :=
  ⟨unequalConstruction Ducci.UnequalSizes.orders21,
    fun _ base => Ducci.UnequalSizes.minimum21 base⟩

theorem exampleSixFiftyOne :
    (∃ T : Tower 2,
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) 2) (Z : Roots (T.R 1) 651) (c : Choice (T.R 1) 651 degrees651)
        (H : (ZMod 2)[X]) (P : Scalar) (g : LiftData 2 651 651 (Fin 3) T.Limit (T.R 1)),
        let G := gridDet (T.e 1) (coeffLevels (Signed.returnSymbol P) 1)
        c.Selects H ∧ (P 0 0).map (residueMap 2) = rule H ∧
        g.red = T.red ∧ (∀ z a, T.proj a (g.incl z) = ((scalarProjection 2 a z).val : T.R a)) ∧
        g.d = degrees651 ∧ (∀ i, g.red (g.x i) = c.x i) ∧ (∀ i, g.red (g.y i) = 1+c.x i) ∧
        G = scalarTime (reduction (T.R 1) H) ∧
        (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
        (∀ x y, x^651 = 1 → y^651 = 1 → value G x y = 0 →
          ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(2^k.val) = x ∧ g.red (g.y i)^(2^k.val) = y) ∧
        (∀ i j, independentAt 2 G (Z.val i) (Z.val j)) ∧
        (∀ x y, x^651 = 1 → y^651 = 1 → independentAt 2 G x y) ∧
        g.good (Signed.returnSymbol P) ∧
        ∀ r : (Fin 3) → Option (Signs × Option ℕ),
          (∃ B : Strip 651 (Fin 1) (Integral 2), ∀ i, Family.matchesRecord 2 (r i)
            (pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (P + 2 • Signed.expandLine B)) i)) ↔
          ∀ i, r i = none → 4 < 2^degrees651 i) ∧
    ∀ (J : ℕ → Prop), J 0 → ∀ M, determinesLayers degrees651 J M ↔
      M first ∧ M second ∧ M total ∧ M common :=
  ⟨unequalConstruction Ducci.UnequalSizes.orders651,
    fun _ base => Ducci.UnequalSizes.minimum651 base⟩

theorem arrayKernel {m n d : ℕ} (u : Array2 (ZMod m) n d) :
    matrixAct (BinaryReturn.matrix (ZMod m)) (fun _ => u) = 0 ↔
      ∀ t, u (t+1) = step (u t) :=
  Ducci.FourierSix.array_kernel u

theorem recordTime (m n d : ℕ) [NeZero d] :
    ∃ E : {x : Word m n // IsPeriodicPt step d x} ≃
      {u : Array2 (ZMod m) n d // matrixAct (BinaryReturn.matrix (ZMod m)) (fun _ => u) = 0},
      ∀ x (t : ZMod d), (E x).val t = step^[t.val] x.val :=
  ⟨Ducci.FourierSix.recordEquiv m n d,fun x t => Ducci.FourierSix.record_time x t⟩

theorem wildCollision {R K : Type} [CommRing R] [Field K] {n p : ℕ} (π : R →+* K) (hp : p.Prime) [CharP K p] [NeZero n]
    (hd : p ∣ n) (z : Fin n → R) (hz : ∀ i, z i ^ n = 1) :
    ∃ i j, i ≠ j ∧ π (z i) = π (z j) :=
  Ducci.FourierSix.collide π hp hd z hz

theorem wildFailure {R K : Type} [CommRing R] [Field K] {n d p : ℕ} (π : R →+* K) (hp : p.Prime) [CharP K p] [NeZero n] [NeZero d]
    (hd : p ∣ n ∨ p ∣ d) (z : Fin n → R) (w : Fin d → R)
    (hz : ∀ i, z i ^ n = 1) (hw : ∀ j, w j ^ d = 1) :
    ¬ Surjective (integralFourier z w) :=
  Ducci.FourierSix.nonunimodular π hp hd z w hz hw

theorem tameOrders {n d p : ℕ} [NeZero n] [NeZero d] (hp : p.Prime) (hn : Nat.Coprime n p) (hd : Nat.Coprime d p) :
    ∃ (T : Tower p) (z : Roots T.Limit n) (w : Roots T.Limit d)
      (L : Array2 T.Limit n d ≃ₗ[T.Limit] (Charts n d → T.Limit)),
      (∀ u, L u = integralFourier z.val w.val u) ∧
      ∀ u i j, L (fun t a => u t (a+1)) (i,j) = z.val i * L u (i,j) ∧
        L (fun t => u (t+1)) (i,j) = w.val j * L u (i,j) :=
  Ducci.FourierSix.tame_orders hp hn hd

theorem sixVanishing {K : Type} [Field K] [CharZero K] {x : K} (hx : x^6 = 1) :
    (∃ y : K, y^6 = 1 ∧ y-1-x = 0) ↔ x^3 = 1 ∧ x ≠ 1 :=
  Ducci.FourierSix.vanishing_iff hx

theorem sixSystemExists : Nonempty FourierSix.System :=
  Ducci.FourierSix.system_exists

theorem sixRootResidue (A : FourierSix.System) (i : Site) : A.T.red (A.root i) = A.z.val i.1 :=
  Ducci.FourierSix.System.root_res A i

theorem sixRoots (A : FourierSix.System) (i : Site) : A.root i ^ 6 = 1 :=
  Ducci.FourierSix.System.root_six A i

theorem sixDistinct (A : FourierSix.System) : Injective A.root :=
  Ducci.FourierSix.System.root_inj A

theorem sixExceptions (A : FourierSix.System) : A.exceptional.card = 2 :=
  Ducci.FourierSix.System.exceptions A

theorem sixLiftPair (A : FourierSix.System) {c : Charts 3 3} (h : c ∈ A.exceptional) : A.u c.2 = -(1+A.u c.1) :=
  Ducci.FourierSix.System.lift_pair A h

theorem sixUnitDepth (A : FourierSix.System) {x : A.T.Limit} (hx : IsUnit x) :
    scalarDepth (fun a => A.T.proj a x) = some 0 :=
  Ducci.FourierSix.System.depth_unit A hx

theorem sixTwiceDepth (A : FourierSix.System) {x : A.T.Limit} (hx : IsUnit x) :
    scalarDepth (fun a => A.T.proj a (2*x)) = some 1 :=
  Ducci.FourierSix.System.depth_twice A hx

theorem sixDepths (A : FourierSix.System) (c : Charts 3 3) (s : Bool × Bool) :
    A.depth c s = if c ∈ A.exceptional then
      (if s = (false,true) then none else some 1) else some 0 :=
  Ducci.FourierSix.System.depths A c s

theorem sixSpectrum (A : FourierSix.System) :
    A.multiplicity (some 0) = 28 ∧ A.multiplicity (some 1) = 6 ∧ A.multiplicity none = 2 :=
  Ducci.FourierSix.System.multiplicities A

theorem sixComparison (A : FourierSix.System) :
    let smith := List.replicate 32 (some 0) ++ [some 1,some 1,none,none]
    let spectrum := List.replicate (A.multiplicity (some 0)) (some 0) ++
      List.replicate (A.multiplicity (some 1)) (some 1) ++ List.replicate (A.multiplicity none) none
    globalCount 6 6 (BinaryReturn.matrix (ZMod 4)) = 2^(truncMass 2 smith) ∧
      2^(truncMass 2 smith) = 64 ∧ 2^(truncMass 2 spectrum) = 1024 ∧
      fixedCount 4 6 6 = 64 ∧ jointCount 4 6 2 6 = 192 :=
  Ducci.FourierSix.table_comparison A

theorem sixDiagonal (A : FourierSix.System) :
    ∃ (K : Type) (_ : Field K) (ι : A.T.Limit →+* K) (z : Roots K 6)
      (e : Fin 6 ≃ FourierSix.Site) (L : Array2 K 6 6 ≃ₗ[K] (Charts 6 6 → K)),
      Injective ι ∧ (∀ j, z.val j = ι (A.root (e j))) ∧
      (∀ u, L u = integralFourier z.val z.val u) ∧
      (∀ (x : Fin 1 → Array2 K 6 6) (c : Charts 3 3) (s : Bool × Bool),
        let j : Charts 6 6 := (e.symm (c.1,s.1), e.symm (c.2,s.2))
        L (matrixAct (BinaryReturn.matrix K) x 0) j =
          ι (A.valueAt c s) * L (x 0) j) ∧
      ∀ (c : Charts 3 3) (s : Bool × Bool),
        ι (A.valueAt c s) = 0 ↔ c ∈ A.exceptional ∧ s = (false,true) := by
  refine ⟨A.K,inferInstance,A.embed,A.roots,Ducci.FourierSix.System.labels,
    Ducci.FiveCases.Six.fourier A.roots,A.embed_inj,fun _ => rfl,fun _ => rfl,
    fun x c s => ?_,Ducci.FourierSix.System.zero_iff A⟩
  exact Ducci.FourierSix.System.diagonal A x (c,s)

theorem sixWitness :
    ∃ A : FourierSix.System,
      (∀ e : Fin 6 ≃ FourierSix.Site,
        ¬Surjective (integralFourier (A.root ∘ e) (A.root ∘ e))) ∧
      (∃ (K : Type) (_ : Field K) (ι : A.T.Limit →+* K) (z : Roots K 6)
          (e : Fin 6 ≃ FourierSix.Site) (L : Array2 K 6 6 ≃ₗ[K] (Charts 6 6 → K)),
          Injective ι ∧ (∀ j, z.val j = ι (A.root (e j))) ∧
          (∀ u, L u = integralFourier z.val z.val u) ∧
          (∀ (x : Fin 1 → Array2 K 6 6) (c : Charts 3 3) (s : Bool × Bool),
            let j : Charts 6 6 := (e.symm (c.1,s.1), e.symm (c.2,s.2))
            L (matrixAct (BinaryReturn.matrix K) x 0) j =
              ι (A.valueAt c s) * L (x 0) j) ∧
          ∀ (c : Charts 3 3) (s : Bool × Bool),
            ι (A.valueAt c s) = 0 ↔ c ∈ A.exceptional ∧ s = (false,true)) ∧
      (A.multiplicity (some 0) = 28 ∧ A.multiplicity (some 1) = 6 ∧ A.multiplicity none = 2) ∧
      let smith := List.replicate 32 (some 0) ++ [some 1,some 1,none,none]
      let spectrum := List.replicate (A.multiplicity (some 0)) (some 0) ++
        List.replicate (A.multiplicity (some 1)) (some 1) ++ List.replicate (A.multiplicity none) none
      KernelProfile 2 1 36 (fun a => globalCount 6 6 (BinaryReturn.matrix (ZMod (2^a)))) smith ∧
      globalCount 6 6 (BinaryReturn.matrix (ZMod 4)) = 2^(truncMass 2 smith) ∧
        2^(truncMass 2 smith) = 64 ∧ 2^(truncMass 2 spectrum) = 1024 ∧
        fixedCount 4 6 6 = 64 ∧ jointCount 4 6 2 6 = 192 := by
  obtain ⟨A⟩ := sixSystemExists
  refine ⟨A,?_,sixDiagonal A,sixSpectrum A,Ducci.FiveCases.Six.six_profile,sixComparison A⟩
  intro e
  let _ := A.T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (A.T.residue_p_zero Nat.prime_two)
  exact Ducci.FourierSix.nonunimodular A.T.red Nat.prime_two (Or.inl (by decide))
    (A.root ∘ e) (A.root ∘ e) (fun i => A.root_six (e i)) (fun j => A.root_six (e j))
end DucciClaims
