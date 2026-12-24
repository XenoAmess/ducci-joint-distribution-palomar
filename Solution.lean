module
public import LiftParameters
@[expose] public section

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
section
variable {p b t w : ℕ} {I S L R N : Type} [Field L] [CommRing R] [Fintype N] [DecidableEq N]
  [Fact p.Prime] [NeZero b] [NeZero t]
  [CharP L p] [Finite L] [IsDomain R]
  (g : Representatives p b t I R L) (P : Base p N) (u v : S → Bool)
  (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
include hu hv in
private theorem dEval (B : Strip b N (Integral p)) (i : I) :
    D (fromRep g) P u v B i = ((g.signed u v hu hv).strip P).value 1 B i := by
  funext s
  have he := (g.signed u v hu hv).strip_evaluation P B 1 i s
  simp only [pow_one] at he
  unfold Family.value
  rw [pow_one]
  exact congrArg Matrix.det he

private theorem agrees (A : ((g.signed u v hu hv).strip P).Sampling)
    {m : ℕ} (x : Fin (m+1) → Strip b N (ZMod p)) (r : I → LiftChoice S m) :
    outcome (fromRep g) P u v A.lift x r = A.outcome x r := by
  unfold outcome Family.Sampling.outcome
  apply propext
  apply forall_congr'
  intro i
  rw [dEval g P u v hu hv]
  cases r i with
  | none => rfl
  | some a => rcases a with ⟨s,k⟩; rfl

private theorem variation (B : Strip b N (Integral p)) (i : I) (s : S) :
    ∃ q : (fromRep g).O i,
      D (fromRep g) P u v B i s = D (fromRep g) P u v 0 i s + p*q ∧
      (fromRep g).red q.val = (((g.signed u v hu hv).strip P).F (firstDigit p B) i).val := by
  obtain ⟨q,eq,rq⟩ := Family.variation ((g.signed u v hu hv).strip P)
    (show 0 < 1 by decide) 0 B 0 i s
  simp only [pow_zero,one_smul,zero_add,Nat.add_zero,pow_one] at eq
  rw [dEval g P u v hu hv,dEval g P u v hu hv]
  exact ⟨q,eq,congrArg Subtype.val rq⟩

private theorem lawProof [Fintype I] [Fintype S] {free : ℕ}
    (h : Law g P u v hu hv w free) : law (fromRep g) P u v w free := by
  obtain ⟨sur,ker,size,A,freq⟩ := h
  refine ⟨⟨_,sur,ker,variation g P u v hu hv⟩,fun i =>
    (Nat.card_eq_fintype_card (α := g.K i)).trans (size i),A.lift,A.section_lift,?_⟩
  intro m r
  simp only [agrees g P u v hu hv]
  exact freq m r

omit [Fact p.Prime] in
private theorem onCoeffs (hp : p.Prime) (T : Tower p) (a : ℕ) (z : Integral p) (n : ℕ)
    (h : scalarProjection p a z = n) : T.proj a (T.incl hp z) = n := by
  change projection p a z = n at h
  rw [T.proj_incl,h,map_natCast]
end

section Proofs
variable {p b t w : ℕ} {I S L R N : Type} [Field L] [CommRing R] [Fintype N] [DecidableEq N]
  [Fact p.Prime] [NeZero b] [NeZero t]
  [Fintype I] [Fintype S] {free m : ℕ} {P : Base p N} {u v : S → Bool}
  {hu : ∀ s, p ≠ 2 → u s = false} {hv : ∀ s, p ≠ 2 → v s = false}
  {extra : ∀ L : Type, [Field L] → (I → L) → (I → L) → Prop}

private theorem exportRow (h : Row p b t w free I P u v hu hv extra) :
    row p b t w free I P u v extra := by
  obtain ⟨T,g,hr,hi,deg,cov,reg,good,law,ex⟩ := h
  let hp := (Fact.out : p.Prime)
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain hp
  refine ⟨T,inferInstance,inferInstance,inferInstance,fromRep g,hr,?_,deg,?_,good,?_,
    lawProof g P u v hu hv law,ex⟩
  · intro a z n hz
    change T.proj a (g.incl z) = n
    rw [hi]
    exact onCoeffs hp T a z n hz
  · change ∀ x y, x^b = 1 → y^t = 1 →
      value (mapSymbol (g.red.comp g.incl) (Signed.returnSymbol P).det) x y = 0 → _
    rw [hi,hr]
    exact cov.2
  · unfold slopes
    change ∀ x y, x^b = 1 → y^t = 1 →
      independentAt p (mapSymbol (g.red.comp g.incl) (Signed.returnSymbol P).det) x y
    rw [hi,hr]
    exact reg

omit [Fintype I] [Fintype S] in
private theorem exportShows {encode : (I → LiftChoice S m) → List (Rec m)}
    {total ordered frames : ℕ} (h : Shows p b t w P u v hu hv encode total ordered frames) :
    shows p b t w P u v encode total ordered frames := by
  obtain ⟨T,g,hr,hi,deg,cov,good,A,n,inj,a,c⟩ := h
  let hp := (Fact.out : p.Prime)
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain hp
  refine ⟨T,inferInstance,inferInstance,inferInstance,fromRep g,hr,?_,deg,?_,good,
    A.lift,A.section_lift,n,inj,?_,?_⟩
  · intro j z k hz
    change T.proj j (g.incl z) = k
    rw [hi]
    exact onCoeffs hp T j z k hz
  · change ∀ x y, x^b = 1 → y^t = 1 →
      value (mapSymbol (g.red.comp g.incl) (Signed.returnSymbol P).det) x y = 0 → _
    rw [hi,hr]
    exact cov.2
  · simp only [agrees g P u v hu hv]
    exact a
  · simp only [agrees g P u v hu hv]
    exact c
end Proofs

section FourthProof
variable {L R : Type} [Field L] [CommRing R] [CharP L 2] [Finite L] [IsDomain R]
    (g : Representatives 2 3 3 Bool R L)

private theorem exportFourth (h : FourthResult g) : fourthResult (fromRep g) := by
  obtain ⟨A,signs,all⟩ := h
  have agr {m : ℕ} (x : Fin (m+1) → Input) (r : Bool → LiftChoice Sign m) :
      outcome (fromRep g) lpFourthP Prod.fst Prod.snd A.lift x r = A.outcome x r :=
    agrees g lpFourthP Prod.fst Prod.snd binaryX binaryY A x r
  refine ⟨A.lift,A.section_lift,?_,?_⟩
  · intro r
    simp only [agr]
    exact signs r
  intro m fixed
  have sm (U : Finset Pos) (event : (Bool → LiftChoice Sign m) → Prop) :
      frequency (fromRep g) m (D (fromRep g) lpFourthP Prod.fst Prod.snd)
        (freeDraw 2 m U fixed) event =
        (A.restricted (integralRed 2) rfl U fixed).frequency event := by
    let f := fourthFamily g
    let ff := f.restrict (integralRed 2) rfl U fixed
    let Q := A.restricted (integralRed 2) rfl U fixed
    have eq (x : Fin (m+1) → U → Bit) (i : Bool) :
        D (fromRep g) lpFourthP Prod.fst Prod.snd (freeDraw 2 m U fixed x) i =
        ff.value 1 (assemble 2 Q.lift x) i := by
      rw [dEval g lpFourthP Prod.fst Prod.snd binaryX binaryY]
      funext s
      let B := assemble 2 Q.lift x
      change (f.A i s + (2^1 : ℕ) • f.B i s (fixed + place U B)).det =
        (f.A i s + (2:ℕ) • f.B i s fixed + (2^1 : ℕ) • f.B i s (place U B)).det
      rw [map_add,smul_add,pow_one,add_assoc]
    have obs (x : Fin (m+1) → U → Bit) (i : Bool) (a : LiftChoice Sign m) :
        measured 2 (D (fromRep g) lpFourthP Prod.fst Prod.snd (freeDraw 2 m U fixed x) i) a =
        ff.observed (assemble 2 Q.lift x) i a := by
      rw [eq]
      rcases a with _|⟨s,k⟩ <;> rfl
    simp only [frequency,obs]
    rfl
  have lg (event : (Bool → LiftChoice Sign m) → Prop) :
      frequency (fromRep g) m (D (fromRep g) lpFourthP Prod.fst Prod.snd)
        (fun x : Fin (m+1) → Input => assemble 2 A.lift x) event = A.frequency event := by
    change Nat.card {x : Fin (m+1) → Input // ∃ r, outcome (fromRep g) lpFourthP
      Prod.fst Prod.snd A.lift x r ∧ event r} = _
    simp only [agr]
    rfl
  have laws (U : Finset Pos) :
      preserves (fromRep g) A.lift m fixed U = LiftParameters.preserves g A m fixed U := by
    unfold preserves
    simp only [sm,lg]
    rfl
  simp only [sm,laws]
  exact all m fixed
end FourthProof

end Parameters
open Ducci Ducci.Grid Ducci.LiftRealization Ducci.LiftTable Ducci.LiftParameters Parameters Function Polynomial
attribute [local instance] Ducci.Grid.Orbit.Representatives.instField
    Ducci.Grid.Orbit.Representatives.instChar Ducci.Grid.Orbit.Representatives.instFinite
variable {p b t w : ℕ} {I S L R N : Type} [Field L] [CommRing R] [Fintype N] [DecidableEq N]

theorem lpTimeEq (P : lpBase p N) : Signed.returnSymbol P = timeSymbol P :=
  Ducci.LiftParameters.time_eq P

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
          g.good (Signed.returnSymbol P) :=
  by
    let _ := T.field.toField
    let h := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    refine ⟨h,T.incl hp,onCoeffs hp T,?_⟩
    intro s
    obtain ⟨g,hr,hi,d,xx,yy,_,good⟩ := materialize hp hb ht hw T Z W P s
    exact ⟨fromRep g,hr,hi,d,xx,yy,good⟩

variable [Fact p.Prime] [NeZero b] [NeZero t] [CharP L p] [Finite L] [IsDomain R]
    [Fintype I] [Fintype S] [Nonempty S]

theorem lpActualLaw (g : LiftData p b t I R L) (P : lpBase p N)
    (u v : S → Bool) (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    (deg : g.d = fun _ => w) (good : g.good (Signed.returnSymbol P))
    (inj : Injective fun s => (u s,v s)) (free : ℕ)
    (size : p^(b*Fintype.card N*Fintype.card N) = free * (p^w)^Fintype.card I) :
    law g P u v w free :=
  lawProof g.actual P u v hu hv (actual_law g.actual P u v hu hv deg good inj free size)

end Towers
section Powers

theorem lpPowerEq {a : L} (nz : a ≠ 0) (ord : orderOf a = b) (m n : ℕ) :
    a^m = a^n ↔ m%b = n%b :=
  Ducci.LiftParameters.power_eq nz ord m n

variable [NeZero b]

theorem lpPowerCover {a : L} (nz : a ≠ 0) (ord : orderOf a = b) (x : L) (hx : x^b = 1) :
    ∃ j : Fin b, a^j.val = x :=
  Ducci.LiftParameters.power_cover nz ord x hx

theorem lpPlusRegular {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    independentAt 2 (scalarTime (1+X)) x y :=
  Ducci.LiftParameters.plus_regular hx hy

variable [CharP L 2]

theorem lpPlusSeed (prime : b.Prime) (exp : b+1 = 2^w)
    (Z : Roots L b) (r : Powers b w I) :
    Nonempty (Seed 2 b b w I L (scalarTime (1+X))) :=
  Ducci.LiftParameters.plus_seed prime exp Z r

theorem lpExponents3 : ∃ e : Powers 3 2 Unit, e.e = fun _ => 1 :=
  ⟨exponents3,rfl⟩

theorem lpExponents7 : ∃ e : Powers 7 3 Bool, e.e = fun i => if i then 3 else 1 :=
  ⟨exponents7,rfl⟩

end Powers
section Third

theorem lpPrimitive4 (Z : Roots L 4) : ∃ a : L, a^2 = -1 :=
  Ducci.LiftParameters.primitive4 Z

variable [CharP L 3]

theorem lpThreeEq : (3:L) = 0 :=
  Ducci.LiftParameters.three_eq (L := L)

theorem lpQuartic {a : L} (ha : a^2 = -1) :
    a^4 = 1 ∧ a^3 = -a ∧ a^3 ≠ a ∧ (1+a)^8 = 1 ∧ (1+a)^9 = 1+a :=
  Ducci.LiftParameters.quartic ha

theorem lpThirdEval {a : L} (ha : a^2 = -1) :
    (thirdPoly L).eval a = 1+a ∧
    a * (thirdPoly L).derivative.eval a / (thirdPoly L).eval a = -a :=
  Ducci.LiftParameters.third_eval ha

theorem lpThirdZero {x y : L} (hx : x^4 = 1) (hy : y^8 = 1) :
    value (scalarTime (thirdPoly L)) x y = 0 ↔ x^2 = -1 ∧ y = 1+x :=
  Ducci.LiftParameters.third_zero hx hy

theorem lpThirdSeed (Z : Roots L 4) :
    Nonempty (Seed 3 4 8 2 Unit L (scalarTime (thirdPoly L))) :=
  Ducci.LiftParameters.third_seed Z

end Third
section BinaryMatrix

theorem lpFourthValue (x y : L) : value (fourthDet L) x y = (block x y).det :=
  Ducci.LiftParameters.fourth_value x y

theorem lpRegularProduct {x y : L} {F H : Symbol2 L}
    (zero : value F x y = 0) (nz : value H x y ≠ 0) (reg : independentAt p F x y) :
    independentAt p (F*H) x y :=
  Ducci.LiftParameters.regular_product zero nz reg

variable [CharP L 2]

theorem lpFourthRegular {x y : L} (hx : x^3 = 1) (hy : y^3 = 1) :
    independentAt 2 (fourthDet L) x y :=
  Ducci.LiftParameters.fourth_regular hx hy

theorem lpFourthSeed (Z : Roots L 3) :
    ∃ s : Seed 2 3 3 2 Bool L (fourthDet L),
      (∀ i, s.x i ≠ 1) ∧ s.y false = s.x false ^ 2 ∧ s.y true = 1 :=
  Ducci.LiftParameters.fourth_seed Z

end BinaryMatrix

theorem lpFirstReduction (φ : Integral 2 →+* L) :
    mapSymbol φ (Signed.returnSymbol lpFirstP).det = scalarTime (1+X) :=
  Ducci.LiftParameters.first_reduction φ

theorem lpThirdReduction (φ : Integral 3 →+* L) :
    mapSymbol φ (Signed.returnSymbol lpThirdP).det = scalarTime (thirdPoly L) :=
  Ducci.LiftParameters.third_reduction φ

theorem lpFourthReduction (φ : Integral 2 →+* L) :
    mapSymbol φ (Signed.returnSymbol lpFourthP).det = fourthDet L :=
  Ducci.LiftParameters.fourth_reduction φ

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
    row p b t w free I P u v extra :=
  exportRow (realize hb ht hw free P u v hu hv inj size extra build)

theorem lpBinaryRow {b w : ℕ} [NeZero b] (prime : b.Prime) (eq : b+1 = 2^w)
    (hb : Nat.Coprime b 2) (hw : 0 < w) (r : Powers b w I)
    (size : 2^b = 2*(2^w)^Fintype.card I) :
    row 2 b b w 2 I lpFirstP Prod.fst Prod.snd
      (fun _ _ x y => ∀ i, y i = 1+x i) :=
  exportRow (Ducci.LiftParameters.binary_row prime eq hb hw r size)

theorem lpRowOne :
    row 2 3 3 2 2 Unit lpFirstP Prod.fst Prod.snd
      (fun _ _ x y => ∀ i, y i = 1+x i) :=
  exportRow (Ducci.LiftParameters.row_one)

theorem lpRowTwo :
    row 2 7 7 3 2 Bool lpFirstP Prod.fst Prod.snd
      (fun _ _ x y => ∀ i, y i = 1+x i) :=
  exportRow (Ducci.LiftParameters.row_two)

theorem lpRowThree :
    row 3 4 8 2 9 Unit lpThirdP plain plain
      (fun _ _ x y => ∀ i, x i ^ 2 = -1 ∧ y i = 1+x i) :=
  exportRow (Ducci.LiftParameters.row_three)

theorem lpRowFour :
    row 2 3 3 2 256 Bool lpFourthP Prod.fst Prod.snd
      (fun _ _ x y => (∀ i, x i ≠ 1) ∧ y false = x false ^ 2 ∧ y true = 1) :=
  exportRow (Ducci.LiftParameters.row_four)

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
            ∀ B, (F B i).val = ι (LiftTable.variation x y B) :=
  by
    let h := g.actual
    refine ⟨(fourthFamily h).F,Parameters.variation h lpFourthP Prod.fst Prod.snd binaryX binaryY,?_⟩
    intro i
    exact ⟨h.K i,h.instField i,h.instChar i,h.charts.embed i,h.charts.x i,h.charts.y i,
      RingHom.injective _,rfl,rfl,fun B => congrArg Subtype.val (fourth_digit h B i)⟩

theorem lpFourthColumns (deg : g.d = fun _ => 2) (ne : ∀ i, g.red (g.x i) ≠ 1)
    (a : g.red (g.y false) = g.red (g.x false)^2) (b : g.red (g.y true) = 1) :
    ∃ F : Input →+ (∀ i, g.K i),
      variationMap g lpFourthP Prod.fst Prod.snd F ∧
      ∀ U : Finset Pos, Surjective (columns F U) ↔ Surjective (columns digit U) :=
  ⟨(fourthFamily g.actual).F,Parameters.variation g.actual lpFourthP Prod.fst Prod.snd binaryX binaryY,
    fourth_columns g.actual deg ne a b⟩

theorem lpFourthResult (deg : g.d = fun _ => 2) (ne : ∀ i, g.red (g.x i) ≠ 1)
    (a : g.red (g.y false) = g.red (g.x false)^2) (b : g.red (g.y true) = 1)
    (good : g.good (Signed.returnSymbol lpFourthP)) : fourthResult g :=
  exportFourth g.actual (fourth_result g.actual deg ne a b
    (actual_law g.actual lpFourthP Prod.fst Prod.snd binaryX binaryY deg good
      (fun _ _ h => h) 256 (by decide)))

end Last

theorem lpFourthComplete : setup 2 3 3 2 Bool lpFourthP (fun _ _ _ g => fourthResult g) :=
  by
    obtain ⟨T,g,hr,hi,deg,cov,good,h⟩ := fourth_complete
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (T.residue_p_zero Nat.prime_two)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain Nat.prime_two
    refine ⟨T,inferInstance,inferInstance,inferInstance,fromRep g,hr,?_,deg,?_,good,exportFourth g h⟩
    · intro a z n hz
      change lpProjection T a (g.incl z) = n
      rw [hi]
      exact onCoeffs Nat.prime_two T a z n hz
    · change ∀ x y, x^3 = 1 → y^3 = 1 →
        value (mapSymbol (g.red.comp g.incl) (Signed.returnSymbol lpFourthP).det) x y = 0 → _
      rw [hi,hr]
      exact cov.2

section Reports
variable {m Q : ℕ}

theorem lpInChoices (Q : ℕ) (r : Rec m) :
    r ∈ choices m Q signs ↔ 0 < liftMultiplicity Q 4 r :=
  Ducci.LiftParameters.in_choices Q r

theorem lpChartSingle : Chart Q (firstCode (m := m)) (oneRow m Q signs) :=
  Ducci.LiftParameters.chart_single

theorem lpChartPair : Chart Q (pairCode (m := m)) (twoRow m Q) :=
  Ducci.LiftParameters.chart_pair

theorem lpChartPlain : Chart 9 (thirdCode (m := 1)) (oneRow 1 9 [(false,false)]) :=
  Ducci.LiftParameters.chart_plain

theorem lpCardList {α : Type} [DecidableEq α] (ls : List α) (pred : α → Prop)
    (h : ∀ x, x ∈ ls ↔ pred x) :
    Nat.card {x // pred x} = ls.dedup.length :=
  Ducci.LiftParameters.card_list ls pred h

end Reports

theorem lpCalculate {m free : ℕ} [NeZero p] [Fintype I] [Fintype S] {P : lpBase p N} {u v : S → Bool}
    {extra : ∀ L : Type, [Field L] → (I → L) → (I → L) → Prop}
    {encode : (I → LiftChoice S m) → List (Rec m)} {records : List (List (Rec m))}
    {total ordered frames : ℕ}
    (h : row p b t w free I P u v extra) (chart : Chart (p^w) encode records)
    (size : Nat.card (Fin (m+1) → Strip b N (ZMod p)) = total) (pos : 0 < free)
    (count : rowTotals w (p^w) (Fintype.card S) free records = (total,ordered,frames)) :
    shows p b t w P u v encode total ordered frames :=
  by
    obtain ⟨T,cp,fin,dom,g,hr,hi,deg,cover,good,_,⟨_,_,lift,hl,freq⟩,_⟩ := h
    let _ := T.field.toField
    let _ := cp
    have avail (r : I → LiftChoice S m) :
        (∃ x, outcome g P u v lift x r) ↔ 0 < mass (p^w) r := by
      rw [← Nat.mul_pos_iff_of_pos_left (pow_pos pos (m+1)),mass,← freq m r,Nat.card_pos_iff]
      exact ⟨fun ⟨x,h⟩ => ⟨⟨⟨x,h⟩⟩,inferInstance⟩,fun ⟨⟨⟨x,h⟩⟩,_⟩ => ⟨x,h⟩⟩
    have support (l) : l ∈ records ↔ ∃ r, encode r = l ∧ ∃ x, outcome g P u v lift x r := by
      simp only [chart.2,avail]
    obtain ⟨n,k⟩ := Prod.mk.inj (Prod.mk.inj count).2
    refine ⟨T,cp,fin,dom,g,hr,hi,deg,cover,good,lift,hl,size,chart.1,?_,?_⟩
    · exact (card_list records _ support).trans n
    · apply Eq.trans _ k
      apply card_list (records.map (frame w))
      intro l
      rw [List.mem_map]
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨r,rfl,h⟩ := (support _).mp ha
        exact ⟨r,rfl,h⟩
      · rintro ⟨r,rfl,h⟩
        exact ⟨encode r,(support _).mpr ⟨r,rfl,h⟩,rfl⟩

theorem lpNumerical :
    shows 2 3 3 2 lpFirstP Prod.fst Prod.snd (firstCode (m := 2)) 512 12 12 ∧
    shows 2 7 7 3 lpFirstP Prod.fst Prod.snd (pairCode (m := 1)) 16384 81 45 ∧
    shows 3 4 8 2 lpThirdP plain plain (thirdCode (m := 1)) 6561 3 3 ∧
    shows 2 3 3 2 lpFourthP Prod.fst Prod.snd (pairCode (m := 0)) 4096 16 10 :=
  by
    obtain ⟨a,b,c,d⟩ := numerical
    exact ⟨exportShows a,exportShows b,exportShows c,exportShows d⟩

end
end DucciClaims
