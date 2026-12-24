module
public import LiftConditions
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
/-- The four signed pairs at two and the positive pair at every odd prime.
A true coordinate indicates a minus sign. -/
abbrev Signs (p : ℕ) := {s : Bool × Bool // p = 2 ∨ s = (false,false)}
def xSign {p : ℕ} (s : Signs p) := s.val.1
def ySign {p : ℕ} (s : Signs p) := s.val.2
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
/-- Independent digits on all positions. -/
noncomputable def fullDraw (p m : ℕ) (x : Fin (m+1) → Matrix N N (E → ZMod p)) :
    Matrix N N (E → Integral p) :=
  assemble p (fun d => Matrix.of fun i j e => ((d i j e).val : Integral p)) x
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
private theorem xAdmissible {p : ℕ} (s : Signs p) (h : p ≠ 2) : xSign s = false :=
  congrArg Prod.fst (s.property.resolve_left h)
private theorem yAdmissible {p : ℕ} (s : Signs p) (h : p ≠ 2) : ySign s = false :=
  congrArg Prod.snd (s.property.resolve_left h)
private theorem signsInjective {p : ℕ} : Injective (fun s : Signs p => (xSign s,ySign s)) :=
  fun _ _ h => Subtype.ext h

private theorem coordinateProof {p b t : ℕ} {I R L N E S : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [Fintype N] [DecidableEq N] [Fintype E] [DecidableEq E] [Fintype I] [Fintype S] [Nonempty S]
    (f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → Integral p))
      g.actual.K g.actual.O)
    (data : f.Sampling) (sur : Surjective f.F) (red : f.reduce = coeffReduce (residueMap p))
    (redOrbit : ∀ i (q : g.O i), g.red q.val = (f.red i q).val)
    (D : Matrix N N (E → Integral p) → ∀ i, S → g.O i)
    (ev : ∀ B i, D B i = f.value 1 B i) :
    ∃ F : Matrix N N (E → ZMod p) →+ (∀ i, g.K i),
      Surjective F ∧
      (∀ B i s, ∃ q : g.O i, D B i s = D 0 i s + p*q ∧
        g.red q.val = (F (firstDigit p B) i).val) ∧
      (∃ U : Finset (N × N × E), U.card = ∑ i, g.d i ∧
        Bijective (fun x : U → ZMod p => F (insertFree U x))) ∧
      ∀ U : Finset (N × N × E),
        let cols := fun x : U → ZMod p => F (insertFree U x)
        (Surjective cols → (∑ i, g.d i) ≤ U.card ∧ ((∑ i, g.d i) = U.card → Bijective cols)) ∧
        (Bijective cols → ∀ (fixed : Matrix N N (E → Integral p)) (a : I → S),
          ∃ H : (U → Integral p) ≃ (∀ i, g.O i),
            (∀ w i, D (fixed + insertFree U w) i (a i) = p * H w i) ∧
            ∀ n : ℕ, ∀ w v, (∀ i, (p:g.O i)^n ∣ H w i - H v i) ↔
              ∃ z, w = v + p^n • z) ∧
        ∀ (fixed : Matrix N N (E → Integral p)) (m : ℕ) {J : Type} (allowed : J → S → Prop)
          (o : J) (a : S), (∀ s, allowed o s ↔ s = a) →
          ((∀ event : (J → ℕ → ℕ) → Prop,
            frequency g m D (freeDraw p m U fixed) (event ∘ tailTable g.d allowed) *
              Nat.card (Fin (m+1) → Matrix N N (E → ZMod p)) =
            frequency g m D (fullDraw p m) (event ∘ tailTable g.d allowed) *
              Nat.card (Fin (m+1) → U → ZMod p)) ↔ Surjective cols) ∧
          (frequency g m D (freeDraw p m U fixed) (fun r => ∀ i, ∃ k, r i = some (a,k)) *
            p^(∑ i, g.d i) = Nat.card (Fin (m+1) → U → ZMod p) ↔ Surjective cols) := by
  let P : f.Sampling := {data with
    lift := fun x => Matrix.of fun i j e => ((x i j e).val : Integral p)
    section_lift := by
      intro x
      rw [red]
      ext i j e
      exact (map_natCast (residueMap p) _).trans (ZMod.natCast_zmod_val _) }
  have size (i : I) : Nat.card (g.actual.K i) = p^g.d i := by
    rw [Nat.card_eq_fintype_card]
    exact g.actual.size i
  have count : Nat.card (∀ i, g.actual.K i) = p^(∑ i, g.d i) := by
    rw [Nat.card_pi,show (∏ i, Nat.card (g.actual.K i)) = ∏ i, p ^ g.d i from
      Finset.prod_congr rfl (fun i _ => size i),Finset.prod_pow_eq_pow_sum]
  refine ⟨f.F,sur,?_,Ducci.LiftRealization.minimum_coordinates f.F sur count,?_⟩
  · intro B i s
    obtain ⟨q,eq,rq⟩ := Ducci.LiftRealization.Family.variation f
      (show 0 < 1 by decide) 0 B 0 i s
    simp only [pow_zero,one_smul,zero_add,Nat.add_zero,pow_one] at eq
    rw [red] at rq
    rw [ev,ev]
    exact ⟨q,eq,(redOrbit i q).trans (congrArg Subtype.val rq)⟩
  intro U cols
  refine ⟨Ducci.LiftRealization.coordinate_budget f.F count U,?_⟩
  refine ⟨?_,?_⟩
  · intro bij fixed a
    let ff := f.restrict (residueMap p) red U fixed
    let Q := P.restricted (residueMap p) red U fixed
    have hp : p.Prime := Fact.out
    have ker (z : Integral p) (hz : residueMap p z = 0) : (p:Integral p) ∣ z := by
      have clear (n : ℕ) (e : n = p) (d : p ∣ n) (r : ZMod n) :
          ZMod.castHom d (ZMod p) r = 0 → r = 0 := by
        subst n
        intro hr
        rw [← ZMod.natCast_zmod_val r, map_natCast, ZMod.natCast_zmod_val] at hr
        exact hr
      exact ((Tower.prime hp).red_kernel hp z).mp
        (clear (p^1) (pow_one _) (by simp) (scalarProjection p 1 z) hz)
    have separated (z : U → Integral p) (h : ∀ n : ℕ, ∃ w, z = p^n • w) : z = 0 := by
      funext j
      apply (Tower.prime hp).separated hp
      intro n
      obtain ⟨w,hw⟩ := h n
      rw [hw]
      refine ⟨w j,?_⟩
      change p^n • w j = (p : Integral p)^n * w j
      rw [nsmul_eq_mul,Nat.cast_pow]
    obtain ⟨H,hH,iso⟩ := Ducci.LiftRealization.Family.divided_bijection ff Q.nz bij
      (Family.free_kernel U (residueMap p) ker) (complete_pi (complete_integral hp))
      separated g.actual.separated a (fun i => ⟨_, Q.start i (a i)⟩)
    refine ⟨H,?_,iso⟩
    intro w i
    rw [ev]
    refine Eq.trans ?_ (hH w i)
    change (f.A i (a i) + (p^1 : ℕ) • f.B i (a i) (fixed + place U w)).det =
      (f.A i (a i) + p • f.B i (a i) fixed + (p^1 : ℕ) • f.B i (a i) (place U w)).det
    rw [map_add,smul_add,pow_one,add_assoc]
  intro fixed m J allowed o a one
  let ff := f.restrict (residueMap p) red U fixed
  let Q := P.restricted (residueMap p) red U fixed
  have small (x : Fin (m+1) → U → ZMod p) (i : I) :
      D (freeDraw p m U fixed x) i = ff.value 1 (assemble p Q.lift x) i := by
    rw [ev]
    funext s
    let B := assemble p Q.lift x
    change (f.A i s + (p^1 : ℕ) • f.B i s (fixed + place U B)).det =
      (f.A i s + p • f.B i s fixed + (p^1 : ℕ) • f.B i s (place U B)).det
    rw [map_add,smul_add,pow_one,add_assoc]
  have sf (event : (I → LiftChoice S m) → Prop) :
      frequency g m D (freeDraw p m U fixed) event = Q.frequency event := by
    have obs (x : Fin (m+1) → U → ZMod p) (i : I) (a : LiftChoice S m) :
        measured p (D (freeDraw p m U fixed x) i) a = ff.observed (assemble p Q.lift x) i a := by
      rw [small]
      rcases a with _ | ⟨s,k⟩ <;> rfl
    simp only [frequency,obs]
    rfl
  have lf (event : (I → LiftChoice S m) → Prop) :
      frequency g m D (fullDraw p m) event = P.frequency event := by
    have obs (x : Fin (m+1) → Matrix N N (E → ZMod p)) (i : I) (a : LiftChoice S m) :
        measured p (D (fullDraw p m x) i) a = f.observed (assemble p P.lift x) i a := by
      rw [ev]
      rcases a with _ | ⟨s,k⟩ <;> rfl
    simp only [frequency,obs]
    rfl
  simp only [sf,lf]
  exact Ducci.LiftRealization.Family.coordinates P (residueMap p) red sur U fixed
    m g.d g.pos size allowed o a one


theorem orbitalSize {L : Type} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p]
    [Finite L] {x y : L} {d : ℕ} (pos : 0 < d)
    (hx : x^(p^d) = x) (hy : y^(p^d) = y)
    (least : ∀ e : ℕ, 0 < e → x^(p^e) = x → y^(p^e) = y → d ≤ e) :
    Nat.card (small x y) = p^d :=
  Ducci.Grid.Orbit.small_size pos hx hy least

theorem representativeSize {p b t : ℕ} {I R L : Type} [CommRing R] [Field L] [CharP L p]
    [Fact p.Prime] [Finite L] (g : LiftData p b t I R L) (i : I) :
    Nat.card (g.K i) = p^g.d i := by
  change Nat.card (g.actual.K i) = _
  rw [Nat.card_eq_fintype_card]
  exact Ducci.Grid.Orbit.Representatives.size g.actual i

theorem orbitSetup {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ T : Tower p,
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) p) (φ : Integral p →+* T.Limit),
        Injective φ ∧ (∀ z, T.red (φ z) = scalarMap p (T.R 1) (residueMap p z)) ∧
        ∀ {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N (Symbol2 (Integral p))),
          let G := mapSymbol (T.red.comp φ) A.det
          (∀ x y : T.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
          ∃ (I : Type) (_ : Fintype I) (g : LiftData p b t I T.Limit (T.R 1)),
            g.red = T.red ∧ g.incl = φ ∧ g.good A ∧
            ∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
              ∃ i, ∃ k : Fin (g.d i), T.red (g.x i)^(p^k.val) = x ∧ T.red (g.y i)^(p^k.val) = y := by
  obtain ⟨T,h⟩ := Ducci.Grid.Orbit.lifting_setup hp hb ht
  refine ⟨T,?_⟩
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  refine ⟨inferInstance,T.incl hp,T.incl_injective hp,T.red_incl hp,?_⟩
  intro N _ _ A G slope
  have reg : T.logarithmicTest hp b t G := by
    intro x y hx hy hxy
    exact (Ducci.Grid.Tower.slope_iff T hp _ _).mpr (slope x y hx hy hxy)
  obtain ⟨I,F,g,hr,hi,good,full⟩ := h A reg
  exact ⟨I,F,fromRep g,hr,hi,good,full⟩

theorem distinctPartials {p b t : ℕ} {I R L : Type} [CommRing R]
    [Field L] [CharP L p] [Fact p.Prime] (g : LiftData p b t I R L)
    {N : Type} [Fintype N] [DecidableEq N]
    {A : Matrix N N (Symbol2 (Integral p))}
    (h : g.good A) (i : I) :
    let x := g.red (g.x i)
    let y := g.red (g.y i)
    let D := x * (asX (g.red.comp g.incl) y A.det).derivative.eval x
    let E := y * (asY (g.red.comp g.incl) x A.det).derivative.eval y
    (asY (g.red.comp g.incl) x A.det).eval y = 0 ∧ D ≠ 0 ∧ E ≠ 0 ∧ D ≠ E :=
  Ducci.Grid.Orbit.Representatives.distinct_partials g.actual h i

theorem firstDigits {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A)
    (inj : Injective fun s => (u s,v s)) :
    ∃ d : ∀ i, S → g.O i, (∀ i s, pairedDet g u v A i s = p*d i s) ∧
      ∀ i, Injective (fun s => g.red (d i s).val) := by
  obtain ⟨d,eq,sep⟩ := Ducci.Grid.Orbit.Representatives.first g.actual u v hu hv h inj
  exact ⟨d,eq,fun i _ _ e => sep i (Subtype.ext e)⟩

theorem boxRecords {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A)
    (inj : Injective fun s => (u s,v s)) (r : I → Option (S × Option ℕ)) :
    (∃ B : Rectangle b t N (Integral p), ∀ i, Family.matchesRecord p (r i)
      (pairedDet g u v (A + p • Signed.expandBox B) i)) ↔
      ∀ i, r i = none → Fintype.card S < p^g.d i :=
  Ducci.Grid.Orbit.Representatives.box_records g.actual u v hu hv A h inj r

theorem stripRecords {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (P : Matrix N N (Polynomial (Integral p))) (h : g.good (Signed.returnSymbol P))
    (inj : Injective fun s => (u s,v s)) (r : I → Option (S × Option ℕ)) :
    (∃ B : Strip b N (Integral p), ∀ i, Family.matchesRecord p (r i)
      (pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine B)) i)) ↔
      ∀ i, r i = none → Fintype.card S < p^g.d i :=
  Ducci.Grid.Orbit.Representatives.strip_records g.actual u v hu hv P h inj r

theorem prescribeBox {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false) [Fintype I]
    (A : Matrix N N (Symbol2 (Integral p))) (reg : g.good A)
    (h : ℕ) (hh : 0 < h) (sign : I → S) (target : ∀ i, g.O i)
    (agree : ∀ i, (p:g.O i)^h ∣ target i - pairedDet g u v A i (sign i)) :
    ∃ B : Rectangle b t N (Integral p),
      let A' := A + (p^h : ℕ) • Signed.expandBox B
      (∀ i, pairedDet g u v A' i (sign i) = target i) ∧
      ∀ i s n, n ≤ h → ((p:g.O i)^n ∣ pairedDet g u v A' i s ↔
        (p:g.O i)^n ∣ pairedDet g u v A i s) :=
  Ducci.Grid.Orbit.Representatives.prescribe_box g.actual u v hu hv A
    (fun i => (g.actual.zero_simple u v hu hv reg i).2) h hh sign target agree

theorem prescribeStrip {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false) [Fintype I]
    (P : Matrix N N (Polynomial (Integral p))) (reg : g.good (Signed.returnSymbol P))
    (h : ℕ) (hh : 0 < h) (sign : I → S) (target : ∀ i, g.O i)
    (agree : ∀ i, (p:g.O i)^h ∣ target i - pairedDet g u v (Signed.returnSymbol P) i (sign i)) :
    ∃ B : Strip b N (Integral p),
      let A' := Signed.returnSymbol (P + (p^h : ℕ) • Signed.expandLine B)
      (∀ i, pairedDet g u v A' i (sign i) = target i) ∧
      ∀ i s n, n ≤ h → ((p:g.O i)^n ∣ pairedDet g u v A' i s ↔
        (p:g.O i)^n ∣ pairedDet g u v (Signed.returnSymbol P) i s) := by
  apply Ducci.Grid.Orbit.Representatives.prescribe_strip g.actual u v hu hv P _ _ h hh sign target agree
  · intro i
    have a := (g.actual.zero_simple u v hu hv reg i).1
    have e := Ducci.Grid.Orbit.Representatives.return_identity g.actual u v hu hv P i
    dsimp only at e
    rw [e] at a
    rw [Ducci.LiftRealization.Grid.returnAt,← characteristic_eval,← RingHom.map_det]
    exact a
  · intro i
    have e := Ducci.Grid.Orbit.Representatives.return_identity g.actual u v hu hv P i
    dsimp only at e
    rw [← e]
    exact (Ducci.Grid.Orbit.Representatives.zero_simple g.actual u v hu hv reg i).2

theorem numberOfSigns (p : ℕ) :
    Fintype.card (Signs p) = if p = 2 then 4 else 1 := by
  by_cases hp : p = 2
  · subst p
    decide
  rw [ite_eq_right hp]
  apply Fintype.card_eq_one_iff.mpr
  exact ⟨⟨(false,false),Or.inr rfl⟩,fun s => Subtype.ext (s.property.resolve_left hp)⟩

theorem binarySigns {b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L 2] [Finite L] (g : LiftData 2 b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    (A : Matrix N N (Symbol2 (Integral 2))) (h : g.good A) :
    ∃ d : ∀ i, Bool × Bool → g.O i,
      (∀ i s, pairedDet g Prod.fst Prod.snd A i s = 2*d i s) ∧
      ∀ i, Injective (fun s => g.red (d i s).val) := by
  simpa using firstDigits g (S := Bool × Bool) Prod.fst Prod.snd
    (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) A h (fun _ _ eq => eq)

theorem singleSign {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    (odd : p ≠ 2) (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A) :
    Fintype.card (Signs p) = 1 ∧ ∀ i, (p:g.O i) ∣ pairedDet g xSign ySign A i
      (⟨(false,false),Or.inr rfl⟩ : Signs p) := by
  obtain ⟨d,eq,_⟩ := firstDigits g (S := Signs p) xSign ySign xAdmissible yAdmissible
    A h signsInjective
  exact ⟨(numberOfSigns p).trans (ite_eq_right odd),fun i => ⟨_,eq i _⟩⟩

theorem boxLift {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ T : Tower p,
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) p) (φ : Integral p →+* T.Limit),
        Injective φ ∧ (∀ z, T.red (φ z) = scalarMap p (T.R 1) (residueMap p z)) ∧
        ∀ {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N (Symbol2 (Integral p))),
          let G := mapSymbol (T.red.comp φ) A.det
          (∀ x y : T.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
          ∃ (I : Type) (_ : Fintype I) (g : LiftData p b t I T.Limit (T.R 1)),
            g.red = T.red ∧ g.incl = φ ∧ g.good A ∧
            (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
              ∃ i, ∃ k : Fin (g.d i), T.red (g.x i)^(p^k.val) = x ∧ T.red (g.y i)^(p^k.val) = y) ∧
            (∀ i, Nat.card (g.K i) = p^g.d i) ∧
            (∀ r : I → Option (Signs p × Option ℕ),
              (∃ B : Rectangle b t N (Integral p), ∀ i, Family.matchesRecord p (r i)
                (pairedDet g xSign ySign (A + p • Signed.expandBox B) i)) ↔
              ∀ i, r i = none → (if p = 2 then 4 else 1) < p^g.d i) ∧
            ∀ h : ℕ, 0 < h → ∀ (sign : I → Signs p) (target : ∀ i, g.O i),
              (∀ i, (p:g.O i)^h ∣ target i - pairedDet g xSign ySign A i (sign i)) →
              ∃ B : Rectangle b t N (Integral p),
                let A' := (A + (p^h : ℕ) • Signed.expandBox B)
                (∀ i, pairedDet g xSign ySign A' i (sign i) = target i) ∧
                ∀ i (s : Signs p) n, n ≤ h → ((p:g.O i)^n ∣ pairedDet g xSign ySign A' i s ↔
                  (p:g.O i)^n ∣ pairedDet g xSign ySign A i s) := by
  obtain ⟨T,cp,φ,hi,hr,prep⟩ := orbitSetup hp hb ht
  refine ⟨T,cp,φ,hi,hr,?_⟩
  let _ := T.field.toField
  let _ : CharP (T.R 1) p := cp
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : IsDomain T.Limit := Ducci.Grid.Tower.domain T hp
  have _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  have _ : Nonempty (Signs p) := ⟨⟨(false,false),Or.inr rfl⟩⟩
  intro N _ _ A G slope
  obtain ⟨I,F,g,red,inc,good,full⟩ := prep A slope
  refine ⟨I,F,g,red,inc,good,full,representativeSize g,?_,?_⟩
  · intro r
    have h := boxRecords g (S := Signs p) xSign ySign xAdmissible yAdmissible
      A good signsInjective r
    rw [numberOfSigns] at h
    exact h
  · exact prescribeBox g (S := Signs p) xSign ySign xAdmissible yAdmissible A good

theorem stripLift {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ T : Tower p,
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) p) (φ : Integral p →+* T.Limit),
        Injective φ ∧ (∀ z, T.red (φ z) = scalarMap p (T.R 1) (residueMap p z)) ∧
        ∀ {N : Type} [Fintype N] [DecidableEq N] (P : Matrix N N (Polynomial (Integral p))),
          let G := mapSymbol (T.red.comp φ) (Signed.returnSymbol P).det
          (∀ x y : T.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
          ∃ (I : Type) (_ : Fintype I) (g : LiftData p b t I T.Limit (T.R 1)),
            g.red = T.red ∧ g.incl = φ ∧ g.good (Signed.returnSymbol P) ∧
            (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
              ∃ i, ∃ k : Fin (g.d i), T.red (g.x i)^(p^k.val) = x ∧ T.red (g.y i)^(p^k.val) = y) ∧
            (∀ i, Nat.card (g.K i) = p^g.d i) ∧
            (∀ r : I → Option (Signs p × Option ℕ),
              (∃ B : Strip b N (Integral p), ∀ i, Family.matchesRecord p (r i)
                (pairedDet g xSign ySign (Signed.returnSymbol (P + p • Signed.expandLine B)) i)) ↔
              ∀ i, r i = none → (if p = 2 then 4 else 1) < p^g.d i) ∧
            ∀ h : ℕ, 0 < h → ∀ (sign : I → Signs p) (target : ∀ i, g.O i),
              (∀ i, (p:g.O i)^h ∣ target i - pairedDet g xSign ySign (Signed.returnSymbol P) i (sign i)) →
              ∃ B : Strip b N (Integral p),
                let A' := (Signed.returnSymbol (P + (p^h : ℕ) • Signed.expandLine B))
                (∀ i, pairedDet g xSign ySign A' i (sign i) = target i) ∧
                ∀ i (s : Signs p) n, n ≤ h → ((p:g.O i)^n ∣ pairedDet g xSign ySign A' i s ↔
                  (p:g.O i)^n ∣ pairedDet g xSign ySign (Signed.returnSymbol P) i s) := by
  obtain ⟨T,cp,φ,hi,hr,prep⟩ := orbitSetup hp hb ht
  refine ⟨T,cp,φ,hi,hr,?_⟩
  let _ := T.field.toField
  let _ : CharP (T.R 1) p := cp
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : IsDomain T.Limit := Ducci.Grid.Tower.domain T hp
  have _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  have _ : Nonempty (Signs p) := ⟨⟨(false,false),Or.inr rfl⟩⟩
  intro N _ _ P G slope
  obtain ⟨I,F,g,red,inc,good,full⟩ := prep (Signed.returnSymbol P) slope
  refine ⟨I,F,g,red,inc,good,full,representativeSize g,?_,?_⟩
  · intro r
    have h := stripRecords g (S := Signs p) xSign ySign xAdmissible yAdmissible
      P good signsInjective r
    rw [numberOfSigns] at h
    exact h
  · exact prescribeStrip g (S := Signs p) xSign ySign xAdmissible yAdmissible P good

theorem boxLaw {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A)
    (inj : Injective fun s => (u s,v s)) (m : ℕ) (r : I → LiftChoice S m)
    (lift : Rectangle b t N (ZMod p) → Rectangle b t N (Integral p))
    (hl : ∀ x i j e, residueMap p (lift x i j e) = x i j e) :
    Nat.card {x : Fin (m+1) → Rectangle b t N (ZMod p) //
      ∀ i, measured p (pairedDet g u v (A + p • Signed.expandBox (assemble p lift x)) i) (r i)} *
        (∏ i, (p^g.d i)^(m+1)) =
    Nat.card (Fin (m+1) → Rectangle b t N (ZMod p)) *
        ∏ i, liftMultiplicity (p^g.d i) (Fintype.card S) (r i) := by
  let z := g.actual.signed u v hu hv
  let f := z.rectangle A
  have init := Ducci.Grid.Orbit.Representatives.first g.actual u v hu hv h inj
  let data := z.rectangleSampling A init g.actual.prime_nz
  have sur : Surjective f.F := by
    exact z.rectangle_surjective A (fun i => (g.actual.zero_simple u v hu hv h i).2)
  have sectionLift (x : Rectangle b t N (ZMod p)) : f.reduce (lift x) = x := by
    ext i j e
    exact hl x i j e
  have prob := Ducci.LiftRealization.Family.determinant_law f data.nz data.hz lift
    sectionLift sur data.d data.start data.inj r
  have ev (B : Rectangle b t N (Integral p)) (i : I) :
      pairedDet g u v (A + p • Signed.expandBox B) i = f.value 1 B i := by
    funext s
    have he := z.box_evaluation A B 1 i s
    simp only [pow_one] at he
    unfold Family.value
    rw [pow_one]
    exact congrArg Matrix.det he
  have obs (B : Rectangle b t N (Integral p)) (i : I) (a : LiftChoice S m) :
      measured p (pairedDet g u v (A + p • Signed.expandBox B) i) a = f.observed B i a := by
    rw [ev]
    rcases a with _ | ⟨s,k⟩ <;> rfl
  simp only [obs]
  simp only [g.actual.size] at prob
  rw [prob.1,prob.2]
  ac_rfl

theorem stripLaw {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (P : Matrix N N (Polynomial (Integral p))) (h : g.good (Signed.returnSymbol P))
    (inj : Injective fun s => (u s,v s)) (m : ℕ) (r : I → LiftChoice S m)
    (lift : Strip b N (ZMod p) → Strip b N (Integral p))
    (hl : ∀ x i j e, residueMap p (lift x i j e) = x i j e) :
    Nat.card {x : Fin (m+1) → Strip b N (ZMod p) //
      ∀ i, measured p (pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine (assemble p lift x))) i) (r i)} *
        (∏ i, (p^g.d i)^(m+1)) =
    Nat.card (Fin (m+1) → Strip b N (ZMod p)) *
        ∏ i, liftMultiplicity (p^g.d i) (Fintype.card S) (r i) := by
  let z := g.actual.signed u v hu hv
  let f := z.strip P
  have init := Ducci.Grid.Orbit.Representatives.first g.actual u v hu hv h inj
  let data := z.stripSampling P init g.actual.prime_nz
  have sur : Surjective f.F := by
    apply z.strip_surjective P
    · intro i
      have a := (g.actual.zero_simple u v hu hv h i).1
      have e := g.actual.return_identity u v hu hv P i
      dsimp only at e
      rw [e] at a
      rw [Ducci.LiftRealization.Grid.returnAt,← characteristic_eval,← RingHom.map_det]
      exact a
    · intro i
      have e := g.actual.return_identity u v hu hv P i
      dsimp only at e
      rw [← e]
      exact (g.actual.zero_simple u v hu hv h i).2
  have sectionLift (x : Strip b N (ZMod p)) : f.reduce (lift x) = x := by
    ext i j e
    exact hl x i j e
  have prob := Ducci.LiftRealization.Family.determinant_law f data.nz data.hz lift
    sectionLift sur data.d data.start data.inj r
  have ev (B : Strip b N (Integral p)) (i : I) :
      pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine B)) i = f.value 1 B i := by
    funext s
    have he := z.strip_evaluation P B 1 i s
    simp only [pow_one] at he
    unfold Family.value
    rw [pow_one]
    exact congrArg Matrix.det he
  have obs (B : Strip b N (Integral p)) (i : I) (a : LiftChoice S m) :
      measured p (pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine B)) i) a = f.observed B i a := by
    rw [ev]
    rcases a with _ | ⟨s,k⟩ <;> rfl
  simp only [obs]
  simp only [g.actual.size] at prob
  rw [prob.1,prob.2]
  ac_rfl

theorem boxCoordinates {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A)
    (inj : Injective fun s => (u s,v s)) :
    let D := fun B : Rectangle b t N (Integral p) => pairedDet g u v (A + p • Signed.expandBox B)
    ∃ F : Matrix N N ((Fin b × Fin t) → ZMod p) →+ (∀ i, g.K i),
      Surjective F ∧
      (∀ B i s, ∃ q : g.O i, D B i s = D 0 i s + p*q ∧
        g.red q.val = (F (firstDigit p B) i).val) ∧
      (∃ U : Finset (N × N × (Fin b × Fin t)), U.card = ∑ i, g.d i ∧
        Bijective (fun x : U → ZMod p => F (insertFree U x))) ∧
      ∀ U : Finset (N × N × (Fin b × Fin t)),
        let cols := fun x : U → ZMod p => F (insertFree U x)
        (Surjective cols → (∑ i, g.d i) ≤ U.card ∧ ((∑ i, g.d i) = U.card → Bijective cols)) ∧
        (Bijective cols → ∀ (fixed : Matrix N N ((Fin b × Fin t) → Integral p)) (a : I → S),
          ∃ H : (U → Integral p) ≃ (∀ i, g.O i),
            (∀ w i, D (fixed + insertFree U w) i (a i) = p * H w i) ∧
            ∀ n : ℕ, ∀ w v, (∀ i, (p:g.O i)^n ∣ H w i - H v i) ↔
              ∃ z, w = v + p^n • z) ∧
        ∀ (fixed : Matrix N N ((Fin b × Fin t) → Integral p)) (m : ℕ) {J : Type} (allowed : J → S → Prop)
          (o : J) (a : S), (∀ s, allowed o s ↔ s = a) →
          ((∀ event : (J → ℕ → ℕ) → Prop,
            frequency g m D (freeDraw p m U fixed) (event ∘ tailTable g.d allowed) *
              Nat.card (Fin (m+1) → Matrix N N ((Fin b × Fin t) → ZMod p)) =
            frequency g m D (fullDraw p m) (event ∘ tailTable g.d allowed) *
              Nat.card (Fin (m+1) → U → ZMod p)) ↔ Surjective cols) ∧
          (frequency g m D (freeDraw p m U fixed) (fun r => ∀ i, ∃ k, r i = some (a,k)) *
            p^(∑ i, g.d i) = Nat.card (Fin (m+1) → U → ZMod p) ↔ Surjective cols) := by
  let z := g.actual.signed u v hu hv
  let f := z.rectangle A
  have init := Ducci.Grid.Orbit.Representatives.first g.actual u v hu hv h inj
  let data := z.rectangleSampling A init g.actual.prime_nz
  have sur : Surjective f.F := by
    exact z.rectangle_surjective A (fun i => (g.actual.zero_simple u v hu hv h i).2)
  have ev (B : Rectangle b t N (Integral p)) (i : I) :
      pairedDet g u v (A + p • Signed.expandBox B) i = f.value 1 B i := by
    funext s
    have he := z.box_evaluation A B 1 i s
    simp only [pow_one] at he
    unfold Family.value
    rw [pow_one]
    exact congrArg Matrix.det he
  exact coordinateProof g f data sur rfl (fun _ _ => rfl) _ ev

theorem stripCoordinates {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (P : Matrix N N (Polynomial (Integral p))) (h : g.good (Signed.returnSymbol P))
    (inj : Injective fun s => (u s,v s)) :
    let D := fun B : Strip b N (Integral p) => pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine B))
    ∃ F : Matrix N N (Fin b → ZMod p) →+ (∀ i, g.K i),
      Surjective F ∧
      (∀ B i s, ∃ q : g.O i, D B i s = D 0 i s + p*q ∧
        g.red q.val = (F (firstDigit p B) i).val) ∧
      (∃ U : Finset (N × N × Fin b), U.card = ∑ i, g.d i ∧
        Bijective (fun x : U → ZMod p => F (insertFree U x))) ∧
      ∀ U : Finset (N × N × Fin b),
        let cols := fun x : U → ZMod p => F (insertFree U x)
        (Surjective cols → (∑ i, g.d i) ≤ U.card ∧ ((∑ i, g.d i) = U.card → Bijective cols)) ∧
        (Bijective cols → ∀ (fixed : Matrix N N (Fin b → Integral p)) (a : I → S),
          ∃ H : (U → Integral p) ≃ (∀ i, g.O i),
            (∀ w i, D (fixed + insertFree U w) i (a i) = p * H w i) ∧
            ∀ n : ℕ, ∀ w v, (∀ i, (p:g.O i)^n ∣ H w i - H v i) ↔
              ∃ z, w = v + p^n • z) ∧
        ∀ (fixed : Matrix N N (Fin b → Integral p)) (m : ℕ) {J : Type} (allowed : J → S → Prop)
          (o : J) (a : S), (∀ s, allowed o s ↔ s = a) →
          ((∀ event : (J → ℕ → ℕ) → Prop,
            frequency g m D (freeDraw p m U fixed) (event ∘ tailTable g.d allowed) *
              Nat.card (Fin (m+1) → Matrix N N (Fin b → ZMod p)) =
            frequency g m D (fullDraw p m) (event ∘ tailTable g.d allowed) *
              Nat.card (Fin (m+1) → U → ZMod p)) ↔ Surjective cols) ∧
          (frequency g m D (freeDraw p m U fixed) (fun r => ∀ i, ∃ k, r i = some (a,k)) *
            p^(∑ i, g.d i) = Nat.card (Fin (m+1) → U → ZMod p) ↔ Surjective cols) := by
  let z := g.actual.signed u v hu hv
  let f := z.strip P
  have init := Ducci.Grid.Orbit.Representatives.first g.actual u v hu hv h inj
  let data := z.stripSampling P init g.actual.prime_nz
  have sur : Surjective f.F := by
    apply z.strip_surjective P
    · intro i
      have a := (g.actual.zero_simple u v hu hv h i).1
      have e := g.actual.return_identity u v hu hv P i
      dsimp only at e
      rw [e] at a
      rw [Ducci.LiftRealization.Grid.returnAt,← characteristic_eval,← RingHom.map_det]
      exact a
    · intro i
      have e := g.actual.return_identity u v hu hv P i
      dsimp only at e
      rw [← e]
      exact (g.actual.zero_simple u v hu hv h i).2
  have ev (B : Strip b N (Integral p)) (i : I) :
      pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine B)) i = f.value 1 B i := by
    funext s
    have he := z.strip_evaluation P B 1 i s
    simp only [pow_one] at he
    unfold Family.value
    rw [pow_one]
    exact congrArg Matrix.det he
  exact coordinateProof g f data sur rfl (fun _ _ => rfl) _ ev
end DucciClaims
