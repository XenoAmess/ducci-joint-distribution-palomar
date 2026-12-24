module
public import Thresholds
public import CoefficientLaw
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

/-- N is the cap on the terminal depth. None keeps the full list. -/
def cap (shift : ℕ) (N e : Option ℕ) : Option ℕ :=
  N.elim e (fun k => some (min (shift+k) (e.getD (shift+k))))
/-- Equality up to permutation after truncation at s+r+N. -/
def agree (s r : ℕ) (N : Option ℕ) (xs ys : List (Option ℕ)) : Prop :=
  (xs.map (cap (s+r) N)).Perm (ys.map (cap (s+r) N))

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
/-- A negative sign in either direction needs positive order in that direction. -/
def canUse {S : Type} (u v : S → Bool) (o : ℕ × ℕ) (a : S) :=
  (u a = true → 0 < o.1) ∧ (v a = true → 0 < o.2)
/-- Include every signed pair at two and the positive pair elsewhere. -/
def completeSigns {S : Type} (p : ℕ) (u v : S → Bool) :=
  ∀ e δ : Bool, (p ≠ 2 → e = false ∧ δ = false) → ∃ a, u a = e ∧ v a = δ
/-- The given list, after restoring any removed units, accounts for the kernel at every precision. -/
def profile {p : ℕ} (b t : ℕ) {N : Type} [Fintype N] [DecidableEq N]
    (A : Matrix N N (Symbol2 (Integral p))) (s r : ℕ) (L : List (Option ℕ)) (removed : ℕ) :=
  KernelProfile p 1 (Fintype.card N * (b*p^s) * (t*p^r))
    (fun a => globalCount (b*p^s) (t*p^r) (coeffLevels A a))
    (List.replicate removed (some 0) ++ L)
open scoped Classical
open Ducci.CoefficientLaw MvPolynomial
/-- The measured height on an array of signed determinants, with no record tuple supplied. -/
noncomputable def tally {S O I : Type} [Fintype I] {R : I → Type} [∀ i, CommRing (R i)]
    (p : ℕ) (D : ∀ i, S → R i) (w : I → ℕ) (allowed : O → S → Prop) (o : O) (n : ℕ) :=
  ∑ i, w i * (if ∃ a, allowed o a ∧ (p:R i)^(n+2) ∣ D i a then 1 else 0)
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

private theorem cap_eq (s : ℕ) (N : Option ℕ) : cap s N = observe s N := by
  funext e
  cases N <;> rfl
private theorem agree_eq (s r : ℕ) (N : Option ℕ) (xs ys : List (Option ℕ)) :
    agree s r N xs ys = agrees s r N xs ys := by
  simp only [agree,agrees,cap_eq]


private theorem xAdmissible {p : ℕ} (s : Signs p) (h : p ≠ 2) : xSign s = false :=
  congrArg Prod.fst (s.property.resolve_left h)
private theorem yAdmissible {p : ℕ} (s : Signs p) (h : p ≠ 2) : ySign s = false :=
  congrArg Prod.snd (s.property.resolve_left h)
private theorem signsInjective {p : ℕ} : Injective (fun s : Signs p => (xSign s,ySign s)) :=
  fun _ _ h => Subtype.ext h


theorem heightRecovery {b t : ℕ} (p s r m : ℕ) (N : Option ℕ) (Z : Finset (Charts b t))
    (d e : Charts b t → Option ℕ) (hd : ∀ x ∈ Z, 1 ≤ (d x).getD 1)
    (he : ∀ x ∈ Z, 1 ≤ (e x).getD 1) :
    agree s r N (entries p s r m Z d) (entries p s r m Z e) ↔
    ∀ n : ℕ, n+1 < N.getD (n+2) →
      aboveLevel (s+r+1+n) (entries p s r m Z d) =
      aboveLevel (s+r+1+n) (entries p s r m Z e) := by
  rw [agree_eq]
  exact Ducci.Grid.Orbit.height_iff p s r m N Z d e hd he

theorem orbitHeight {p b t : ℕ} {I : Type} [Fintype I] [NeZero b] [NeZero t]
    (hp : p.Prime) (T : Tower p) {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    (A : Matrix N N (Symbol2 (Integral p))) (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (s r n : ℕ) (L : List (Option ℕ)) (removed : ℕ)
    (counts : profile b t A s r L removed)
    {S : Type} (u v : S → Bool)
    (hu : ∀ a, p ≠ 2 → u a = false) (hv : ∀ a, p ≠ 2 → v a = false)
    (all : completeSigns p u v) :
    let _ := T.field.toField
    let G := gridDet (T.e 1) (coeffLevels A 1)
    ∀ [CharP (T.R 1) p] (g : LiftData p b t I T.Limit (T.R 1)),
      g.red = T.red → (∀ z a, T.proj a (g.incl z) = ((scalarProjection p a z).val : T.R a)) →
      (∀ x y : T.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
      (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) →
      (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
        ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧ g.red (g.y i)^(p^k.val) = y) →
      aboveLevel (s+r+1+n) L =
        ∑ i, g.d i * (if ∃ a, canUse u v (s,r) a ∧
          (p:g.O i)^(n+2) ∣ pairedDet g u v A i a then 1 else 0) := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro _ G _ g red inc slope zeros cover
  have hi : g.incl = T.incl hp := by
    apply RingHom.ext
    intro z
    apply T.limit_ext
    intro a
    rw [inc,T.proj_incl]
    exact ((congrArg (scalarIn (T.co.drop hp.pos a).nil)
      (ZMod.natCast_zmod_val (projection p a z)).symm).trans (map_natCast _ _)).symm
  have test : T.logarithmicTest hp b t (detAt T.co hp (levels A) 1) := by
    intro x y hx hy he
    exact (T.slope_iff hp _ _).mpr (slope x y hx hy he)
  exact Ducci.Grid.Orbit.observed_height hp T A Z W s r n L removed counts test
    u v hu hv all g.actual red hi ⟨zeros,cover⟩

theorem measuredTable {p m : ℕ} {I S O : Type} [Fintype I] {R : I → Type}
    [∀ i, CommRing (R i)] (D : ∀ i, S → R i) (w : I → ℕ)
    (allowed : O → S → Prop) (o : O) (r : I → LiftChoice S m)
    (obs : ∀ i, measured p (D i) (r i))
    (unique : ∀ i a b, (p:R i)^2 ∣ D i a → (p:R i)^2 ∣ D i b → a = b)
    (n : ℕ) (hn : n ≤ m) :
    (∑ i, w i * (if ∃ a, allowed o a ∧ (p:R i)^(n+2) ∣ D i a then 1 else 0)) =
      Family.table w allowed r o n := by
  have eq (i : I) : (∃ a, allowed o a ∧ (p:R i)^(n+2) ∣ D i a) ↔
      ∃ a k, r i = some (a,k) ∧ allowed o a ∧ n ≤ k.val := by
    have h := obs i
    rw [Nat.add_comm n 2]
    constructor
    · rintro ⟨a,ha,hp⟩
      have ha2 : (p:R i)^2 ∣ D i a := (pow_dvd_pow _ (Nat.le_add_right 2 n)).trans hp
      rcases e : r i with _ | ⟨b,k⟩
      · rw [e] at h
        exact (h ⟨a,ha2⟩).elim
      · rw [e] at h
        have ab := unique i a b ha2 h.1
        subst b
        exact ⟨a,k,rfl,ha,(h.2 n hn).mp hp⟩
    · rintro ⟨a,k,e,ha,le⟩
      rw [e] at h
      exact ⟨a,ha,(h.2 n hn).mpr le⟩
  rw [Ducci.LiftRealization.Family.table,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eq,mul_ite,mul_one,mul_zero]

theorem recordTable {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I]
    (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A)
    (inj : Injective fun a => (u a,v a)) (m : ℕ) :
    ∃! q : I → LiftChoice S m, (∀ i, measured p (pairedDet g u v A i) (q i)) ∧
      ∀ s r n : ℕ, n ≤ m →
        (∑ i, g.d i * (if ∃ a, canUse u v (s,r) a ∧
            (p:g.O i)^(n+2) ∣ pairedDet g u v A i a then 1 else 0)) =
          Family.table g.d (canUse u v) q (s,r) n := by
  let z := g.actual.signed u v hu hv
  let f := z.rectangle A
  have init := Ducci.Grid.Orbit.Representatives.first g.actual u v hu hv h inj
  let data := z.rectangleSampling A init g.actual.prime_nz
  have ev (i : I) : pairedDet g u v A i = f.value 1 0 i := by
    funext a
    exact (Ducci.LiftRealization.Family.value_zero f 1 i a).symm
  have same (i : I) (a : LiftChoice S m) :
      measured p (pairedDet g u v A i) a = f.observed 0 i a := by
    rw [ev]
    rcases a with _ | ⟨s,k⟩ <;> rfl
  obtain ⟨q,hq,un⟩ := Ducci.LiftRealization.Family.orbit_tuple f data.nz
    data.d data.start data.inj m 0
  have obs : ∀ i, measured p (pairedDet g u v A i) (q i) := by
    simpa only [same] using hq
  refine ⟨q,⟨obs,?_⟩,?_⟩
  · intro s r n le
    apply measuredTable (pairedDet g u v A) g.d (canUse u v) (s,r) q obs _ n le
    intro i a b
    rw [ev]
    exact Ducci.LiftRealization.Family.unique_sign f data.nz data.d data.start data.inj 0 i a b
  · intro q' h'
    apply un
    simpa only [same] using h'.1

theorem integralTable {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) :
    ∃ (T : Tower p) (_ : Roots (T.R 1) b) (_ : Roots (T.R 1) t),
      let _ := T.field.toField
      ∃ (_ : CharP (T.R 1) p),
        ∀ {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
          (A : Matrix N N (Symbol2 (Integral p))),
          let G := gridDet (T.e 1) (coeffLevels A 1)
          (∀ x y : T.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
          ∃ (I : Type) (_ : Fintype I) (g : LiftData p b t I T.Limit (T.R 1)),
            g.red = T.red ∧ (∀ z a, T.proj a (g.incl z) = ((scalarProjection p a z).val : T.R a)) ∧
            g.good A ∧ (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
              ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧ g.red (g.y i)^(p^k.val) = y) ∧
            ∀ m : ℕ, ∃ q : I → LiftChoice (Signs p) m,
              (∀ i, measured p (pairedDet g xSign ySign A i) (q i)) ∧
              ∀ s r n : ℕ, n ≤ m → ∀ (L : List (Option ℕ)) (removed : ℕ),
                profile b t A s r L removed →
                aboveLevel (s+r+1+n) L =
                  Family.table g.d (canUse xSign ySign) q (s,r) n := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,⟨Z⟩,⟨W⟩⟩ := Ducci.Grid.Tower.exists_grid hp hb ht
  refine ⟨T,Z,W,?_⟩
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := Ducci.Grid.Tower.domain T hp
  refine ⟨inferInstance,?_⟩
  intro N _ _ _ A G slope
  obtain ⟨I,F,g,red,inc,zeros,cover⟩ := Ducci.Grid.Orbit.system T hp hb ht Z W
    (fun x y => value G x y = 0)
  have incl (z : Integral p) (a : ℕ) :
      T.proj a (g.incl z) = ((projection p a z).val : T.R a) := by
    rw [inc,T.proj_incl]
    exact (congrArg (scalarIn (T.co.drop hp.pos a).nil)
      (ZMod.natCast_zmod_val (projection p a z)).symm).trans (map_natCast _ _)
  have good : (fromRep g).good A := by
    intro i
    change value (mapSymbol (g.red.comp g.incl) A.det) (g.red (g.x i)) (g.red (g.y i)) = 0 ∧
      independentAt p (mapSymbol (g.red.comp g.incl) A.det) (g.red (g.x i)) (g.red (g.y i))
    rw [red,inc]
    change value (mapSymbol ((T.proj 1).comp (T.incl hp)) A.det) _ _ = 0 ∧
      independentAt p (mapSymbol ((T.proj 1).comp (T.incl hp)) A.det) _ _
    rw [← Ducci.Grid.Orbit.det_levels]
    exact ⟨zeros i,slope _ _ (by rw [← map_pow,g.hx,map_one]) (by rw [← map_pow,g.hy,map_one])⟩
  rw [← red] at cover zeros
  refine ⟨I,F,fromRep g,red,incl,good,cover,?_⟩
  intro m
  obtain ⟨q,⟨obs,eq⟩,_⟩ := recordTable (fromRep g) xSign ySign xAdmissible yAdmissible
    A good signsInjective m
  refine ⟨q,obs,?_⟩
  intro s r n hn L removed counts
  have all : completeSigns (S := Signs p) p xSign ySign := by
    intro e d h
    by_cases hp2 : p = 2
    · exact ⟨⟨(e,d),Or.inl hp2⟩,rfl,rfl⟩
    exact ⟨⟨(e,d),Or.inr (Prod.ext (h hp2).1 (h hp2).2)⟩,rfl,rfl⟩
  exact (orbitHeight (S := Signs p) hp T A Z W s r n L removed counts xSign ySign
    xAdmissible yAdmissible all (fromRep g) red incl slope zeros cover).trans (eq s r n hn)

theorem emptyMass {S : Type} {m : ℕ} [Fintype S] {Q : ℕ} (pos : 0 < Q) (le : Fintype.card S ≤ Q) :
    mass Q (none : LiftChoice S m) = 1 - (Fintype.card S : ℚ) / Q :=
  Ducci.CoefficientLaw.mass_none pos le

theorem cappedMass {S : Type} {m : ℕ} [Fintype S] (Q : ℕ) (a : S) :
    mass Q (some (a, Fin.last m) : LiftChoice S m) = 1 / (Q : ℚ)^(m+1) :=
  Ducci.CoefficientLaw.mass_capped Q a

theorem interiorMass {S : Type} {m : ℕ} [Fintype S] {Q : ℕ} (pos : 0 < Q)
    (a : S) (k : Fin (m+1)) (lt : k.val < m) :
    mass Q (some (a,k) : LiftChoice S m) = ((Q : ℚ)-1) / (Q : ℚ)^(k.val+2) :=
  Ducci.CoefficientLaw.mass_interior pos a k lt

theorem totalMass {S : Type} {A : Type} [Field A] [Fintype A] [Fintype S] (m : ℕ)
    (a : S → A) (inj : Function.Injective a) :
    (∑ r : LiftChoice S m, mass (Fintype.card A) r) = 1 :=
  Ducci.CoefficientLaw.mass_total m a inj

theorem orbitFactor {I S : Type} {m : ℕ} [Fintype S] {Q : ℕ} (pos : 0 < Q) (le : Fintype.card S ≤ Q) (w : I → ℕ) (i : I) :
    (∑ a : LiftChoice S m, monomial (recordMark w i a) (mass Q a)) =
      MvPolynomial.C (1 - (Fintype.card S : ℚ) / Q) +
      ∑ s : S, ∑ k : Fin (m+1),
        MvPolynomial.C (mass Q (some (s,k) : LiftChoice S m)) * X (s,k) ^ w i :=
  Ducci.CoefficientLaw.factor pos le w i

theorem readTail {S O I : Type} {m : ℕ} [Fintype S] [Fintype I] (w : I → ℕ) (allowed : O → S → Prop) (r : I → LiftChoice S m)
    (o : O) (j : ℕ) :
    read allowed (totals w r) o j = Family.table w allowed r o j :=
  Ducci.CoefficientLaw.read_table w allowed r o j

theorem tailDifference {S : Type} {m : ℕ} (n : Counts S m) (s : S) (k : Fin (m+1)) :
    tail n s k.val = n (s,k) + tail n s (k.val+1) :=
  Ducci.CoefficientLaw.tail_step n s k

theorem tableFit {S O I : Type} {m : ℕ} [Fintype S] [Fintype I] (w : I → ℕ) (allowed : O → S → Prop) (H : Observation O m)
    (r : I → LiftChoice S m) :
    tableEvent w allowed H r ↔ fits allowed H (totals w r) :=
  Ducci.CoefficientLaw.tableEvent_iff w allowed H r

theorem oddInverse {S O : Type} [Fintype S] [Unique S] (o : O) :
    Inverts (CoefficientLaw.allSigns : O → S → Prop) (fun H _ => H o) :=
  Ducci.CoefficientLaw.odd_inverse o

theorem binaryInverse : Inverts admits binaryWeight :=
  Ducci.CoefficientLaw.binary_inverse

theorem oddCheck {S O : Type} {m : ℕ} [Fintype S] [Unique S] (H : Observation O m) (base : O)
    (consistent : ∀ o k, H o k = H base k)
    (ok : ∀ (s : S) k, 0 ≤ differences (fun h _ => h base) H s k) :
    fits CoefficientLaw.allSigns H (extract (fun h (_ : S) => h base) H) :=
  Ducci.CoefficientLaw.odd_check H base consistent ok

theorem binaryCheck {m : ℕ} (H : Observation CoefficientLaw.Signs m)
    (ok : ∀ s k, 0 ≤ differences binaryWeight H s k) :
    fits admits H (extract binaryWeight H) :=
  Ducci.CoefficientLaw.binary_check H ok

theorem fitWeights {S O : Type} {m : ℕ} [Fintype S] {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) {H : Observation O m} {n : Counts S m}
    (h : fits allowed H n) (s : S) (j : ℕ) (hj : j ≤ m+1) :
    weights inv H s j = tail n s j :=
  Ducci.CoefficientLaw.weights_of_fit left h s j hj

theorem fitDifferences {S O : Type} {m : ℕ} [Fintype S] {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) {H : Observation O m} {n : Counts S m}
    (h : fits allowed H n) (s : S) (k : Fin (m+1)) :
    differences inv H s k = n (s,k) :=
  Ducci.CoefficientLaw.differences_of_fit left h s k

theorem fitUnique {S O : Type} {m : ℕ} [Fintype S] {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) {H : Observation O m} {n : Counts S m}
    (h : fits allowed H n) : extract inv H = n :=
  Ducci.CoefficientLaw.extract_of_fit left h

theorem markedCoefficient {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)] {T : Type}
    (sur : Function.Surjective f.F)
    (mark : I → LiftChoice S m → T →₀ ℕ) (n : T →₀ ℕ) :
    probability P (fun r => n = ∑ i, mark i (r i)) =
      (generating (fun i => Fintype.card (K i)) mark).coeff n :=
  Ducci.CoefficientLaw.coefficient P sur mark n

theorem tableCoefficient {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (check : fits allowed H (extract inv H)) :
    probability P (tableEvent w allowed H) =
      (generating (fun i => Fintype.card (K i)) (recordMark w)).coeff (extract inv H) :=
  Ducci.CoefficientLaw.unlabelled P sur left w H check

theorem expandedCoefficient {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (check : fits allowed H (extract inv H)) :
    probability P (tableEvent w allowed H) =
      (∏ i, (MvPolynomial.C (1 - (Fintype.card S : ℚ) / Fintype.card (K i)) +
        ∑ s : S, ∑ k : Fin (m+1),
          MvPolynomial.C (mass (Fintype.card (K i)) (some (s,k) : LiftChoice S m)) *
            MvPolynomial.X (s,k) ^ w i)).coeff (extract inv H) :=
  Ducci.CoefficientLaw.unlabelled_explicit P sur left w H check

theorem positiveCoefficient {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (check : fits allowed H (extract inv H)) :
    0 < (generating (fun i => Fintype.card (K i)) (recordMark w)).coeff (extract inv H) ↔
      ∃ x r, P.outcome x r ∧ tableEvent w allowed H r :=
  Ducci.CoefficientLaw.attainable P sur left w H check

theorem rejectMismatch {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (bad : ¬ fits allowed H (extract inv H)) :
    probability P (tableEvent w allowed H) = 0 :=
  Ducci.CoefficientLaw.rejected P left w H bad

theorem rejectNegative {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (s : S) (k : Fin (m+1)) (bad : weights inv H s k.val < 0 ∨ differences inv H s k < 0) :
    probability P (tableEvent w allowed H) = 0 :=
  Ducci.CoefficientLaw.negative_rejected P left w H s k bad

theorem rejectOdd {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] {O : Type}
    (w : I → ℕ) (H : Observation O m) (o o' : O)
    (k : Fin (m+1)) (bad : H o k ≠ H o' k) :
    probability P (tableEvent w CoefficientLaw.allSigns H) = 0 :=
  Ducci.CoefficientLaw.odd_disagreement P w H o o' k bad

theorem binarySeven {p : ℕ} {S N V W : Type} {K R : Bool → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    (sur : Function.Surjective f.F)
    (size : Fintype.card S = 4) (fields : ∀ i, Fintype.card (K i) = 8) (m j : ℕ) :
    probability P (m := m) (fun r => Family.table (fun _ => 3) CoefficientLaw.allSigns r () 0 = j) =
      (if j = 0 then 1/4 else if j = 3 then 1/2 else if j = 6 then 1/4 else 0) :=
  Ducci.CoefficientLaw.binary_seven P sur size fields m j

theorem binaryThree {p m : ℕ} {S N V W : Type} {K R : Unit → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype S] [∀ i, Fintype (K i)]
    (size : Fintype.card S = 4) (field : Fintype.card (K ()) = 4)
    (w : W) (r : Unit → LiftChoice S m) (obs : ∀ i, f.observed w i (r i)) :
    Family.table (fun _ => 2) CoefficientLaw.allSigns r () 0 = 2 :=
  Ducci.CoefficientLaw.binary_three P size field w r obs

theorem cubeFormula {A : Type} [CommRing A] [IsDomain A] {z : A}
    (cube : z^3 = 1) (nontrivial : z ≠ 1) : 1 + z = -z^2 ∧ (1+z)^6 = 1 :=
  Ducci.CoefficientLaw.cube_identity cube nontrivial

theorem fiveOrbit {A : Type} [Field A] [CharP A 5] {z : A} (cube : z^3 = 1) (nz : z ≠ 1) :
    z^5 = z^2 ∧ z^5 ≠ z ∧ (z^2)^5 = z :=
  Ducci.CoefficientLaw.five_frobenius cube nz

theorem fiveKernel {A : Type} [Field A] [CharP A 5] {z : A} (cube : z^3 = 1) (nz : z ≠ 1) (B : Triple) :
    evalFive B z = 0 ↔ diagonal B :=
  Ducci.CoefficientLaw.five_kernel cube nz B

theorem fiveDepth {A : Type} [Field A] [CharP A 5] {R : Type} [CommRing R] [IsDomain R] (π : R →+* A)
    (ker : ∀ v, π v = 0 ↔ (5 : R) ∣ v) (nz : (5 : R) ≠ 0)
    (z : R) (cube : z^3 = 1) (nontrivial : π z ≠ 1)
    (B : Triple) (b : R) (evaluation : π b = evalFive B (π z)) :
    (5 : R)^2 ∣ (-z^2) - (1 + z + 5*b) ↔ diagonal B :=
  Ducci.CoefficientLaw.five_depth π ker nz z cube nontrivial B b evaluation

theorem fiveCounts :
    Nat.card Triple = 125 ∧ Nat.card {B // diagonal B} = 5 ∧
      Nat.card {B // ¬ diagonal B} = 120 ∧ (Nat.card {B // diagonal B} : ℚ) / Nat.card Triple = 1/25 :=
  Ducci.CoefficientLaw.five_counts

theorem fiveResidueGrid {A : Type} [Field A] [CharP A 5] {z : A} (cube : z^3 = 1) (nz : z ≠ 1) (x : A) :
    x^3 = 1 ∧ (1+x)^6 = 1 ↔ x = z ∨ x = z^2 :=
  Ducci.CoefficientLaw.five_residue_grid cube nz x

theorem fiveSlope {A : Type} [Field A] [CharP A 5] {z : A} (cube : z^3 = 1) (nz : z ≠ 1) (a : ZMod 5) :
    z / (1+z) ≠ scalarMap 5 A a :=
  Ducci.CoefficientLaw.five_slope cube nz a

theorem fiveTableValues (B : Triple) (o : CoefficientLaw.Signs) :
    fiveTable B o = if diagonal B then 2 else 0 :=
  Ducci.CoefficientLaw.five_table B o

theorem fiveHistogram :
    Nat.card {B // ∀ o, fiveTable B o = 2} = 5 ∧
    Nat.card {B // ∀ o, fiveTable B o = 0} = 120 ∧
    Nat.card {B // fiveTable B (false,false) = 2 ∧ fiveTable B (true,false) = 0 ∧
      fiveTable B (false,true) = 0 ∧ fiveTable B (true,true) = 0} = 0 ∧
    (Nat.card {B // fiveTable B (false,false) = 2} : ℚ) / Nat.card Triple = 1/25 :=
  Ducci.CoefficientLaw.five_histogram

theorem heightProbability {p m : ℕ} {S N V W I : Type} {K R : I → Type}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m) :
    ((Nat.card {x : Fin (m+1) → V // ∀ o (k : Fin (m+1)),
        tally p (f.value 1 (assemble p P.lift x)) w allowed o k.val = H o k} : ℚ) /
      Nat.card (Fin (m+1) → V)) =
      if fits allowed H (extract inv H) then
        (generating (fun i => Fintype.card (K i)) (recordMark w)).coeff (extract inv H)
      else 0 := by
  have eq (x : Fin (m+1) → V) :
      (∀ o (k : Fin (m+1)), tally p (f.value 1 (assemble p P.lift x)) w allowed o k.val = H o k) =
      (∃ r, P.outcome x r ∧ tableEvent w allowed H r) := by
    let B := assemble p P.lift x
    obtain ⟨q,hq,un⟩ := Ducci.LiftRealization.Family.Sampling.unique P x
    have a (i : I) : measured p (f.value 1 B i) (q i) := by
      have h := hq i
      generalize q i = r at h ⊢
      rcases r with _ | ⟨s,k⟩ <;> exact h
    have same (o : O) (k : Fin (m+1)) :
        tally p (f.value 1 B) w allowed o k.val = Family.table w allowed q o k.val :=
      measuredTable (f.value 1 B) w allowed o q a
        (Ducci.LiftRealization.Family.unique_sign f P.nz P.d P.start P.inj B) _ (Nat.le_of_lt_succ k.isLt)
    apply propext
    constructor
    · exact fun h => ⟨q,hq,fun o k => (same o k).symm.trans (h o k)⟩
    · rintro ⟨r,hr,t⟩ o k
      rw [un r hr] at t
      exact (same o k).trans (t o k)
  simp only [eq]
  split
  · rename_i h
    exact Ducci.CoefficientLaw.unlabelled P sur left w H h
  · rename_i h
    exact Ducci.CoefficientLaw.rejected P left w H h

theorem boxHeightLaw {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A)
    (inj : Injective fun s => (u s,v s)) (m : ℕ)
    (lift : Rectangle b t N (ZMod p) → Rectangle b t N (Integral p))
    (hl : ∀ x i j e, residueMap p (lift x i j e) = x i j e)
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) (H : Observation O m) :
    ((Nat.card {x : Fin (m+1) → Rectangle b t N (ZMod p) // ∀ o (k : Fin (m+1)),
        tally p (pairedDet g u v (A + p • Signed.expandBox (assemble p lift x)))
          g.d allowed o k.val = H o k} : ℚ) / Nat.card (Fin (m+1) → Rectangle b t N (ZMod p))) =
      if fits allowed H (extract inv H) then
        (generating (fun i => p^g.d i) (recordMark g.d)).coeff (extract inv H)
      else 0 := by
  let z := g.actual.signed u v hu hv
  let f := z.rectangle A
  have init := Ducci.Grid.Orbit.Representatives.first g.actual u v hu hv h inj
  let data := z.rectangleSampling A init g.actual.prime_nz
  have sur : Surjective f.F := by
    exact z.rectangle_surjective A (fun i => (g.actual.zero_simple u v hu hv h i).2)
  have sectionLift (x : Rectangle b t N (ZMod p)) : f.reduce (lift x) = x := by
    ext i j e
    exact hl x i j e
  have ev (B : Rectangle b t N (Integral p)) (i : I) :
      pairedDet g u v (A + p • Signed.expandBox B) i = f.value 1 B i := by
    funext s
    have he := z.box_evaluation A B 1 i s
    simp only [pow_one] at he
    unfold Family.value
    rw [pow_one]
    exact congrArg Matrix.det he
  let Q : f.Sampling := {data with lift := lift, section_lift := sectionLift}
  have prob := heightProbability Q sur left g.d H
  have eq (B : Rectangle b t N (Integral p)) :
      pairedDet g u v (A + p • Signed.expandBox B) = f.value 1 B := funext (ev B)
  simp only [g.actual.size] at prob
  simp only [eq]
  exact prob

theorem stripHeightLaw {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
    [Field L] [CharP L p] [Fact p.Prime] [Finite L] (g : LiftData p b t I R L)
    [NeZero b] [NeZero t] {N : Type} [Fintype N] [DecidableEq N]
    {S : Type} (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    [Fintype I] [Fintype S] [Nonempty S]
    (P : Matrix N N (Polynomial (Integral p))) (h : g.good (Signed.returnSymbol P))
    (inj : Injective fun s => (u s,v s)) (m : ℕ)
    (lift : Strip b N (ZMod p) → Strip b N (Integral p))
    (hl : ∀ x i j e, residueMap p (lift x i j e) = x i j e)
    {O : Type} {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) (H : Observation O m) :
    ((Nat.card {x : Fin (m+1) → Strip b N (ZMod p) // ∀ o (k : Fin (m+1)),
        tally p (pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine (assemble p lift x))))
          g.d allowed o k.val = H o k} : ℚ) / Nat.card (Fin (m+1) → Strip b N (ZMod p))) =
      if fits allowed H (extract inv H) then
        (generating (fun i => p^g.d i) (recordMark g.d)).coeff (extract inv H)
      else 0 := by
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
  have ev (B : Strip b N (Integral p)) (i : I) :
      pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine B)) i = f.value 1 B i := by
    funext s
    have he := z.strip_evaluation P B 1 i s
    simp only [pow_one] at he
    unfold Family.value
    rw [pow_one]
    exact congrArg Matrix.det he
  let Q : f.Sampling := {data with lift := lift, section_lift := sectionLift}
  have prob := heightProbability Q sur left g.d H
  have eq (B : Strip b N (Integral p)) :
      pairedDet g u v (Signed.returnSymbol (P + p • Signed.expandLine B)) = f.value 1 B := funext (ev B)
  simp only [g.actual.size] at prob
  simp only [eq]
  exact prob
end DucciClaims
