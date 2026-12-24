module
public import MinimalLists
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
open Ducci.ViewKind Finset

attribute [local instance] Ducci.Grid.Orbit.Representatives.instField
    Ducci.Grid.Orbit.Representatives.instChar Ducci.Grid.Orbit.Representatives.instFinite
private def LiftData.actual {p b t : ℕ} {I R L : Type} [CommRing R] [Field L] [CharP L p]
    (g : LiftData p b t I R L) : Representatives p b t I R L :=
  ⟨g.hb,g.ht,g.red,g.ker,g.nz,g.sep,g.incl,g.residual,g.approx,g.x,g.y,
      g.hx,g.hy,g.d,g.pos,g.fx,g.fy,g.distinct⟩
private theorem cap_eq (s : ℕ) (N : Option ℕ) : cap s N = observe s N := by
  funext e
  cases N <;> rfl
private theorem agree_eq (s r : ℕ) (N : Option ℕ) (xs ys : List (Option ℕ)) :
    agree s r N xs ys = agrees s r N xs ys := by
  simp only [agree,agrees,cap_eq]

section Layers
variable {ι : Type*} [DecidableEq ι]
variable [Fintype ι]
omit [DecidableEq ι] in
/-- Theorem 4.4, validity of the depth two test configurations. -/
theorem minimumAtTwoValid (w : ι → ℕ) (A B : Finset ι) : (atTwo A B).valid w :=
  Ducci.atTwo_valid w A B

/-- Theorem 4.4, counts distinguishing the depth two configurations. -/
theorem minimumAtTwoRead (w : ι → ℕ) {J : ℕ → Prop} (base : J 0)
    (M : ViewKind → Prop) (A B C D : Finset ι) :
    readLayers w J M (atTwo A B) (atTwo C D) ↔
      (M first → orbitMass w A = orbitMass w C) ∧
      (M second → orbitMass w B = orbitMass w D) ∧
      (M common → orbitMass w (A ∩ B) = orbitMass w (C ∩ D)) :=
  Ducci.atTwo_read w base M A B C D

/-- Theorem 4.4, the exceptional case for the total weight. -/
theorem minimumTotalForced (w : ι → ℕ) [Nonempty ι] (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w → x.A = ∅ → x.B = ∅ →
      y.A = ∅ → y.B = ∅ → ∀ j, J j → orbitMass w (x.live j) = orbitMass w (y.live j)) ↔
    (∀ j, J j → j = 0) ∧ ∀ i, w i = 2 :=
  Ducci.total_forced w hw base

/-- Theorem 4.4, necessary and sufficient binary observation types. -/
theorem minimumSignedMinimum (w : ι → ℕ) [Nonempty ι] (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    determinesLayers w J M ↔ M first ∧ M second ∧
      (M total ∨ ((∀ j, J j → j = 0) ∧ ∀ i, w i = 2)) ∧
      (M common ∨ Function.Injective (orbitMass w)) :=
  Ducci.signed_minimum w hw base M

/-- Theorem 4.4, recovery of individual binary orbit records. -/
theorem minimumSignedIdentifies (w : ι → ℕ) {J : ℕ → Prop} (base : J 0) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w →
      readLayers w J (fun _ => True) x y →
        x.A = y.A ∧ x.B = y.B ∧ ∀ j, J j → x.live j = y.live j) ↔
    Function.Injective (orbitMass w) :=
  Ducci.signed_identifies w base

omit [Fintype ι] in
/-- Theorem 4.4, the empty zero set. -/
theorem minimumSignedEmpty (w : ι → ℕ) [IsEmpty ι] (J : ℕ → Prop) (M : ViewKind → Prop) :
    determinesLayers w J M :=
  Ducci.signed_empty w J M

omit [Fintype ι] [DecidableEq ι] in
/-- Theorem 4.4, a single observation at odd primes. -/
theorem minimumOddMinimum (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) →
       (∀ j k, j ≤ k → y k ⊆ y j) →
       (∀ k, M k → ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) →
        ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) ↔
    (IsEmpty ι ∨ ∃ k, M k) :=
  Ducci.odd_minimum w hw base M

omit [Fintype ι] [DecidableEq ι] in
/-- Theorem 4.4, recovery of individual positive records. -/
theorem minimumOddIdentifies (w : ι → ℕ) {J : ℕ → Prop} (base : J 0) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) →
       (∀ j k, j ≤ k → y k ⊆ y j) →
       (∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) →
        ∀ j, J j → x j = y j) ↔ Function.Injective (orbitMass w) :=
  Ducci.odd_identifies w base

omit [Fintype ι] [DecidableEq ι] in
/-- Theorem 4.4, unique depths for nested live sets. -/
theorem minimumLayersToDepths (L : ℕ → Finset ι) :
    (∀ j k, j ≤ k → L k ⊆ L j) ↔
    ∃! d : ι → Option ℕ, ∀ i j, i ∈ L j ↔ reachesDepth (d i) j :=
  Ducci.layers_to_depths L

/-- Theorem 4.4, retained thresholds and equality of capped depths. -/
theorem minimumReachesTruncated (c : ℕ) (a b : Option ℕ) :
    (∀ j, j < c → (reachesDepth a j ↔ reachesDepth b j)) ↔
    min c (a.getD c) = min c (b.getD c) :=
  Ducci.reaches_truncated c a b

end Layers

section Determinants
variable {I : Type*} [Fintype I] {R : I → Type*} [∀ i, CommRing (R i)]
  {S : Type*} {p : ℕ}

/-- Theorem 4.4, prescribed signs and exact depths at each threshold. -/
theorem minimumPrescribedIff {T : Type*} [CommRing T] (a : S) (h : Option ℕ)
    (D : S → T) (realized : Family.matchesRecord p (prescription a h) D)
    (exactly : ∀ n : ℕ, ¬ (p:T)^(2+n+1) ∣ Family.requested p (some n))
    (s : S) (j : ℕ) :
    (p:T)^(j+2) ∣ D s ↔ s = a ∧ reachesDepth h j :=
  Ducci.Grid.Orbit.prescribed_iff a h D realized exactly s j

omit [Fintype I] in
/-- Theorem 4.4, visibility of a sign at the given orders. -/
theorem minimumSignVisible (x : SignedLayers I) (i : I) (s r j : ℕ) :
    i ∈ x.visible j (kind s r) ↔
    allowed s r (signOf x i).1 (signOf x i).2 ∧ i ∈ x.live j :=
  Ducci.Grid.Orbit.sign_visible x i s r j

/-- Theorem 4.4, weighted counts for all four types. -/
theorem minimumBinaryCount (w : I → ℕ) (x : SignedLayers I) (H : ∀ i, PairSign → R i)
    (real : realizes 2 x H) (s r j : ℕ) :
    thresholdSum 2 w H (fun a => allowed s r a.1 a.2) j =
    orbitMass w (x.visible j (kind s r)) :=
  Ducci.Grid.Orbit.binary_count w x H real s r j

variable {W : Type*}
omit [Fintype I] in
/-- Theorem 4.4, realization of every valid signed record. -/
theorem minimumBinaryLift (w : I → ℕ) (hw : ∀ i, 2 ≤ w i)
    (H : W → ∀ i, PairSign → R i)
    (attain : ∀ r : I → Option (PairSign × Option ℕ),
      (∀ i, r i = none → Fintype.card PairSign < 2^w i) →
      ∃ z, ∀ i, Family.matchesRecord 2 (r i) (H z i))
    (exactly : ∀ i (n : ℕ), ¬ ((2:ℕ):R i)^(2+n+1) ∣ Family.requested 2 (some n))
    (x : SignedLayers I) (valid : x.valid w) : ∃ z, realizes 2 x (H z) :=
  Ducci.Grid.Orbit.binary_lift w hw H attain exactly x valid

/-- Theorem 4.4, extraction of valid signed records from a lift. -/
theorem minimumBinaryLayers (w : I → ℕ) (H : ∀ i, PairSign → R i)
    (unique : ∀ i a b, ((2:ℕ):R i)^2 ∣ H i a → ((2:ℕ):R i)^2 ∣ H i b → a = b)
    (force : ∀ i, w i = 2 → ∃ a, ((2:ℕ):R i)^2 ∣ H i a) :
    ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x H :=
  Ducci.Grid.Orbit.binary_layers w H unique force

section
variable {N V : Type*} {K : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, IsDomain (R i)]
    (f : Family 2 PairSign N V W K R)

/-- Theorem 4.4, both directions for a signed family. -/
theorem minimumBinaryCorrespondence (w : I → ℕ) (sz : ∀ i, Fintype.card (K i) = 2^w i)
    (P : f.Sampling) (H : W → ∀ i, PairSign → R i)
    (ev : ∀ z i a, H z i a = f.value 1 z i a)
    (attain : ∀ r : I → Option (PairSign × Option ℕ),
      (∀ i, r i = none → Fintype.card PairSign < 2^w i) →
      ∃ z, ∀ i, Family.matchesRecord 2 (r i) (H z i)) :
    (∀ z, ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x (H z)) ∧
    (∀ x : SignedLayers I, x.valid w → ∃ z, realizes 2 x (H z)) :=
  Ducci.Grid.Orbit.binary_correspondence f w sz P H ev attain

end

/-- Theorem 4.4, transport to another equivalent list comparison. -/
theorem minimumBinaryMinimal [Nonempty I] (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (H : W → ∀ i, PairSign → R i)
    (corr : (∀ z, ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x (H z)) ∧
      (∀ x : SignedLayers I, x.valid w → ∃ z, realizes 2 x (H z)))
    (J : ℕ → Prop) (base : J 0) (M : ViewKind → Prop)
    (eqList : W → W → ViewKind → Prop)
    (read : ∀ z y x t, realizes 2 x (H z) → realizes 2 t (H y) → ∀ k,
      eqList z y k ↔ ∀ j, J j → orbitMass w (x.visible j k) = orbitMass w (t.visible j k)) :
    (∀ z y, (∀ k, M k → eqList z y k) → ∀ k, eqList z y k) ↔ M first ∧ M second ∧
      (M total ∨ ((∀ j, J j → j = 0) ∧ ∀ i, w i = 2)) ∧
      (M common ∨ Function.Injective (orbitMass w)) :=
  Ducci.Grid.Orbit.binary_minimal w hw H corr J base M eqList read

/-- Theorem 4.4, both directions for a positive family. -/
theorem minimumSingleCorrespondence (w : I → ℕ) (hw : ∀ i, 1 < p^w i)
    (H : W → ∀ i, Unit → R i)
    (attain : ∀ r : I → Option (Unit × Option ℕ),
      (∀ i, r i = none → Fintype.card Unit < p^w i) →
      ∃ z, ∀ i, Family.matchesRecord p (r i) (H z i))
    (exactly : ∀ i (n : ℕ), ¬ (p:R i)^(2+n+1) ∣ Family.requested p (some n)) :
    (∀ z, ∃ L : ℕ → Finset I, monotoneDepth L ∧
      ∀ i j, (p:R i)^(j+2) ∣ H z i () ↔ i ∈ L j) ∧
    (∀ L : ℕ → Finset I, monotoneDepth L → ∃ z,
      ∀ i j, (p:R i)^(j+2) ∣ H z i () ↔ i ∈ L j) :=
  Ducci.Grid.Orbit.single_correspondence w hw H attain exactly

/-- Theorem 4.4, order independence for the positive sign. -/
theorem minimumSingleCount (w : I → ℕ) (H : ∀ i, Unit → R i) (L : ℕ → Finset I)
    (real : ∀ i j, (p:R i)^(j+2) ∣ H i () ↔ i ∈ L j) (s r j : ℕ) :
    thresholdSum p w H (fun _ => allowed s r false false) j = orbitMass w (L j) :=
  Ducci.Grid.Orbit.single_count w H L real s r j

end Determinants

/-- Theorem 4.4, full or capped grid lists from their heights. -/
theorem minimumGridHeights {b t : ℕ} (p s r m : ℕ) (N : Option ℕ) (Z : Finset (Charts b t))
    (d e : Charts b t → Option ℕ) (hd : ∀ x ∈ Z, 1 ≤ (d x).getD 1)
    (he : ∀ x ∈ Z, 1 ≤ (e x).getD 1) :
    agree s r N (entries p s r m Z d) (entries p s r m Z e) ↔
    ∀ n : ℕ, n+1 < N.getD (n+2) →
      aboveLevel (s+r+1+n) (entries p s r m Z d) =
      aboveLevel (s+r+1+n) (entries p s r m Z e) := by
  rw [agree_eq]
  exact Ducci.Grid.Orbit.height_iff p s r m N Z d e hd he

/-- Theorem 4.4, heights of the Smith lists from the actual determinants. -/
theorem minimumOrbitHeights {p b t : ℕ} {I : Type} [Fintype I] [NeZero b] [NeZero t]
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
        thresholdSum p g.d (pairedDet g u v A) (fun a => allowed s r (u a) (v a)) n := by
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

section
variable {b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L 2]
    (g : LiftData 2 b t I' B L)
/-- Theorem 4.4, binary record correspondence for the matrix rectangle. -/
theorem minimumBinaryBox (A : Matrix N N (Symbol2 (Integral 2))) (good : g.good A) :
    let H := fun z : Rectangle b t N (Integral 2) => fun i a =>
      pairedDet g Prod.fst Prod.snd (A + 2 • Signed.expandBox z) i a
    (∀ z, ∃ x : SignedLayers I', x.valid g.d ∧ realizes 2 x (H z)) ∧
    (∀ x : SignedLayers I', x.valid g.d → ∃ z, realizes 2 x (H z)) :=
  Ducci.Grid.Orbit.Representatives.binary_box g.actual A good

/-- Theorem 4.4, binary record correspondence for the return strip. -/
theorem minimumBinaryStrip (P : Matrix N N (Polynomial (Integral 2))) (good : g.good (Signed.returnSymbol P)) :
    let H := fun z : Strip b N (Integral 2) => fun i a =>
      pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (P + 2 • Signed.expandLine z)) i a
    (∀ z, ∃ x : SignedLayers I', x.valid g.d ∧ realizes 2 x (H z)) ∧
    (∀ x : SignedLayers I', x.valid g.d → ∃ z, realizes 2 x (H z)) :=
  Ducci.Grid.Orbit.Representatives.binary_strip g.actual P good

end

section
variable {b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L p] [Fact p.Prime]
    (g : LiftData p b t I' B L)
/-- Theorem 4.4, positive record realization for the matrix rectangle. -/
theorem minimumPositiveBox (A : Matrix N N (Symbol2 (Integral p)))
    (good : g.good A) (l : ℕ → Finset I') (h : monotoneDepth l) :
    ∃ z : Rectangle b t N (Integral p), ∀ i j,
      (p:g.O i)^(j+2) ∣ pairedDet g (S := Unit) (fun _ => false) (fun _ => false)
        (A + p • Signed.expandBox z) i () ↔ i ∈ l j :=
  Ducci.Grid.Orbit.Representatives.positive_box g.actual A good l h

/-- Theorem 4.4, positive record realization for the return strip. -/
theorem minimumPositiveStrip (A : Matrix N N (Polynomial (Integral p)))
    (good : g.good (Signed.returnSymbol A)) (l : ℕ → Finset I') (h : monotoneDepth l) :
    ∃ z : Strip b N (Integral p), ∀ i j,
      (p:g.O i)^(j+2) ∣ pairedDet g (S := Unit) (fun _ => false) (fun _ => false)
        (Signed.returnSymbol (A + p • Signed.expandLine z)) i () ↔ i ∈ l j :=
  Ducci.Grid.Orbit.Representatives.positive_strip g.actual A good l h

end


/-- A recorded threshold j corresponds to depth at least j+2. -/
def retained (C : Option ℕ) (j : ℕ) := j+1 < C.getD (j+2)

/-- An arbitrary set of order pairs induces a set of observation types. -/
def seen (O : ℕ → ℕ → Prop) (k : ViewKind) := ∃ s r, O s r ∧ kind s r = k

section Criteria
variable {I S W : Type*} [Fintype I] {R : I → Type*} [∀ i, CommRing (R i)]

/-- Compare all retained heights at this pair of orders. -/
def sameHeights (p : ℕ) (w : I → ℕ) (u v : S → Bool) (C : Option ℕ)
    (D E : ∀ i, S → R i) (s r : ℕ) : Prop :=
  ∀ j, retained C j →
    thresholdSum p w D (fun a => allowed s r (u a) (v a)) j =
    thresholdSum p w E (fun a => allowed s r (u a) (v a)) j

/-- A determining collection recovers the heights at every pair of orders. -/
def determining (p : ℕ) (w : I → ℕ) (u v : S → Bool) (C : Option ℕ)
    (D : W → ∀ i, S → R i) (O : ℕ → ℕ → Prop) : Prop :=
  ∀ z y, (∀ s r, O s r → sameHeights p w u v C (D z) (D y) s r) →
    ∀ s r, sameHeights p w u v C (D z) (D y) s r

/-- Full observations identify the divisibility record of each individual
orbit and sign through the cap. -/
def identifying (p : ℕ) (w : I → ℕ) (u v : S → Bool) (C : Option ℕ)
    (D : W → ∀ i, S → R i) : Prop :=
  ∀ z y, (∀ s r, sameHeights p w u v C (D z) (D y) s r) →
    ∀ i a j, retained C j → ((p:R i)^(j+2) ∣ D z i a ↔ (p:R i)^(j+2) ∣ D y i a)

def binaryCriterion (w : I → ℕ) (C : Option ℕ)
    (D : W → ∀ i, PairSign → R i) (O : ℕ → ℕ → Prop) : Prop :=
  (determining 2 w Prod.fst Prod.snd C D O ↔ IsEmpty I ∨
    seen O first ∧ seen O second ∧ (seen O total ∨ (C = some 2 ∧ ∀ i, w i = 2)) ∧
    (seen O common ∨ Injective (orbitMass w))) ∧
  (identifying 2 w Prod.fst Prod.snd C D ↔ Injective (orbitMass w))

def positiveCriterion (p : ℕ) (w : I → ℕ) (C : Option ℕ)
    (D : W → ∀ i, Unit → R i) (O : ℕ → ℕ → Prop) : Prop :=
  (determining p w (fun _ => false) (fun _ => false) C D O ↔
    IsEmpty I ∨ ∃ s r, O s r) ∧
  (identifying p w (fun _ => false) (fun _ => false) C D ↔ Injective (orbitMass w))

/-- Theorem 4.4, classification and identification for every realized binary family. -/
theorem minimumBinaryCriterion (w : I → ℕ) (hw : ∀ i, 0 < w i) (C : Option ℕ)
    (base : retained C 0) (O : ℕ → ℕ → Prop) (H : W → ∀ i, PairSign → R i)
    (corr : (∀ z, ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x (H z)) ∧
      (∀ x : SignedLayers I, x.valid w → ∃ z, realizes 2 x (H z))) :
    binaryCriterion w C H O := by
  have pair {x y : SignedLayers I} {z t : W}
      (hx : realizes 2 x (H z)) (hy : realizes 2 y (H t)) (s r : ℕ) :
      sameHeights 2 w Prod.fst Prod.snd C (H z) (H t) s r ↔
        ∀ j, retained C j → orbitMass w (x.visible j (kind s r)) =
          orbitMass w (y.visible j (kind s r)) := by
    simp only [sameHeights, binary_count w x _ hx, binary_count w y _ hy]
  have all {x y : SignedLayers I} {z t : W}
      (hx : realizes 2 x (H z)) (hy : realizes 2 y (H t)) :
      (∀ s r, sameHeights 2 w Prod.fst Prod.snd C (H z) (H t) s r) ↔
        readLayers w (retained C) (fun _ => True) x y := by
    constructor
    · intro h k _
      have ex : ∃ s r, kind s r = k := by
        cases k with
        | common => exact ⟨0,0,rfl⟩
        | first => exact ⟨1,0,rfl⟩
        | second => exact ⟨0,1,rfl⟩
        | total => exact ⟨1,1,rfl⟩
      obtain ⟨s,r,rfl⟩ := ex
      exact (pair hx hy s r).mp (h s r)
    · exact fun h s r => (pair hx hy s r).mpr (h _ trivial)
  constructor
  · have eq : determining 2 w Prod.fst Prod.snd C H O ↔
        determinesLayers w (retained C) (seen O) := by
      constructor
      · intro h x y vx vy e
        obtain ⟨z,hx⟩ := corr.2 x vx
        obtain ⟨t,hy⟩ := corr.2 y vy
        exact (all hx hy).mp (h z t fun s r o =>
          (pair hx hy s r).mpr (e _ ⟨s,r,o,rfl⟩))
      · intro h z t e
        obtain ⟨x,vx,hx⟩ := corr.1 z
        obtain ⟨y,vy,hy⟩ := corr.1 t
        apply (all hx hy).mpr
        apply h x y vx vy
        rintro _ ⟨s,r,o,rfl⟩
        exact (pair hx hy s r).mp (e s r o)
    rw [eq]
    cases isEmpty_or_nonempty I with
    | inl h => exact iff_of_true (signed_empty w _ _) (Or.inl h)
    | inr h =>
      have only : (∀ j, retained C j → j = 0) ↔ C = some 2 := by
        cases C with
        | none => exact iff_of_false (fun e => Nat.one_ne_zero (e 1 (by simp [retained]))) (by simp)
        | some n =>
          simp only [retained, Option.getD_some, Option.some.injEq] at base ⊢
          constructor
          · intro e
            have := e 1
            omega
          · intro hn j hj
            omega
      rw [signed_minimum w hw base, only, or_iff_right (not_isEmpty_of_nonempty I)]
  · constructor
    · intro h
      apply (signed_identifies w base).mp
      intro x y vx vy e
      obtain ⟨z,hx⟩ := corr.2 x vx
      obtain ⟨t,hy⟩ := corr.2 y vy
      have a (i : I) (b : PairSign) (j : ℕ) (hj : retained C j) :=
        h z t ((all hx hy).mpr e) i b j hj
      unfold realizes at hx hy
      simp only [hx,hy] at a
      have live (j : ℕ) (hj : retained C j) : x.live j = y.live j := by
        ext i
        exact ⟨fun b => ((a i _ j hj).mp ⟨rfl,b⟩).2,
          fun b => ((a i _ j hj).mpr ⟨rfl,b⟩).2⟩
      have sg (i : I) (hi : i ∈ x.live 0) : signOf x i = signOf y i :=
        ((a i _ 0 base).mp ⟨rfl,hi⟩).1
      refine ⟨?_,?_,live⟩
      · ext i
        by_cases hi : i ∈ x.live 0
        · simpa [signOf] using congrArg Prod.snd (sg i hi)
        · have hn : i ∉ y.live 0 := by rwa [← live 0 base]
          exact iff_of_false (fun b => hi (vx.1 b)) (fun b => hn (vy.1 b))
      · ext i
        by_cases hi : i ∈ x.live 0
        · simpa [signOf] using congrArg Prod.fst (sg i hi)
        · have hn : i ∉ y.live 0 := by rwa [← live 0 base]
          exact iff_of_false (fun b => hi (vx.2.1 b)) (fun b => hn (vy.2.1 b))
    · intro inj z t e i a j hj
      obtain ⟨x,vx,hx⟩ := corr.1 z
      obtain ⟨y,vy,hy⟩ := corr.1 t
      obtain ⟨l,r,f⟩ := (signed_identifies w base).mpr inj x y vx vy ((all hx hy).mp e)
      unfold realizes at hx hy
      simp only [hx, hy, signOf, l, r, f j hj]

/-- Theorem 4.4, classification and identification for the positive sign. -/
theorem minimumPositiveCriterion (p : ℕ) (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) (H : W → ∀ i, Unit → R i)
    (realize : ∀ l : ℕ → Finset I, monotoneDepth l → ∃ z, ∀ i j,
      (p:R i)^(j+2) ∣ H z i () ↔ i ∈ l j) :
    positiveCriterion p w C H O := by
  let real (x : ℕ → Finset I) (z : W) := ∀ i j, (p:R i)^(j+2) ∣ H z i () ↔ i ∈ x j
  have extract (z : W) : ∃ l : ℕ → Finset I, monotoneDepth l ∧ real l z := by
    let l (j : ℕ) := univ.filter (fun i => (p:R i)^(j+2) ∣ H z i ())
    have a : real l z := by intro i j; simp [l]
    exact ⟨l,fun j k h i hi => (a i j).mp
      ((pow_dvd_pow _ (Nat.add_le_add_right h 2)).trans ((a i k).mpr hi)),a⟩
  have pair {x y : ℕ → Finset I} {z t : W}
      (hx : real x z) (hy : real y t) (s r : ℕ) :
      sameHeights p w (fun _ => false) (fun _ => false) C (H z) (H t) s r ↔
        ∀ j, retained C j → orbitMass w (x j) = orbitMass w (y j) := by
    simp only [sameHeights, single_count w _ x hx, single_count w _ y hy]
  constructor
  · have mark : (∃ k, seen O k) ↔ ∃ s r, O s r :=
      ⟨fun ⟨_,s,r,h,_⟩ => ⟨s,r,h⟩,fun ⟨s,r,h⟩ => ⟨_,s,r,h,rfl⟩⟩
    rw [← mark, ← odd_minimum w hw base]
    constructor
    · intro h x y vx vy e
      obtain ⟨z,hx⟩ := realize x vx
      obtain ⟨t,hy⟩ := realize y vy
      exact (pair hx hy 0 0).mp (h z t (fun s r o => (pair hx hy s r).mpr
        (e _ ⟨s,r,o,rfl⟩)) 0 0)
    · intro h z t e s r
      obtain ⟨x,vx,hx⟩ := extract z
      obtain ⟨y,vy,hy⟩ := extract t
      apply (pair hx hy s r).mpr
      apply h x y vx vy
      rintro _ ⟨s,r,o,rfl⟩
      exact (pair hx hy s r).mp (e s r o)
  · constructor
    · intro h
      apply (odd_identifies w base).mp
      intro x y vx vy e j hj
      obtain ⟨z,hx⟩ := realize x vx
      obtain ⟨t,hy⟩ := realize y vy
      ext i
      exact (hx i j).symm.trans ((h z t (fun s r => (pair hx hy s r).mpr e) i () j hj).trans
        (hy i j))
    · intro inj z t e i a j hj
      obtain ⟨x,vx,hx⟩ := extract z
      obtain ⟨y,vy,hy⟩ := extract t
      have f := (odd_identifies w base).mpr inj x y vx vy ((pair hx hy 0 0).mp (e 0 0))
      cases a
      rw [hx i j,hy i j,f j hj]

end Criteria

section
variable {b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L 2]
    (g : LiftData 2 b t I' B L)
/-- Theorem 4.4, binary classification and identification for the matrix family. -/
theorem minimumBinaryBoxTest (A : Matrix N N (Symbol2 (Integral 2))) (good : g.good A)
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) :
    binaryCriterion g.d C (fun z : Rectangle b t N (Integral 2) =>
      pairedDet g Prod.fst Prod.snd (A + 2 • Signed.expandBox z)) O := by
  exact minimumBinaryCriterion g.d g.pos C base O _ (minimumBinaryBox g A good)

/-- Theorem 4.4, binary classification and identification for the return family. -/
theorem minimumBinaryStripTest (A : Matrix N N (Polynomial (Integral 2))) (good : g.good (Signed.returnSymbol A))
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) :
    binaryCriterion g.d C (fun z : Strip b N (Integral 2) =>
      pairedDet g Prod.fst Prod.snd (Signed.returnSymbol (A + 2 • Signed.expandLine z))) O := by
  exact minimumBinaryCriterion g.d g.pos C base O _ (minimumBinaryStrip g A good)

end

section
variable {p b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L p] [Fact p.Prime]
    (g : LiftData p b t I' B L)
/-- Theorem 4.4, positive-sign classification and identification for the matrix family. -/
theorem minimumPositiveBoxTest (A : Matrix N N (Symbol2 (Integral p))) (good : g.good A)
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) :
    positiveCriterion p g.d C (fun z : Rectangle b t N (Integral p) =>
      pairedDet g (S := Unit) (fun _ => false) (fun _ => false) (A + p • Signed.expandBox z)) O := by
  exact minimumPositiveCriterion p g.d g.pos C base O _ (minimumPositiveBox g A good)

/-- Theorem 4.4, positive-sign classification and identification for the return family. -/
theorem minimumPositiveStripTest (A : Matrix N N (Polynomial (Integral p))) (good : g.good (Signed.returnSymbol A))
    (C : Option ℕ) (base : retained C 0) (O : ℕ → ℕ → Prop) :
    positiveCriterion p g.d C (fun z : Strip b N (Integral p) =>
      pairedDet g (S := Unit) (fun _ => false) (fun _ => false) (Signed.returnSymbol (A + p • Signed.expandLine z))) O := by
  exact minimumPositiveCriterion p g.d g.pos C base O _ (minimumPositiveStrip g A good)

end

/-- Theorem 4.4, transfer of both criteria to Smith lists with common unit deletions. -/
theorem minimumSmithLists {p b t : ℕ} {I V : Type} [Fintype I] [NeZero b] [NeZero t]
    (hp : p.Prime) (T : Tower p) {N : Type} [Fintype N] [DecidableEq N] [Nonempty N]
    (A : V → Matrix N N (Symbol2 (Integral p))) (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (G : Symbol2 (T.R 1)) (fixed : ∀ z, gridDet (T.e 1) (coeffLevels (A z) 1) = G)
    (L : V → ℕ → ℕ → List (Option ℕ)) (removed : ℕ → ℕ → ℕ)
    (counts : ∀ z s r, profile b t (A z) s r (L z s r) (removed s r))
    {S : Type} (u v : S → Bool)
    (hu : ∀ a, p ≠ 2 → u a = false) (hv : ∀ a, p ≠ 2 → v a = false)
    (all : completeSigns p u v) (C : Option ℕ) (O : ℕ → ℕ → Prop) :
    let _ := T.field.toField
    ∀ [CharP (T.R 1) p] (g : LiftData p b t I T.Limit (T.R 1)),
      g.red = T.red → (∀ z a, T.proj a (g.incl z) = ((scalarProjection p a z).val : T.R a)) →
      ((∀ x y : T.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) ∧
        (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
        (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
          ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧
            g.red (g.y i)^(p^k.val) = y)) →
      let H := fun z => pairedDet g u v (A z)
      ((∀ z y, (∀ s r, O s r → agree s r C (L z s r) (L y s r)) →
        ∀ s r, agree s r C (L z s r) (L y s r)) ↔ determining p g.d u v C H O) ∧
      ((∀ z y, (∀ s r, agree s r C (L z s r) (L y s r)) →
        ∀ i a j, retained C j → ((p:g.O i)^(j+2) ∣ H z i a ↔
          (p:g.O i)^(j+2) ∣ H y i a)) ↔ identifying p g.d u v C H) := by
  intro _ _ g red inc setup H
  let E := zeroGrid G Z W
  have data (z : V) (s r : ℕ) :
      ∃ d : Charts b t → Option ℕ, (∀ i ∈ E, 1 ≤ (d i).getD 1) ∧
        (entries p s r (Fintype.card N) E d).Perm
          (List.replicate (removed s r) (some 0) ++ L z s r) := by
    have h := setup
    rw [← fixed z] at h
    have regular : ∀ i j, independentAt p (detAt T.co hp (levels (A z)) 1) (Z.val i) (W.val j) :=
      fun i j => h.1 _ _ (Z.pow_eq_one i) (W.pow_eq_one j)
    obtain ⟨X,Y,hx,hy,cx,cy,hgrid⟩ := global_kernel_profile T.co hp (levels (A z)) T.hf T.unit
      g.hb g.ht Z W (levels_det (A z)) regular
    have same : zeroGrid (detAt T.co hp (levels (A z)) 1) Z W = E := by
      rw [show detAt T.co hp (levels (A z)) 1 = G from fixed z]
    obtain ⟨d,test,pr⟩ := hgrid s r
    rw [same] at pr
    refine ⟨d,?_, KernelProfile.unique hp.two_le one_pos pr (counts z s r)⟩
    intro i hi
    rw [← same] at hi
    apply (test i hi 0).mp
    left
    rw [hx,hy]
    exact (mem_filter.mp hi).2
  choose d pos table using data
  let B (z : V) (s r : ℕ) := entries p s r (Fintype.card N) E (d z s r)
  have height (z : V) (s r j : ℕ) :
      aboveLevel (s+r+1+j) (B z s r) =
        thresholdSum p g.d (H z) (fun a => allowed s r (u a) (v a)) j := by
    have prof : profile b t (A z) s r (B z s r) 0 := by
      have e := table z s r
      have c := counts z s r
      refine ⟨e.length_eq.trans c.1, fun a => (c.2 a).trans ?_⟩
      have m := (e.map (fun t : Option ℕ => min a (t.getD a))).sum_eq
      change truncMass a (B z s r) = truncMass a (List.replicate (removed s r) (some 0) ++ L z s r) at m
      simp only [List.replicate_zero, List.nil_append, m]
    have h := setup
    rw [← fixed z] at h
    exact minimumOrbitHeights hp T (A z) Z W s r j _ 0 prof u v hu hv all
      g red inc h.1 h.2.1 h.2.2
  have eq (z y : V) (s r : ℕ) :
      agree s r C (L z s r) (L y s r) ↔ sameHeights p g.d u v C (H z) (H y) s r := by
    have he : agree s r C (L z s r) (L y s r) ↔ agree s r C (B z s r) (B y s r) := by
      have x := (table z s r).map (cap (s+r) C)
      have a := (table y s r).map (cap (s+r) C)
      rw [List.map_append] at x a
      constructor
      · intro e
        apply x.trans
        apply List.Perm.trans _ a.symm
        rw [List.perm_append_left_iff]
        exact e
      · intro e
        have h' := x.symm.trans ((show List.Perm _ _ from e).trans a)
        rw [List.perm_append_left_iff] at h'
        exact h'
    rw [he, minimumGridHeights p s r _ C E _ _ (pos z s r) (pos y s r)]
    exact forall_congr' fun j => forall_congr' fun _ => by
      change aboveLevel _ (B z s r) = aboveLevel _ (B y s r) ↔ _
      rw [height, height]
  simp only [determining, identifying, eq, iff_self, and_self]

end DucciClaims
