module
public import LiftLists
@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Ducci.Grid.Orbit Ducci.LiftRealization Ducci.LiftTable
open Ducci.LiftParameters Ducci.LiftLists Function
noncomputable section
/-- Projection to precision a. -/
def listProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
section
variable {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Projection of the spatial polynomial alone. -/
def listSpatialLevels (P : Matrix I I (Polynomial (Integral p))) (a : ℕ) :=
  (Polynomial.mapRingHom (listProjection p a)).mapMatrix P
end
/-- Reduction of the inverse-limit coefficient ring to its first digit. -/
def listIntegralRed (p : ℕ) : Integral p →+* ZMod p :=
  (ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)).comp (listProjection p 1)
abbrev listBase (p : ℕ) (N : Type) := Matrix N N (Polynomial (Integral p))
def listFirstP : listBase 2 (Fin 1) := fun _ _ => 1+Polynomial.X
def listThirdP : listBase 3 (Fin 1) := fun _ _ => thirdPoly _
def listFourthP : listBase 2 (Fin 2) := fourthPoly _
section
variable {p b t w m : ℕ} {I S N : Type} [Fintype I] [Fintype N] [DecidableEq N]
def listLifted (P : listBase p N) (B : Coeff p b N) := P + p • Signed.expandLine B
def listSmith (n d : ℕ) (P : listBase p N) (xs : List (Option ℕ)) :=
  LinearSmithTower (V := fun a => N → ZMod n → ZMod (p^a)) p
    (fun a x i j => primeDrop p a (x i j)) xs (fun a => returnAct d (listSpatialLevels P a))
abbrev listTuple := Sign → Multiset (Option ℕ)

/-- At each of the four orders, all entries of the original return
matrix are retained, including units. The cap is s+r+(m+2). -/
def listPresents (b t m : ℕ) (P : listBase p N) (T : listTuple) :=
  ∃ xs : Sign → List (Option ℕ),
    (∀ o, listSmith (b*p^(order o.1)) (t*p^(order o.2)) P (xs o)) ∧
    T = fun o => full m o (xs o)
def listImage (b t m : ℕ) (P : listBase p N) (z : listTuple) :=
  ∃ B : Coeff p b N, listPresents b t m (listLifted P B) z

def listMatch (b t w : ℕ) (P : listBase p N)
    (f : Coeff p b N → I → LiftChoice S m → Prop)
    (encode : (I → LiftChoice S m) → List (Rec m)) :=
  (∀ B : Coeff p b N, ∃! z, listPresents b t m (listLifted P B) z) ∧
  ∀ (B C : Coeff p b N) (r q : I → LiftChoice S m) (x y : listTuple),
    (∀ i, f B i (r i)) → (∀ i, f C i (q i)) →
    listPresents b t m (listLifted P B) x → listPresents b t m (listLifted P C) y →
    (x = y ↔ frame w (encode r) = frame w (encode q))
def listTruncate (m : ℕ) (B : Coeff p b N) : Residues p b m N :=
  Matrix.of fun i j k => listProjection p (m+1) (B i j k)
def listFiniteImage (b t m : ℕ) (P : listBase p N) (z : listTuple) :=
  ∃ C : Residues p b m N, listPresents b t m (listLifted P (standard C)) z
end
variable {p b t w m : ℕ} {I S N : Type} [Fintype I] [Fintype N] [DecidableEq N]

theorem listsLabelPos (u v : S → Bool) (o : Sign) (r : LiftChoice S m) :
    0 < depth o (label u v r) := Ducci.LiftLists.label_pos u v o r

theorem listsLabelGe (u v : S → Bool) (o : Sign) (r : LiftChoice S m) (n : ℕ) :
    n+1 < depth o (label u v r) ↔ ∃ a k, r = some (a,k) ∧ allow u v o a ∧ n ≤ k.val := Ducci.LiftLists.label_ge u v o r n

theorem listsCopies (n w a : ℕ) :
    aboveLevel n ((List.replicate w a).map some) = if n < a then w else 0 := Ducci.LiftLists.copies n w a

theorem listsSolo (u v : S → Bool) :
    Layout w u v (fun r : Unit → LiftChoice S m => [label u v (r ())]) := Ducci.LiftLists.solo u v

theorem listsSortedTwo {a b : ℕ} :
    (List.replicate w (min a b) ++ List.replicate w (max a b)).Pairwise (· ≤ ·) := Ducci.LiftLists.sorted_two

theorem listsPairLayout : Layout w Prod.fst Prod.snd (pairCode (m := m)) := Ducci.LiftLists.pair_layout

theorem listsSingleLayout : Layout w Prod.fst Prod.snd (firstCode (m := m)) := Ducci.LiftLists.single_layout

theorem listsThirdLayout : Layout w plain plain (thirdCode (m := m)) := Ducci.LiftLists.third_layout

variable {u v : S → Bool} {encode : (I → LiftChoice S m) → List (Rec m)}

theorem listsAboveZero (r : I → LiftChoice S m) (o : Sign) (n : ℕ) (gt : m < n) :
    Family.table (fun _ => w) (allow u v) r o n = 0 := Ducci.LiftLists.above_zero r o n gt

theorem listsTailsIff (layout : Layout w u v encode) (r q : I → LiftChoice S m) (o : Sign) :
    tails w (encode r) o = tails w (encode q) o ↔ ∀ n : ℕ, n ≤ m →
      Family.table (fun _ => w) (allow u v) r o n =
      Family.table (fun _ => w) (allow u v) q o n := Ducci.LiftLists.tails_iff layout r q o

theorem listsReadoutIff {dim : ℕ} {Z : Finset (Charts b t)} {o : Sign} {r q : I → LiftChoice S m}
    {xs ys : List (Option ℕ)} (layout : Layout w u v encode)
    (x : Readout p dim w u v Z o r xs) (y : Readout p dim w u v Z o q ys) :
    full m o xs = full m o ys ↔ tails w (encode r) o = tails w (encode q) o := Ducci.LiftLists.readout_iff layout x y

theorem listsTupleIff {dim : ℕ} {Z : Finset (Charts b t)} {r q : I → LiftChoice S m}
    {xs ys : Sign → List (Option ℕ)} (layout : Layout w u v encode)
    (x : ∀ o, Readout p dim w u v Z o r (xs o)) (y : ∀ o, Readout p dim w u v Z o q (ys o)) :
    (fun o => full m o (xs o)) = (fun o => full m o (ys o)) ↔
      frame w (encode r) = frame w (encode q) := Ducci.LiftLists.tuple_iff layout x y

variable [Fact p.Prime] [NeZero b] [NeZero t] [Nonempty N]
    {hu : ∀ a, p ≠ 2 → u a = false} {hv : ∀ a, p ≠ 2 → v a = false}

section Diagonal
variable {K L : Type} [CommRing K] [CommRing L] {n d : ℕ}

omit [DecidableEq N] [Nonempty N] in

theorem listsSpatialAdd (P : Matrix N N (Polynomial K)) (x y : N → ZMod n → K) :
    spatialAct P (x+y) = spatialAct P x + spatialAct P y := Ducci.LiftLists.spatial_add P x y

omit [Nonempty N] in

theorem listsSpatialReduce (φ : K →+* L) (P : Matrix N N (Polynomial K)) (x : N → ZMod n → K) :
    (fun i j => φ (spatialAct P x i j)) =
      spatialAct ((Polynomial.mapRingHom φ).mapMatrix P) (fun i j => φ (x i j)) := Ducci.LiftLists.spatial_reduce φ P x

omit [Nonempty N] in

theorem listsFlatReduce (φ : K →+* L) (P : Matrix N N (Polynomial K)) (x : (N × ZMod n) → K)
    (i : N × ZMod n) :
    φ (flatReturn n d P x i) =
      flatReturn n d ((Polynomial.mapRingHom φ).mapMatrix P) (fun k => φ (x k)) i := Ducci.LiftLists.flat_reduce φ P x i

omit [Nonempty N] [Fact p.Prime] in

theorem listsSmithIff (hp : p.Prime) [NeZero n] (P : listBase p N) (xs : List (Option ℕ)) :
    listSmith n d P xs ↔ KernelProfile p 1 (Fintype.card N*n)
      (fun a => returnCount n d (listSpatialLevels P a)) xs := Ducci.LiftLists.smith_iff hp P xs

end Diagonal

section Digits
variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R)
    (A : f.Sampling)
omit [Fintype I] [Nonempty N] [NeZero b] [Fact p.Prime] [∀ i, IsDomain (R i)] in

theorem listsObservedCongr (B C : Coeff p b N) (i : I) (r : LiftChoice S m) :
    f.observed (B + p^(m+1) • C) i r ↔ f.observed B i r := Ducci.LiftLists.observed_congr f B C i r

omit [Fintype I] [Nonempty N] [NeZero b] [∀ i, IsDomain (R i)] in

theorem listsSections (red : f.reduce = coeffReduce (listIntegralRed p)) (m : ℕ) (B : Coeff p b N) :
    ∃! x : Sample p b m N, ∃ C, B = assemble p A.lift x + p^(m+1) • C := Ducci.LiftLists.sections f A red m B

omit [Fintype I] [Nonempty N] [NeZero b] [∀ i, IsDomain (R i)] in

theorem listsAttainable (red : f.reduce = coeffReduce (listIntegralRed p)) (r : I → LiftChoice S m) :
    (∃ B, ∀ i, f.observed B i (r i)) ↔ ∃ x, A.outcome x r := Ducci.LiftLists.attainable f A red r

end Digits
omit [Fact p.Prime] [Nonempty N] [NeZero t] in

theorem listsPresentsUnique (hp : p.Prime) (P : listBase p N) {T U : listTuple}
    (x : listPresents b t m P T) (y : listPresents b t m P U) : T = U := Ducci.LiftLists.presents_unique hp P x y

theorem listsSameCard {X Y Z : Type} (f : X → Y) (g : X → Z)
    (same : ∀ a b, f a = f b ↔ g a = g b) :
    Nat.card (Set.range f) = Nat.card (Set.range g) := Ducci.LiftLists.same_card f g same

section Count
variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R)
    (A : f.Sampling) [Fintype S]
omit [Nonempty N] [NeZero t] in

theorem listsCountImage (P : listBase p N) {records : List (List (Rec m))} {free : ℕ}
    (red : f.reduce = coeffReduce (listIntegralRed p)) (pairing : listMatch b t w P f.observed encode)
    (chart : Chart (p^w) encode records) (pos : 0 < free)
    (freq : ∀ r : I → LiftChoice S m, Nat.card {v // A.outcome v r} = free^(m+1) * mass (p^w) r) :
    Nat.card {z // listImage b t m P z} = (records.map (frame w)).dedup.length := Ducci.LiftLists.count_image f A P red pairing chart pos freq

end Count
omit [Fintype N] [DecidableEq N] [Nonempty N] [NeZero b] in

theorem listsRepresentatives (m : ℕ) (B : Coeff p b N) :
    ∃ C, B = standard (listTruncate m B) + p^(m+1) • C := Ducci.LiftLists.representatives m B

section Truncate
variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R)
    (A : f.Sampling)

include A in
omit [Nonempty N] [NeZero b] [NeZero t] [Fintype I] in

theorem listsBounded (P : listBase p N) (pairing : listMatch b t w P f.observed encode) (z : listTuple) :
    listImage b t m P z ↔ listFiniteImage b t m P z := Ducci.LiftLists.bounded f A P pairing z
end Truncate

theorem listsAllBinary : allSigns 2 (S := Sign) Prod.fst Prod.snd := Ducci.LiftLists.all_binary

theorem listsAllPlain : allSigns 3 plain plain := Ducci.LiftLists.all_plain

theorem listsFullLists :
    Nat.card {z // listFiniteImage 3 3 2 listFirstP z} = 12 ∧
    Nat.card {z // listFiniteImage 7 7 1 listFirstP z} = 45 ∧
    Nat.card {z // listFiniteImage 4 8 1 listThirdP z} = 3 ∧
    Nat.card {z // listFiniteImage 3 3 0 listFourthP z} = 10 := Ducci.LiftLists.full_lists

section ResidueInputs
omit [Fintype N] [DecidableEq N] [Nonempty N] [NeZero b] in
theorem listsStandard (C : Residues p b m N) :
    listTruncate m (standard C) = C := by
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ext i j : 1
  funext k
  change listProjection p (m+1) ((C i j k).val : Integral p) = _
  rw [map_natCast,ZMod.natCast_zmod_val]

omit [Fintype N] [DecidableEq N] [Nonempty N] [NeZero b] [Fact p.Prime] in
theorem listsTruncateAddition (m : ℕ) (B C : Coeff p b N) :
    listTruncate m (B + p^(m+1) • C) = listTruncate m B := by
  ext i j : 1
  funext k
  change listProjection p (m+1) (B i j k + p^(m+1) • C i j k) = listProjection p (m+1) (B i j k)
  rw [map_add,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,add_zero]

variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R) (A : f.Sampling)
omit [Fintype I] [Nonempty N] [NeZero b] in
theorem listsDigitBijection (red : f.reduce = coeffReduce (listIntegralRed p)) (m : ℕ) :
    Bijective (fun x : Sample p b m N => listTruncate m (assemble p A.lift x)) := by
  constructor
  · have decomp (x : Sample p b m N) : ∃ C,
        standard (listTruncate m (assemble p A.lift x)) = assemble p A.lift x + p^(m+1) • C := by
      obtain ⟨C,h⟩ := listsRepresentatives m (assemble p A.lift x)
      exact ⟨-C,by rw [smul_neg,← sub_eq_add_neg,eq_sub_iff_add_eq];exact h.symm⟩
    intro x y h
    have hx := decomp x
    change listTruncate m (assemble p A.lift x) = listTruncate m (assemble p A.lift y) at h
    rw [h] at hx
    exact (listsSections f A red m _).unique hx (decomp y)
  · intro C
    obtain ⟨x,⟨D,h⟩,_⟩ := listsSections f A red m (standard C)
    have e := congrArg (listTruncate m) h
    rw [listsStandard,listsTruncateAddition] at e
    exact ⟨x,e.symm⟩

omit [Fintype I] [Nonempty N] [NeZero b] in
theorem listsResidueFrequency (red : f.reduce = coeffReduce (listIntegralRed p))
    (r : I → LiftChoice S m) :
    Nat.card {C : Residues p b m N // ∀ i, f.observed (standard C) i (r i)} =
      Nat.card {x // A.outcome x r} := by
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv
    (Equiv.ofBijective _ (listsDigitBijection f A red m)) ?_)
  intro x
  change (∀ i, f.observed (assemble p A.lift x) i (r i)) ↔
    ∀ i, f.observed (standard (listTruncate m (assemble p A.lift x))) i (r i)
  apply forall_congr'
  intro i
  obtain ⟨C,h⟩ := listsRepresentatives m (assemble p A.lift x)
  exact (iff_of_eq (congrArg (fun B => f.observed B i (r i)) h)).trans (listsObservedCongr f _ _ _ _)
end ResidueInputs

section Certification
section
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
  residual : ∀ z, red (incl z) = scalarMap p L (listIntegralRed p z)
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
abbrev O (i : I) := ↥(ring p (g.x i) (g.y i))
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

/-- Each signed test is evaluated on the polynomial of the lifted return matrix. -/
def listTest {L R : Type} [Field L] [CommRing R] [CharP L p]
    (g : LiftData p b t I R L) (P : listBase p N) (u v : S → Bool)
    (B : Coeff p b N) (i : I) (r : LiftChoice S m) :=
  measured p (pairedDet g u v (Signed.returnSymbol (listLifted P B)) i) r

def listTowerProjection {p : ℕ} (T : Tower p) (a : ℕ) : T.Limit →+* T.R a where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

/-- The field, the orbit representatives, the first coefficients and
the genuine Smith lists are all recovered from the base polynomial. -/
def ListCertificate [Fintype S] (p b t w : ℕ) (P : listBase p N) (u v : S → Bool)
    (encode : (I → LiftChoice S m) → List (Rec m)) (free ordered count : ℕ) : Prop :=
  Nat.card {z // listFiniteImage b t m P z} = count ∧
  (∀ z, listImage b t m P z ↔ listFiniteImage b t m P z) ∧
  ∃ T : Tower p,
    let _ := T.field.toField
    ∃ (_ : CharP (T.R 1) p) (_ : Finite (T.R 1)) (_ : IsDomain T.Limit)
      (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t) (g : LiftData p b t I T.Limit (T.R 1)),
      g.red = listTowerProjection T 1 ∧
      (∀ a z (n : ℕ), listProjection p a z = n → listTowerProjection T a (g.incl z) = n) ∧
      g.d = (fun _ => w) ∧
      let G := mapSymbol (g.red.comp g.incl) (Signed.returnSymbol P).det
      (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
      (∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
        ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧ g.red (g.y i)^(p^k.val) = y) ∧
      (∀ x y, x^b = 1 → y^t = 1 → independentAt p G x y) ∧
      (∀ B : Coeff p b N, ∃! r : I → LiftChoice S m, ∀ i, listTest g P u v B i (r i)) ∧
      (∀ B : Coeff p b N, ∀ r : I → LiftChoice S m, (∀ i, listTest g P u v B i (r i)) →
        ∀ o : Sign, ∃ xs,
          listSmith (b*p^(order o.1)) (t*p^(order o.2)) (listLifted P B) xs ∧
          Readout p (Fintype.card N) w u v (zeroGrid G Z W) o r xs) ∧
      (∀ r : I → LiftChoice S m, Nat.card {C : Residues p b m N //
        ∀ i, listTest g P u v (standard C) i (r i)} = free^(m+1) * mass (p^w) r) ∧
      Injective encode ∧
      Nat.card {l // ∃ r, encode r = l ∧ ∃ C : Residues p b m N,
        ∀ i, listTest g P u v (standard C) i (r i)} = ordered ∧
      listMatch b t w P (listTest g P u v) encode

variable [Fintype S] [Nonempty S]
attribute [local instance] Ducci.Grid.Orbit.Representatives.instField
    Ducci.Grid.Orbit.Representatives.instChar Ducci.Grid.Orbit.Representatives.instFinite
private def fromRep {p b t : ℕ} {I R L : Type} [CommRing R] [Field L] [CharP L p]
    (g : Representatives p b t I R L) : LiftData p b t I R L :=
  ⟨g.hb,g.ht,g.red,g.ker,g.nz,g.sep,g.incl,g.residual,g.approx,g.x,g.y,
      g.hx,g.hy,g.d,g.pos,g.fx,g.fy,g.distinct⟩

section Realization
variable {R L : Type} [CommRing R] [Field L] [CharP L p] [Finite L] [IsDomain R]
    (g : Representatives p b t I R L) (P : listBase p N)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)

omit [Fintype I] [Fintype S] [Nonempty S] [Nonempty N] in
private theorem event_identity :
    listTest (m := m) (fromRep g) P u v = ((g.signed u v hu hv).strip P).observed := by
  funext B i r
  have eq : pairedDet (fromRep g) u v (Signed.returnSymbol (listLifted P B)) i =
      ((g.signed u v hu hv).strip P).value 1 B i := by
    funext s
    have he := (g.signed u v hu hv).strip_evaluation P B 1 i s
    simp only [pow_one] at he
    unfold Family.value
    rw [pow_one]
    exact congrArg Matrix.det he
  unfold listTest
  rw [eq]
  cases r with
  | none => rfl
  | some a => rcases a with ⟨s,k⟩; rfl

end Realization

private theorem exportCertificate (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) (hw : 0 < w)
    {free total ordered count : ℕ} (pos : 0 < free) (P : Base p N)
    (inj : Injective fun s => (u s,v s)) (all : allSigns p u v)
    (size : p^(b*Fintype.card N*Fintype.card N) = free * (p^w)^Fintype.card I)
    {records : List (List (Rec m))} (chart : Chart (p^w) encode records)
    (layout : Layout w u v encode)
    (totals : rowTotals w (p^w) (Fintype.card S) free records = (total,ordered,count))
    (build : ∀ (K : Type) [Field K] [CharP K p] (φ : Integral p →+* K),
      Roots K b → Nonempty (Seed p b t w I K (mapSymbol φ (Signed.returnSymbol P).det)))
    (cert : Certifies p b t w P u v hu hv encode count) :
    ListCertificate p b t w P u v encode free ordered count := by
  let hp := (Fact.out : p.Prime)
  obtain ⟨T,⟨Z⟩,⟨W⟩⟩ := Tower.exists_grid hp hb ht
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain hp
  obtain ⟨s⟩ := build _ (T.red.comp (T.incl hp)) Z
  obtain ⟨g,hr,hi,deg,_,_,cover,good⟩ := materialize hp hb ht hw T Z W P s
  obtain ⟨_,_,_,A,freq⟩ := actual_law g P u v hu hv deg good inj free size
  have eq : reduced hp T P =
      mapSymbol (T.red.comp (T.incl hp)) (Signed.returnSymbol P).det := det_levels hp T _ 1
  have cv : Covers g (reduced hp T P) := by rw [eq];exact cover
  have test : T.logarithmicTest hp b t (reduced hp T P) := by
    rw [eq]
    intro x y hx hy e
    exact (T.slope_iff hp _ _).mpr (s.reg _ _ hx hy e)
  have main := match_of_grid hp T Z W P test all layout g hr hi deg cv A
  have read := read_exists (m := m) hp T Z W P test all g hr hi deg cv A
  refine ⟨cert.1,cert.2.1,T,inferInstance,inferInstance,inferInstance,Z,W,fromRep g,hr,?_,deg,?_⟩
  · intro a z n h
    change T.proj a (g.incl z) = n
    change projection p a z = n at h
    rw [hi,T.proj_incl,h,map_natCast]
  · have same : mapSymbol ((fromRep g).red.comp (fromRep g).incl) (Signed.returnSymbol P).det =
        reduced hp T P := by
      change mapSymbol (g.red.comp g.incl) _ = _
      rw [hi,hr,eq]
    dsimp only
    rw [same,event_identity g P hu hv]
    let f := (g.signed u v hu hv).strip P
    have direct (r : I → LiftChoice S m) :
        Nat.card {C : Residues p b m N // ∀ i, f.observed (standard C) i (r i)} =
          free^(m+1) * mass (p^w) r :=
      (listsResidueFrequency f A rfl r).trans (freq m r)
    refine ⟨cv.1,cv.2,?_,?_,?_,direct,chart.1,?_,main⟩
    · rw [eq]; exact s.reg
    · intro B
      exact ((g.signed u v hu hv).strip P).orbit_tuple A.nz A.d A.start A.inj m B
    · intro B r obs o
      obtain ⟨xs,h,k⟩ := read B r obs o
      let _ : NeZero p := ⟨hp.ne_zero⟩
      exact ⟨xs,(smith_iff hp _ _).mpr h,k⟩
    · have seen (r : I → LiftChoice S m) : (∃ C : Residues p b m N,
          ∀ i, f.observed (standard C) i (r i)) ↔ 0 < mass (p^w) r := by
        rw [← Nat.mul_pos_iff_of_pos_left (pow_pos pos (m+1)),← direct r,Nat.card_pos_iff]
        exact ⟨fun ⟨x,h⟩ => ⟨⟨⟨x,h⟩⟩,inferInstance⟩,fun ⟨⟨⟨x,h⟩⟩,_⟩ => ⟨x,h⟩⟩
      refine (card_list records _ ?_).trans (Prod.mk.inj (Prod.mk.inj totals).2).1
      intro l
      rw [chart.2]
      exact exists_congr fun r => and_congr Iff.rfl (seen r).symm

theorem listsCertify (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) (hw : 0 < w)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    {free total ordered count : ℕ} (pos : 0 < free) (P : listBase p N)
    (inj : Injective fun s => (u s,v s)) (all : allSigns p u v)
    (size : p^(b*Fintype.card N*Fintype.card N) = free * (p^w)^Fintype.card I)
    {records : List (List (Rec m))} (chart : Chart (p^w) encode records)
    (layout : Layout w u v encode)
    (totals : rowTotals w (p^w) (Fintype.card S) free records = (total,ordered,count))
    (build : ∀ (K : Type) [Field K] [CharP K p] (φ : Integral p →+* K),
      Roots K b → Nonempty (Seed p b t w I K (mapSymbol φ (Signed.returnSymbol P).det))) :
    ListCertificate p b t w P u v encode free ordered count := by
  exact exportCertificate hb ht hw pos P inj all size chart layout totals build
    (Ducci.LiftLists.certify (hu := hu) (hv := hv) hb ht hw pos P inj all size chart layout totals build)

theorem listsFirstLists : ListCertificate 2 3 3 2 listFirstP Prod.fst Prod.snd
    (firstCode (m := 2)) 2 12 12 := by
  refine exportCertificate (by decide) (by decide) (by decide) (by decide : 0 < 2) _
    (fun _ _ h => h) all_binary (by decide) chart_single single_layout lift_rows.1 ?_ Ducci.LiftLists.first_lists
  intro K _ _ φ Z
  rw [show listFirstP = firstP from rfl,first_reduction]
  exact plus_seed (by decide) (by decide) Z exponents3

theorem listsSecondLists : ListCertificate 2 7 7 3 listFirstP Prod.fst Prod.snd
    (pairCode (m := 1)) 2 81 45 := by
  refine exportCertificate (by decide) (by decide) (by decide) (by decide : 0 < 2) _
    (fun _ _ h => h) all_binary (by decide) chart_pair pair_layout lift_rows.2.1 ?_ Ducci.LiftLists.second_lists
  intro K _ _ φ Z
  rw [show listFirstP = firstP from rfl,first_reduction]
  exact plus_seed (by decide) (by decide) Z exponents7

theorem listsThirdLists : ListCertificate 3 4 8 2 listThirdP plain plain
    (thirdCode (m := 1)) 9 3 3 := by
  refine exportCertificate (by decide) (by decide) (by decide) (by decide : 0 < 9) _
    (fun _ _ _ => Subsingleton.elim _ _) all_plain (by decide)
    chart_plain third_layout lift_rows.2.2.1 ?_ Ducci.LiftLists.third_lists
  intro K _ _ φ Z
  rw [show listThirdP = thirdP from rfl,third_reduction]
  exact third_seed Z

theorem listsFourthLists : ListCertificate 2 3 3 2 listFourthP Prod.fst Prod.snd
    (pairCode (m := 0)) 256 16 10 := by
  refine exportCertificate (by decide) (by decide) (by decide) (by decide : 0 < 256) _
    (fun _ _ h => h) all_binary (by decide) chart_pair pair_layout lift_rows.2.2.2 ?_ Ducci.LiftLists.fourth_lists
  intro K _ _ φ Z
  rw [show listFourthP = fourthP from rfl,fourth_reduction]
  obtain ⟨s,_⟩ := fourth_seed Z
  exact ⟨s⟩
end Certification

section Size
omit [NeZero b] [Nonempty N] [Fact p.Prime] in
theorem listsUnchanged (hp : p.Prime) (T : Tower p) (φ : Integral p →+* T.Limit)
    (incl : ∀ a z (n : ℕ), listProjection p a z = n → listTowerProjection T a (φ z) = n)
    (P : listBase p N) (B : Coeff p b N) :
    mapSymbol ((listTowerProjection T 1).comp φ) (Signed.returnSymbol (listLifted P B)).det =
    mapSymbol ((listTowerProjection T 1).comp φ) (Signed.returnSymbol P).det := by
  have eq : φ = T.incl hp := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    apply RingHom.ext
    intro z
    apply T.limit_ext
    intro a
    have h := incl a z (projection p a z).val (ZMod.natCast_zmod_val _).symm
    change T.proj a (φ z) = (projection p a z).val at h
    rw [h,T.proj_incl,← ZMod.natCast_zmod_val (projection p a z),map_natCast]
    simp only [ZMod.natCast_zmod_val]
  rw [eq]
  have e := Ducci.LiftLists.unchanged hp T P B
  unfold reduced at e
  rw [det_levels,det_levels] at e
  exact e

theorem listsInputSize (p b m : ℕ) (N : Type) [Fintype N] :
    Nat.card (Residues p b m N) = p^(Fintype.card N ^ 2 * b * (m+1)) := by
  change Nat.card (N → N → Fin b → ZMod (p^(m+1))) = _
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_zmod,
    Nat.card_eq_fintype_card,← pow_mul,← pow_mul,← pow_mul]
  congr 1
  ring

def tupleSize (z : listTuple) := (signs.map fun o => (z o).card).sum

omit [NeZero t] [Nonempty N] in
theorem listsLength (P : listBase p N) {z : listTuple} (h : listPresents b t m P z) (o : Sign) :
    (z o).card = Fintype.card N * (b*p^(order o.1)) := by
  let hp := (Fact.out : p.Prime)
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨xs,hx,rfl⟩ := h
  simpa only [full,Multiset.coe_card,List.length_map] using
    ((Ducci.LiftLists.smith_iff hp P _).mp (hx o)).1

omit [NeZero t] [Nonempty N] in
theorem listsTupleSize (P : listBase p N) {z : listTuple} (h : listPresents b t m P z) :
    tupleSize z = 2 * Fintype.card N * b * (1+p) := by
  simp [tupleSize,signs,listsLength P h,order]
  ring

/-- Inputs, distinct complete outputs and the number of entries of each output. -/
def ListRun (b t m : ℕ) (P : listBase p N) (inputs count entries : ℕ) :=
  Nat.card (Residues p b m N) = inputs ∧
  Nat.card {z // listFiniteImage b t m P z} = count ∧
  Nat.card {z // listImage b t m P z} = count ∧
  ∀ C : Residues p b m N, ∃! z, listPresents b t m (listLifted P (standard C)) z ∧
      tupleSize z = entries

omit [NeZero t] [Nonempty N] in
theorem listsRunOfCertificate [Fintype S] (P : listBase p N) {free ordered count : ℕ}
    (cert : ListCertificate p b t w P u v encode free ordered count) :
    ListRun b t m P (p^(Fintype.card N ^ 2 * b * (m+1))) count
      (2 * Fintype.card N * b * (1+p)) := by
  refine ⟨listsInputSize p b m N,cert.1,
    (Nat.card_congr (Equiv.subtypeEquivRight cert.2.1)).trans cert.1,?_⟩
  obtain ⟨T,_,_,_,Z,W,g,_,_,_,_,_,_,_,_,_,_,_,pairing⟩ := cert.2.2
  intro C
  obtain ⟨z,hz,uniq⟩ := pairing.1 (standard C)
  exact ⟨z,⟨hz,listsTupleSize _ hz⟩,fun y h => uniq y h.1⟩

theorem listsTable :
    ListRun 3 3 2 listFirstP 512 12 18 ∧
    ListRun 7 7 1 listFirstP 16384 45 42 ∧
    ListRun 4 8 1 listThirdP 6561 3 32 ∧
    ListRun 3 3 0 listFourthP 4096 10 36 := by
  exact ⟨listsRunOfCertificate _ listsFirstLists,listsRunOfCertificate _ listsSecondLists,
    listsRunOfCertificate _ listsThirdLists,listsRunOfCertificate _ listsFourthLists⟩

theorem listsComparisonSizes :
    ∃ a b c d i j k l : ℕ,
      ListRun 3 3 2 listFirstP a 12 i ∧ ListRun 7 7 1 listFirstP b 45 j ∧
      ListRun 4 8 1 listThirdP c 3 k ∧ ListRun 3 3 0 listFourthP d 10 l ∧
      (a+b+c+d) * signs.length = 110212 ∧ a*i + b*j + c*k + d*l = 1054752 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := listsTable
  exact ⟨512,16384,6561,4096,18,42,32,36,h₁,h₂,h₃,h₄,by decide,by decide⟩
end Size
end
end DucciClaims
