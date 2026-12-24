module
public import SampledTables

@[expose] public section
namespace Ducci.Grid.Orbit
open LiftRealization ViewKind Finset
open scoped Classical
noncomputable section
abbrev PairSign := Bool × Bool
variable {I : Type*} [Fintype I] {R : I → Type*} [∀ i, CommRing (R i)]
  {S : Type*} {p : ℕ}

def thresholdSum (p : ℕ) (w : I → ℕ) (H : ∀ i, S → R i)
    (allow : S → Prop) (j : ℕ) :=
  ∑ i, w i * (if ∃ a, allow a ∧ (p:R i)^(j+2) ∣ H i a then 1 else 0)

def prescription (a : S) : Option ℕ → Option (S × Option ℕ)
  | none => some (a,none)
  | some 0 => none
  | some (n+1) => some (a,some n)

theorem prescribed_iff {T : Type*} [CommRing T] (a : S) (h : Option ℕ)
    (D : S → T) (realized : Family.matchesRecord p (prescription a h) D)
    (exactly : ∀ n : ℕ, ¬ (p:T)^(2+n+1) ∣ Family.requested p (some n))
    (s : S) (j : ℕ) :
    (p:T)^(j+2) ∣ D s ↔ s = a ∧ reachesDepth h j := by
  have down (e : (p:T)^(j+2) ∣ D s) : (p:T)^2 ∣ D s :=
    (pow_dvd_pow _ (by omega : 2 ≤ j+2)).trans e
  cases h with
  | none =>
    simp only [prescription,Family.matchesRecord,Family.requested] at realized
    refine ⟨fun e => ⟨Classical.byContradiction fun ne => realized.2 s ne (down e),Nat.lt_succ_self j⟩,?_⟩
    rintro ⟨rfl,_⟩
    rw [realized.1]
    exact dvd_zero _
  | some d =>
    cases d with
    | zero =>
      simp only [prescription,Family.matchesRecord] at realized
      exact ⟨fun e => (realized s (down e)).elim,fun e => (Nat.not_lt_zero _ e.2).elim⟩
    | succ n =>
      simp only [prescription,Family.matchesRecord] at realized
      constructor
      · intro e
        have eq : s = a := Classical.byContradiction fun ne => realized.2 s ne (down e)
        refine ⟨eq,?_⟩
        change j < n+1
        rw [eq,realized.1] at e
        exact Nat.lt_of_not_ge fun le => exactly n ((pow_dvd_pow _ (by omega : 2+n+1 ≤ j+2)).trans e)
      · rintro ⟨rfl,e⟩
        change j < n+1 at e
        rw [realized.1]
        exact pow_dvd_pow _ (by omega : j+2 ≤ 2+n)

def signOf (x : SignedLayers I) (i : I) : PairSign :=
  (decide (i ∉ x.B),decide (i ∉ x.A))

def kind (s r : ℕ) : ViewKind :=
  if 0 < s then (if 0 < r then total else first)
  else if 0 < r then second else common

omit [Fintype I] in
theorem sign_visible (x : SignedLayers I) (i : I) (s r j : ℕ) :
    i ∈ x.visible j (kind s r) ↔
    allowed s r (signOf x i).1 (signOf x i).2 ∧ i ∈ x.live j := by
  by_cases a : 0 < s <;> by_cases b : 0 < r <;>
    simp [kind,a,b,SignedLayers.visible,signOf,allowed]
  tauto

def realizes (p : ℕ) (x : SignedLayers I) (H : ∀ i, PairSign → R i) : Prop :=
  ∀ i a j, (p:R i)^(j+2) ∣ H i a ↔ a = signOf x i ∧ i ∈ x.live j

theorem binary_count (w : I → ℕ) (x : SignedLayers I) (H : ∀ i, PairSign → R i)
    (real : realizes 2 x H) (s r j : ℕ) :
    thresholdSum 2 w H (fun a => allowed s r a.1 a.2) j =
    orbitMass w (x.visible j (kind s r)) := by
  have e : x.visible j (kind s r) =
      univ.filter (fun i => allowed s r (signOf x i).1 (signOf x i).2 ∧ i ∈ x.live j) := by
    ext i
    simp [sign_visible]
  rw [orbitMass,e,sum_filter]
  unfold realizes at real
  simp only [thresholdSum,real,mul_ite,mul_one,mul_zero]
  simp

variable {W : Type*}
omit [Fintype I] in
theorem binary_lift (w : I → ℕ) (hw : ∀ i, 2 ≤ w i)
    (H : W → ∀ i, PairSign → R i)
    (attain : ∀ r : I → Option (PairSign × Option ℕ),
      (∀ i, r i = none → Fintype.card PairSign < 2^w i) →
      ∃ z, ∀ i, Family.matchesRecord 2 (r i) (H z i))
    (exactly : ∀ i (n : ℕ), ¬ ((2:ℕ):R i)^(2+n+1) ∣ Family.requested 2 (some n))
    (x : SignedLayers I) (valid : x.valid w) : ∃ z, realizes 2 x (H z) := by
  obtain ⟨d,hd,_⟩ := (layers_to_depths x.live).mp valid.2.2.2
  have ok (i : I) (e : prescription (signOf x i) (d i) = none) :
      Fintype.card PairSign < 2 ^ w i := by
    have h : i ∉ x.live 0 := by
      rw [hd]
      cases eq : d i with
      | none => simp [eq,prescription] at e
      | some j => cases j <;> simp [eq,prescription,reachesDepth] at e ⊢
    have hn : w i ≠ 2 := fun e => h (valid.2.2.1 i e)
    have h2 : 2 < w i := lt_of_le_of_ne (hw i) (Ne.symm hn)
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) h2
  obtain ⟨z,hz⟩ := attain (fun i => prescription (signOf x i) (d i)) ok
  refine ⟨z,fun i a j => ?_⟩
  rw [hd]
  exact prescribed_iff _ _ _ (hz i) (exactly i) _ _

theorem binary_layers (w : I → ℕ) (H : ∀ i, PairSign → R i)
    (unique : ∀ i a b, ((2:ℕ):R i)^2 ∣ H i a → ((2:ℕ):R i)^2 ∣ H i b → a = b)
    (force : ∀ i, w i = 2 → ∃ a, ((2:ℕ):R i)^2 ∣ H i a) :
    ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x H := by
  let d (i : I) (a : PairSign) (j : ℕ) := ((2:ℕ):R i)^(j+2) ∣ H i a
  let e (i : I) := ∃ a, d i a 0
  let s (i : I) := if h : e i then h.choose else (true,true)
  have down (i : I) (a : PairSign) {j k : ℕ} (le : j ≤ k) (ha : d i a k) : d i a j :=
    (pow_dvd_pow _ (Nat.add_le_add_right le 2)).trans ha
  have spec (i : I) (h : e i) : d i (s i) 0 := by
    rw [show s i = h.choose from dite_eq_left h]
    exact h.choose_spec
  let x : SignedLayers I :=
    ⟨univ.filter (fun i => e i ∧ (s i).2 = false),
     univ.filter (fun i => e i ∧ (s i).1 = false),
     fun j => univ.filter (fun i => ∃ a, d i a j)⟩
  have lv (i : I) (j : ℕ) : i ∈ x.live j ↔ ∃ a, d i a j := by simp [x]
  have eq (i : I) (h : e i) : signOf x i = s i := by
    ext <;> simp [signOf,x,h]
  refine ⟨x,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    exact (lv _ _).mpr (mem_filter.mp hi).2.1
  · intro i hi
    exact (lv _ _).mpr (mem_filter.mp hi).2.1
  · intro i h
    exact (lv _ _).mpr (force i h)
  · intro j k le i hi
    obtain ⟨a,ha⟩ := (lv _ _).mp hi
    exact (lv _ _).mpr ⟨a,down i a le ha⟩
  · intro i a j
    rw [lv]
    constructor
    · intro ha
      have base := down i a (Nat.zero_le j) ha
      have h : e i := ⟨a,base⟩
      exact ⟨(unique _ _ _ base (spec i h)).trans (eq i h).symm,a,ha⟩
    · rintro ⟨rfl,b,hb⟩
      have base := down i b (Nat.zero_le j) hb
      have h : e i := ⟨b,base⟩
      rw [eq i h,← unique _ _ _ base (spec i h)]
      exact hb

section
variable {N V : Type*} {K : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, IsDomain (R i)]
    (f : Family 2 PairSign N V W K R)

theorem binary_correspondence (w : I → ℕ) (sz : ∀ i, Fintype.card (K i) = 2^w i)
    (P : f.Sampling) (H : W → ∀ i, PairSign → R i)
    (ev : ∀ z i a, H z i a = f.value 1 z i a)
    (attain : ∀ r : I → Option (PairSign × Option ℕ),
      (∀ i, r i = none → Fintype.card PairSign < 2^w i) →
      ∃ z, ∀ i, Family.matchesRecord 2 (r i) (H z i)) :
    (∀ z, ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x (H z)) ∧
    (∀ x : SignedLayers I, x.valid w → ∃ z, realizes 2 x (H z)) := by
  have hw (i : I) : 2 ≤ w i := by
    have e := Fintype.card_le_of_injective _ (P.inj i)
    rw [sz] at e
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  refine ⟨fun z => binary_layers w (H z) ?_ ?_,
    binary_lift w hw H attain (f.requested_exact P.nz)⟩
  · intro i a b ha hb
    rw [ev] at ha hb
    exact f.unique_sign P.nz P.d P.start P.inj z i a b ha hb
  · intro i two
    have sur := ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨P.inj i,by rw [sz,two];rfl⟩).2
    obtain ⟨a,e⟩ := sur (-(f.F (f.reduce z) i))
    refine ⟨a,?_⟩
    rw [ev,f.first_iff P.nz _ _ _ _ (P.start i a)]
    change f.red i (P.d i a) = _ at e
    rw [e,neg_add_cancel]
end

theorem binary_minimal [Nonempty I] (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (H : W → ∀ i, PairSign → R i)
    (corr : (∀ z, ∃ x : SignedLayers I, x.valid w ∧ realizes 2 x (H z)) ∧
      (∀ x : SignedLayers I, x.valid w → ∃ z, realizes 2 x (H z)))
    (J : ℕ → Prop) (base : J 0) (M : ViewKind → Prop)
    (eqList : W → W → ViewKind → Prop)
    (read : ∀ z y x t, realizes 2 x (H z) → realizes 2 t (H y) → ∀ k,
      eqList z y k ↔ ∀ j, J j → orbitMass w (x.visible j k) = orbitMass w (t.visible j k)) :
    (∀ z y, (∀ k, M k → eqList z y k) → ∀ k, eqList z y k) ↔ M first ∧ M second ∧
      (M total ∨ ((∀ j, J j → j = 0) ∧ ∀ i, w i = 2)) ∧
      (M common ∨ Function.Injective (orbitMass w)) := by
  rw [← signed_minimum w hw base M]
  constructor
  · intro all x t vx vt e
    obtain ⟨z,hz⟩ := corr.2 x vx
    obtain ⟨y,hy⟩ := corr.2 t vt
    exact fun k _ => (read z y _ _ hz hy k).mp
      (all z y (fun l h => (read z y _ _ hz hy l).mpr (e l h)) k)
  · intro all z y e
    obtain ⟨x,vx,hz⟩ := corr.1 z
    obtain ⟨t,vt,hy⟩ := corr.1 y
    exact fun k => (read z y _ _ hz hy k).mpr
      (all x t vx vt (fun l h => (read z y _ _ hz hy l).mp (e l h)) k trivial)

def monotoneDepth (L : ℕ → Finset I) := ∀ j k, j ≤ k → L k ⊆ L j

theorem single_correspondence (w : I → ℕ) (hw : ∀ i, 1 < p^w i)
    (H : W → ∀ i, Unit → R i)
    (attain : ∀ r : I → Option (Unit × Option ℕ),
      (∀ i, r i = none → Fintype.card Unit < p^w i) →
      ∃ z, ∀ i, Family.matchesRecord p (r i) (H z i))
    (exactly : ∀ i (n : ℕ), ¬ (p:R i)^(2+n+1) ∣ Family.requested p (some n)) :
    (∀ z, ∃ L : ℕ → Finset I, monotoneDepth L ∧
      ∀ i j, (p:R i)^(j+2) ∣ H z i () ↔ i ∈ L j) ∧
    (∀ L : ℕ → Finset I, monotoneDepth L → ∃ z,
      ∀ i j, (p:R i)^(j+2) ∣ H z i () ↔ i ∈ L j) := by
  constructor
  · intro z
    let L (j : ℕ) := univ.filter fun i => (p:R i)^(j+2) ∣ H z i ()
    have h (i : I) (j : ℕ) : (p:R i)^(j+2) ∣ H z i () ↔ i ∈ L j := by simp [L]
    refine ⟨L,?_,h⟩
    intro j k le i hi
    exact (h i j).mp ((pow_dvd_pow _ (Nat.add_le_add_right le 2)).trans ((h i k).mpr hi))
  · intro L h
    obtain ⟨d,hd,_⟩ := (layers_to_depths L).mp h
    obtain ⟨z,hz⟩ := attain (fun i => prescription () (d i)) (fun i _ => hw i)
    refine ⟨z,fun i j => ?_⟩
    rw [hd,prescribed_iff () (d i) _ (hz i) (exactly i) () j]
    simp

theorem single_count (w : I → ℕ) (H : ∀ i, Unit → R i) (L : ℕ → Finset I)
    (real : ∀ i j, (p:R i)^(j+2) ∣ H i () ↔ i ∈ L j) (s r j : ℕ) :
    thresholdSum p w H (fun _ => allowed s r false false) j = orbitMass w (L j) := by
  have e : L j = univ.filter (fun i => (p:R i)^(j+2) ∣ H i ()) := by
    ext i
    simp [real]
  rw [orbitMass,e,sum_filter]
  have h (i : I) : (∃ a, (p:R i)^(j+2) ∣ H i a) ↔ (p:R i)^(j+2) ∣ H i () :=
    ⟨fun ⟨(),e⟩ => e,fun e => ⟨(),e⟩⟩
  simp [thresholdSum,allowed,mul_ite,h]

namespace Representatives
attribute [local instance] instField instChar instFinite
variable {b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L 2]
    (g : Representatives 2 b t I' B L)

def allFour := g.signed (S := PairSign) Prod.fst Prod.snd
  (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)

theorem binary_box (A : Matrix N N (Symbol2 (Integral 2))) (good : g.good A) :
    let H := fun z : Rectangle b t N (Integral 2) => fun i a =>
      (g.allFour.matrixAt (A + 2 • Signed.expandBox z) i a).det
    (∀ z, ∃ x : SignedLayers I', x.valid g.d ∧ realizes 2 x (H z)) ∧
    (∀ x : SignedLayers I', x.valid g.d → ∃ z, realizes 2 x (H z)) := by
  intro H
  have ini : g.allFour.Initial A :=
    g.first (S := PairSign) Prod.fst Prod.snd (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) good (fun _ _ h => h)
  exact binary_correspondence _ g.d g.size (g.allFour.rectangleSampling A ini g.prime_nz)
    H (g.allFour.rectangle_value A)
    (fun r => (g.box_records (S := PairSign) Prod.fst Prod.snd (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) A good (fun _ _ h => h) r).mpr)

theorem binary_strip (P : Matrix N N (Polynomial (Integral 2))) (good : g.good (Signed.returnSymbol P)) :
    let H := fun z : Strip b N (Integral 2) => fun i a =>
      (g.allFour.matrixAt (Signed.returnSymbol (P + 2 • Signed.expandLine z)) i a).det
    (∀ z, ∃ x : SignedLayers I', x.valid g.d ∧ realizes 2 x (H z)) ∧
    (∀ x : SignedLayers I', x.valid g.d → ∃ z, realizes 2 x (H z)) := by
  intro H
  have ini : g.allFour.Initial (Signed.returnSymbol P) :=
    g.first (S := PairSign) Prod.fst Prod.snd (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) good (fun _ _ h => h)
  exact binary_correspondence _ g.d g.size (g.allFour.stripSampling P ini g.prime_nz)
    H (g.allFour.strip_value P)
    (fun r => (g.strip_records (S := PairSign) Prod.fst Prod.snd (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) P good (fun _ _ h => h) r).mpr)

end Representatives

namespace Representatives
attribute [local instance] instField instChar instFinite
variable {b t : ℕ} [NeZero b] [NeZero t] {I' B L N : Type} [Fintype I'] [CommRing B] [IsDomain B]
    [Fintype N] [DecidableEq N] [Field L] [Finite L] [CharP L p] [Fact p.Prime]
    (g : Representatives p b t I' B L)

def positiveSign := g.signed (S := Unit) (fun _ => false) (fun _ => false)
  (fun _ _ => rfl) (fun _ _ => rfl)

theorem positive_box (A : Matrix N N (Symbol2 (Integral p)))
    (good : g.good A) (l : ℕ → Finset I') (h : monotoneDepth l) :
    ∃ z : Rectangle b t N (Integral p), ∀ i j,
      (p:g.O i)^(j+2) ∣ (g.positiveSign.matrixAt
        (A + p • Signed.expandBox z) i ()).det ↔ i ∈ l j := by
  let H := fun z : Rectangle b t N (Integral p) => fun i a =>
    (g.positiveSign.matrixAt (A + p • Signed.expandBox z) i a).det
  exact (single_correspondence g.d (fun i => one_lt_pow₀ (Fact.out : p.Prime).one_lt (g.pos i).ne')
    H (fun r => (g.box_records (fun _ => false) (fun _ => false) (fun _ _ => rfl)
      (fun _ _ => rfl) A good (fun a b _ => Subsingleton.elim a b) r).mpr)
    ((g.positiveSign.rectangle A).requested_exact g.prime_nz)).2 l h

theorem positive_strip (A : Matrix N N (Polynomial (Integral p)))
    (good : g.good (Signed.returnSymbol A)) (l : ℕ → Finset I') (h : monotoneDepth l) :
    ∃ z : Strip b N (Integral p), ∀ i j,
      (p:g.O i)^(j+2) ∣ (g.positiveSign.matrixAt
        (Signed.returnSymbol (A + p • Signed.expandLine z)) i ()).det ↔ i ∈ l j := by
  let H := fun z : Strip b N (Integral p) => fun i a =>
    (g.positiveSign.matrixAt (Signed.returnSymbol (A + p • Signed.expandLine z)) i a).det
  exact (single_correspondence g.d (fun i => one_lt_pow₀ (Fact.out : p.Prime).one_lt (g.pos i).ne')
    H (fun r => (g.strip_records (fun _ => false) (fun _ => false) (fun _ _ => rfl)
      (fun _ _ => rfl) A good (fun a b _ => Subsingleton.elim a b) r).mpr)
    ((g.positiveSign.strip A).requested_exact g.prime_nz)).2 l h

end Representatives

end
end Ducci.Grid.Orbit
