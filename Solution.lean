module

public import UniformReturn

@[expose] public section

namespace DucciClaims
noncomputable section

open Ducci Ducci.Grid Ducci.Uniform Ducci.UniformReturn Polynomial
attribute [local instance] Ducci.UniformReturn.residueField

variable {p : ℕ}

open Ducci.OddReturn

def urStep {p n : ℕ} (x : ZMod n → Integral p) : ZMod n → Integral p :=
  fun i => x i + x (i+1)

def urProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

def urReductionMap (p : ℕ) : Integral p →+* ZMod p :=
  (ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)).comp (urProjection p 1)

def urActual (p n d : ℕ) (xs : Exponents) : Prop :=
  Profile p n d xs ∧
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (urStep^[d] x - x) i =
        limitEntry (Integral p) p (xs.get i) * u x i

open scoped Classical in
def urSmithList (p n d : ℕ) : Exponents :=
  if h : ∃ xs, urActual p n d xs then h.choose else []
def urStatistic (p j n d : ℕ) := finiteAbove ((n*d).factorization p + j) (urSmithList p n d)
def urRecurrence (p : ℕ) (B : ℕ → (ZMod p)[X]) : Prop :=
  ∀ j, 2 ≤ j → B j ≠ 1 →
    ∀ H : (Integral p)[X], H.Monic → H.map (urReductionMap p) = B j →
      ∃ q : (Integral p)[X],
        Unramified.numerator (Integral p) p (j-1) H = Polynomial.C ((p:Integral p)^(j-1)) * q ∧
        ∀ b : (ZMod p)[X], b ∣ B (j+1) ↔ b ∣ B j ∧ b ∣ q.map (urReductionMap p)

section Towers
variable (T : Tower p)

theorem urScalarNil (hp : p.Prime) (a : ℕ) : (p:T.R a)^a = 0 :=
  (T.co.drop hp.pos a).nil

theorem urResidueZero (hp : p.Prime) : (p:T.R 1) = 0 :=
  T.residue_p_zero hp

theorem urKernel (hp : p.Prime) (z : T.Limit) : T.red z = 0 ↔ (p:T.Limit) ∣ z :=
  T.red_kernel hp z

theorem urSeparated (hp : p.Prime) (z : T.Limit) (h : ∀ i : ℕ, (p:T.Limit)^i ∣ z) : z = 0 :=
  T.separated hp z h

def urScalar (hp : p.Prime) : ZMod p →+* T.R 1 :=
  ZMod.castHom (ringChar.dvd (urResidueZero T hp)) _

/-- The scalar map into each ring of the chosen tower. -/
def urCoordinate (P : Σ p, Tower p) (hp : P.1.Prime) (a : ℕ) : Integral P.1 →+* P.2.R a :=
  (scalarIn (urScalarNil P.2 hp a)).comp (urProjection P.1 a)

/-- The compatible scalar map into the inverse limit. -/
def urIncl (P : Σ p, Tower p) (hp : P.1.Prime) : Integral P.1 →+* P.2.Limit where
  toFun z := ⟨fun a => urCoordinate P hp a z, by
    intro a
    have eq := scalarIn_comp hp.pos (urScalarNil P.2 hp (a+1)) (urScalarNil P.2 hp a) (P.2.π a)
    have e := DFunLike.congr_fun eq (urProjection P.1 (a+1) z)
    rw [RingHom.comp_apply, RingHom.comp_apply, show primeDrop P.1 a (urProjection P.1 (a+1) z)
      = urProjection P.1 a z from z.2 a] at e
    exact e⟩
  map_zero' := by apply Subtype.ext; funext a; simp
  map_one' := by apply Subtype.ext; funext a; simp
  map_add' x y := by apply Subtype.ext; funext a; simp
  map_mul' x y := by apply Subtype.ext; funext a; simp
end Towers

section Lift
variable (T : Tower p)

theorem urResidueSize (hp : p.Prime) [Fintype (T.R 1)] :
    Fintype.card (T.R 1) = p^T.f :=
  Ducci.UniformReturn.cardResidue T hp

theorem urLimitChar (hp : p.Prime) : CharZero T.Limit :=
  Ducci.UniformReturn.limit_char T hp

theorem urRootLift (hp : p.Prime) {m : ℕ} [NeZero m] (hm : m.Coprime p) (x : T.R 1)
    (hx : x^m = 1) : ∃ z : T.Limit, T.red z = x ∧ z^m = 1 :=
  Ducci.UniformReturn.root_lift T hp hm x hx

end Lift
section Compare
variable {R : Type} [CommRing R] {α : Type} (σ : α → α) (G : Set (α → R))
  (hp : p.Prime) (gen : ∀ v ∈ G, ∀ i, v (σ i) = v i ^ p)

include gen hp in
theorem urNextDigit (T : Tower p) (f : R →+* T.Limit) (v : α → R)
    (hv : v ∈ Subring.closure G) (i : α) :
    T.red (f (v (σ i))) = 0 ↔ T.red (f (v i)) = 0 :=
  Ducci.UniformReturn.next_digit σ G hp gen T f v hv i

theorem urStepTest (T : Tower p) (hp : p.Prime) (n : ℕ) (x y : T.Limit)
    (h : (p:T.Limit)^(n+1) ∣ x^p + p*y ↔ (p:T.Limit)^(n+1) ∣ x) :
    (p:T.Limit)^(n+2) ∣ x^p + p*y ↔
    (p:T.Limit)^(n+1) ∣ x ∧ (p:T.Limit)^(n+1) ∣ y :=
  Ducci.UniformReturn.step_test T hp n x y h

include hp gen in
theorem urCompare (surj : Function.Surjective σ) (n : ℕ)
    (T S : Tower p) (f : R →+* T.Limit) (g : R →+* S.Limit) (i l : α)
    (match0 : ∀ v ∈ Subring.closure G, T.red (f (v i)) = 0 ↔ S.red (g (v l)) = 0)
    (v : α → R) (hv : v ∈ Subring.closure G) :
    (p:T.Limit)^n ∣ f (v i) ↔ (p:S.Limit)^n ∣ g (v l) :=
  Ducci.UniformReturn.compare σ G hp gen surj n T S f g i l match0 v hv

end Compare
section Graph
variable {T S : Tower p} {B : Type} [CommRing B]
  (left : B →+* T.Limit) (right : B →+* S.Limit)

theorem urApproximate (hp : p.Prime) (sur : Function.Surjective (T.red.comp left))
    (n : ℕ) (x : T.Limit) : ∃ b, T.proj n (left b) = T.proj n x :=
  Ducci.UniformReturn.approximate left hp sur n x

theorem urExtendMap (hp : p.Prime) (sur : Function.Surjective (T.red.comp left))
    (match0 : ∀ n b, T.proj n (left b) = 0 ↔ S.proj n (right b) = 0) :
    ∃ f : T.Limit →+* S.Limit, ∀ b, f (left b) = right b :=
  Ducci.UniformReturn.extend_map left right hp sur match0

end Graph
section SectionLift
variable (T : Tower p)

theorem urOrder (hp : p.Prime) : 0 < p^T.f-1 ∧ (p^T.f-1).Coprime p :=
  Ducci.UniformReturn.order_data T hp

theorem urSection (hp : p.Prime) : Nonempty (SectionLift T) :=
  Ducci.UniformReturn.section_exists T hp

variable {T} {S : Tower p} (X : SectionLift T) (Y : SectionLift S)

theorem urUnique (hp : p.Prime) {m : ℕ} [NeZero m] (hm : m.Coprime p)
    (u : T.Limit) (hu : u^m = 1) : X.val (T.red u) = u :=
  Ducci.UniformReturn.SectionLift.unique X hp hm u hu

theorem urPower (hp : p.Prime) (x : T.R 1) :
    X.val (x^p) = (X.val x)^p :=
  Ducci.UniformReturn.SectionLift.power X hp x

theorem urDetermine (hp : p.Prime) (f g : T.Limit →+* S.Limit)
    (eq : ∀ x, f (X.val x) = g (X.val x)) (u : T.Limit) : f u = g u :=
  Ducci.UniformReturn.SectionLift.determine X hp f g eq u

theorem urMap (hp : p.Prime) (φ : T.R 1 →+* S.R 1) :
    ∃ f : T.Limit →+* S.Limit, ∀ x, f (X.val x) = Y.val (φ x) :=
  Ducci.UniformReturn.SectionLift.map X Y hp φ

theorem urFrobenius (hp : p.Prime) :
    ∃ F : T.Limit ≃+* T.Limit, ∀ x, F (X.val x) = (X.val x)^p :=
  Ducci.UniformReturn.SectionLift.frobenius X hp

def urModel (P : Σ p, Tower p) (Y : SectionLift P.2) (hp : P.1.Prime) : Unramified P.1 (P.2.R 1) P.2.Limit where
  red := P.2.red
  lift := Y.val
  section_eq := Y.section_eq
  kernel := urKernel P.2 hp
  separated := urSeparated P.2 hp
  σ := (urFrobenius Y hp).choose
  frob := (urFrobenius Y hp).choose_spec

theorem urExtension (hp : p.Prime) (φ : T.R 1 →+* S.R 1) :
    ∃ f : T.Limit →+* S.Limit, (urModel ⟨p,T⟩ X hp).Extension (urModel ⟨p,S⟩ Y hp) φ f :=
  Ducci.UniformReturn.SectionLift.extension X Y hp φ

end SectionLift

theorem urSplit (hp : p.Prime) :
    ∃ T : Tower p, (E (T.R 1) p).roots.card = (E (T.R 1) p).natDegree :=
  Ducci.UniformReturn.split_E hp

open Ducci.OddReturn

theorem urRowBound (p s r h count : ℕ) (hh : h ≤ 2) {x : Option ℕ} (hx : x ∈ row p s r h count) :
    x.getD 0 ≤ s+r :=
  Ducci.UniformReturn.row_small p s r h count hh hx

theorem urFiniteEntries {p : ℕ} (large : 5 ≤ p) (b t s r m q j : ℕ) (hj : 2 ≤ j)
    {ι : Type} (Z : Finset ι) (c : ι → Option ℕ) :
    finiteAbove (s+r+j) (entries p b t s r m q (baseList Z c)) =
      (Z.filter fun i => j ≤ (c i).getD 0).card :=
  Ducci.UniformReturn.finite_entries large b t s r m q j hj Z c

section GridCount
variable {b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (X : SectionLift S)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

include hp hb cz in
theorem urProject (i : Fin b) (a : ℕ) :
    S.proj a (X.val ((Z 1).val i)) = (Z a).val i :=
  Ducci.UniformReturn.project_val S hp hb X Z cz i a

include hb ht cz cw in
theorem urDelta (u : Charts b t) (hu : u ∈ pairs (Z 1) (W 1)) (a : ℕ) :
    (p:S.Limit)^a ∣ (urModel ⟨p,S⟩ X hp).delta ((Z 1).val u.1) ↔
      a ≤ (depth S Z W u).getD a :=
  Ducci.UniformReturn.depth_delta S hp hb ht X Z W cz cw u hu a

include hb ht cz cw in
theorem urDepthLevel [Fintype (S.R 1)] [DecidableEq (S.R 1)]
    (u : Charts b t) (hu : u ∈ pairs (Z 1) (W 1)) {j : ℕ} (hj : 2 ≤ j) :
    (Z 1).val u.1 ∈ (urModel ⟨p,S⟩ X hp).level j ↔ j ≤ (depth S Z W u).getD 0 :=
  Ducci.UniformReturn.depth_level S hp hb ht X Z W cz cw u hu hj

include hb ht cz cw in
theorem urGridHits [Fintype (S.R 1)] [DecidableEq (S.R 1)]
    (large : 5 ≤ p) (s r : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    finiteAbove (s+r+j) (OddReturn.entries p b t s r (M hp b t) (OddReturn.R hp b t) (base S Z W)) =
      hits ((urModel ⟨p,S⟩ X hp).level j) b t :=
  Ducci.UniformReturn.grid_hits S hp hb ht X Z W cz cw large s r hj

end GridCount

theorem urProfileCount (hp : p.Prime) (large : 5 ≤ p)
    {n d j : ℕ} (hn : 0 < n) (hd : 0 < d) (hj : 2 ≤ j)
    (T : Tower p) [Fintype (T.R 1)] [DecidableEq (T.R 1)]
    (X : SectionLift T) (split : (E (T.R 1) p).roots.card = (E (T.R 1) p).natDegree)
    {xs : Exponents} (hx : Profile p n d xs) :
    finiteAbove ((n*d).factorization p+j) xs = (urModel ⟨p,T⟩ X hp).U j n d :=
  Ducci.UniformReturn.profile_count hp large hn hd hj T X split hx

theorem urTable (hp : p.Prime) (large : 5 ≤ p) {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    urActual p n d (urSmithList p n d) :=
  Ducci.UniformReturn.table_spec hp large hn hd

theorem urChoice (hp : p.Prime) (large : 5 ≤ p) {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (xs : Exponents) (h : Profile p n d xs) (j : ℕ) :
    urStatistic p j n d = finiteAbove ((n*d).factorization p + j) xs :=
  Ducci.UniformReturn.U_spec hp large hn hd xs h j

theorem urReflect (hp : p.Prime) (T : Tower p) (i : ℕ) (H : (Integral p)[X])
    (h : Polynomial.C ((p:T.Limit)^i) ∣ H.map (urIncl ⟨p,T⟩ hp)) :
    Polynomial.C ((p:Integral p)^i) ∣ H :=
  Ducci.UniformReturn.reflect_coefficients hp T i H h

theorem urReduction (hp : p.Prime) (T : Tower p) [CharP (T.R 1) p] :
    T.red.comp (urIncl ⟨p,T⟩ hp) = (urScalar T hp).comp (urReductionMap p) :=
  Ducci.UniformReturn.residue_comp hp T

theorem urNextIntegral (hp : p.Prime) (T : Tower p) [Fintype (T.R 1)] [DecidableEq (T.R 1)]
    [CharP (T.R 1) p] (X : SectionLift T) (i : ℕ) (B C : (ZMod p)[X])
    (hb : B.map (urScalar T hp) = simplePoly ((urModel ⟨p,T⟩ X hp).level (i+1)))
    (hc : C.map (urScalar T hp) = simplePoly ((urModel ⟨p,T⟩ X hp).level (i+2)))
    (h1 : B ≠ 1) (H : (Integral p)[X]) (hm : H.Monic) (lifted : H.map (urReductionMap p) = B) :
    ∃ q : (Integral p)[X],
      Unramified.numerator (Integral p) p i H = Polynomial.C ((p:Integral p)^i) * q ∧
      ∀ b : (ZMod p)[X], b ∣ C ↔ b ∣ B ∧ b ∣ q.map (urReductionMap p) :=
  Ducci.UniformReturn.next_integral hp T X i B C hb hc h1 H hm lifted

theorem urMonicInput (hp : p.Prime) (B : (ZMod p)[X]) (h : B.Monic) :
    ∃ H : (Integral p)[X], H.Monic ∧ H.map (urReductionMap p) = B ∧ H.natDegree = B.natDegree :=
  Ducci.UniformReturn.monic_input hp B h

/-- Theorem 5.3, with one tower and one sequence for all lengths, times and levels. -/
theorem urUniformReturn (hp : p.Prime) (large : 5 ≤ p) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ := primeField hp
    (∀ n d, 0 < n → 0 < d → urActual p n d (urSmithList p n d)) ∧
    ∃ (T : Tower p) (X : SectionLift T) (B : ℕ → (ZMod p)[X]),
      let _ := finiteResidue T hp
      let _ := Classical.typeDecidableEq (T.R 1)
      let A := urModel ⟨p,T⟩ X hp
      (E (T.R 1) p).roots.card = (E (T.R 1) p).natDegree ∧
      A.level 2 = (((E (T.R 1) p).roots.toFinset.erase 0).erase (-1)).filter
        (fun x => x^2+x+1 ≠ 0) ∧
      (B 2).natDegree = p - 5 - rho (ZMod p) p ∧
      (∃ m, ∀ j ≥ m, B j = 1) ∧
      urRecurrence p B ∧
      ∀ j, 2 ≤ j →
        let S := A.level j
        let L := spaceOrder S
        let D := timeOrder S
        (B j).map (urScalar T hp) = simplePoly S ∧
        (B j).Monic ∧ Squarefree (B j) ∧ B (j+1) ∣ B j ∧
        (B j).natDegree ≤ p - 5 - rho (ZMod p) p ∧
        (∃ H : (Integral p)[X], H.Monic ∧ H.map (urReductionMap p) = B j ∧
          H.natDegree = (B j).natDegree) ∧
        0 < L ∧ 0 < D ∧
        (∀ n d, 0 < n → 0 < d →
          urStatistic p j n d = (jointGcd (B j) n d).natDegree ∧
          urStatistic p j n d ≤ (B j).natDegree ∧
          (urStatistic p j n d = (B j).natDegree ↔ L ∣ n ∧ D ∣ d)) ∧
        urStatistic p j (spaceOrder (A.level 2)) (timeOrder (A.level 2)) = (B j).natDegree ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → urStatistic p j (n+k) d = urStatistic p j n d) ↔ L ∣ k) ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → urStatistic p j n (d+k) = urStatistic p j n d) ↔ D ∣ k) :=
  Ducci.UniformReturn.uniform_return hp large

end
end DucciClaims
