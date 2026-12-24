module
public import Thresholds
@[expose] public section

/-! Sharp precision for simultaneous lifts (Corollary 4.2).
A finite cap N in this file means truncation at s + r + N.
The missing cap denotes comparison of the full lists, including zeros. -/
namespace Ducci.Grid.Orbit.Precision
noncomputable section
open LiftRealization Function
open scoped Classical

variable {p b t : ℕ} {I S U : Type}

/-- Both choices of signs are present exactly in the dyadic case. -/
structure Signs (p : ℕ) (S : Type) where
  u : S → Bool
  v : S → Bool
  hu : ∀ a, p ≠ 2 → u a = false
  hv : ∀ a, p ≠ 2 → v a = false
  inj : Injective fun a => (u a, v a)
  all : allSigns p u v

theorem signs_exist (p : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S), Nonempty (Signs p S) := by
  by_cases e : p = 2
  · exact ⟨Bool × Bool, inferInstance, inferInstance,
      ⟨Prod.fst, Prod.snd, fun _ h => (h e).elim, fun _ h => (h e).elim,
      fun _ _ h => h, fun u v _ => ⟨(u,v),rfl,rfl⟩⟩⟩
  · refine ⟨Unit, inferInstance, inferInstance,
      ⟨fun _ => false, fun _ => false, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ _ => Subsingleton.elim _ _, ?_⟩⟩
    intro u v h
    exact ⟨(),(h e).1.symm,(h e).2.symm⟩

def Signs.ok (z : Signs p S) (s r : ℕ) (a : S) := allowed s r (z.u a) (z.v a)

theorem Signs.plus (z : Signs p S) (s r : ℕ) : ∃ a, z.ok s r a := by
  obtain ⟨a,h,k⟩ := z.all false false (fun _ => ⟨rfl,rfl⟩)
  exact ⟨a,by simp [Signs.ok,allowed,h,k]⟩

theorem Signs.size [Fintype S] (z : Signs p S) :
    Fintype.card S = if p = 2 then 4 else 1 := by
  by_cases e : p = 2
  · have sur : Surjective (fun a => (z.u a,z.v a)) := by
      rintro ⟨x,y⟩
      obtain ⟨a,h,k⟩ := z.all x y (fun ne => (ne e).elim)
      exact ⟨a,Prod.ext h k⟩
    rw [ite_eq_left e,Fintype.card_congr (Equiv.ofBijective _ ⟨z.inj,sur⟩)]
    simp
  · rw [ite_eq_right e,Fintype.card_eq_one_iff]
    obtain ⟨a,_⟩ := z.plus 0 0
    exact ⟨a,fun c => z.inj (by simp [z.hu _ e,z.hv _ e])⟩

def Exceptional (p s r : ℕ) (d : I → ℕ) :=
  p = 2 ∧ 0 < s ∧ 0 < r ∧ ∀ i, d i = 2

/-- `none` is the full list and hence exceeds every finite cap. -/
def atMost (N : Option ℕ) (h : ℕ) : Prop := N.getD (h+1) ≤ h

theorem atMost.bound {N : Option ℕ} {h n : ℕ} (q : atMost N h) (k : n ≤ N.getD n) :
    n ≤ h := by
  cases N <;> simp [atMost] at *; omega

theorem next_visible {N : Option ℕ} {h : ℕ} (hN : ¬ atMost N h) :
    h+1 ≤ N.getD (h+1) := Nat.lt_of_not_ge hN

section Abstract
variable {R : I → Type} [∀ i, CommRing (R i)] [Fintype I]

def Hit (p : ℕ) (ok : S → Prop) (D : ∀ i, S → R i) (i : I) (n : ℕ) :=
  ∃ a, ok a ∧ (p : R i)^n ∣ D i a

def height (p : ℕ) (ok : S → Prop) (d : I → ℕ) (D : ∀ i, S → R i) (n : ℕ) :=
  ∑ i, d i * (if Hit p ok D i n then 1 else 0)

omit [Fintype I] in
theorem Hit.lower {D : ∀ i, S → R i} {ok : S → Prop} {i : I} {m n : ℕ}
    (hn : Hit p ok D i n) (le : m ≤ n) : Hit p ok D i m := by
  obtain ⟨a,ha,dvd⟩ := hn
  exact ⟨a,ha,(pow_dvd_pow _ le).trans dvd⟩

theorem height_strict (ok : S → Prop) (d : I → ℕ) (pos : ∀ i, 0 < d i)
    {A B : ∀ i, S → R i} {n : ℕ} (le : ∀ i, Hit p ok A i n → Hit p ok B i n)
    (lt : ∃ i, ¬ Hit p ok A i n ∧ Hit p ok B i n) :
    height p ok d A n < height p ok d B n := by
  refine Finset.sum_lt_sum (fun i _ => ?_) ?_
  · by_cases hi : Hit p ok A i n
    · simp [hi,le i hi]
    · simp [hi]
  · obtain ⟨i,ha,hb⟩ := lt
    exact ⟨i,Finset.mem_univ _,by simp [ha,hb,pos i]⟩

/-- The exact set of guaranteed caps, with both exceptions. -/
def Guaranteed (p h s r : ℕ) (d : I → ℕ) (ok : S → Prop) (D : ∀ i, S → R i)
    (N : Option ℕ) :=
  (h = 1 → Nonempty I → atMost N (if Exceptional p s r d then 2 else 1)) ∧
  (2 ≤ h → (∃ i, Hit p ok D i h) → atMost N h)

def SameHeights (p : ℕ) (ok : S → Prop) (d : I → ℕ) (D : U → ∀ i, S → R i)
    (C : U → Prop) (N : Option ℕ) :=
  ∀ B, C B → ∀ B', C B' → ∀ n : ℕ, 2 ≤ n → n ≤ N.getD n →
    height p ok d (D B) n = height p ok d (D B') n

/-- The data needed to pass from simultaneous prescription to a strict
change in the number of Smith exponents reaching the next level. -/
structure Control [Fintype S] (p h : ℕ) (d : I → ℕ) (z : Signs p S)
    (D : U → ∀ i, S → R i) (A : U) (C : U → Prop) : Prop where
  pos : ∀ i, 0 < d i
  fixed : ∀ B, C B → ∀ i a n, n ≤ h →
    ((p : R i)^n ∣ D B i a ↔ (p : R i)^n ∣ D A i a)
  unique : ∀ i a a', (p : R i)^2 ∣ D A i a → (p : R i)^2 ∣ D A i a' → a = a'
  forced : ∀ B, C B → ∀ i, Fintype.card S = p^d i → ∃ a, (p : R i)^2 ∣ D B i a
  room : ∀ i, Fintype.card S ≤ p^d i
  exactPower : ∀ i k, ¬ (p : R i)^(k+1) ∣ (p : R i)^k
  prescribe : ∀ (a : I → S) (target : ∀ i, R i),
    (∀ i, (p : R i)^h ∣ target i - D A i (a i)) →
      ∃ B, C B ∧ ∀ i, D B i (a i) = target i
  records : h = 1 → ∀ f : I → Option (S × Option ℕ),
    (∀ i, f i = none → Fintype.card S < p^d i) →
      ∃ B, C B ∧ ∀ i, Family.matchesRecord p (f i) (D B i)

namespace Control
variable [Fintype S] {h s r : ℕ} {d : I → ℕ} {z : Signs p S}
    {D : U → ∀ i, S → R i} {A : U} {C : U → Prop}
    (c : Control p h d z D A C)
include c

omit [Fintype I] in
theorem fixed_hit {B : U} (hB : C B) (i : I) {n : ℕ} (hn : n ≤ h) :
    Hit p (z.ok s r) (D B) i n ↔ Hit p (z.ok s r) (D A) i n := by
  simp only [Hit,c.fixed B hB i _ n hn]

omit [Fintype I] in
theorem forced_hit {B : U} (hB : C B) (e : Exceptional p s r d) (i : I) :
    Hit p (z.ok s r) (D B) i 2 := by
  obtain ⟨a,ha⟩ := c.forced B hB i (by rw [z.size, e.2.2.2, e.1]; decide)
  exact ⟨a, ⟨fun _ => e.2.1,fun _ => e.2.2.1⟩, ha⟩

theorem lower {N : Option ℕ} (hh : 0 < h)
    (g : Guaranteed p h s r d (z.ok s r) (D A) N) :
    SameHeights p (z.ok s r) d D C N := by
  intro B hB B' hB' n hn cap
  apply Finset.sum_congr rfl
  intro i _
  have eq : Hit p (z.ok s r) (D B) i n ↔ Hit p (z.ok s r) (D B') i n := by
    by_cases le : n ≤ h
    · exact (c.fixed_hit hB i le).trans (c.fixed_hit hB' i le).symm
    by_cases one : h = 1
    · have bound := (g.1 one ⟨i⟩).bound cap
      split at bound
      next ex =>
        obtain rfl : n = 2 := by omega
        exact iff_of_true (c.forced_hit hB ex i) (c.forced_hit hB' ex i)
      next => omega
    have no (Y : U) (hy : C Y) (hit : Hit p (z.ok s r) (D Y) i n) : False :=
      le ((g.2 (by omega) ⟨i,(c.fixed_hit hy i (le_refl h)).mp
        (hit.lower (by omega))⟩).bound cap)
    exact iff_of_false (no B hB) (no B' hB')
  simp only [eq]

/-- At higher precision choose the unique active sign on each open orbit.
The two prescriptions make all those depths exactly h, or all infinite. -/
theorem sharp_later (hh : 2 ≤ h) (active : ∃ i, Hit p (z.ok s r) (D A) i h) :
    ∃ B, C B ∧ ∃ B', C B' ∧
      height p (z.ok s r) d (D B) (h+1) < height p (z.ok s r) d (D B') (h+1) := by
  let openAt := fun i => Hit p (z.ok s r) (D A) i h
  have select (i : I) : ∃ a, openAt i → z.ok s r a ∧ (p : R i)^h ∣ D A i a := by
    by_cases hi : openAt i
    · obtain ⟨a,ha,hv⟩ := hi
      exact ⟨a,fun _ => ⟨ha,hv⟩⟩
    · exact ⟨(z.plus s r).choose,fun q => (hi q).elim⟩
  choose a ha using select
  have move (x : ∀ i, R i) (hx : ∀ i, (p:R i)^h ∣ x i) :
      ∃ B, C B ∧ ∀ i, openAt i → D B i (a i) = x i := by
    let t := fun i => if openAt i then x i else D A i (a i)
    have ht (i : I) : (p:R i)^h ∣ t i - D A i (a i) := by
      by_cases hi : openAt i
      · rw [show t i = x i from ite_eq_left hi]
        exact dvd_sub (hx i) (ha i hi).2
      · simp [t,hi]
    obtain ⟨B,hB,e⟩ := c.prescribe a t ht
    exact ⟨B,hB,fun i hi => (e i).trans (ite_eq_left hi)⟩
  obtain ⟨B,hB,f⟩ := move (fun i => (p:R i)^h) (fun _ => dvd_refl _)
  obtain ⟨B',hB',f'⟩ := move (fun _ => 0) (fun _ => dvd_zero _)
  have no (i : I) : ¬ Hit p (z.ok s r) (D B) i (h+1) := by
    rintro ⟨k,hk,hv⟩
    have hv' := (c.fixed B hB i k h le_rfl).mp ((pow_dvd_pow _ (Nat.le_succ h)).trans hv)
    have hi : openAt i := ⟨k,hk,hv'⟩
    have eq := c.unique i k (a i) ((pow_dvd_pow _ hh).trans hv')
      ((pow_dvd_pow _ hh).trans (ha i hi).2)
    rw [eq,f i hi] at hv
    exact c.exactPower i h hv
  obtain ⟨i,hi⟩ := active
  exact ⟨B,hB,B',hB',height_strict _ _ c.pos (fun k q => (no k q).elim)
    ⟨i,no i,a i,(ha i hi).1,by rw [f' i hi]; exact dvd_zero _⟩⟩

theorem alternative (hp : p.Prime) (ne : Nonempty I) (ex : ¬ Exceptional p s r d) :
    ∃ i, Fintype.card S < p^d i ∨ ∃ a, ¬ z.ok s r a := by
  by_contra! bad
  obtain ⟨i⟩ := ne
  have sat (k : I) := le_antisymm (c.room k) (bad k).1
  have two : p = 2 := by
    by_contra np
    have hi := sat i
    rw [z.size,ite_eq_right np] at hi
    exact (one_lt_pow₀ hp.one_lt (c.pos i).ne').ne hi
  obtain ⟨a,hu,hv⟩ := z.all true true (fun e => (e two).elim)
  apply ex
  refine ⟨two, ((bad i).2 a).1 hu, ((bad i).2 a).2 hv, fun k => ?_⟩
  apply Nat.pow_right_injective hp.two_le
  change p^d k = p^2
  rw [← sat k,z.size,two]
  decide

theorem sharp_first (hp : p.Prime) (one : h = 1) (ne : Nonempty I) (s r : ℕ) :
    let n := (if Exceptional p s r d then 2 else 1) + 1
    ∃ B, C B ∧ ∃ B', C B' ∧
      height p (z.ok s r) d (D B) n < height p (z.ok s r) d (D B') n := by
  intro n
  obtain ⟨a,ha⟩ := z.plus s r
  obtain ⟨B',hB',f'⟩ := c.records one (fun _ => some (a,none)) (by simp)
  have high (i : I) : Hit p (z.ok s r) (D B') i n := by
    refine ⟨a,ha,?_⟩
    rw [(f' i).1]
    exact dvd_zero _
  suffices ∃ B, C B ∧ ∃ i, ¬ Hit p (z.ok s r) (D B) i n by
    obtain ⟨B,hB,i,lo⟩ := this
    exact ⟨B,hB,B',hB',height_strict _ _ c.pos (fun k _ => high k) ⟨i,lo,high i⟩⟩
  by_cases ex : Exceptional p s r d
  · obtain ⟨i⟩ := ne
    obtain ⟨B,hB,f⟩ := c.records one (fun _ => some (a,some 0)) (by simp)
    refine ⟨B,hB,i,?_⟩
    rintro ⟨k,_,hv⟩
    have en : n = 2+1 := by simp [n,ex]
    rw [en] at hv
    by_cases e : k = a
    · rw [e,(f i).1] at hv
      exact c.exactPower i 2 hv
    · exact (f i).2 k e ((pow_dvd_pow _ (by decide : 2 ≤ 2+1)).trans hv)
  · obtain ⟨i,choice⟩ := c.alternative hp ne ex
    have en : n = 2 := by simp [n,ex]
    rw [en]
    rcases choice with size | ⟨k,hk⟩
    · let f : I → Option (S × Option ℕ) := fun j => if j = i then none else some (a,none)
      have ok (j : I) (hj : f j = none) : Fintype.card S < p^d j := by
        by_cases hji : j = i
        · exact hji.symm ▸ size
        · simp [f,hji] at hj
      obtain ⟨B,hB,v⟩ := c.records one f ok
      have v' := v i
      rw [show f i = none by simp [f]] at v'
      exact ⟨B,hB,i,fun ⟨l,_,hl⟩ => v' l hl⟩
    · obtain ⟨B,hB,f⟩ := c.records one (fun _ => some (k,none)) (by simp)
      exact ⟨B,hB,i,fun ⟨l,hl,q⟩ => (f i).2 l (fun e => hk (e ▸ hl)) q⟩

theorem precise (hp : p.Prime) (hh : 0 < h) (s r : ℕ) (N : Option ℕ) :
    SameHeights p (z.ok s r) d D C N ↔ Guaranteed p h s r d (z.ok s r) (D A) N := by
  refine ⟨fun same => ⟨?_,?_⟩,c.lower hh⟩
  · intro one ne
    by_contra no
    obtain ⟨B,hB,B',hB',lt⟩ := c.sharp_first hp one ne s r
    exact lt.ne (same B hB B' hB' _ (by split <;> omega) (next_visible no))
  · intro high act
    by_contra no
    obtain ⟨B,hB,B',hB',lt⟩ := c.sharp_later high act
    exact lt.ne (same B hB B' hB' _ (by omega) (next_visible no))

end Control
end Abstract

abbrev SymbolMatrix (p : ℕ) (J : Type) := Matrix J J (Symbol2 (Integral p))
abbrev Spatial (p : ℕ) (J : Type) := Matrix J J (Polynomial (Integral p))

attribute [local instance] Representatives.instField Representatives.instChar Representatives.instFinite

section Coefficients
variable {R L J : Type} [CommRing R] [IsDomain R] [Field L] [CharP L p] [Finite L]
  [Fact p.Prime] [NeZero b] [NeZero t] (g : Representatives p b t I R L)
  (z : Signs p S) [Fintype J] [DecidableEq J]

def dets (A : SymbolMatrix p J) (i : I) (a : S) :=
  ((g.signed z.u z.v z.hu z.hv).matrixAt A i a).det

/-- A complete residue test for the first cancellation. -/
theorem first_digit {A : SymbolMatrix p J} (good : g.good A) (i : I) :
    ∃ f : S → g.K i, Injective f ∧
      ∀ a, (p:g.O i)^2 ∣ dets g z A i a ↔ f a = 0 := by
  let w := g.signed z.u z.v z.hu z.hv
  obtain ⟨x,hx,inj⟩ := g.first z.u z.v z.hu z.hv good z.inj
  refine ⟨fun a => w.red i (x i a),inj i,fun a => ?_⟩
  unfold dets
  rw [hx,pow_two,mul_dvd_mul_iff_left (g.prime_nz i)]
  exact (w.kernel i _).symm

omit [Finite L] [NeZero b] [NeZero t] [Fact p.Prime] in
theorem exact_power (i : I) (k : ℕ) : ¬ (p:g.O i)^(k+1) ∣ (p:g.O i)^k := by
  intro dvd
  rw [pow_succ] at dvd
  have eq := mul_dvd_mul_iff_left (pow_ne_zero k (g.prime_nz i)) (b := (p:g.O i)) (c := 1)
  rw [mul_one] at eq
  have q := (g.ker 1).mpr (show (p:R) ∣ 1 from by
    obtain ⟨x,hx⟩ := eq.mp dvd
    exact ⟨x.val,congrArg Subtype.val hx⟩)
  exact one_ne_zero ((map_one g.red).symm.trans q)

variable [Fintype I] [Fintype S] [Nonempty S]
  {h : ℕ} {A : SymbolMatrix p J} {C : SymbolMatrix p J → Prop}

omit [Fintype I] [Nonempty S] in
/-- The common part of the rectangular and return constructions. -/
theorem make_control (good : g.good A) (allgood : ∀ B, C B → g.good B)
    (fixed : ∀ B, C B → ∀ i a n, n ≤ h →
      ((p:g.O i)^n ∣ dets g z B i a ↔ (p:g.O i)^n ∣ dets g z A i a))
    (prescribe : ∀ (a : I → S) (target : ∀ i, g.O i),
      (∀ i, (p:g.O i)^h ∣ target i - dets g z A i (a i)) →
        ∃ B, C B ∧ ∀ i, dets g z B i (a i) = target i)
    (records : h = 1 → ∀ f : I → Option (S × Option ℕ),
      (∀ i, f i = none → Fintype.card S < p^g.d i) →
        ∃ B, C B ∧ ∀ i, Family.matchesRecord p (f i) (dets g z B i)) :
    Control p h g.d z (dets g z) A C := by
  refine ⟨g.pos,fixed,?_,?_,?_,exact_power g,prescribe,records⟩
  · intro i a a' ha ha'
    obtain ⟨f,inj,hf⟩ := first_digit g z good i
    exact inj (((hf a).mp ha).trans ((hf a').mp ha').symm)
  · intro B hB i eq
    obtain ⟨f,inj,hf⟩ := first_digit g z (allgood B hB) i
    have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq.trans (g.size i).symm⟩
    obtain ⟨a,ha⟩ := bij.2 0
    exact ⟨a,(hf a).mpr ha⟩
  · intro i
    obtain ⟨f,inj,_⟩ := first_digit g z good i
    exact (Fintype.card_le_of_injective f inj).trans_eq (g.size i)

variable (hh : 0 < h)
include hh

theorem box_control (good : g.good A) (allgood : ∀ B, C B → g.good B)
    (fixed : ∀ B, C B → ∀ i a n, n ≤ h →
      ((p:g.O i)^n ∣ dets g z B i a ↔ (p:g.O i)^n ∣ dets g z A i a))
    (box : ∀ B : Rectangle b t J (Integral p), C (A + (p^h:ℕ) • Signed.expandBox B)) :
    Control p h g.d z (dets g z) A C := by
  apply make_control g z good allgood fixed
  · intro a target agree
    obtain ⟨B,hB⟩ := g.prescribe_box z.u z.v z.hu z.hv A
      (fun i => (g.zero_simple z.u z.v z.hu z.hv good i).2) h hh a target agree
    exact ⟨_,box B,hB.1⟩
  · intro one f room
    obtain ⟨B,hB⟩ := (g.box_records z.u z.v z.hu z.hv A good z.inj f).mpr room
    exact ⟨A + p • Signed.expandBox B,by simpa only [one,pow_one] using box B,hB⟩

theorem strip_control (P : Spatial p J) (good : g.good (Signed.returnSymbol P))
    (allgood : ∀ B, C B → g.good B)
    (fixed : ∀ B, C B → ∀ i a n, n ≤ h →
      ((p:g.O i)^n ∣ dets g z B i a ↔
        (p:g.O i)^n ∣ dets g z (Signed.returnSymbol P) i a))
    (strip : ∀ B : Strip b J (Integral p),
      C (Signed.returnSymbol (P + (p^h:ℕ) • Signed.expandLine B))) :
    Control p h g.d z (dets g z) (Signed.returnSymbol P) C := by
  apply make_control g z good allgood fixed
  · intro a target agree
    let w := g.signed z.u z.v z.hu z.hv
    have hs (i : I) := g.zero_simple z.u z.v z.hu z.hv good i
    have ei (i : I) := g.return_identity z.u z.v z.hu z.hv P i
    dsimp only at hs ei
    have zero (i : I) : (g.charts.returnAt (w.reduceP P) i).det = 0 := by
      have eq := (hs i).1
      rw [ei] at eq
      rw [Grid.returnAt,← characteristic_eval,← RingHom.map_det]
      exact eq
    obtain ⟨B,hB⟩ := g.prescribe_strip z.u z.v z.hu z.hv P zero
      (fun i => by rw [← ei]; exact (hs i).2) h hh a target agree
    exact ⟨_,strip B,hB.1⟩
  · intro one f room
    obtain ⟨B,hB⟩ := (g.strip_records z.u z.v z.hu z.hv P good z.inj f).mpr room
    exact ⟨Signed.returnSymbol (P + p • Signed.expandLine B),by simpa only [one,pow_one] using strip B,hB⟩
end Coefficients

section Profiles
variable {J : Type} [Fintype J] [DecidableEq J]

def Profile (b t s r : ℕ) (A : SymbolMatrix p J) (xs : List (Option ℕ)) :=
  KernelProfile p 1 (Fintype.card J * (b*p^s) * (t*p^r))
    (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs

def AllAgree (b t s r : ℕ) (C : SymbolMatrix p J → Prop) (N : Option ℕ) :=
  ∀ A, C A → ∀ B, C B → ∀ xs ys, Profile b t s r A xs →
    Profile b t s r B ys → agrees s r N xs ys

/-- A characterization by observed heights, with existence of an actual
kernel profile at every symbol to rule out a vacuous comparison. -/
theorem allAgree_iff {R : I → Type} [∀ i, CommRing (R i)] [Fintype I]
    (hp : p.Prime) (ok : S → Prop) (d : I → ℕ) (D : SymbolMatrix p J → ∀ i, S → R i)
    (C : SymbolMatrix p J → Prop) (N : Option ℕ) (s r : ℕ)
    (Z : Finset (Charts b t))
    (table : ∀ A, C A → ∃ e : Charts b t → Option ℕ,
      (∀ x ∈ Z, 1 ≤ (e x).getD 1) ∧
      Profile b t s r A (entries p s r (Fintype.card J) Z e))
    (read : ∀ A, C A → ∀ xs, Profile b t s r A xs → ∀ n,
      aboveLevel (s+r+1+n) xs = height p ok d (D A) (n+2)) :
    AllAgree b t s r C N ↔ SameHeights p ok d D C N := by
  constructor
  · intro same A hA B hB n hn vis
    obtain ⟨e,pe,ae⟩ := table A hA
    obtain ⟨f,pf,bf⟩ := table B hB
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm] at hk
    subst n
    rw [← read A hA _ ae k,← read B hB _ bf k]
    exact (height_iff _ _ _ _ N Z e f pe pf).mp (same A hA B hB _ _ ae bf) k vis
  · intro same A hA B hB xs ys hx hy
    obtain ⟨e,pe,ae⟩ := table A hA
    obtain ⟨f,pf,bf⟩ := table B hB
    have ab : agrees s r N (entries p s r (Fintype.card J) Z e)
        (entries p s r (Fintype.card J) Z f) := by
      apply (height_iff _ _ _ _ N Z e f pe pf).mpr
      intro n vis
      rw [read A hA _ ae n,read B hB _ bf n]
      exact same A hA B hB _ (by omega) vis
    exact ((KernelProfile.unique hp.two_le one_pos hx ae).map _).trans
      (ab.trans ((KernelProfile.unique hp.two_le one_pos bf hy).map _))

theorem level_lower {A B : SymbolMatrix p J} {h n : ℕ}
    (eq : levels B h = levels A h) (le : n ≤ h) :
    levels B n = levels A n := by
  induction le with
  | refl => exact eq
  | step _ ih =>
    apply ih
    rw [← levels_comp,← levels_comp A,eq]

theorem perturb_level (A B : SymbolMatrix p J) (h : ℕ) :
    levels (A + (p^h:ℕ) • B) h = levels A h := by
  unfold levels
  rw [map_add,map_nsmul]
  suffices ∀ Y : Matrix J J (Symbol2 (ZMod (p^h))), (p^h:ℕ) • Y = 0 by
    rw [this,add_zero]
  intro Y
  have e : ((p^h:ℕ) : Symbol2 (ZMod (p^h))) = 0 := by
    let φ := (Polynomial.C (R := Polynomial (ZMod (p^h)))).comp
      (Polynomial.C (R := ZMod (p^h)))
    rw [← map_natCast φ,ZMod.natCast_self,map_zero]
  ext i j : 1
  rw [Matrix.smul_apply,nsmul_eq_mul,e,zero_mul]
  rfl

theorem return_eq (P : Spatial p J) : Signed.returnSymbol P = timeSymbol P := by
  ext i j : 1
  by_cases e : i = j <;> simp [Signed.returnSymbol,timeSymbol,e]

theorem return_level {P Q : Spatial p J} {h : ℕ}
    (eq : spatialLevels Q h = spatialLevels P h) :
    levels (Signed.returnSymbol Q) h = levels (Signed.returnSymbol P) h := by
  rw [return_eq,return_eq,levels,levels,map_timeSymbol,map_timeSymbol]
  exact congrArg timeSymbol eq

theorem spatial_perturb (P Q : Spatial p J) (h : ℕ) :
    spatialLevels (P + (p^h:ℕ) • Q) h = spatialLevels P h := by
  unfold spatialLevels
  rw [map_add,map_nsmul]
  suffices ∀ Y : Matrix J J (Polynomial (ZMod (p^h))), (p^h:ℕ) • Y = 0 by
    rw [this,add_zero]
  intro Y
  have e : ((p^h:ℕ) : Polynomial (ZMod (p^h))) = 0 := by
    rw [← map_natCast (Polynomial.C (R := ZMod (p^h))),ZMod.natCast_self,map_zero]
  ext i j : 1
  rw [Matrix.smul_apply,nsmul_eq_mul,e,zero_mul]
  rfl

variable [NeZero b] [NeZero t] [Nonempty J]

theorem profile_exists (hp : p.Prime) (T : Tower p) (hb : Nat.Coprime b p)
    (ht : Nat.Coprime t p) (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (A : SymbolMatrix p J)
    (test : T.logarithmicTest hp b t (detAt T.co hp (levels A) 1)) (s r : ℕ) :
    let zeros := zeroGrid (detAt T.co hp (levels A) 1) Z W
    ∃ e : Charts b t → Option ℕ, (∀ x ∈ zeros, 1 ≤ (e x).getD 1) ∧
      Profile b t s r A (entries p s r (Fintype.card J) zeros e) := by
  have regular : ∀ i j, independentAt p (detAt T.co hp (levels A) 1) (Z.val i) (W.val j) :=
    fun i j h => (T.slope_iff hp _ _).mp (test _ _ (Z.pow_eq_one i) (W.pow_eq_one j) h)
  obtain ⟨X,Y,rfl,rfl,_,_,H⟩ := global_kernel_profile T.co hp (levels A) T.hf T.unit
    hb ht Z W (levels_det A) regular
  obtain ⟨e,he,pr⟩ := H s r
  refine ⟨e,fun x hx => (he x hx 0).mp (Or.inl ?_),pr⟩
  exact (mem_zeroGrid _ _ _ _).mp hx

variable [Fact p.Prime] [Fintype I]

theorem profile_bridge (hp : p.Prime) (T : Tower p)
    (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (A : SymbolMatrix p J) (test : T.logarithmicTest hp b t (detAt T.co hp (levels A) 1))
    (z : Signs p S) (C : SymbolMatrix p J → Prop) (h : ℕ) (hh : 0 < h)
    (low : ∀ B, C B → levels B h = levels A h) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain hp
    ∀ g : Representatives p b t I T.Limit (T.R 1),
      g.red = T.red → g.incl = T.incl hp → Covers g (detAt T.co hp (levels A) 1) →
      g.good A ∧ (∀ B, C B → g.good B) ∧
      (∀ B, C B → ∀ i a n, n ≤ h →
        ((p:g.O i)^n ∣ dets g z B i a ↔ (p:g.O i)^n ∣ dets g z A i a)) ∧
      ∀ s r N, AllAgree b t s r C N ↔ SameHeights p (z.ok s r) g.d (dets g z) C N := by
  intro _ _ _ _ g red incl cover
  have level (B : SymbolMatrix p J) (hB : C B) (n : ℕ) (le : n ≤ h) :
      detAt T.co hp (levels B) n = detAt T.co hp (levels A) n := by
    rw [detAt,detAt,level_lower (low B hB) le]
  have good (B : SymbolMatrix p J) (eq : detAt T.co hp (levels B) 1 =
      detAt T.co hp (levels A) 1) : g.good B := by
    intro i
    have det : mapSymbol (g.red.comp g.incl) B.det = detAt T.co hp (levels A) 1 := by
      rw [red,incl,← eq,det_levels]
    dsimp only
    rw [det]
    exact ⟨cover.1 i,fun h => (T.slope_iff hp _ _).mp (test _ _
      (by rw [← map_pow,g.hx,map_one]) (by rw [← map_pow,g.hy,map_one]) h)⟩
  refine ⟨good A rfl,fun B hB => good B (level B hB 1 hh),?_,?_⟩
  · intro B hB i a n hn
    have eq := level B hB n hn
    rw [det_levels,det_levels] at eq
    unfold dets
    rw [g.value_threshold z.u z.v z.hu z.hv B i a (T.proj n) n (T.proj_kernel hp n),
        g.value_threshold z.u z.v z.hu z.hv A i a (T.proj n) n (T.proj_kernel hp n),incl,eq]
  · intro s r N
    apply allAgree_iff hp _ _ _ C N s r (zeroGrid (detAt T.co hp (levels A) 1) Z W)
    · intro B hB
      have tb : T.logarithmicTest hp b t (detAt T.co hp (levels B) 1) := by
        rw [level B hB 1 hh];exact test
      have ex := profile_exists hp T g.hb g.ht Z W B tb s r
      dsimp only at ex
      rw [level B hB 1 hh] at ex
      exact ex
    · intro B hB xs pr n
      have tb : T.logarithmicTest hp b t (detAt T.co hp (levels B) 1) := by
        rw [level B hB 1 hh];exact test
      have cv : Covers g (detAt T.co hp (levels B) 1) := by rw [level B hB 1 hh];exact cover
      exact observed_height hp T B Z W s r n xs 0 pr tb z.u z.v z.hu z.hv z.all g red incl cv

end Profiles

section Returns
variable {J : Type} [Fintype J] [DecidableEq J]

def AsSymbols (C : Spatial p J → Prop) (A : SymbolMatrix p J) :=
  ∃ P, C P ∧ A = Signed.returnSymbol P

def ReturnProfile (b t s r : ℕ) (P : Spatial p J) (xs : List (Option ℕ)) :=
  KernelProfile p 1 (Fintype.card J * (b*p^s))
    (fun a => returnCount (b*p^s) (t*p^r) (spatialLevels P a)) xs

def ReturnAgree (b t s r : ℕ) (C : Spatial p J → Prop) (N : Option ℕ) :=
  ∀ P, C P → ∀ Q, C Q → ∀ xs ys, ReturnProfile b t s r P xs →
    ReturnProfile b t s r Q ys → agrees s r N xs ys

variable [NeZero b] [NeZero t]

omit [NeZero b] in
theorem return_add_units (hp : p.Prime) (s r : ℕ) (P : Spatial p J) {xs : List (Option ℕ)}
    (counts : ReturnProfile b t s r P xs) :
    Profile b t s r (Signed.returnSymbol P)
      (List.replicate (Fintype.card J * (b*p^s) * (t*p^r-1)) (some 0) ++ xs) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have ht : 0 < t*p^r := NeZero.pos _
  rw [return_eq]
  constructor
  · rw [List.length_append, List.length_replicate, counts.1, ← Nat.mul_succ,
      Nat.succ_eq_add_one,Nat.sub_add_cancel ht]
  · intro a
    have level : levels (timeSymbol P) a = timeSymbol (spatialLevels P a) :=
      map_timeSymbol (projection p a) P
    have h := counts.2 a
    dsimp only at h ⊢
    rw [level,return_count,h]
    simp [truncMass]

theorem return_remove_units (hp : p.Prime) (s r : ℕ) (P : Spatial p J) {xs : List (Option ℕ)}
    (counts : Profile b t s r (Signed.returnSymbol P) xs) :
    ∃ ys, ReturnProfile b t s r P ys ∧
      xs.Perm (List.replicate (Fintype.card J * (b*p^s) * (t*p^r-1)) (some 0) ++ ys) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have eq : levels (Signed.returnSymbol P) = fun a => timeSymbol (spatialLevels P a) := by
    rw [return_eq]
    exact funext fun a => map_timeSymbol (projection p a) P
  unfold Profile at counts
  rw [eq] at counts
  exact ⟨_,return_profile hp (spatialLevels P) counts⟩

theorem return_agreement (hp : p.Prime) (C : Spatial p J → Prop) (s r : ℕ) (N : Option ℕ) :
    ReturnAgree b t s r C N ↔ AllAgree b t s r (AsSymbols C) N := by
  constructor
  · rintro same _ ⟨P,hP,rfl⟩ _ ⟨Q,hQ,rfl⟩ xs ys hx hy
    obtain ⟨l,hl,el⟩ := return_remove_units hp s r P hx
    obtain ⟨k,hk,ek⟩ := return_remove_units hp s r Q hy
    unfold agrees
    refine (el.map _).trans (List.Perm.trans ?_ (ek.symm.map _))
    rw [List.map_append,List.map_append,List.perm_append_left_iff]
    exact same P hP Q hQ l k hl hk
  · intro same P hP Q hQ xs ys hx hy
    have eq := same _ ⟨P,hP,rfl⟩ _ ⟨Q,hQ,rfl⟩ _ _
      (return_add_units hp s r P hx) (return_add_units hp s r Q hy)
    rw [agrees,List.map_append,List.map_append,List.perm_append_left_iff] at eq
    exact eq
end Returns

section Conclusion
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [NeZero b] [NeZero t]
    [Fact p.Prime] [Fintype I] [Fintype S] [Nonempty S]

/-- The same sharp cap holds for any intermediate family between the bounded
coefficient lifts and the entire congruence class. -/
theorem precision_at (hp : p.Prime) (T : Tower p)
    (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (A : SymbolMatrix p J) (test : T.logarithmicTest hp b t (detAt T.co hp (levels A) 1))
    (z : Signs p S) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain hp
    ∀ g : Representatives p b t I T.Limit (T.R 1),
      g.red = T.red → g.incl = T.incl hp → Covers g (detAt T.co hp (levels A) 1) →
      ∀ h, 0 < h → ∀ s r N,
      let criterion := Guaranteed p h s r g.d (z.ok s r) (dets g z A) N
      (∀ C : SymbolMatrix p J → Prop,
        (∀ B, C B → levels B h = levels A h) →
        (∀ B : Rectangle b t J (Integral p), C (A + (p^h:ℕ) • Signed.expandBox B)) →
        (AllAgree b t s r C N ↔ criterion)) ∧
      (∀ P : Spatial p J, A = Signed.returnSymbol P → ∀ C : Spatial p J → Prop,
        (∀ Q, C Q → spatialLevels Q h = spatialLevels P h) →
        (∀ B : Strip b J (Integral p), C (P + (p^h:ℕ) • Signed.expandLine B)) →
        (ReturnAgree b t s r C N ↔ criterion)) := by
  intro _ _ _ _ g red incl cv h hh s r N criterion
  constructor
  · intro C low box
    obtain ⟨good,allgood,fixed,read⟩ := profile_bridge hp T Z W A test z C h hh low g red incl cv
    exact (read s r N).trans ((box_control g z hh good allgood fixed box).precise hp hh s r N)
  · intro P eq C low strip
    subst A
    have low' : ∀ B, AsSymbols C B → levels B h = levels (Signed.returnSymbol P) h := by
      rintro _ ⟨Q,hQ,rfl⟩
      exact return_level (low Q hQ)
    obtain ⟨good,allgood,fixed,read⟩ := profile_bridge hp T Z W (Signed.returnSymbol P) test z
      (AsSymbols C) h hh low' g red incl cv
    have st (B : Strip b J (Integral p)) : AsSymbols C
        (Signed.returnSymbol (P + (p^h:ℕ) • Signed.expandLine B)) := ⟨_,strip B,rfl⟩
    rw [return_agreement hp,read]
    exact (strip_control g z hh P good allgood fixed st).precise hp hh s r N

end Conclusion

section Actual
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [NeZero b] [NeZero t]
/-- Corollary 4.2. Build the tower and the full orbit index. For each
congruence class and each pair of orders, the criterion is necessary and
sufficient at *every* finite truncation and for the full Smith list.
The return clause compares the smaller matrices after removal of units. -/
theorem sharp_precision (hp : p.Prime) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (T : Tower p),
      let _ := T.field.toField
      let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
      let _ : Fact p.Prime := ⟨hp⟩
      let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
      let _ := T.domain hp
      ∀ A : SymbolMatrix p J, T.logarithmicTest hp b t (detAt T.co hp (levels A) 1) →
      ∃ (I S : Type) (_ : Fintype I) (_ : Fintype S) (_ : Nonempty S)
        (g : Representatives p b t I T.Limit (T.R 1)) (z : Signs p S),
        g.red = T.red ∧ g.incl = T.incl hp ∧ Covers g (detAt T.co hp (levels A) 1) ∧
        ∀ h, 0 < h → ∀ s r N,
        let criterion := Guaranteed p h s r g.d (z.ok s r) (dets g z A) N
        (AllAgree b t s r (fun B => levels B h = levels A h) N ↔ criterion) ∧
        (∀ P : Spatial p J, A = timeSymbol P →
          (ReturnAgree b t s r (fun Q => spatialLevels Q h = spatialLevels P h) N ↔ criterion)) := by
  obtain ⟨T,⟨Z⟩,⟨W⟩⟩ := Tower.exists_grid hp hb ht
  refine ⟨T,?_⟩
  intro _ _ _ _ _ A test
  let G := detAt T.co hp (levels A) 1
  obtain ⟨I,fi,g,red,incl,mem,full⟩ := system T hp hb ht Z W (fun x y => value G x y = 0)
  obtain ⟨S,fs,ne,⟨z⟩⟩ := signs_exist p
  have cv : Covers g G := by rw [Covers,red];exact ⟨mem,full⟩
  refine ⟨I,S,fi,fs,ne,g,z,red,incl,cv,?_⟩
  intro h hh s r N criterion
  obtain ⟨box,strip⟩ := precision_at hp T Z W A test z g red incl cv h hh s r N
  refine ⟨box _ (fun _ e => e) (fun B => perturb_level A (Signed.expandBox B) h),?_⟩
  intro P eq
  exact strip P (eq.trans (return_eq P).symm) _ (fun _ e => e)
    (fun B => spatial_perturb P (Signed.expandLine B) h)
end Actual
end
end Ducci.Grid.Orbit.Precision
