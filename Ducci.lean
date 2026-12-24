module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Labelled cyclic states. Time zero is the starting state. -/
@[expose] public section

namespace Ducci

abbrev Word (m len : ℕ) := ZMod len → ZMod m

variable {m len : ℕ}

def step (x : Word m len) : Word m len := fun j => x j + x (j + 1)

/-- First entry into a cycle at h and least positive return time d there.
The count identities use the modulus itself, including the trivial modulus. -/
def HasPair (x : Word m len) (h d : ℕ) : Prop :=
  0 < d ∧ Function.IsPeriodicPt step d (step^[h] x) ∧
  (∀ t < h, ∀ e : ℕ, 0 < e → ¬Function.IsPeriodicPt step e (step^[t] x)) ∧
  (∀ e : ℕ, 0 < e → e < d → ¬Function.IsPeriodicPt step e (step^[h] x))

noncomputable def jointCount (m len h d : ℕ) : ℕ :=
  Nat.card {x : Word m len // HasPair x h d}

theorem fixed_iff_zero (x : Word m len) : step x = x ↔ x = 0 := by
  constructor
  · intro hx
    funext i
    have eq : x (i - 1) + x (i - 1 + 1) = x (i - 1) := congrFun hx (i - 1)
    simpa using eq
  · rintro rfl
    funext i
    simp [step]

theorem initial_shortest (x : Word m len) : HasPair x 0 1 ↔ x = 0 := by
  rw [← fixed_iff_zero]
  simp [HasPair, Function.IsPeriodicPt, Function.IsFixedPt]

open Function

def FirstZero (x : Word m len) (h : ℕ) : Prop :=
  step^[h] x = 0 ∧ ∀ t < h, step^[t] x ≠ 0

def ExactPeriod (x : Word m len) (d : ℕ) : Prop :=
  0 < d ∧ minimalPeriod step x = d

theorem iter_add (n : ℕ) (u v : Word m len) :
    step^[n] (u + v) = step^[n] u + step^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply', ih]
    funext i
    exact add_add_add_comm _ _ _ _

theorem zero_later {u : Word m len} {h n : ℕ} (hu : step^[h] u = 0) (hn : h ≤ n) :
    step^[n] u = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, iterate_add_apply, hu]
  exact (show IsFixedPt (@step m len) 0 from (fixed_iff_zero _).2 rfl).isPeriodicPt t

theorem cancel_later {x y : Word m len} {n : ℕ}
    (hx : x ∈ periodicPts step) (hy : y ∈ periodicPts step)
    (he : step^[n] x = step^[n] y) : x = y := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply'] at he
    obtain ⟨d, hd, hx⟩ := mem_periodicPts.mp hx
    obtain ⟨e, hepos, hy⟩ := mem_periodicPts.mp hy
    apply ih
    have px := (hx.mul_const e).apply_iterate n
    have py := (hy.const_mul d).apply_iterate n
    have hp := Nat.mul_pos hd hepos
    exact px.eq_of_apply_eq_same py hp he

/-- This equivalence tests all positive return times, even before entry. -/
theorem return_iff {u v : Word m len} {h e : ℕ}
    (hu : step^[h] u = 0) (hv : v ∈ periodicPts step) (t : ℕ) (he : 0 < e) :
    IsPeriodicPt step e (step^[t] (u + v)) ↔
      step^[t] u = 0 ∧ IsPeriodicPt step e v := by
  have per : IsPeriodicPt step e (step^[t] v) ↔ IsPeriodicPt step e v := by
    rw [isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_iff_minimalPeriod_dvd,
        minimalPeriod_apply_iterate hv]
  rw [iter_add]
  constructor
  · intro hp
    have eq : step^[t] u + step^[t] v = step^[t] v := by
      apply cancel_later (n := h) (mk_mem_periodicPts he hp)
      · obtain ⟨k, hk, hkv⟩ := mem_periodicPts.mp hv
        exact mk_mem_periodicPts hk (hkv.apply_iterate t)
      · rw [iter_add, ← iterate_add_apply, zero_later hu (Nat.le_add_right h t), zero_add]
    exact ⟨add_right_cancel (eq.trans (zero_add _).symm), per.mp (eq ▸ hp)⟩
  · rintro ⟨h0, hp⟩
    rw [h0, zero_add]
    exact per.mpr hp

theorem pair_iff {u v : Word m len} {h : ℕ} (hu : step^[h] u = 0)
    (hv : v ∈ periodicPts step) (d : ℕ) :
    HasPair (u + v) h d ↔ FirstZero u h ∧ ExactPeriod v d := by
  constructor
  · rintro ⟨hd, hp, hf, hm⟩
    have hpd := ((return_iff hu hv h hd).mp hp).2
    refine ⟨⟨hu, ?_⟩, hd, le_antisymm (hpd.minimalPeriod_le hd) ?_⟩
    · intro t ht hz
      exact hf t ht d hd ((return_iff hu hv t hd).mpr ⟨hz, hpd⟩)
    · have pos := hpd.minimalPeriod_pos hd
      exact le_of_not_gt fun lt => hm _ pos lt
        ((return_iff hu hv h pos).mpr ⟨hu, isPeriodicPt_minimalPeriod _ _⟩)
  · rintro ⟨⟨_, hf⟩, hd, rfl⟩
    refine ⟨hd, (return_iff hu hv h hd).mpr ⟨hu, isPeriodicPt_minimalPeriod _ _⟩, ?_, ?_⟩
    · intro t ht e he hp
      exact hf t ht ((return_iff hu hv t he).mp hp).1
    · intro e he lt hp
      exact lt.not_ge (((return_iff hu hv h he).mp hp).2.minimalPeriod_le he)

theorem ExactPeriod.returns {v : Word m len} {d : ℕ} (p : ExactPeriod v d) :
    IsPeriodicPt step d v := p.2 ▸ isPeriodicPt_minimalPeriod step v

theorem recover {u v : Word m len} {h d : ℕ} (hu : FirstZero u h) (hv : ExactPeriod v d) :
    step^[h * d] (u + v) = v := by
  rw [iter_add, zero_later hu.1 (Nat.le_mul_of_pos_right h hv.1), zero_add]
  exact hv.returns.const_mul h

/-- Bijection on labelled starts, with no choices of representatives of cycles. -/
noncomputable def pairEquiv (m len h d : ℕ) :
    ({u : Word m len // FirstZero u h} × {v : Word m len // ExactPeriod v d}) ≃
      {x : Word m len // HasPair x h d} := by
  let join : ({u : Word m len // FirstZero u h} × {v : Word m len // ExactPeriod v d}) →
      {x : Word m len // HasPair x h d} := fun p =>
    ⟨p.1.val + p.2.val, (pair_iff p.1.property.1
      (mk_mem_periodicPts p.2.property.1 p.2.property.returns) d).mpr
        ⟨p.1.property, p.2.property⟩⟩
  refine Equiv.ofBijective join ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨w, hw⟩, ⟨z, hz⟩⟩ he
    have eq : u + v = w + z := congrArg Subtype.val he
    have vz : v = z := (recover hu hv).symm.trans
      ((congrArg (step^[h * d]) eq).trans (recover hw hz))
    subst z
    exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
  · rintro ⟨x, hx⟩
    let v := step^[h * d] x
    have hv : v ∈ periodicPts step := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right h hx.1)
      unfold v
      rw [ht, Nat.add_comm, iterate_add_apply]
      exact mk_mem_periodicPts hx.1 (hx.2.1.apply_iterate t)
    have eq : step^[h] v = step^[h] x := by
      unfold v
      rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply]
      exact hx.2.1.const_mul h
    have hu : step^[h] (x - v) = 0 := by
      apply add_right_cancel (b := step^[h] v)
      rw [← iter_add, sub_add_cancel, eq, zero_add]
    obtain ⟨h1,h2⟩ := (pair_iff hu hv d).mp (by rwa [sub_add_cancel])
    exact ⟨(⟨x - v, h1⟩, ⟨v, h2⟩), Subtype.ext (sub_add_cancel x v)⟩

theorem joint (m len h d : ℕ) :
    jointCount m len h d = Nat.card {u : Word m len // FirstZero u h} *
      Nat.card {v : Word m len // ExactPeriod v d} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (pairEquiv m len h d).symm

theorem diff_card {α : Type} [Finite α] (p q : α → Prop) (hq : ∀ {x}, q x → p x) :
    Nat.card {x // p x ∧ ¬ q x} = Nat.card {x // p x} - Nat.card {x // q x} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun x => ¬ q x)),
      ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype hq)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

noncomputable def kernelCount (m len h : ℕ) := Nat.card {x : Word m len // step^[h] x = 0}
noncomputable def fixedCount (m len d : ℕ) := Nat.card {x : Word m len // IsPeriodicPt step d x}
noncomputable def exactCount (m len d : ℕ) := Nat.card {x : Word m len // ExactPeriod x d}

theorem count_diff_all (m len h d : ℕ) [NeZero len] [NeZero m] :
    jointCount m len h d = (kernelCount m len h - (if h = 0 then 0 else kernelCount m len (h - 1))) * exactCount m len d := by
  rw [joint]
  congr 1
  cases h with
  | zero =>
    simp only [kernelCount, ite_true, Nat.sub_zero]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [FirstZero])
  | succ h =>
    simp only [kernelCount, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    rw [← diff_card _ _ (fun hx => zero_later hx (Nat.le_succ h))]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    exact ⟨fun p => ⟨p.1, p.2 h (Nat.lt_succ_self h)⟩,
      fun p => ⟨p.1, fun _ ht hz => p.2 (zero_later hz (Nat.le_of_lt_succ ht))⟩⟩

/-- Return to the explicit family of lengths three times a power of two. -/
abbrev State (a s : ℕ) := Word (2 ^ a) (3 * 2 ^ s)
variable {a s : ℕ}

noncomputable def count (a s h d : ℕ) := jointCount (2 ^ a) (3 * 2 ^ s) h d
noncomputable def K (a s h : ℕ) := Nat.card {x : State a s // step^[h] x = 0}
noncomputable def F (a s d : ℕ) := Nat.card {x : State a s // IsPeriodicPt step d x}
noncomputable def C (a s d : ℕ) := Nat.card {x : State a s // ExactPeriod x d}

theorem count_diff (a s h d : ℕ) :
    count a s h d = (K a s h - (if h = 0 then 0 else K a s (h - 1))) * C a s d :=
  count_diff_all (2 ^ a) (3 * 2 ^ s) h d

theorem binary_iter {x : State a s} (hx : x + x = 0) (r : ℕ) (i : ZMod (3 * 2 ^ s)) :
    step^[2^r] x i = x i + x (i + ↑(2^r : ℕ)) := by
  induction r generalizing x i with
  | zero => simp [step]
  | succ r ih =>
    have h2 : step^[2^r] x + step^[2^r] x = 0 := by
      rw [← iter_add, hx]
      exact zero_later (h := 0) rfl (Nat.zero_le _)
    rw [pow_succ, Nat.mul_two, iterate_add_apply, ih h2, ih hx, ih hx,
        Nat.cast_add, ← add_assoc i, ← add_assoc, add_assoc (x i)]
    have eq : x (i + ↑(2^r : ℕ)) + x (i + ↑(2^r : ℕ)) = 0 := congrFun hx _
    rw [eq, add_zero]

theorem binary_period {x : State a s} (hx : x + x = 0) (hp : x ∈ periodicPts step) :
    IsPeriodicPt step (3 * 2^s) x := by
  have hx4 : step^[2^(s+2)] x = step^[2^s] x := by
    funext i
    rw [binary_iter hx, binary_iter hx]
    have eq : 2^(s+2) = 2^s + 3 * 2^s := by rw [pow_add, Nat.mul_comm 3]; omega
    rw [eq, Nat.cast_add, ZMod.natCast_self, add_zero]
  obtain ⟨d, hd, h⟩ := mem_periodicPts.mp hp
  apply cancel_later (n := 2^s) (mk_mem_periodicPts hd (h.apply_iterate _))
    (mk_mem_periodicPts hd h)
  have e : 2^s + 3 * 2^s = 2^(s+2) := by rw [pow_add, Nat.mul_comm 3]; omega
  rw [← iterate_add_apply, e, hx4]

theorem period_bound_aux (k : ℕ) {x : State a s} (hx : (2^k : ℕ) • x = 0)
    (hp : x ∈ periodicPts step) : IsPeriodicPt step (3 * 2^(s+k)) x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_smul] at hx
    subst x
    exact (show IsFixedPt (@step (2 ^ a) (3 * 2 ^ s)) 0 from (fixed_iff_zero _).2 rfl).isPeriodicPt _
  | succ k ih =>
    obtain ⟨d, hd, h⟩ := mem_periodicPts.mp hp
    rw [pow_succ, mul_smul, two_smul] at hx
    have hxx : IsPeriodicPt step d (x+x) := by
      change step^[d] (x+x) = x+x
      rw [iter_add, h.isFixedPt.eq]
    let m := 3 * 2^(s+k)
    have e : step^[m] (x+x) = x+x := ih hx (mk_mem_periodicPts hd hxx)
    rw [iter_add] at e
    let y := step^[m] x - x
    have yx : y + x = step^[m] x := sub_add_cancel _ _
    have hy : y+y = 0 := by
      unfold y
      rw [← add_sub_add_comm, e, sub_self]
    have hyp : IsPeriodicPt step d y := by
      change step^[d] y = y
      apply add_right_cancel (b := x)
      calc
        _ = step^[d] (y+x) := by rw [iter_add, h.isFixedPt.eq]
        _ = y+x := by rw [yx]; exact h.apply_iterate _
    have per : step^[m] y = y := by
      apply (binary_period hy (mk_mem_periodicPts hd hyp)).trans_dvd
      exact ⟨2^k, by unfold m; rw [pow_add, mul_assoc]⟩
    change step^[3 * 2^(s+k.succ)] x = x
    rw [Nat.add_succ, pow_succ, ← Nat.mul_assoc, Nat.mul_two, iterate_add_apply]
    change step^[m] (step^[m] x) = x
    rw [← yx, iter_add, per, ← yx, ← add_assoc, hy, zero_add]

theorem period_bound {x : State a s} (hp : x ∈ periodicPts step) :
    IsPeriodicPt step (3 * 2^(s+a)) x := by
  apply period_bound_aux a _ hp
  funext i
  simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem pow_two_only_zero {x : State a s} {r : ℕ} (hp : IsPeriodicPt step (2^r) x) :
    x = 0 := by
  suffices ∀ (k : ℕ) (u : State a s), (2^k : ℕ) • u = 0 →
      IsPeriodicPt step (2^r) u → u = 0 by
    apply this a x _ hp
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  intro k
  induction k with
  | zero => intro u hu _; simpa using hu
  | succ k ih =>
    intro u hu h
    rw [pow_succ, mul_smul, two_smul] at hu
    have u2 := ih (u+u) hu (by
      change step^[2^r] (u+u) = u+u
      rw [iter_add, h.isFixedPt.eq])
    funext i
    have e := binary_iter u2 r (i - ↑(2^r : ℕ))
    rw [h.isFixedPt.eq, sub_add_cancel] at e
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))

theorem noncubic_zero {d : ℕ} (hd : 0 < d) (nd : ¬ 3 ∣ d)
    {x : State a s} (hp : IsPeriodicPt step d x) : x = 0 := by
  have h := (period_bound (mk_mem_periodicPts hd hp)).minimalPeriod_dvd
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr nd).of_dvd_right hp.minimalPeriod_dvd
  exact pow_two_only_zero (isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (cop.symm.dvd_of_dvd_mul_left h))

theorem F_noncubic (a s : ℕ) {d : ℕ} (hd : 0 < d) (nd : ¬ 3 ∣ d) :
    F a s d = 1 := by
  rw [F, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext ((noncubic_zero hd nd x.property).trans
    (noncubic_zero hd nd y.property).symm)⟩, ⟨⟨0, (show IsFixedPt (@step (2 ^ a) (3 * 2 ^ s)) 0 from
      (fixed_iff_zero _).2 rfl).isPeriodicPt d⟩⟩⟩

theorem period_shape {x : State a s} {d : ℕ} (hd : ExactPeriod x d) :
    d = 1 ∨ ∃ r ≤ s+a, d = 3 * 2^r := by
  by_cases h : 3 ∣ d
  · have div := (period_bound (mk_mem_periodicPts hd.1 hd.returns)).minimalPeriod_dvd
    rw [hd.2] at div
    obtain ⟨u, hu⟩ := h
    rw [hu] at div
    obtain ⟨r, hr, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) div)
    exact Or.inr ⟨r, hr, hu⟩
  · have z := noncubic_zero hd.1 h hd.returns
    exact Or.inl (hd.2.symm.trans (minimalPeriod_eq_one_iff_isFixedPt.mpr
      ((fixed_iff_zero _).mpr z)))

theorem C_other (a s d : ℕ) (hne : d ≠ 1) (h : ∀ r : ℕ, d ≠ 3 * 2^r) :
    C a s d = 0 := by
  rw [C, Nat.card_eq_zero]
  exact Or.inl ⟨fun x => (period_shape x.property).elim hne fun ⟨r, _, hr⟩ => h r hr⟩

theorem C_one (a s : ℕ) : C a s 1 = 1 := by
  refine Eq.trans (b := F a s 1) ?_ (F_noncubic a s (by decide) (by decide))
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  exact ⟨fun h => h.returns, fun h => ⟨by decide, minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt step x from h)⟩⟩

theorem C_three (a s : ℕ) : C a s 3 = F a s 3 - 1 := by
  rw [← F_noncubic a s (by decide : 0 < 1) (by decide : ¬ 3 ∣ 1)]
  unfold C F
  rw [← diff_card _ _ (fun hp => hp.trans_dvd (one_dvd _))]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  simp only [ExactPeriod, isPeriodicPt_iff_minimalPeriod_dvd, Nat.dvd_prime Nat.prime_three,
    Nat.dvd_one]
  omega

theorem C_double (a s r : ℕ) :
    C a s (3 * 2^(r+1)) = F a s (3 * 2^(r+1)) - F a s (3 * 2^r) := by
  have div : 3 * 2^r ∣ 3 * 2^(r+1) := ⟨2, by rw [pow_succ, Nat.mul_assoc]⟩
  unfold C F
  rw [← diff_card _ _ (fun hp => hp.trans_dvd div)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  constructor
  · intro he
    refine ⟨he.returns, fun h => ?_⟩
    have le := h.minimalPeriod_le (by exact Nat.mul_pos (by decide) (Nat.two_pow_pos r))
    rw [he.2, pow_succ] at le
    have := Nat.two_pow_pos r
    omega
  · rintro ⟨hp, hn⟩
    have pos := hp.minimalPeriod_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    refine ⟨Nat.mul_pos (by decide) (Nat.two_pow_pos _), ?_⟩
    rcases period_shape (x := x) ⟨pos, rfl⟩ with he | ⟨j, _, he⟩
    · exact False.elim (hn (isPeriodicPt_iff_minimalPeriod_dvd.mpr (he ▸ one_dvd _)))
    have upper := hp.minimalPeriod_le (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    apply le_antisymm upper
    rw [he]
    have hj : r < j := by
      apply Nat.lt_of_not_ge
      intro hj
      apply hn
      rw [isPeriodicPt_iff_minimalPeriod_dvd, he]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 hj)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)

theorem F_odd_multiplier (a s r u : ℕ) (hu : Odd u) :
    F a s (3 * 2^r * u) = F a s (3 * 2^r) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun hp => ?_,
    fun h => h.trans_dvd (dvd_mul_right _ _)⟩)
  have pos := hp.minimalPeriod_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.two_pow_pos r)) hu.pos)
  rcases period_shape (x := x) ⟨pos, rfl⟩ with he | ⟨j, _, he⟩
  · rw [isPeriodicPt_iff_minimalPeriod_dvd, he]
    exact one_dvd _
  have dv := hp.minimalPeriod_dvd
  rw [he, Nat.mul_assoc] at dv
  have co : Nat.Coprime (2^j) u := (Nat.coprime_two_left.mpr hu).pow_left _
  rw [isPeriodicPt_iff_minimalPeriod_dvd, he]
  exact Nat.mul_dvd_mul_left _ (co.dvd_of_dvd_mul_right
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) dv))

/-! Length three. These calculations work for every exponent of the modulus. -/

abbrev Letters (a : ℕ) := ZMod (2 ^ a)
abbrev Index3 := ZMod (3 * 2 ^ 0)
def killed (a h : ℕ) (z : Letters a) := (↑(2^h : ℕ) : Letters a) * z = 0

theorem killed_card (a h : ℕ) : Nat.card {z : Letters a // killed a h z} = 2^min a h := by
  let m := min a h
  let k := 2^(a-m)
  have kp : 0 < k := Nat.two_pow_pos _
  have km : k * 2^m = 2^a := Nat.pow_sub_mul_pow 2 (min_le_left a h)
  have iff' (z : Letters a) : killed a h z ↔ k ∣ z.val := by
    have hn : killed a h z ↔ 2^a ∣ 2^h * z.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
      rfl
    rw [hn]
    by_cases lt : a ≤ h
    · have km1 : k = 1 := by simp [k, m, min_eq_left lt]
      rw [km1]
      exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow 2 lt) _) (one_dvd _)
    · have km2 : 2^a = 2^h * k := by
        rw [← km, Nat.mul_comm]
        simp only [m, min_eq_right (le_of_not_ge lt)]
      conv => lhs; lhs; rw [km2]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos h), Nat.mul_dvd_mul_left _⟩
  let t (i : Fin (2^m)) : Letters a := ↑(k * i.val)
  have tv (i : Fin (2^m)) : (t i).val = k * i.val :=
    ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_left i.isLt kp).trans_eq km)
  let f : Fin (2^m) → {z : Letters a // killed a h z} := fun i =>
    ⟨t i, (iff' _).mpr (by rw [tv]; exact dvd_mul_right _ _)⟩
  have bij : Bijective f := by
    constructor
    · intro i j he
      have hv : (t i).val = (t j).val := congrArg (fun z => ZMod.val (Subtype.val z)) he
      rw [tv, tv] at hv
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left kp hv)
    · rintro ⟨z, hz⟩
      obtain ⟨j, hj⟩ := (iff' z).mp hz
      have hlt : k*j < k*2^m := by rw [km, ← hj]; exact z.val_lt
      refine ⟨⟨j, Nat.lt_of_mul_lt_mul_left hlt⟩, Subtype.ext (ZMod.val_injective _ ?_)⟩
      exact (tv _).trans hj.symm
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans (Nat.card_fin _)

theorem constant_iter (z : Letters a) (h : ℕ) :
    step^[h] (fun _ : Index3 => z) = fun _ => (↑(2^h : ℕ) : Letters a) * z := by
  induction h with
  | zero => simp; rfl
  | succ h ih =>
    rw [iterate_succ_apply', ih]
    funext i
    rw [pow_succ, Nat.mul_two, Nat.cast_add, add_mul]
    rfl

theorem triple_kernel_const (h : ℕ) (x : State a 0) (hx : step^[h] x = 0) :
    ∀ i, x i = x 0 := by
  induction h generalizing x with
  | zero =>
    change x = 0 at hx
    simp [hx]
  | succ h ih =>
    rw [iterate_succ_apply] at hx
    have e := ih (step x) hx
    have e1 : x 1 + x 2 = x 0 + x 1 := e 1
    have e2 : x 2 + x 0 = x 0 + x 1 := e 2
    have h2 : x 2 = x 0 := add_left_cancel (e1.trans (add_comm _ _))
    have h1 : x 1 = x 0 := by
      rw [h2] at e2
      exact (add_left_cancel e2).symm
    intro i
    rcases (show ∀ t : Index3, t = 0 ∨ t = 1 ∨ t = 2 by decide) i with h|h|h <;>
      rw [h] <;> first | exact h1 | exact h2

theorem K_three (a h : ℕ) : K a 0 h = 2^min a h := by
  rw [← killed_card a h]
  let f : {z : Letters a // killed a h z} → {x : State a 0 // step^[h] x = 0} :=
    fun z => ⟨fun _ => z.val, by rw [constant_iter]; funext i; exact z.property⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · exact fun _ _ he => Subtype.ext (congrFun (congrArg Subtype.val he) 0)
  · rintro ⟨x, hx⟩
    have eq : x = fun _ => x 0 := funext (triple_kernel_const h x hx)
    have hz : killed a h (x 0) := by
      rw [eq, constant_iter] at hx
      exact congrFun hx 0
    exact ⟨⟨x 0,hz⟩, Subtype.ext eq.symm⟩

def triSum (x : State a 0) (i : Index3) := x i + x (i+1) + x (i+1+1)

theorem three_shift (i : Index3) : i+1+1+1 = i := by revert i; decide

theorem sum_iter (x : State a 0) (i : Index3) (h : ℕ) :
    triSum (step^[h] x) i = (↑(2^h : ℕ) : Letters a) * triSum x i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [iterate_succ_apply', pow_succ, Nat.mul_two, Nat.cast_add, add_mul, ← ih]
    unfold triSum step
    rw [three_shift]
    exact (show ∀ u v w : Letters a, (u+v)+(v+w)+(w+u) = (u+v+w)+(u+v+w) from
      fun u v w => by ac_rfl) _ _ _

theorem triple_balanced {x : State a 0} {d : ℕ} (hd : 0 < d)
    (hp : IsPeriodicPt step d x) (i : Index3) : triSum x i = 0 := by
  have h := sum_iter x i (a*d)
  rw [(hp.const_mul a).isFixedPt.eq] at h
  have hz := (ZMod.natCast_eq_zero_iff (2^(a*d)) (2^a)).mpr
    (pow_dvd_pow 2 (Nat.le_mul_of_pos_right a hd))
  rw [hz, zero_mul] at h
  exact h

theorem triple_cube {x : State a 0} (hx : ∀ i, triSum x i = 0) : step^[3] x = -x := by
  have rel (h : ℕ) (i : Index3) : step^[h+1] x i = -step^[h] x (i+1+1) := by
    rw [iterate_succ_apply', ← add_eq_zero_iff_eq_neg]
    change triSum (step^[h] x) i = 0
    rw [sum_iter, hx, mul_zero]
  funext i
  rw [rel 2, rel 1, rel 0]
  simp only [iterate_zero_apply, neg_neg, three_shift, Pi.neg_apply]

def triple (u v : Letters a) : State a 0 := fun i =>
  if i = 0 then u else if i = 1 then v else -(u+v)

theorem triple_sum (u v : Letters a) (i : Index3) : triSum (triple u v) i = 0 := by
  have e : u + v + -(u+v) = 0 := add_neg_cancel _
  rcases (show ∀ t : Index3, t = 0 ∨ t = 1 ∨ t = 2 by decide) i with h|h|h
  · rw [h]; exact e
  · rw [h]
    change v + -(u+v) + u = 0
    exact (show v + -(u+v) + u = u + v + -(u+v) by ac_rfl).trans e
  · rw [h]
    change -(u+v) + u + v = 0
    rw [add_assoc, neg_add_cancel]

theorem triple_repr {x : State a 0} (hx : ∀ i, triSum x i = 0) :
    triple (x 0) (x 1) = x := by
  funext i
  rcases (show ∀ t : Index3, t = 0 ∨ t = 1 ∨ t = 2 by decide) i with h|h|h
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]
    have ht : x 0 + x 1 + x 2 = 0 := hx 0
    exact (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact ht : x 2 + (x 0 + x 1) = 0)).symm

theorem triple_return_three (a : ℕ) : F a 0 3 = 2^(2*min a 1) := by
  let U := {z : Letters a // killed a 1 z}
  have size : Nat.card (U × U) = 2^(2*min a 1) := by
    rw [Nat.card_prod, show Nat.card U = _ from killed_card a 1, Nat.two_mul, pow_add]
  rw [← size]
  have hz (z : U) : z.val + z.val = 0 := by
    have hz' : (2 : Letters a) * z.val = 0 := by simpa [killed] using z.property
    rwa [two_mul] at hz'
  let f : (U × U) → {x : State a 0 // IsPeriodicPt step 3 x} := fun p =>
    ⟨triple p.1.val p.2.val, by
      change step^[3] _ = _
      rw [triple_cube (triple_sum _ _)]
      apply neg_eq_of_add_eq_zero_left
      funext i
      rcases (show ∀ t : Index3, t = 0 ∨ t = 1 ∨ t = 2 by decide) i with h | h | h
      · rw [h]; exact hz p.1
      · rw [h]; exact hz p.2
      · rw [h]
        change -(p.1.val+p.2.val) + -(p.1.val+p.2.val) = 0
        rw [← neg_add, add_add_add_comm, hz, hz, zero_add, neg_zero]⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro p q he
    have eq : triple p.1.val p.2.val = triple q.1.val q.2.val := congrArg Subtype.val he
    exact Prod.ext (Subtype.ext (congrFun eq 0)) (Subtype.ext (congrFun eq 1))
  · rintro ⟨x,hx⟩
    have hx' := triple_balanced (by decide : 0 < 3) hx
    have hn : -x = x := (triple_cube hx').symm.trans hx
    have kill (i : Index3) : killed a 1 (x i) := by
      have eq : -x i = x i := congrFun hn i
      simp only [killed, pow_one, Nat.cast_ofNat, two_mul]
      exact (show x i + x i = 0 by
        calc
          _ = x i + -x i := congrArg (x i + ·) eq.symm
          _ = 0 := add_neg_cancel _)
    exact ⟨(⟨x 0,kill 0⟩,⟨x 1,kill 1⟩), Subtype.ext (triple_repr hx')⟩

theorem triple_six_iff (x : State a 0) :
    IsPeriodicPt step 6 x ↔ ∀ i, triSum x i = 0 := by
  refine ⟨triple_balanced (by decide : 0 < 6), fun h => ?_⟩
  have h0 : step^[3] (x + -x) = 0 := by
    rw [add_neg_cancel]
    exact zero_later (h := 0) rfl (Nat.zero_le _)
  rw [iter_add, triple_cube h] at h0
  change step^[3+3] x = x
  rw [iterate_add_apply, triple_cube h]
  exact (neg_add_eq_zero.mp h0).symm

theorem triple_return_six (a : ℕ) : F a 0 6 = 2^(2*a) := by
  have size : Nat.card (Letters a × Letters a) = 2^(2*a) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, Nat.two_mul, pow_add]
  rw [← size]
  let f : Letters a × Letters a → {x : State a 0 // IsPeriodicPt step 6 x} := fun p =>
    ⟨triple p.1 p.2, (triple_six_iff _).mpr (triple_sum _ _)⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro p q he
    have eq : triple p.1 p.2 = triple q.1 q.2 := congrArg Subtype.val he
    exact Prod.ext (congrFun eq 0) (congrFun eq 1)
  · rintro ⟨x,hx⟩
    exact ⟨(x 0, x 1), Subtype.ext (triple_repr (triple_balanced (by decide : 0 < 6) hx))⟩

theorem F_three_even (a r : ℕ) : F a 0 (3 * 2^(r+1)) = 2^(2*a) := by
  rw [← triple_return_six]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun h => ?_, fun h => ?_⟩)
  · have hp := triple_balanced (Nat.mul_pos (by decide) (Nat.two_pow_pos _)) h
    exact (triple_six_iff _).mpr hp
  · exact h.trans_dvd ⟨2^r, by rw [pow_succ', ← Nat.mul_assoc]⟩

theorem period_six_boundary (a : ℕ) :
    C a 0 6 = 2^(2*a) - 2^(2*min a 1) := by
  exact (C_double a 0 0).trans (congrArg₂ Nat.sub (triple_return_six a) (triple_return_three a))

/-! A direct two-coordinate presentation of every odd return in length 3·2^s. -/

def advance (p : Letters a × Letters a) : Letters a × Letters a :=
  (p.2, -(3 * (p.1 + p.2)))

def seed (x : State a s) : Letters a × Letters a := (x 0, x 1)

theorem return_three_iff (x : State a s) :
    IsPeriodicPt step 3 x ↔ ∀ i, x (i+1+1) = -(3 * (x i + x (i+1))) := by
  have at_i (i : ZMod (3 * 2^s)) :
      step^[3] x i = x i ↔
        x (i+1+1+1) = -(3 * (x (i+1) + x (i+1+1))) := by
    rw [← sub_eq_zero, eq_neg_iff_add_eq_zero]
    have expansion : step^[3] x i - x i =
        x (i+1+1+1) + 3 * (x (i+1) + x (i+1+1)) := by
      change step (step (step x)) i - _ = _
      simp only [step]
      ring
    rw [expansion]
  constructor
  · intro hp i
    have e := (at_i (i-1)).mp (congrFun hp (i-1))
    rwa [sub_add_cancel] at e
  · intro h
    exact funext fun i => (at_i i).mpr (h (i+1))

theorem advance_seed {x : State a s} (hx : IsPeriodicPt step 3 x) (j : ℕ) :
    advance^[j] (seed x) = (x j, x (↑j+1)) := by
  induction j with
  | zero => simp [seed]
  | succ j ih =>
    rw [iterate_succ_apply', ih, Nat.cast_succ, (return_three_iff x).mp hx (↑j)]
    rfl

def readSeed (s : ℕ) (p : Letters a × Letters a) : State a s :=
  fun i => (advance^[i.val] p).1

theorem readSeed_nat {p : Letters a × Letters a} (hp : IsPeriodicPt advance (3*2^s) p)
    (j : ℕ) : readSeed s p j = (advance^[j] p).1 := by
  unfold readSeed
  rw [ZMod.val_natCast, hp.iterate_mod_apply]

theorem readSeed_return {p : Letters a × Letters a}
    (hp : IsPeriodicPt advance (3*2^s) p) : IsPeriodicPt step 3 (readSeed s p) := by
  rw [return_three_iff]
  intro i
  have nat (j : ℕ) : readSeed s p (↑j+1+1) =
      -(3 * (readSeed s p j + readSeed s p (↑j+1))) := by
    rw [← Nat.cast_succ, ← Nat.cast_succ, readSeed_nat hp, readSeed_nat hp, readSeed_nat hp,
        iterate_succ_apply', iterate_succ_apply']
    rfl
  simpa only [ZMod.natCast_zmod_val] using nat i.val

noncomputable def threeEquiv (a s : ℕ) :
    {x : State a s // IsPeriodicPt step 3 x} ≃
      {p : Letters a × Letters a // IsPeriodicPt advance (3*2^s) p} where
  toFun x := ⟨seed x.val, by
    change advance^[3*2^s] (seed x.val) = seed x.val
    rw [advance_seed x.property, ZMod.natCast_self, zero_add]; rfl⟩
  invFun p := ⟨readSeed s p.val, readSeed_return p.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (advance^[i.val] (seed x.val)).1 = x.val i
    rw [advance_seed x.property, ZMod.natCast_zmod_val]
  right_inv p := by
    apply Subtype.ext
    have hz := readSeed_nat p.property 0
    have ho := readSeed_nat p.property 1
    rw [Nat.cast_zero] at hz
    rw [Nat.cast_one] at ho
    exact Prod.ext hz ho

theorem six_advance (p : Letters a × Letters a) :
    advance^[6] p = (-27 * p.1, -27 * p.2) := by
  apply Prod.ext <;> simp only [show 6 = Nat.succ 5 from rfl,
    iterate_succ_apply', iterate_zero_apply, advance] <;> ring

theorem six_blocks (p : Letters a × Letters a) (k : ℕ) :
    advance^[6*k] p = ((-27)^k * p.1, (-27)^k * p.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, six_advance, pow_succ']
    simp only [mul_assoc]

theorem odd_unit (z : Letters a) : IsUnit (1 + 2*z) := by
  have co : Nat.Coprime 2 (2*z.val+1) := Nat.coprime_two_left.mpr ⟨z.val, rfl⟩
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (co.symm.pow_right a)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    ZMod.natCast_zmod_val, add_comm] using hu

theorem scalar_lift (a r : ℕ) : ∃ u : Letters a, IsUnit u ∧
    (-27 : Letters a)^(2^r) - 1 = u * 2^(r+2) := by
  induction r with
  | zero =>
    refine ⟨-7, ?_, ?_⟩
    · have h := odd_unit (-4 : Letters a)
      rw [show (1 : Letters a) + 2 * -4 = -7 by ring] at h
      exact h
    · ring
  | succ r ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨u * (1 + 2*(u*2^r)), hu.mul (odd_unit _), ?_⟩
    rw [pow_succ 2 r, pow_mul, sub_eq_iff_eq_add.mp he]
    ring

theorem scalar_fixed (r : ℕ) (z : Letters a) :
    (-27)^(2^r)*z = z ↔ killed a (r+2) z := by
  obtain ⟨u, hu, he⟩ := scalar_lift a r
  rw [← sub_eq_zero, ← sub_one_mul, he, mul_assoc, hu.mul_right_eq_zero]
  simp only [killed, Nat.cast_pow, Nat.cast_ofNat]

theorem advance_return (s : ℕ) (p : Letters a × Letters a) :
    IsPeriodicPt advance (3*2^(s+1)) p ↔ killed a (s+2) p.1 ∧ killed a (s+2) p.2 := by
  change advance^[3*2^(s+1)] p = p ↔ _
  rw [pow_succ', ← Nat.mul_assoc, show 3*2 = 6 by rfl, six_blocks,
    Prod.ext_iff, scalar_fixed, scalar_fixed]

theorem F_three (a s : ℕ) : F a s 3 = 2^(2*min a (s+1)) := by
  cases s with
  | zero => exact triple_return_three a
  | succ s =>
    let U := {z : Letters a // killed a (s+2) z}
    let e : {p : Letters a × Letters a // IsPeriodicPt advance (3*2^(s+1)) p} ≃ U × U :=
      { toFun := fun p =>
          ⟨⟨p.val.1, ((advance_return s p.val).mp p.property).1⟩,
           ⟨p.val.2, ((advance_return s p.val).mp p.property).2⟩⟩
        invFun := fun p =>
          ⟨(p.1.val, p.2.val), (advance_return s _).mpr ⟨p.1.property, p.2.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (Nat.card_congr ((threeEquiv a (s+1)).trans e)).trans ?_
    rw [Nat.card_prod, show Nat.card U = _ from killed_card a (s+2), Nat.two_mul, pow_add]

theorem F_cubic_odd (a s t : ℕ) (ht : Odd t) :
    F a s (3*t) = 2^(2*min a (s+1)) := by
  exact (F_odd_multiplier a s 0 t ht).trans (F_three a s)

theorem column_three (a s h : ℕ) :
    count a s h 3 =
      (K a s h - (if h = 0 then 0 else K a s (h-1))) * (2^(2*min a (s+1))-1) := by
  rw [count_diff, C_three, F_three]

/-- Capped positive exponents, in decreasing order. u counts the increments
above a diagonal block, and c = a represents an infinite contact at cap a.
At p = 2 the first recursive step encodes the separate rank-two base case. -/
def smithLayers (p a c : ℕ) : ℕ → ℕ → List ℕ
  | 0, u => [min a (u+c)]
  | k+1, u => smithLayers p a c k (u+2) ++
                List.replicate ((p-1)*p^k) (min a (u+1))

theorem smith_layers_closed (p a c k u : ℕ) :
    smithLayers p a c k u =
      min a (u+2*k+c) :: (List.range k).flatMap (fun i =>
        List.replicate ((p-1)*p^i) (min a (u+2*k+1-2*(i+1)))) := by
  induction k generalizing u with
  | zero => simp [smithLayers]
  | succ k ih =>
    rw [smithLayers, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have h : u + 2 * (k+1) = u + 2 + 2 * k := by omega
    have last : u + 2 + 2 * k + 1 - 2 * (k+1) = u+1 := by omega
    rw [h, last]
    rfl

theorem smith_layers_length {p : ℕ} (hp : 1 ≤ p) (a c k u : ℕ) :
    (smithLayers p a c k u).length = p^k := by
  induction k generalizing u with
  | zero => simp [smithLayers]
  | succ k ih =>
    rw [smithLayers, List.length_append, List.length_replicate, ih, pow_succ]
    have e : p = (p-1) + 1 := by omega
    calc
      _ = p^k * ((p-1) + 1) := by ring
      _ = p^k * p := by rw [← e]

/-- The exact rank-one obstruction for n = 3 and d = 6, before reduction. -/
def tripleMap (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.1+v.2.1, v.2.1+v.2.2, v.2.2+v.1)

theorem triple_six_return (x y z : ℤ) :
    tripleMap^[6] (x,y,z) - (x,y,z) =
      (21*(x+y+z), 21*(x+y+z), 21*(x+y+z)) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, tripleMap,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  exact ⟨by ring, by ring, by ring⟩

/-- The four signed first digits after division by two.
The two directions are distinct and nonzero in the residue field. -/
def signedDigit {L : Type*} [Field L] (a u v : L) (i : Bool × Bool) : L :=
  a + ((if i.1 then u else 0) + (if i.2 then v else 0))

theorem signed_digit_injective {L : Type*} [Field L] [CharP L 2] (a u v : L)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Function.Injective (signedDigit a u v) := by
  have hs : u+v ≠ 0 := by
    intro he
    have hz : v+v = 0 := by
      rw [← two_mul, show (2 : L) = 0 by simpa using CharP.cast_eq_zero L 2, zero_mul]
    exact huv (add_right_cancel (he.trans hz.symm))
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [signedDigit, hu, hv, huv, hs, Ne.symm huv] at h ⊢

/-- Exactly one field digit cancels any prescribed residue. -/
theorem cancel_digit {L : Type*} [Field L] (a : L) :
    ∃! d : L, a+d=0 := by
  refine ⟨-a, add_neg_cancel a, ?_⟩
  intro d hd
  exact add_left_cancel (hd.trans (add_neg_cancel a).symm)

/-- Count the choices avoiding all cancellations. -/
theorem avoiding_digits {L I : Type*} [Field L] [Fintype L] [Fintype I]
    (f : I → L) (hf : Function.Injective f) :
    Nat.card {d : L // ¬ ∃ i, f i + d = 0} = Fintype.card L - Fintype.card I := by
  classical
  let e : I ≃ {d : L // ∃ i, f i+d=0} := Equiv.ofBijective
    (fun i => ⟨-f i,i,add_neg_cancel _⟩)
    (by
      constructor
      · intro i j h
        exact hf (neg_injective (congrArg Subtype.val h))
      · rintro ⟨d,i,hi⟩
        exact ⟨i, Subtype.ext (show -f i = d from
          add_left_cancel ((add_neg_cancel (f i)).trans hi.symm))⟩)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun d => ∃ i, f i+d=0),
      Fintype.card_congr e.symm]

theorem smith_layers_precision (p h u k c d : ℕ) (hc : min h c = min h d) :
    smithLayers p (u+2*k+h) c k u = smithLayers p (u+2*k+h) d k u := by
  rw [smith_layers_closed, smith_layers_closed, Nat.add_min_add_left,
    Nat.add_min_add_left, hc]

theorem dyadic_no_empty {L : Type*} [Field L] [CharP L 2] [Fintype L]
    (hL : Fintype.card L = 4) (a u v : L)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (d : L) :
    ∃! i, signedDigit a u v i + d = 0 := by
  have hi := signed_digit_injective a u v hu hv huv
  have hb : Function.Bijective (signedDigit a u v) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨hi, by simp [Fintype.card_prod, hL]⟩
  obtain ⟨i, h⟩ := hb.2 (-d)
  have hz : signedDigit a u v i + d = 0 := by rw [h, neg_add_cancel]
  exact ⟨i,hz,fun j hj => hi (add_right_cancel (hj.trans hz.symm))⟩

/-- Inversion of the four counts at a fixed depth threshold. -/
theorem recover_four (x y z w : ℕ) :
    (x, (x+y)-x, (x+z)-x, (x+y+z+w+x)-((x+y)+(x+z))) = (x,y,z,w) := by
  rw [show x+y-x = y by omega, show x+z-x = z by omega,
    show (x+y+z+w+x)-((x+y)+(x+z)) = w by omega]

/-- Compute modulo 8 in the basis 1, X, X² with X³ = 1+3X+2X².
The triples retain integer coordinates until the divisibility test. -/
def timesRoot (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.2.2, v.1 + 3*v.2.2, v.2.1 + 2*v.2.2)

def signedValue (k : ℕ) (e : ℤ) (cs : List ℤ) : ℤ × ℤ × ℤ :=
  cs.foldr (fun c z =>
    let w := timesRoot^[k] z
    (c+e*w.1, e*w.2.1, e*w.2.2)) (0,0,0)

def contactAt8 (cs : List ℤ) (k l : ℕ) (e d : ℤ) : ℕ :=
  let x := signedValue k e cs
  let y := timesRoot^[l] (1,0,0)
  let test := fun m : ℤ => (x.1-d*y.1)%m = 0 ∧
    (x.2.1-d*y.2.1)%m = 0 ∧ (x.2.2-d*y.2.2)%m = 0
  if test 8 then 3 else if test 4 then 2 else if test 2 then 1 else 0

def signedChecks (cs : List ℤ) (k l : ℕ) : List ℕ :=
  [(1,1),(1,-1),(-1,1),(-1,-1)].map fun s => contactAt8 cs k l s.1 s.2

theorem seven_factorization (x : ℤ) :
    (x^3-2*x^2-3*x-1)*(x^3+3*x^2+2*x-1) =
      x^6+x^5+x^4+x^3+x^2+x+1-8*(x^4+2*x^3+x^2) := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem six_signed_examples :
    ([[1,1],[1,1,2,2],[-1,-1,2,2],[1,-1,2,2],[1,-1,2],[1,1,2]] : List (List ℤ)).map
        (fun cs => (signedChecks cs 1 3, signedChecks cs 6 2)) =
      [([1,1,1,1],[1,1,1,1]), ([1,1,1,2],[1,1,1,1]), ([1,1,2,1],[1,1,1,1]),
       ([1,2,1,1],[1,1,1,1]), ([2,1,1,1],[1,1,1,2]), ([1,1,2,1],[1,2,1,1])] := by
  decide

/-- The local first-layer ranks attain the common upper bound exactly
when every truncated contact has order one. -/
theorem contact_extremal (p w : ℕ) (hw : 0 < w) (es : List ℕ)
    (valid : ∀ e ∈ es, 1 ≤ e ∧ e ≤ p) :
    let ranks := (es.map fun e => (p-e)*w).sum
    ranks + (es.map fun e => (e-1)*w).sum = es.length*((p-1)*w) ∧
      (ranks = es.length*((p-1)*w) ↔ ∀ e ∈ es, e = 1) := by
  dsimp only
  have hd : (es.map fun e => (p-e)*w).sum + (es.map fun e => (e-1)*w).sum =
      es.length*((p-1)*w) := by
    induction es with
    | nil => simp
    | cons e es ih =>
      obtain ⟨lo,hi⟩ := valid e (by simp)
      have h := ih (fun x hx => valid x (by simp [hx]))
      have a : (p-e)*w+(e-1)*w = (p-1)*w := by
        rw [← Nat.add_mul, show p-e+(e-1)=p-1 by omega]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  refine ⟨hd, ?_⟩
  have hz : (es.map fun e => (e-1)*w).sum = 0 ↔ ∀ e ∈ es, e = 1 := by
    clear hd
    induction es with
    | nil => simp
    | cons e es ih =>
      obtain ⟨lo,hi⟩ := valid e (by simp)
      have h := ih (fun x hx => valid x (by simp [hx]))
      have he : (e-1)*w=0 ↔ e=1 := by
        rw [Nat.mul_eq_zero]
        omega
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff, he, h,
        List.forall_mem_cons]
  rw [← hz]
  omega

/-- A sum of strictly positive orbit sizes separates nested subsets. -/
theorem weight_strict {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (A B : Finset ι) (sub : A ⊆ B) (eq : ∑ i ∈ A, w i = ∑ i ∈ B, w i) : A = B := by
  apply Finset.Subset.antisymm sub
  intro x hx
  by_contra hn
  have le := Finset.sum_le_sum_of_subset (f := w) (Finset.insert_subset hx sub)
  rw [Finset.sum_insert hn, eq] at le
  have pos := hw x
  omega

/-- Exactly when the weights of the two visible sets always determine
the weight of their intersection, for arbitrary positive orbit sizes. -/
theorem intersection_observable {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) :
    let mass : Finset ι → ℕ := fun S => ∑ i ∈ S, w i
    (∀ A B C D, mass A = mass C → mass B = mass D →
      mass (A ∩ B) = mass (C ∩ D)) ↔ Function.Injective mass := by
  intro mass
  constructor
  · intro h A B he
    have eq : mass A = mass (A ∩ B) := by simpa using h A A A B rfl he
    have l := weight_strict w hw (A ∩ B) A Finset.inter_subset_left eq.symm
    have r := weight_strict w hw (A ∩ B) B Finset.inter_subset_right (eq.symm.trans he)
    exact l.symm.trans r
  · intro hi A B C D e f
    rw [hi e, hi f]

/-- The kernel relation in the time coordinate holds for any state map. -/
theorem cyclic_relation {V : Type*} {d : ℕ} (P : V → V) (u : ZMod d → V)
    (h : ∀ i, u (i+1) = P (u i)) (j : ℕ) : P^[j] (u 0) = u j := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply', ih, Nat.cast_succ, h]

noncomputable def cyclicEquiv {V : Type*} (d : ℕ) [NeZero d] (P : V → V) :
    {u : ZMod d → V // ∀ i, u (i+1) = P (u i)} ≃ {v : V // IsPeriodicPt P d v} where
  toFun u := ⟨u.val 0, by
    show P^[d] (u.val 0) = u.val 0
    rw [cyclic_relation P u.val u.property d, ZMod.natCast_self]⟩
  invFun v := ⟨fun i => P^[i.val] v.val, by
    intro i
    have hi : i + 1 = (↑(i.val + 1) : ZMod d) := by simp
    change P^[(i+1).val] v.val = P (P^[i.val] v.val)
    rw [hi, ZMod.val_natCast, v.property.iterate_mod_apply, iterate_succ_apply']⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    change P^[i.val] (u.val 0) = u.val i
    rw [cyclic_relation P u.val u.property, ZMod.natCast_zmod_val]
  right_inv v := by
    apply Subtype.ext
    change P^[(0 : ZMod d).val] v.val = v.val
    simp

/-- Some e encodes a finite exponent e. None encodes a zero diagonal entry. -/
def truncMass (a : ℕ) (es : List (Option ℕ)) : ℕ :=
  (es.map fun e => min a (e.getD a)).sum

def aboveLevel (a : ℕ) (es : List (Option ℕ)) : ℕ :=
  (es.map fun e => if a < e.getD (a+1) then 1 else 0).sum

theorem mass_succ (a : ℕ) (es : List (Option ℕ)) :
    truncMass (a+1) es = truncMass a es + aboveLevel a es := by
  induction es with
  | nil => simp [truncMass, aboveLevel]
  | cons e es ih =>
    unfold truncMass aboveLevel at *
    cases e <;> simp only [List.map_cons, List.sum_cons, Option.getD_some, Option.getD_none] <;>
      split_ifs <;> omega

theorem above_succ (a : ℕ) (es : List (Option ℕ)) :
    aboveLevel a es = aboveLevel (a+1) es + es.count (some (a+1)) := by
  induction es with
  | nil => simp [aboveLevel]
  | cons e es ih =>
    unfold aboveLevel at *
    cases e <;> simp [List.count_cons, beq_iff_eq] <;> (try split_ifs) <;> omega

theorem above_eventually (es : List (Option ℕ)) :
    ∃ k : ℕ, ∀ a ≥ k, aboveLevel a es = es.count none := by
  induction es with
  | nil => exact ⟨0, fun a _ => by simp [aboveLevel]⟩
  | cons e es ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨max k (e.getD 0), ?_⟩
    intro a ha
    have hh := h a (by omega)
    unfold aboveLevel at *
    cases e <;> simp [hh] at * <;> omega

theorem truncMass_perm {xs ys : List (Option ℕ)}
    (h : ∀ a, truncMass a xs = truncMass a ys) :
    (xs.filter (· != some 0)).Perm (ys.filter (· != some 0)) := by
  have eq (a : ℕ) : aboveLevel a xs = aboveLevel a ys := by
    have g := h (a+1)
    rw [mass_succ, mass_succ, h a] at g
    exact Nat.add_left_cancel g
  apply List.perm_iff_count.mpr
  intro e
  cases e with
  | none =>
    rw [List.count_filter (by decide), List.count_filter (by decide)]
    obtain ⟨j,hj⟩ := above_eventually xs
    obtain ⟨k,hk⟩ := above_eventually ys
    exact (hj (max j k) (le_max_left _ _)).symm.trans
      ((eq _).trans (hk _ (le_max_right _ _)))
  | some b =>
    cases b with
    | zero =>
      have ez (l : List (Option ℕ)) : (l.filter (· != some 0)).count (some 0) = 0 :=
        List.count_eq_zero_of_not_mem (by simp)
      rw [ez, ez]
    | succ a =>
      rw [List.count_filter (by simp), List.count_filter (by simp)]
      have g := eq a
      rw [above_succ, above_succ a ys, eq (a+1)] at g
      exact Nat.add_left_cancel g

/-- Return matrices and the two-shift relation have the same nonunit
exponents, given the scalar Smith kernel counts over each residue ring. -/
theorem cyclic_nonunits {V : ℕ → Type*} (P : ∀ a, V a → V a)
    (d p : ℕ) [NeZero d] (hp : 2 ≤ p) (xs ys : List (Option ℕ))
    (h : ∀ a, 0 < a → Nat.card {u : ZMod d → V a // ∀ i, u (i+1) = P a (u i)} =
        p ^ truncMass a xs)
    (g : ∀ a, 0 < a → Nat.card {v : V a // IsPeriodicPt (P a) d v} =
        p ^ truncMass a ys) :
    (xs.filter (· != some 0)).Perm (ys.filter (· != some 0)) := by
  apply truncMass_perm
  intro a
  cases a with
  | zero => simp [truncMass]
  | succ a =>
    apply Nat.pow_right_injective hp
    exact (h _ (Nat.succ_pos a)).symm.trans
      ((Nat.card_congr (cyclicEquiv d (P _))).trans (g _ (Nat.succ_pos a)))

/-- Count a scalar diagonal block in the finite residue ring, including
the zero map. No primality is needed for this cancellation. -/
theorem scalar_smith_card (p a e : ℕ) (hp : 0 < p) :
    Nat.card {z : ZMod (p^a) // (p : ZMod (p^a))^e * z = 0} = p ^ min a e := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  by_cases hae : a ≤ e
  · have he : (p : ZMod (p^a))^e = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow _ hae
    rw [min_eq_left hae, he]
    let u : {z : ZMod (p^a) // (0 : ZMod (p^a)) * z = 0} ≃ ZMod (p^a) :=
      { toFun := Subtype.val, invFun := fun v => ⟨v,zero_mul v⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr u, Nat.card_eq_fintype_card, ZMod.card]
  · have h : e ≤ a := by omega
    rw [min_eq_right h]
    let b := p^(a-e)
    have hb : 0 < b := Nat.pow_pos hp
    have hb' : b * p^e = p^a := Nat.pow_sub_mul_pow p h
    have test (z : ZMod (p^a)) : (p : ZMod (p^a))^e * z = 0 ↔ b ∣ z.val := by
      conv_lhs => lhs; rhs; rw [← ZMod.natCast_zmod_val z]
      rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have eq : p^e * b = p^a := (Nat.mul_comm _ _).trans hb'
      have changeDiv := congrArg (fun n : ℕ => n ∣ p^e * z.val) eq
      exact ⟨fun hd => Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp) (changeDiv.mpr hd),
        fun hd => changeDiv.mp (Nat.mul_dvd_mul_left _ hd)⟩
    have bound (i : Fin (p^e)) : b * i.val < p^a :=
      (Nat.mul_lt_mul_of_pos_left i.isLt hb).trans_eq hb'
    let f : Fin (p^e) → {z : ZMod (p^a) // (p : ZMod (p^a))^e * z = 0} :=
      fun i => ⟨↑(b * i.val), (test _).mpr (by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bound i)]
        exact dvd_mul_right _ _)⟩
    have value (i : Fin (p^e)) : (f i).val.val = b * i.val := by
      exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (bound i))
    have bij : Function.Bijective f := by
      constructor
      · intro i j eq
        have he := congrArg (fun z => ZMod.val (Subtype.val z)) eq
        rw [value, value] at he
        exact Fin.ext (Nat.mul_left_cancel hb he)
      · intro z
        obtain ⟨i,hi⟩ := (test z.val).mp z.property
        have ilt : i < p^e := by
          apply Nat.lt_of_mul_lt_mul_left (a := b)
          rw [← hi, hb']
          exact z.val.val_lt
        refine ⟨⟨i,ilt⟩, Subtype.ext ?_⟩
        change (↑(b*i) : ZMod (p^a)) = z.val
        rw [← hi, ZMod.natCast_zmod_val]
    exact (Nat.card_eq_of_bijective f bij).symm.trans (Nat.card_fin _)

def diagEntry (p a : ℕ) (e : Option ℕ) : ZMod (p^a) := (p : ZMod (p^a))^(e.getD a)

theorem diagonal_card (p a : ℕ) (hp : 0 < p) (es : List (Option ℕ)) :
    Nat.card ((i : Fin es.length) → {z : ZMod (p^a) // diagEntry p a (es.get i) * z = 0}) =
      p ^ truncMass a es := by
  induction es with
  | nil => simp [truncMass]
  | cons e es ih =>
    let T (i : Fin (es.length + 1)) :=
      {z : ZMod (p^a) // diagEntry p a ((e :: es).get i) * z = 0}
    change Nat.card ((i : Fin (es.length+1)) → T i) = _
    rw [Nat.card_congr (Fin.consEquiv T).symm, Nat.card_prod]
    change Nat.card {z : ZMod (p^a) // (p : ZMod (p^a))^(e.getD a) * z = 0} *
      Nat.card ((i : Fin es.length) → {z : ZMod (p^a) // diagEntry p a (es.get i) * z = 0}) = _
    rw [ih, scalar_smith_card _ _ _ hp]
    simp only [truncMass, List.map_cons, List.sum_cons, pow_add]

/-- A diagonal presentation after two coordinate changes, with the output
coordinates sending zero to zero. Units may be absorbed in the changes. -/
def SmithCoordinates {V W : Type*} [Zero W] (p a : ℕ) (es : List (Option ℕ)) (T : V → W) :=
  ∃ (u : V ≃ (Fin es.length → ZMod (p^a))) (v : W ≃ (Fin es.length → ZMod (p^a))),
    v 0 = 0 ∧ ∀ x i, v (T x) i = diagEntry p a (es.get i) * (u x) i

theorem smith_kernel_card {V W : Type*} [Zero W] {p a : ℕ} {es : List (Option ℕ)}
    {T : V → W} (hp : 0 < p) (s : SmithCoordinates p a es T) :
    Nat.card {x : V // T x = 0} = p ^ truncMass a es := by
  obtain ⟨u,v,hv,diag⟩ := s
  let pred := fun (i : Fin es.length) (z : ZMod (p^a)) => diagEntry p a (es.get i) * z = 0
  have eq (x : V) : T x = 0 ↔ ∀ i, pred i (u x i) := by
    rw [← v.injective.eq_iff, hv, funext_iff]
    simp [diag, pred]
  let f := Equiv.subtypeEquiv (p := fun x => T x = 0) (q := fun y => ∀ i, pred i (y i)) u eq
  exact (Nat.card_congr (f.trans (Equiv.subtypePiEquivPi (p := pred)))).trans
    (diagonal_card p a hp es)

/-- Apply the same lists of exponents at all precisions. The hypothesis
is diagonalizability with the indicated entries, not the kernel sizes. -/
theorem cyclic_smith {V : ℕ → Type*} [∀ a, AddCommGroup (V a)]
    (P : ∀ a, V a → V a) (d p : ℕ) [NeZero d] (hp : 2 ≤ p)
    (xs ys : List (Option ℕ))
    (h : ∀ a, 0 < a → SmithCoordinates p a xs (fun u : ZMod d → V a =>
      fun i => u (i+1) - P a (u i)))
    (g : ∀ a, 0 < a → SmithCoordinates p a ys (fun v => (P a)^[d] v - v)) :
    (xs.filter (· != some 0)).Perm (ys.filter (· != some 0)) := by
  apply cyclic_nonunits P d p hp xs ys
  · intro a ha
    have test (u : ZMod d → V a) :
        (fun i => u (i+1) - P a (u i)) = 0 ↔ ∀ i, u (i+1) = P a (u i) := by
      simp [funext_iff, sub_eq_zero]
    simpa only [test] using smith_kernel_card (by omega) (h a ha)
  · intro a ha
    simpa only [sub_eq_zero, IsPeriodicPt, IsFixedPt] using
      smith_kernel_card (by omega) (g a ha)

/-- Two successive exchanges at a rational contact. The parameter a
is the cap, u the common shift, c the terminal depth truncated at a. -/
def contactLayers (p e a c : ℕ) : ℕ → ℕ → List ℕ
  | 0, u => [min a (u+c)]
  | k+1, u => contactLayers p e a c k (u+2) ++
    (List.replicate ((p-e)*p^k) (min a (u+1)) ++
     List.replicate ((e-1)*p^k) (min a (u+2)))

theorem contact_layers_closed (p e a c k u : ℕ) :
    contactLayers p e a c k u =
      min a (u+2*k+c) :: (List.range k).flatMap (fun i =>
        List.replicate ((p-e)*p^i) (min a (u+2*k+1-2*(i+1))) ++
        List.replicate ((e-1)*p^i) (min a (u+2*k+2-2*(i+1)))) := by
  induction k generalizing u with
  | zero => simp [contactLayers]
  | succ k ih =>
    rw [contactLayers, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have h : u+2*(k+1) = u+2+2*k := by omega
    have a1 : u+2+2*k+1-2*(k+1) = u+1 := by omega
    have a2 : u+2+2*k+2-2*(k+1) = u+2 := by omega
    rw [h,a1,a2]
    rfl

theorem contact_layers_length {p e : ℕ} (lo : 1 ≤ e) (hi : e ≤ p) (a c k u : ℕ) :
    (contactLayers p e a c k u).length = p^k := by
  induction k generalizing u with
  | zero => simp [contactLayers]
  | succ k ih =>
    simp only [contactLayers, List.length_append, List.length_replicate, ih, pow_succ]
    rw [← Nat.add_mul, Nat.add_comm, ← Nat.succ_mul, show (p-e+(e-1)).succ=p by omega, Nat.mul_comm]


/-- Partition the fixed points by their least positive period. -/
noncomputable def fixedPartition (m len d : ℕ) (hd : 0 < d) :
    {x : Word m len // IsPeriodicPt step d x} ≃
    ((i : ↥d.divisors) × {x : Word m len // ExactPeriod x i.val}) where
  toFun x := ⟨⟨minimalPeriod step x.val,
    Nat.mem_divisors.mpr ⟨isPeriodicPt_iff_minimalPeriod_dvd.mp x.property,hd.ne'⟩⟩,
    ⟨x.val, x.property.minimalPeriod_pos hd, rfl⟩⟩
  invFun y := ⟨y.2.val, isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (by rw [y.2.property.2]; exact (Nat.mem_divisors.mp y.1.property).1)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩,⟨x,hx,he⟩⟩
    change minimalPeriod step x = i at he
    subst i
    rfl

theorem fixed_divisor_sum (m len d : ℕ) [NeZero len] [NeZero m] (hd : 0 < d) :
    fixedCount m len d = ∑ i ∈ d.divisors, exactCount m len i := by
  unfold fixedCount
  rw [Nat.card_congr (fixedPartition m len d hd), Nat.card_sigma]
  exact (Finset.sum_subtype d.divisors (fun x => Iff.rfl) (exactCount m len)).symm

noncomputable def wordCRT {m n : ℕ} (hc : Nat.Coprime m n) (l : ℕ) :
    Word (m*n) l ≃ Word m l × Word n l :=
  (Equiv.arrowCongr (Equiv.refl (ZMod l)) (ZMod.chineseRemainder hc).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

theorem wordCRT_iter {m n l : ℕ} (hc : Nat.Coprime m n) (x : Word (m*n) l) (h : ℕ) :
    wordCRT hc l (step^[h] x) =
    (step^[h] (wordCRT hc l x).1, step^[h] (wordCRT hc l x).2) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [iterate_succ_apply']
    have one (y : Word (m*n) l) : wordCRT hc l (step y) =
        (step (wordCRT hc l y).1, step (wordCRT hc l y).2) := by
      apply Prod.ext
      · funext i
        exact congrArg Prod.fst (map_add (ZMod.chineseRemainder hc) (y i) (y (i+1)))
      · funext i
        exact congrArg Prod.snd (map_add (ZMod.chineseRemainder hc) (y i) (y (i+1)))
    rw [one, ih]

theorem fixedCount_crt {m n : ℕ} (hc : Nat.Coprime m n) (l d : ℕ) :
    fixedCount (m*n) l d = fixedCount m l d * fixedCount n l d := by
  have test (x : Word (m*n) l) : IsPeriodicPt step d x ↔
      IsPeriodicPt step d (wordCRT hc l x).1 ∧ IsPeriodicPt step d (wordCRT hc l x).2 := by
    change step^[d] x = x ↔ _
    rw [← (wordCRT hc l).injective.eq_iff, wordCRT_iter]
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  let u := Equiv.subtypeEquiv (p := IsPeriodicPt step d)
    (q := fun y => IsPeriodicPt step d y.1 ∧ IsPeriodicPt step d y.2) (wordCRT hc l) test
  unfold fixedCount
  rw [← Nat.card_prod]
  exact Nat.card_congr (u.trans Equiv.subtypeProdEquivProd)

theorem kernelCount_crt {m n : ℕ} (hc : Nat.Coprime m n) (l h : ℕ) :
    kernelCount (m*n) l h = kernelCount m l h * kernelCount n l h := by
  have hz : wordCRT hc l 0 = (0,0) := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (map_zero (ZMod.chineseRemainder hc))
    · funext i
      exact congrArg Prod.snd (map_zero (ZMod.chineseRemainder hc))
  have test (x : Word (m*n) l) : step^[h] x = 0 ↔
      step^[h] (wordCRT hc l x).1 = 0 ∧ step^[h] (wordCRT hc l x).2 = 0 := by
    rw [← (wordCRT hc l).injective.eq_iff, wordCRT_iter, hz, Prod.mk.injEq]
  let u := Equiv.subtypeEquiv (p := fun x => step^[h] x = 0)
    (q := fun y => step^[h] y.1 = 0 ∧ step^[h] y.2 = 0) (wordCRT hc l) test
  unfold kernelCount
  rw [← Nat.card_prod]
  exact Nat.card_congr (u.trans (Equiv.subtypeProdEquivProd
    (p := fun x : Word m l => step^[h] x = 0)
    (q := fun x : Word n l => step^[h] x = 0)))

theorem exact_from_fixed (m l d : ℕ) [NeZero m] [NeZero l] (hd : 0 < d) :
    exactCount m l d = fixedCount m l d -
      ∑ i ∈ d.divisors.erase d, exactCount m l i := by
  have hdv : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩
  rw [fixed_divisor_sum m l d hd, ← Finset.add_sum_erase _ (exactCount m l) hdv]
  omega

/-- Arithmetic of the difference-operator length for positive time h.
At h = 0 the actual kernel has log size zero, handled separately. -/
def powerLength (p h : ℕ) : ℕ → ℕ → ℕ
  | a, 0 => a
  | 0, _+1 => 0
  | a+1, s+1 => min h ((1+(a+1)*(p-1))*p^s) + powerLength p h a s

theorem power_length_expansion (p h a s : ℕ) :
    powerLength p h a s = a-s +
      ∑ i ∈ Finset.range (min a s), min h ((1+(a-i)*(p-1))*p^(s-1-i)) := by
  induction s generalizing a with
  | zero => simp [powerLength]
  | succ s ih =>
    cases a with
    | zero => simp [powerLength]
    | succ a =>
      rw [powerLength, ih, show min (a+1) (s+1) = min a s + 1 by omega,
        Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have ex : ∀ i : ℕ, s - (i+1) = s - 1 - i := by intros; omega
      have aux : (∑ i ∈ Finset.range (min a s), min h ((1+(a-i)*(p-1))*p^(s-(i+1)))) =
          ∑ i ∈ Finset.range (min a s), min h ((1+(a-i)*(p-1))*p^(s-1-i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ex i]
      omega

theorem power_length_saturated {p : ℕ} (hp : 1 ≤ p) (h a s : ℕ)
    (bound : (1+a*(p-1))*p^(s-1) ≤ h) :
    powerLength p h a s = a * p^s := by
  induction s generalizing a with
  | zero => simp [powerLength]
  | succ s ih =>
    cases a with
    | zero => simp [powerLength]
    | succ a =>
      simp only [Nat.add_sub_cancel] at bound
      have sm : (1+a*(p-1))*p^(s-1) ≤ h :=
        le_trans (Nat.mul_le_mul (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.le_succ a)) _)
          (Nat.pow_le_pow_right hp (Nat.sub_le _ _))) bound
      rw [powerLength, min_eq_right bound, ih _ sm, ← Nat.add_mul, pow_succ]
      have eq : 1 + (a+1)*(p-1) + a = (a+1)*p := by
        have e : p - 1 + 1 = p := by omega
        calc
          _ = (a+1)*(p-1+1) := by ring
          _ = _ := congrArg ((a+1)*·) e
      rw [eq]
      ring

/-! Lifting congruences and a test for the exceptional return exponents. -/

section
variable {R : Type*} [CommRing R]

theorem power_remainder (u v : R) (k : ℕ) :
    (u-v)^2 ∣ u^(k+1) - v^(k+1) - ((k:R)+1)*v^k*(u-v) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨u*w + ((k:R)+1)*v^k, ?_⟩
    rw [Nat.cast_succ, show (u-v)^2 * (u*w + ((k:R)+1)*v^k) =
      u*((u-v)^2*w) + (u-v)^2*(((k:R)+1)*v^k) by ring, ← hw]
    ring

theorem gain_digit {p j : ℕ} (hp : 0 < p) (hj : 0 < j) {u v : R}
    (hu : (p:R)^j ∣ u-v) : (p:R)^(j+1) ∣ u^p-v^p := by
  have twice : (p:R)^(j+1) ∣ (u-v)^2 := by
    exact dvd_trans (pow_dvd_pow (p:R) (show j+1 ≤ j*2 by omega))
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hu _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have lin : ((k+1:ℕ):R)^(j+1) ∣ ((k:R)+1)*v^k*(u-v) := by
    rw [pow_succ', ← Nat.cast_succ, mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hu _)
  exact (dvd_sub_left lin).mp (dvd_trans twice (power_remainder u v k))

theorem lift_digits {p : ℕ} (hp : 0 < p) {u v : R} (hu : (p:R) ∣ u-v) (i : ℕ) :
    (p:R)^(i+1) ∣ u^(p^i)-v^(p^i) := by
  induction i with
  | zero => simpa using hu
  | succ i ih =>
    rw [pow_succ p, pow_mul, pow_mul]
    exact gain_digit hp (Nat.succ_pos _) ih

theorem exceptional_depth [IsDomain R] {p : ℕ} (hp : 0 < p) (hn : (p:R) ≠ 0)
    {x y E : R} (hxy : (p:R) ∣ 1+x-y)
    (hf : ∀ j : ℕ, (p:R)^j ∣ 1+x^p-y^p ↔ (p:R)^j ∣ 1+x-y)
    (he : (1+x)^p = 1+x^p + (p:R)*E) (i : ℕ) :
    (p:R)^(i+1) ∣ 1+x-y ↔ (p:R)^i ∣ E := by
  induction i with
  | zero => simp [hxy]
  | succ i ih =>
    constructor
    · intro h
      have a := gain_digit hp (Nat.succ_pos _) (dvd_trans
        (pow_dvd_pow (p:R) (Nat.le_succ _)) h)
      have b := (hf _).mpr h
      have c : (p:R)^(i+1+1) ∣ (p:R)*E := by
        rw [show (p:R)*E = ((1+x)^p-y^p)-(1+x^p-y^p) by rw [he]; ring]
        exact dvd_sub a b
      rw [pow_succ'] at c
      exact (mul_dvd_mul_iff_left hn).mp c
    · intro h
      have a := gain_digit hp (Nat.succ_pos _) (ih.mpr (dvd_trans
        (pow_dvd_pow (p:R) (Nat.le_succ _)) h))
      apply (hf _).mp
      rw [show 1+x^p-y^p = ((1+x)^p-y^p)-(p:R)*E by rw [he]; ring]
      exact dvd_sub a (by rw [pow_succ']; exact mul_dvd_mul_left _ h)
end

section
variable {R : Type*} [CommRing R] [IsDomain R]

theorem delta_threshold {p : ℕ} (hp : 2 ≤ p) (hn : (p:R) ≠ 0)
    {x y z : R} (hx : (p:R) ∣ x)
    (hf : ∀ j : ℕ, (p:R)^j ∣ y ↔ (p:R)^j ∣ x)
    (he : y = x^p + (p:R)*z) (i : ℕ) :
    (p:R)^(i+1) ∣ x ↔ (p:R)^i ∣ z := by
  induction i with
  | zero => simp [hx]
  | succ i ih =>
    have extra : (p:R)^(i+1) ∣ x → (p:R)^(i+1+1) ∣ x^p := by
      intro h
      apply dvd_trans (pow_dvd_pow (p:R) (show i+1+1 ≤ (i+1)*p by
        have b := Nat.mul_le_mul_left (i+1) hp
        omega))
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd h _
    constructor
    · intro h
      have a := extra (dvd_trans (pow_dvd_pow (p:R) (Nat.le_succ _)) h)
      have b := (hf _).mpr h
      rw [he, dvd_add_right a, pow_succ'] at b
      exact (mul_dvd_mul_iff_left hn).mp b
    · intro h
      have a := extra (ih.mpr (dvd_trans (pow_dvd_pow (p:R) (Nat.le_succ _)) h))
      apply (hf _).mp
      rw [he, dvd_add_right a, pow_succ']
      exact mul_dvd_mul_left _ h

theorem delta_chain {p : ℕ} (hp : 2 ≤ p) (hn : (p:R) ≠ 0)
    (x y : ℕ → R) (hf : ∀ i j : ℕ, (p:R)^j ∣ y i ↔ (p:R)^j ∣ x i)
    (he : ∀ i : ℕ, y i = (x i)^p + (p:R)*x (i+1)) (i j : ℕ) :
    (p:R)^j ∣ x i ↔ ∀ k < j, (p:R) ∣ x (i+k) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    constructor
    · intro h k hk
      have hx := dvd_trans (dvd_pow_self (p:R) (Nat.succ_ne_zero j)) h
      cases k with
      | zero => simpa using hx
      | succ k =>
        have d := (delta_threshold hp hn hx (hf i) (he i) j).mp h
        rw [show i+k.succ = i+1+k by omega]
        exact (ih _).mp d k (by omega)
    · intro h
      have hx : (p:R) ∣ x i := by simpa using h 0 (Nat.succ_pos j)
      apply (delta_threshold hp hn hx (hf i) (he i) j).mpr
      apply (ih _).mpr
      intro k hk
      rw [show i+1+k = i+(k+1) by omega]
      exact h _ (by omega)
end

/-! Exchange two principal relations over a ring of arbitrary precision. -/

section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

def PrincipalMap (φ : R →+* A) (h : R) : Prop :=
  Function.Surjective φ ∧ (∀ x, φ x = 0 ↔ h ∣ x) ∧ Function.Injective (h * ·)

def ExchangePair (φ : R →+* A) (ψ : R →+* B) (h l : R) (a : A) (b : B) : Prop :=
  ∃ x y, φ x = a ∧ ψ y = b ∧ l*x = h*y

variable {φ : R →+* A} {ψ : R →+* B} {h l : R}

theorem exchange_symm {a : A} {b : B} (r : ExchangePair φ ψ h l a b) :
    ExchangePair ψ φ l h b a := by
  obtain ⟨x,y,hx,hy,e⟩ := r
  exact ⟨y,x,hy,hx,e.symm⟩

theorem exchange_unique (hf : PrincipalMap φ h) (hg : PrincipalMap ψ l)
    {a : A} {b c : B} (r : ExchangePair φ ψ h l a b)
    (s : ExchangePair φ ψ h l a c) : b = c := by
  obtain ⟨x,y,hx,hy,e⟩ := r
  obtain ⟨u,v,hu,hv,f⟩ := s
  obtain ⟨z,hz⟩ := (hf.2.1 (x-u)).mp (by rw [map_sub, hx, hu, sub_self])
  have eq : y-v = l*z := by
    apply hf.2.2
    change h*(y-v) = h*(l*z)
    rw [mul_sub, ← e, ← f, ← mul_sub, hz]
    ring
  apply sub_eq_zero.mp
  rw [← hy, ← hv, ← map_sub]
  exact (hg.2.1 _).mpr ⟨z,eq⟩

theorem exchange_exists (hf : PrincipalMap φ h) (hg : PrincipalMap ψ l)
    (a : {a : A // φ l * a = 0}) :
    ∃ b : {b : B // ψ h * b = 0}, ExchangePair φ ψ h l a.val b.val := by
  obtain ⟨x,hx⟩ := hf.1 a.val
  obtain ⟨y,e⟩ := (hf.2.1 (l*x)).mp (by rw [map_mul,hx]; exact a.property)
  have hy : ψ h * ψ y = 0 := by
    rw [← map_mul, ← e]
    exact (hg.2.1 _).mpr ⟨x,rfl⟩
  exact ⟨⟨ψ y,hy⟩,x,y,hx,rfl,e⟩

noncomputable def exchangeEquiv (hf : PrincipalMap φ h) (hg : PrincipalMap ψ l) :
    {a : A // φ l * a = 0} ≃ {b : B // ψ h * b = 0} where
  toFun a := (exchange_exists hf hg a).choose
  invFun b := (exchange_exists hg hf b).choose
  left_inv a := Subtype.ext (exchange_unique hg hf
    (exchange_exists hg hf _).choose_spec (exchange_symm (exchange_exists hf hg a).choose_spec))
  right_inv b := Subtype.ext (exchange_unique hf hg
    (exchange_exists hf hg _).choose_spec (exchange_symm (exchange_exists hg hf b).choose_spec))

theorem exchange_mass {p a : ℕ} (hp : 2 ≤ p)
    (hf : PrincipalMap φ h) (hg : PrincipalMap ψ l) {xs ys : List (Option ℕ)}
    (sx : SmithCoordinates p a xs (φ l * ·)) (sy : SmithCoordinates p a ys (ψ h * ·)) :
    truncMass a xs = truncMass a ys := by
  apply Nat.pow_right_injective hp
  change p ^ truncMass a xs = p ^ truncMass a ys
  rw [← smith_kernel_card (by omega) sx, ← smith_kernel_card (by omega) sy]
  exact Nat.card_congr (exchangeEquiv hf hg)
end

theorem exchange_smith {R A B : ℕ → Type*}
    [∀ a, CommRing (R a)] [∀ a, CommRing (A a)] [∀ a, CommRing (B a)]
    {p : ℕ} (hp : 2 ≤ p) (h l : ∀ a, R a)
    (φ : ∀ a, R a →+* A a) (ψ : ∀ a, R a →+* B a) (xs ys : List (Option ℕ))
    (hf : ∀ a, 0 < a → PrincipalMap (φ a) (h a))
    (hg : ∀ a, 0 < a → PrincipalMap (ψ a) (l a))
    (sx : ∀ a, 0 < a → SmithCoordinates p a xs (φ a (l a) * ·))
    (sy : ∀ a, 0 < a → SmithCoordinates p a ys (ψ a (h a) * ·)) :
    (xs.filter (· != some 0)).Perm (ys.filter (· != some 0)) := by
  apply truncMass_perm
  intro a
  cases a with
  | zero => simp [truncMass]
  | succ a =>
    exact exchange_mass hp (hf _ (Nat.succ_pos a)) (hg _ (Nat.succ_pos a))
      (sx _ (Nat.succ_pos a)) (sy _ (Nat.succ_pos a))

/-- Regularity of a series modulo p^a from reduction modulo p.
The annihilator condition is coefficientwise for a free series ring. -/
theorem regular_lift {R : Type*} [CommRing R] {p h : R} {a : ℕ}
    (nil : p^a = 0) (ann : ∀ i < a, ∀ w : R, p^i*w = 0 → p ∣ w)
    (reg : ∀ z : R, p ∣ h*z → p ∣ z) : Function.Injective (h * ·) := by
  intro x y he
  have hz : h*(x-y) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr he
  have step : ∀ i ≤ a, p^i ∣ x-y := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      obtain ⟨v,hv⟩ := ih (by omega)
      have eq : p^i*(h*v) = 0 := by
        rw [← mul_assoc, mul_comm _ h, mul_assoc, ← hv, hz]
      rw [hv, pow_succ]
      exact mul_dvd_mul_left _ (reg v (ann i hi _ eq))
  have hd := step a le_rfl
  rw [nil, zero_dvd_iff] at hd
  exact sub_eq_zero.mp hd

def raiseEntries (xs : List (Option ℕ)) := xs.map (Option.map Nat.succ)

theorem raise_scalar (p a : ℕ) (e : Option ℕ) :
    diagEntry p a (e.map Nat.succ) = (p : ZMod (p^a)) * diagEntry p a e := by
  cases e with
  | none =>
    have h : (p : ZMod (p^a))^a = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    simp [diagEntry,h]
  | some n => simp [diagEntry,pow_succ']

theorem raise_coordinates {V W : Type*} [CommRing W] {p a : ℕ}
    (xs : List (Option ℕ)) (f : V → W) (u : V ≃ (Fin xs.length → ZMod (p^a)))
    (v : W ≃ (Fin xs.length → ZMod (p^a))) (hv : v 0 = 0)
    (scale : ∀ w i, v (p*w) i = (p : ZMod (p^a))*v w i)
    (diag : ∀ x i, v (f x) i = diagEntry p a (xs.get i) * u x i) :
    SmithCoordinates p a (raiseEntries xs) (fun x => (p:W) * f x) := by
  let r : Fin xs.length ≃ Fin (raiseEntries xs).length :=
    finCongr (by simp [raiseEntries])
  let e := r.arrowCongr (Equiv.refl (ZMod (p^a)))
  refine ⟨u.trans e,v.trans e,?_,?_⟩
  · ext i
    change v 0 (r.symm i) = 0
    rw [hv]; rfl
  · intro x i
    change v ((p:W) * f x) (r.symm i) = _ * u x (r.symm i)
    have eq : (raiseEntries xs).get i = (xs.get (r.symm i)).map Nat.succ := by
      rw [List.get_eq_getElem, List.get_eq_getElem]
      exact List.getElem_map (Option.map Nat.succ) (l := xs) (i := i.val) (h := i.isLt)
    rw [scale,diag,eq,raise_scalar,mul_assoc]

theorem raise_mass (a : ℕ) (xs : List (Option ℕ)) :
    truncMass (a+1) (raiseEntries xs) = xs.length + truncMass a xs := by
  induction xs with
  | nil => simp [raiseEntries,truncMass]
  | cons e xs ih =>
    unfold truncMass raiseEntries at *
    cases e <;> simp only [List.map_cons,List.sum_cons,Option.map_some,Option.map_none,
      Option.getD_some,Option.getD_none,List.length_cons] <;> omega

theorem raise_no_units (xs : List (Option ℕ)) :
    (raiseEntries xs).filter (· != some 0) = raiseEntries xs := by
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
  cases z <;> simp

/-- The two exchanges at equal orders. x and y are the lists on the
large and intermediate quotients before the final multiplications by p.
z is the list at the preceding order. -/
theorem double_exchange (x y z : List (Option ℕ)) (le : y.length ≤ x.length)
    (len : y.length = z.length)
    (h : ∀ a, truncMass a x = truncMass a (raiseEntries y))
    (g : ∀ a, truncMass a y = truncMass a z) :
    (raiseEntries x).Perm (List.replicate (x.length-y.length) (some 1) ++
      raiseEntries (raiseEntries z)) := by
  let out := List.replicate (x.length-y.length) (some 1) ++ raiseEntries (raiseEntries z)
  have mass (a : ℕ) : truncMass a (raiseEntries x) = truncMass a out := by
    cases a with
    | zero => simp [truncMass]
    | succ a =>
      rw [raise_mass,h]
      have split : truncMass (a+1) out = (x.length-y.length) +
          truncMass (a+1) (raiseEntries (raiseEntries z)) := by
        simp [truncMass,out,List.sum_replicate]
      rw [split,raise_mass]
      have n : (raiseEntries z).length = z.length := List.length_map _
      cases a with
      | zero => simp [truncMass,n]; omega
      | succ a => rw [raise_mass,raise_mass,g]; omega
  have perm := truncMass_perm mass
  have r : (List.replicate (x.length-y.length) (some 1 : Option ℕ)).filter
      (· != some 0) = List.replicate (x.length-y.length) (some 1) := by
    apply List.filter_eq_self.mpr
    intro e he
    simp at he
    simp [he.2]
  unfold out at perm
  rw [raise_no_units,List.filter_append,raise_no_units,r] at perm
  exact perm

/-! A complete exchange step conditional on the three local presentations. -/

section
variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]

def Scalable (p a : ℕ) (xs : List (Option ℕ)) (t : A) : Prop :=
  ∃ u v : A ≃ (Fin xs.length → ZMod (p^a)), v 0 = 0 ∧
    (∀ w i, v ((p:A)*w) i = (p : ZMod (p^a))*v w i) ∧
    ∀ x i, v (t*x) i = diagEntry p a (xs.get i) * u x i

theorem Scalable.plain {p a : ℕ} {xs : List (Option ℕ)} {t : A}
    (s : Scalable p a xs t) : SmithCoordinates p a xs (t * ·) := by
  obtain ⟨u,v,hv,_,d⟩ := s
  exact ⟨u,v,hv,d⟩

theorem Scalable.next {p a : ℕ} {xs : List (Option ℕ)} {t : A}
    (s : Scalable p a xs t) :
    SmithCoordinates p a (raiseEntries xs) (((p:A)*t) * ·) := by
  obtain ⟨u,v,hv,scale,d⟩ := s
  simpa only [mul_assoc] using raise_coordinates xs (t * ·) u v hv scale d

theorem unit_coordinates {p a : ℕ} {xs : List (Option ℕ)} {t : A}
    (s : SmithCoordinates p a xs (t * ·)) (w : Aˣ) :
    SmithCoordinates p a xs (((w:A)*t) * ·) := by
  obtain ⟨u,v,hv,d⟩ := s
  refine ⟨u,(Units.mulLeft w).symm.trans v,?_,?_⟩
  · change v ((↑(w⁻¹) : A) * 0) = 0
    rw [mul_zero,hv]
  · intro x i
    change v ((↑(w⁻¹) : A) * ((↑w*t)*x)) i = _
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, d]

def ExchangeStep (p a : ℕ) (xs ys zs : List (Option ℕ))
    (φ : R →+* A) (ψ : R →+* B) (χ : R →+* C) (F H f g G : R) : Prop :=
  PrincipalMap φ F ∧ PrincipalMap ψ H ∧ PrincipalMap χ f ∧
  Scalable p a xs (φ H) ∧ Scalable p a ys (ψ f) ∧
  SmithCoordinates p a zs (χ g * ·) ∧
  (∃ u : Bˣ, ψ F = (u:B)*((p:B)*ψ f)) ∧
  (∃ v : Cˣ, χ H = (v:C)*χ g) ∧ φ G = (p:A)*φ H

theorem exchange_step {p a : ℕ} (hp : 2 ≤ p) {xs ys zs : List (Option ℕ)}
    {φ : R →+* A} {ψ : R →+* B} {χ : R →+* C} {F H f g G : R}
    (s : ExchangeStep p a xs ys zs φ ψ χ F H f g G) :
    truncMass a xs = truncMass a (raiseEntries ys) ∧
    truncMass a ys = truncMass a zs ∧
    SmithCoordinates p a (raiseEntries xs) (φ G * ·) := by
  obtain ⟨hF,hH,hf,sx,sy,sz,⟨u,eu⟩,⟨v,ev⟩,eG⟩ := s
  refine ⟨exchange_mass hp hF hH sx.plain ?_,exchange_mass hp hH hf sy.plain ?_,?_⟩
  · rw [eu]
    exact unit_coordinates sy.next u
  · rw [ev]
    exact unit_coordinates sz v
  · rw [eG]
    exact sx.next
end

theorem local_recursion {R A B C : ℕ → Type*}
    [∀ a, CommRing (R a)] [∀ a, CommRing (A a)] [∀ a, CommRing (B a)] [∀ a, CommRing (C a)]
    {p : ℕ} (hp : 2 ≤ p) (xs ys zs : List (Option ℕ))
    (le : ys.length ≤ xs.length) (len : ys.length = zs.length)
    (φ : ∀ a, R a →+* A a) (ψ : ∀ a, R a →+* B a) (χ : ∀ a, R a →+* C a)
    (F H f g G : ∀ a, R a)
    (stepData : ∀ a, 0 < a → ExchangeStep p a xs ys zs (φ a) (ψ a) (χ a)
      (F a) (H a) (f a) (g a) (G a)) :
    (∀ a, 0 < a → SmithCoordinates p a (raiseEntries xs) (φ a (G a) * ·)) ∧
    (raiseEntries xs).Perm (List.replicate (xs.length-ys.length) (some 1) ++
      raiseEntries (raiseEntries zs)) := by
  refine ⟨fun a ha => (exchange_step hp (stepData a ha)).2.2,?_⟩
  apply double_exchange xs ys zs le len
  · rintro (_ | a)
    · simp [truncMass]
    · exact (exchange_step hp (stepData (a+1) (Nat.succ_pos _))).1
  · rintro (_ | a)
    · simp [truncMass]
    · exact (exchange_step hp (stepData (a+1) (Nat.succ_pos _))).2.1


/-! Division at finite precision. The correction is nilpotent even over
nonreduced coefficient rings. No cancellation by the uniformizer is used. -/
theorem nilpotent_correction {A : Type*} [CommRing A] {c : A} {a : ℕ}
    (nil : c^a = 0) (u : Aˣ) (T : A → A)
    (add : ∀ x y, T (x+y) = T x + T y)
    (scale : ∀ i x, T (c^i*x) = c^i*T x) :
    Function.Bijective (fun x => (u:A)*x + c*T x) := by
  constructor
  · intro x y h
    change (u:A)*x + c*T x = (u:A)*y + c*T y at h
    have ht : T (x-y) + T y = T x := by rw [← add,sub_add_cancel]
    have e : (u:A)*(x-y) = -c*T (x-y) := by
      rw [mul_sub,neg_mul, eq_sub_iff_add_eq.mpr ht, mul_sub]
      rw [eq_sub_iff_add_eq.mpr h]
      ring
    have step : ∀ i : ℕ, c^i ∣ x-y := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨v,hv⟩ := ih
        refine ⟨-(↑(u⁻¹):A)*T v,?_⟩
        calc
          x-y = (↑(u⁻¹):A)*((u:A)*(x-y)) := by rw [← mul_assoc,Units.inv_mul,one_mul]
          _ = _ := by rw [e,hv,scale,pow_succ]; ring
    have hd := step a
    rw [nil,zero_dvd_iff] at hd
    exact sub_eq_zero.mp hd
  · intro y
    have step : ∀ i : ℕ, ∃ x v, (u:A)*x + c*T x + c^i*v = y := by
      intro i
      induction i with
      | zero =>
        have hz : T 0 = 0 := by
          have hh := add 0 0
          rw [zero_add] at hh
          exact add_left_cancel (show T 0 + T 0 = T 0 + 0 by rw [← hh,add_zero])
        exact ⟨0,y,by simp [hz]⟩
      | succ i ih =>
        obtain ⟨x,v,hv⟩ := ih
        let z := (↑(u⁻¹):A)*v
        have hu : (u:A)*z = v := by dsimp [z]; rw [← mul_assoc,Units.mul_inv,one_mul]
        refine ⟨x+c^i*z,-T z,?_⟩
        rw [add,scale,pow_succ,← hv, ← hu]
        ring
    obtain ⟨x,v,hv⟩ := step a
    exact ⟨x,by simpa [nil] using hv⟩

section
open PowerSeries
variable {R : Type*} [CommRing R]

/-- The reduction has order w over a local ring with maximal ideal (c). -/
def InitialOrder (c : R) (w : ℕ) (h : PowerSeries R) : Prop :=
  IsUnit (coeff w h) ∧ ∀ j < w, c ∣ coeff j h

noncomputable def highPart (w : ℕ) (z : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun i => coeff (i+w) z

theorem high_add (w : ℕ) (x y : PowerSeries R) :
    highPart w (x+y) = highPart w x + highPart w y := by
  apply PowerSeries.ext
  intro i
  simp only [highPart,coeff_mk,map_add]

theorem high_zero (w : ℕ) : highPart w (0 : PowerSeries R) = 0 := by
  apply PowerSeries.ext
  intro i
  simp only [highPart,coeff_mk,map_zero]

theorem high_scale (w : ℕ) (r : R) (z : PowerSeries R) :
    highPart w (PowerSeries.C r * z) = PowerSeries.C r * highPart w z := by
  apply PowerSeries.ext
  intro i
  simp only [highPart,coeff_mk,coeff_C_mul]

theorem high_shift (w : ℕ) (z : PowerSeries R) :
    highPart w (X^w*z) = z := by
  apply PowerSeries.ext
  intro i
  rw [highPart,coeff_mk,coeff_X_pow_mul]

variable {c : R} {w a : ℕ} {h : PowerSeries R}

theorem InitialOrder.split (ord : InitialOrder c w h) :
    ∃ (u : (PowerSeries R)ˣ) (v : PowerSeries R), h = X^w * (u : PowerSeries R) + PowerSeries.C c * v := by
  have unit : IsUnit (highPart w h) := by
    rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff_apply,highPart,coeff_mk,zero_add]
    exact ord.1
  have low : ∀ j, c ∣ coeff j (h - X^w * highPart w h) := by
    intro j
    rw [map_sub,coeff_X_pow_mul']
    split
    · next hj => rw [highPart,coeff_mk,Nat.sub_add_cancel hj,sub_self]; exact dvd_zero _
    · next hj => rw [sub_zero]; exact ord.2 j (by omega)
  choose f hf using low
  refine ⟨unit.unit,PowerSeries.mk f,?_⟩
  rw [unit.unit_spec,add_comm,← sub_eq_iff_eq_add]
  apply PowerSeries.ext
  intro i
  rw [coeff_C_mul,coeff_mk,hf]

theorem finite_division (nil : c^a = 0) (ord : InitialOrder c w h) :
    Function.Bijective (fun z => highPart w (h*z)) := by
  obtain ⟨u,v,e⟩ := ord.split
  have eq : (fun z => highPart w (h*z)) = fun z =>
      (u : PowerSeries R)*z + PowerSeries.C c * highPart w (v*z) := by
    funext z
    rw [e,add_mul,mul_assoc,mul_assoc,high_add,high_shift,high_scale]
  rw [eq]
  apply nilpotent_correction (a := a) _ u (fun z => highPart w (v*z))
  · intro x y
    rw [mul_add,high_add]
  · intro i x
    rw [mul_left_comm,← map_pow,high_scale]
  · rw [← map_pow,nil,map_zero]

abbrev SeriesBlock (h : PowerSeries R) := PowerSeries R ⧸ Ideal.span {h}

noncomputable def blockMap (h : PowerSeries R) : PowerSeries R →+* SeriesBlock h :=
  Ideal.Quotient.mk (Ideal.span {h})

theorem series_principal (nil : c^a = 0) (ord : InitialOrder c w h) :
    PrincipalMap (blockMap h) h := by
  refine ⟨Ideal.Quotient.mk_surjective,Ideal.Quotient.eq_zero_iff_dvd h,?_⟩
  intro x y e
  exact (finite_division nil ord).1 (congrArg (highPart w) e)

noncomputable def shortSeries (w : ℕ) : (Fin w → R) →ₗ[R] PowerSeries R where
  toFun x := PowerSeries.mk fun j => if hj : j < w then x ⟨j,hj⟩ else 0
  map_add' x y := by
    apply PowerSeries.ext
    intro i
    rw [map_add,coeff_mk,coeff_mk,coeff_mk]
    split <;> simp
  map_smul' r x := by
    apply PowerSeries.ext
    intro i
    simp only [RingHom.id_apply,coeff_smul,coeff_mk]
    split <;> simp

theorem high_short (x : Fin w → R) : highPart w (shortSeries w x) = 0 := by
  apply PowerSeries.ext
  intro i
  simp [highPart,shortSeries]

theorem low_short (x : Fin w → R) (j : Fin w) :
    coeff j.val (shortSeries w x) = x j := by
  simp [shortSeries,j.isLt]

theorem short_recovery {z : PowerSeries R} (hz : highPart w z = 0) :
    shortSeries w (fun j => coeff j.val z) = z := by
  apply PowerSeries.ext
  intro i
  by_cases hi : i < w
  · exact low_short _ ⟨i,hi⟩
  · have e := congrArg (coeff (i-w)) hz
    rw [highPart,coeff_mk,Nat.sub_add_cancel (by omega),map_zero] at e
    simp [shortSeries,hi,e]

noncomputable def shortMap (w : ℕ) (h : PowerSeries R) :
    (Fin w → R) →ₗ[R] SeriesBlock h :=
  (Ideal.Quotient.mkₐ R (Ideal.span {h})).toLinearMap.comp (shortSeries w)

theorem short_bijective (nil : c^a = 0) (ord : InitialOrder c w h) :
    Function.Bijective (shortMap w h) := by
  have pr := series_principal nil ord
  have div := finite_division nil ord
  constructor
  · intro x y e
    have hz : blockMap h (shortSeries w (x-y)) = 0 := by
      rw [map_sub,map_sub]
      exact sub_eq_zero.mpr e
    obtain ⟨z,hz⟩ := (pr.2.1 _).mp hz
    have eq : z = 0 := by
      apply div.1
      change highPart w (h*z) = highPart w (h*0)
      rw [← hz,high_short,mul_zero,high_zero]
    rw [eq,mul_zero] at hz
    apply sub_eq_zero.mp
    funext j
    rw [← low_short (x-y) j,hz,map_zero]
    rfl
  · intro x
    obtain ⟨v,rfl⟩ := pr.1 x
    obtain ⟨z,hz⟩ := div.2 (highPart w v)
    let t := v-h*z
    have ht : highPart w t = 0 := by
      apply add_right_cancel (b := highPart w (h*z))
      rw [← high_add,zero_add,show t+h*z = v by simp [t]]
      exact hz.symm
    refine ⟨fun j => coeff j.val t,?_⟩
    change blockMap h (shortSeries w (fun j => coeff j.val t)) = blockMap h v
    rw [short_recovery ht,show t = v-h*z by rfl,map_sub,(pr.2.1 _).mpr ⟨z,rfl⟩,sub_zero]

noncomputable def remainderBasis (nil : c^a = 0) (ord : InitialOrder c w h) :
    (Fin w → R) ≃ₗ[R] SeriesBlock h :=
  LinearEquiv.ofBijective _ (short_bijective nil ord)

/-- Length after restricting scalars. The factor d is the residue degree. -/
theorem block_length {p d : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    (nil : c^a = 0) (ord : InitialOrder c w h) (size : Nat.card R = (p^a)^d)
    {V : Type*} [Zero V] {es : List (Option ℕ)} {T : SeriesBlock h → V}
    (s : SmithCoordinates p a es T) : es.length = d*w := by
  obtain ⟨u,_⟩ := s
  have eq := Nat.card_congr ((remainderBasis nil ord).toEquiv.trans u)
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.card_zmod,size,← pow_mul] at eq
  have hp' : 2 ≤ p^a := hp.trans (Nat.le_self_pow ha.ne' p)
  exact Nat.pow_right_injective hp' eq.symm

end

/-! The two exchanges on actual power series quotients at every precision. -/
section
variable {p a d q w : ℕ} {xs ys zs : List (Option ℕ)}
variable {R : Type*} [CommRing R] {F H f g G : PowerSeries R}

def SeriesStep (p a d q w : ℕ) (xs ys zs : List (Option ℕ))
    (F H f g G : PowerSeries R) : Prop :=
  (p:R)^a = 0 ∧ Nat.card R = (p^a)^d ∧
  InitialOrder (p:R) q F ∧ InitialOrder (p:R) w H ∧ InitialOrder (p:R) w f ∧
  Scalable p a xs (blockMap F H) ∧ Scalable p a ys (blockMap H f) ∧
  SmithCoordinates p a zs (blockMap f g * ·) ∧
  (∃ u : (SeriesBlock H)ˣ, blockMap H F = (u:SeriesBlock H)*(p*blockMap H f)) ∧
  (∃ v : (SeriesBlock f)ˣ, blockMap f H = (v:SeriesBlock f)*blockMap f g) ∧
  F ∣ G - p*H

theorem SeriesStep.exchange (s : SeriesStep p a d q w xs ys zs F H f g G) :
    ExchangeStep p a xs ys zs (blockMap F) (blockMap H) (blockMap f) F H f g G := by
  obtain ⟨nil,_,oF,oH,of',sx,sy,sz,e₁,e₂,e₃⟩ := s
  have pr := series_principal nil oF
  refine ⟨pr,series_principal nil oH,series_principal nil of',sx,sy,sz,e₁,e₂,?_⟩
  have eg := (pr.2.1 _).mpr e₃
  rw [map_sub,map_mul,map_natCast,sub_eq_zero] at eg
  exact eg

theorem SeriesStep.lengths (hp : 2 ≤ p) (ha : 0 < a)
    (s : SeriesStep p a d q w xs ys zs F H f g G) :
    xs.length = d*q ∧ ys.length = d*w ∧ zs.length = d*w := by
  obtain ⟨nil,size,oF,oH,of',sx,sy,sz,_⟩ := s
  exact ⟨block_length hp ha nil oF size sx.plain,
    block_length hp ha nil oH size sy.plain,block_length hp ha nil of' size sz⟩
end

theorem series_recursion {R : ℕ → Type*} [∀ a, CommRing (R a)]
    {p d q w : ℕ} (hp : 2 ≤ p) (hw : w ≤ q) (xs ys zs : List (Option ℕ))
    (F H f g G : ∀ a, PowerSeries (R a))
    (stepData : ∀ a, 0 < a → SeriesStep p a d q w xs ys zs (F a) (H a) (f a) (g a) (G a)) :
    (∀ a, 0 < a → SmithCoordinates p a (raiseEntries xs) (blockMap (F a) (G a) * ·)) ∧
    (raiseEntries xs).Perm (List.replicate (d*(q-w)) (some 1) ++
      raiseEntries (raiseEntries zs)) := by
  obtain ⟨hx,hy,hz⟩ := (stepData 1 Nat.one_pos).lengths hp Nat.one_pos
  have le : ys.length ≤ xs.length := by rw [hy,hx]; exact Nat.mul_le_mul_left d hw
  rw [Nat.mul_sub,← hx,← hy]
  exact local_recursion hp xs ys zs le (hy.trans hz.symm) (fun a => blockMap (F a))
    (fun a => blockMap (H a)) (fun a => blockMap (f a)) F H f g G
    (fun a ha => (stepData a ha).exchange)


/-! Integral formulas for one lifting step. All identities before reduction
make sense over any commutative ring, including rings of positive characteristic. -/
section
open Finset
variable {S : Type*} [CommRing S] {p : ℕ}

noncomputable def binTail (p : ℕ) (x : S) : S :=
  ∑ i ∈ range (p-2), x^i * ↑(p.choose (i+2) / p)

theorem bin_expansion (hp : p.Prime) (x : S) :
    (1+x)^p-1 = x^p + (p:S)*x*(1+x*binTail p x) := by
  have he : 2 ≤ p := hp.two_le
  have step : ∑ j ∈ range p, x^j * (p.choose j : S) =
      (p:S)*x^2 * binTail p x + x*p + 1 := by
    let b := fun j => x^j * (p.choose j : S)
    change ∑ j ∈ range p, b j = _
    have s : ∑ j ∈ range p, b j =
        ∑ j ∈ range (p-2), b (j+2) + b 1 + b 0 := by
      conv => lhs; arg 1; rw [show p = p-2+1+1 by omega]
      rw [sum_range_succ',sum_range_succ']
    rw [s,show b 0 = 1 by simp [b],show b 1 = x*p by simp [b]]
    unfold binTail
    rw [Finset.mul_sum]
    congr 2
    apply sum_congr rfl
    intro i hi
    have hii := mem_range.mp hi
    have dv := hp.dvd_choose_self (k := i+2) (by omega) (by omega)
    have mul : (p:S) * ↑(p.choose (i+2)/p) = ↑(p.choose (i+2)) := by
      rw [← Nat.cast_mul,Nat.mul_div_cancel' dv]
    dsimp [b]
    rw [← mul,pow_add]
    ring
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one]
  rw [sum_range_succ,step,Nat.choose_self,Nat.cast_one]
  ring

noncomputable def dividedA (p : ℕ) (g D : S) :=
  1 + g * binTail p g + D*g^(p-2)

noncomputable def dividedJ (p : ℕ) (g t : S) :=
  g^(p-2) + t * ∑ i ∈ range (p-2), g^i * t^(p-2-1-i)

noncomputable def dividedU (p : ℕ) (f g k D : S) :=
  k * dividedA p g D - k^p * (1 + f * binTail p f) + D*k*dividedJ p g (k*f)

noncomputable def dividedH (p : ℕ) (f g k D : S) :=
  f * dividedU p f g k D + (p:S)*D*dividedA p g D

theorem divided_identity (hp : p.Prime) (f g k D : S) (eg : g = k*f + p*D) :
    (1+g)^p-1 = k^p*((1+f)^p-1) + (p:S)*dividedH p f g k D := by
  have he : 2 ≤ p := hp.two_le
  have pow (z : S) : z^p = z^(p-2)*z^2 := by rw [← pow_add,Nat.sub_add_cancel he]
  have gp : g^p = (k*f)^p + (p:S)*D*(g*g^(p-2)+k*f*dividedJ p g (k*f)) := by
    rw [show (p:S)*D = g-k*f by rw [eg]; ring, pow g,pow (k*f)]
    unfold dividedJ
    have e := geom_sum₂_mul g (k*f) (p-2)
    rw [show (k*f)^(p-2) = g^(p-2) -
        (∑ i ∈ range (p-2), g^i * (k*f)^(p-2-1-i))*(g-k*f) by rw [e]; ring]
    ring
  rw [bin_expansion hp,bin_expansion hp,gp,mul_pow k f p]
  unfold dividedH dividedU dividedA
  rw [eg]
  ring
end

section
variable {S K : Type*} [CommRing S] [CommRing K] {p : ℕ}
variable (ρ : S →+* K)

theorem divided_residue (hp : 2 ≤ p) (hz : (p:K) = 0)
    (f g k D : S) (eg : g = k*f + p*D) (hf : ρ f = 0) :
    ρ g = 0 ∧ ρ (dividedU p f g k D) = ρ k - (ρ k)^p ∧
    ((p = 2 → ρ D = 0) → ρ (dividedA p g D) = 1) := by
  have hg : ρ g = 0 := by rw [eg,map_add,map_mul,map_mul,map_natCast,hz,hf]; ring
  have hu : ρ (dividedU p f g k D) = ρ k - (ρ k)^p := by
    unfold dividedU dividedA dividedJ
    simp only [map_add,map_sub,map_mul,map_pow,map_one,hf,hg]
    by_cases h : p = 2
    · subst p
      simp only [Nat.cast_ofNat] at hz
      simp only [Nat.sub_self,pow_zero]
      calc
        _ = ρ k - ρ k ^ 2 + 2 * ρ D * ρ k := by ring
        _ = _ := by rw [hz]; ring
    · rw [zero_pow (show p-2 ≠ 0 by omega)]
      ring
  refine ⟨hg,hu,?_⟩
  intro hD
  unfold dividedA
  simp only [map_add,map_mul,map_pow,map_one,hg,zero_mul,add_zero]
  by_cases h : p = 2
  · rw [hD h,zero_mul,add_zero]
  · rw [zero_pow (show p-2 ≠ 0 by omega),mul_zero,add_zero]

theorem divided_units (hp : p.Prime) (hz : (p:K) = 0)
    (lift : ∀ z, IsUnit (ρ z) → IsUnit z)
    (f g k D : S) (eg : g = k*f + p*D) (hf : ρ f = 0)
    (hk : IsUnit (ρ k - (ρ k)^p)) (hD : p = 2 → ρ D = 0) :
    IsUnit (dividedU p f g k D) ∧ IsUnit (dividedA p g D) ∧
    (∃ L : Sˣ, dividedH p f g k D ∣ ((1+f)^p-1) - (L:S)*(p*f)) ∧
    f ∣ dividedH p f g k D - dividedA p g D * g := by
  obtain ⟨_,hu,ha⟩ := divided_residue ρ hp.two_le hz f g k D eg hf
  have eu : IsUnit (dividedU p f g k D) := lift _ (hu.symm ▸ hk)
  have ea : IsUnit (dividedA p g D) := lift _ (by rw [ha hD]; exact isUnit_one)
  refine ⟨eu,ea,?_,?_⟩
  · let t : S := ↑(eu.unit⁻¹)
    let v := -D * dividedA p g D * t
    have inv : dividedU p f g k D * t = 1 := by
      exact eu.unit.mul_inv
    have ef : f = (p:S)*v + dividedH p f g k D * t := by
      unfold dividedH v
      rw [add_mul,mul_assoc f,inv]
      ring
    let l := 1 + f * binTail p f + v * f^(p-2)
    have el : IsUnit l := by
      apply lift
      unfold l
      simp only [map_add,map_mul,map_one,map_pow,hf,zero_mul,add_zero]
      by_cases h : p = 2
      · simp [v,hD h]
      · rw [zero_pow (show p-2 ≠ 0 by have := hp.two_le; omega),mul_zero,add_zero]
        exact isUnit_one
    refine ⟨el.unit,f*t*f^(p-2),?_⟩
    rw [el.unit_spec,bin_expansion hp,show f^p = f*f*f^(p-2) by
        rw [← sq,← pow_add,show 2+(p-2)=p by have := hp.two_le; omega]]
    unfold l
    rw [mul_assoc f f,show f*f^(p-2) = ((p:S)*v + dividedH p f g k D * t)*f^(p-2) by rw [← ef]]
    ring
  · refine ⟨dividedU p f g k D - dividedA p g D*k,?_⟩
    unfold dividedH
    rw [eg]
    ring
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {p a w : ℕ}

abbrev ModScalar (R : Type*) [CommRing R] (p : ℕ) := R ⧸ Ideal.span {(p:R)}

noncomputable def atOrigin (p : ℕ) : PowerSeries R →+* ModScalar R p :=
  (Ideal.Quotient.mk (Ideal.span {(p:R)})).comp constantCoeff

theorem scalar_zero (p : ℕ) : (p : ModScalar R p) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p:R)})) p]
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl

theorem scalar_lift_unit (nil : (p:R)^a = 0) {z : R}
    (e : IsUnit (Ideal.Quotient.mk (Ideal.span {(p:R)}) z)) : IsUnit z := by
  let π := Ideal.Quotient.mk (Ideal.span {(p:R)})
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p:R)}) (↑(e.unit⁻¹))
  have h : π (z*v-1) = 0 := by
    rw [map_sub,map_mul,map_one,sub_eq_zero]
    rw [show π v = ↑(e.unit⁻¹) from hv]
    exact e.unit.mul_inv
  obtain ⟨y,hy⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp h
  have hn : IsNilpotent (z*v-1) := ⟨a,by rw [hy,mul_pow,nil,zero_mul]⟩
  apply isUnit_of_mul_isUnit_left (y := v)
  rw [show z*v = 1 + (z*v-1) by ring]
  exact hn.isUnit_one_add

theorem origin_lift_unit (nil : (p:R)^a = 0) (z : PowerSeries R)
    (e : IsUnit (atOrigin p z)) : IsUnit z :=
  isUnit_iff_constantCoeff.mpr (scalar_lift_unit nil e)

theorem order_from_split (nil : (p:R)^a = 0) (w : ℕ) (u v : PowerSeries R) (hu : IsUnit u) :
    InitialOrder (p:R) w (X^w*u + (p:PowerSeries R)*v) := by
  rw [← map_natCast (PowerSeries.C (R := R)) p]
  constructor
  · rw [map_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply]
    apply scalar_lift_unit nil
    rw [map_add,map_mul,map_natCast,scalar_zero,zero_mul,add_zero]
    exact (hu.map constantCoeff).map _
  · intro j hj
    rw [map_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_right (by omega),zero_add]
    exact dvd_mul_right _ _

theorem InitialOrder.decompose {f : PowerSeries R} (hf : InitialOrder (p:R) w f) :
    ∃ (u v : PowerSeries R), IsUnit u ∧ f = X^w*u + (p:PowerSeries R)*v := by
  obtain ⟨u,v,e⟩ := hf.split
  rw [map_natCast] at e
  exact ⟨u,v,u.isUnit,e⟩

theorem InitialOrder.at_zero {f : PowerSeries R} (hf : InitialOrder (p:R) w f)
    (hw : 0 < w) : atOrigin p f = 0 := by
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact hf.2 0 hw

theorem InitialOrder.next {f : PowerSeries R} (hf : InitialOrder (p:R) w f)
    (hp : p.Prime) (nil : (p:R)^a = 0) :
    InitialOrder (p:R) (p*w) ((1+f)^p-1) := by
  obtain ⟨u,v,hu,e⟩ := hf.decompose
  have hd : (p:PowerSeries R) ∣ f^p - (X^w*u)^p := by
    rw [← geom_sum₂_mul]
    exact dvd_mul_of_dvd_right ⟨v,by rw [e]; ring⟩ _
  obtain ⟨z,hz⟩ := hd
  rw [bin_expansion hp,sub_eq_iff_eq_add.mp hz,mul_pow,← pow_mul,Nat.mul_comm w p,
      show (p:PowerSeries R)*z+X^(p*w)*u^p+(p:PowerSeries R)*f*(1+f*binTail p f) =
        X^(p*w)*u^p+(p:PowerSeries R)*(z+f*(1+f*binTail p f)) by ring]
  exact order_from_split nil _ _ _ (hu.pow p)

theorem divided_order (hp : p.Prime) (nil : (p:R)^a = 0) (hw : 0 < w)
    (f g k D : PowerSeries R) (eg : g = k*f+p*D) (hf : InitialOrder (p:R) w f)
    (hk : IsUnit (atOrigin p k - (atOrigin p k)^p)) :
    InitialOrder (p:R) w (dividedH p f g k D) := by
  have he := (divided_residue (atOrigin p) hp.two_le (scalar_zero p)
    f g k D eg (hf.at_zero hw)).2.1
  have hu : IsUnit (dividedU p f g k D) := origin_lift_unit nil _ (by rw [he]; exact hk)
  obtain ⟨u,v,hu',e⟩ := hf.decompose
  let l := dividedU p f g k D
  have h : dividedH p f g k D = X^w*(u*l) + (p:PowerSeries R)*(v*l+D*dividedA p g D) := by
    change f*l + (p:PowerSeries R)*D*dividedA p g D = _
    rw [e]
    ring
  rw [h]
  exact order_from_split nil _ _ _ (hu'.mul hu)
end

section
variable {R : Type*} [CommRing R] {p a d w : ℕ} {xs ys zs : List (Option ℕ)}
variable {f g k D : PowerSeries R}

def LiftInput (p a d w : ℕ) (xs ys zs : List (Option ℕ))
    (f g k D : PowerSeries R) : Prop :=
  (p:R)^a = 0 ∧ Nat.card R = (p^a)^d ∧
  InitialOrder (p:R) w f ∧ g = k*f + p*D ∧
  IsUnit (atOrigin p k - (atOrigin p k)^p) ∧
  (p = 2 → atOrigin p D = 0) ∧
  Scalable p a xs (blockMap ((1+f)^p-1) (dividedH p f g k D)) ∧
  Scalable p a ys (blockMap (dividedH p f g k D) f) ∧
  SmithCoordinates p a zs (blockMap f g * ·)

theorem LiftInput.toSeries (hp : p.Prime) (hw : 0 < w)
    (s : LiftInput p a d w xs ys zs f g k D) :
    SeriesStep p a d (p*w) w xs ys zs ((1+f)^p-1) (dividedH p f g k D) f g ((1+g)^p-1) := by
  obtain ⟨nil,size,hf,eg,hk,hD,sx,sy,sz⟩ := s
  have hH := divided_order hp nil hw f g k D eg hf hk
  have pr := series_principal nil hH
  have pf := series_principal nil hf
  obtain ⟨_,ha,⟨l,hl⟩,e⟩ := divided_units (atOrigin p) hp (scalar_zero p)
    (origin_lift_unit nil) f g k D eg (hf.at_zero hw) hk hD
  refine ⟨nil,size,hf.next hp nil,hH,hf,sx,sy,sz,?_,?_,?_⟩
  · have eq := (pr.2.1 _).mpr hl
    rw [map_sub,map_mul,map_mul,map_natCast,sub_eq_zero] at eq
    exact ⟨(l.isUnit.map (blockMap _)).unit,eq⟩
  · have eq := (pf.2.1 _).mpr e
    rw [map_sub,map_mul,sub_eq_zero] at eq
    exact ⟨(ha.map (blockMap _)).unit,eq⟩
  · exact ⟨k^p,by rw [divided_identity hp f g k D eg]; ring⟩
end

theorem lifted_recursion {R : ℕ → Type*} [∀ a, CommRing (R a)]
    {p d w : ℕ} (hp : p.Prime) (hw : 0 < w) (xs ys zs : List (Option ℕ))
    (f g k D : ∀ a, PowerSeries (R a))
    (data : ∀ a, 0 < a → LiftInput p a d w xs ys zs (f a) (g a) (k a) (D a)) :
    (∀ a, 0 < a → SmithCoordinates p a (raiseEntries xs)
      (blockMap ((1+f a)^p-1) ((1+g a)^p-1) * ·)) ∧
    (raiseEntries xs).Perm (List.replicate (d*(p*w-w)) (some 1) ++
      raiseEntries (raiseEntries zs)) :=
  series_recursion hp.two_le (Nat.le_mul_of_pos_left _ hp.pos) xs ys zs
    (fun a => (1+f a)^p-1) (fun a => dividedH p (f a) (g a) (k a) (D a)) f g
    (fun a => (1+g a)^p-1) (fun a ha => (data a ha).toSeries hp hw)

/-- At the first dyadic step the relation modulo f can fail even for
a nonrational tangent. The obstruction holds for every k. -/
theorem dyadic_obstruction {R : Type*} [CommRing R] (h₂ : (2:R) ≠ 0) (h₄ : (4:R) = 0)
    (k : PowerSeries R) :
    ¬ ∃ v : (SeriesBlock (PowerSeries.X (R := R)))ˣ,
      blockMap PowerSeries.X (dividedH 2 PowerSeries.X (k*PowerSeries.X+2) k 1) =
      (v:SeriesBlock PowerSeries.X)*blockMap PowerSeries.X (k*PowerSeries.X+2) := by
  let x : PowerSeries R := PowerSeries.X
  let g := k*x+2
  let h := dividedH 2 x g k 1
  have hx : PowerSeries.constantCoeff x = 0 := PowerSeries.constantCoeff_X
  have hg : PowerSeries.constantCoeff g = 2 := by
    unfold g
    rw [map_add,map_mul,hx,mul_zero,zero_add,map_ofNat]
  have hh : PowerSeries.constantCoeff h = 0 := by
    unfold h dividedH dividedA binTail
    simp only [Nat.sub_self,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero,
      pow_zero,mul_one,map_add,map_mul,map_one,hx,zero_mul,zero_add,map_natCast]
    rw [show (↑(2:ℕ):R) * (1+1) = 4 by ring,h₄]
  have eq (z : PowerSeries R) : blockMap x z = 0 ↔ x ∣ z := Ideal.Quotient.eq_zero_iff_dvd x z
  have hz : blockMap x h = 0 := (eq _).mpr (PowerSeries.X_dvd_iff.mpr hh)
  intro bad
  obtain ⟨v,hv⟩ := bad
  change blockMap x h = (v:SeriesBlock x)*blockMap x g at hv
  have hd : blockMap x g = 0 := by
    rw [hz] at hv
    apply (Units.mulLeft v).injective
    change (v:SeriesBlock x)*blockMap x g = (v:SeriesBlock x)*0
    rw [← hv,mul_zero]
  exact h₂ (hg.symm.trans (PowerSeries.X_dvd_iff.mp ((eq _).mp hd)))


/-! Construct the input at every lifting index from a single formal series. -/
section
open Finset
variable {R : Type*} [CommRing R] {p : ℕ}

theorem prime_sum_power (hp : p.Prime) (hz : (p:R) = 0) (x y : R) :
    (x+y)^p = x^p + y^p := by
  have he : 2 ≤ p := hp.two_le
  let b := fun j => x^j * y^(p-j) * (p.choose j : R)
  have z : ∑ j ∈ range p, b j = y^p := by
    have e : ∑ j ∈ range p, b j = ∑ j ∈ range (p-1), b (j+1) + b 0 := by
      conv => lhs; arg 1; rw [show p = p-1+1 by omega]
      rw [sum_range_succ']
    rw [e,show b 0 = y^p by simp [b],add_eq_right]
    apply sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    obtain ⟨q,hq⟩ := hp.dvd_choose_self (k := i+1) (by omega) (by omega)
    dsimp [b]
    rw [hq,Nat.cast_mul,hz,zero_mul,mul_zero]
  rw [add_pow,sum_range_succ,z,Nat.choose_self,Nat.cast_one,Nat.sub_self,pow_zero,mul_one,mul_one,
    add_comm]

theorem prime_difference_power (hp : p.Prime) (hz : (p:R) = 0) (x y : R) (i : ℕ) :
    (x-y)^(p^i) = x^(p^i)-y^(p^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_mul,pow_mul,pow_mul,ih,eq_sub_iff_add_eq,
      ← prime_sum_power hp hz,sub_add_cancel]

noncomputable def iterLift (p : ℕ) (z : R) (i : ℕ) := (1+z)^(p^i)-1

theorem iterLift_zero (p : ℕ) (z : R) : iterLift p z 0 = z := by
  simp only [iterLift,pow_zero,pow_one]
  ring

theorem iterLift_step (p : ℕ) (z : R) (i : ℕ) :
    iterLift p z (i+1) = (1+iterLift p z i)^p-1 := by
  unfold iterLift
  rw [pow_succ,pow_mul,show 1+((1+z)^(p^i)-1) = (1+z)^(p^i) by ring]

noncomputable def dividedAt (p : ℕ) (f g c b : R) : ℕ → R
  | 0 => b
  | i+1 => dividedH p (iterLift p f i) (iterLift p g i) (c^(p^i)) (dividedAt p f g c b i)

theorem lift_relation (hp : p.Prime) (f g c b : R) (hg : g = c*f+p*b) (i : ℕ) :
    iterLift p g i = c^(p^i)*iterLift p f i + p*dividedAt p f g c b i := by
  induction i with
  | zero => rw [iterLift_zero,iterLift_zero,pow_zero,pow_one,dividedAt]; exact hg
  | succ i ih =>
    rw [iterLift_step,iterLift_step,dividedAt,pow_succ,pow_mul]
    exact divided_identity hp _ _ _ _ ih
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {p a : ℕ}

/-- Starting with B = 1 + p b, the lower series is U - 1. -/
noncomputable def tangentSeed (p : ℕ) (c : PowerSeries R) (b : R) :=
  c * X + (p:PowerSeries R) * PowerSeries.C b

noncomputable def middleAt (p : ℕ) (c : PowerSeries R) (b : R) (i : ℕ) :=
  dividedAt p X (tangentSeed p c b) c (PowerSeries.C b) i

theorem seed_relation (hp : p.Prime) (c : PowerSeries R) (b : R) (i : ℕ) :
    iterLift p (tangentSeed p c b) i =
      c^(p^i)*iterLift p X i + (p:PowerSeries R)*middleAt p c b i :=
  lift_relation hp _ _ _ _ rfl i

theorem iter_order (hp : p.Prime) (nil : (p:R)^a = 0) (i : ℕ) :
    InitialOrder (p:R) (p^i) (iterLift p X i) := by
  induction i with
  | zero =>
    rw [iterLift_zero,pow_zero]
    simpa using order_from_split nil 1 (1:PowerSeries R) 0 isUnit_one
  | succ i ih =>
    rw [iterLift_step,pow_succ']
    exact ih.next hp nil

theorem slope_power (hp : p.Prime) (c : PowerSeries R)
    (hc : IsUnit (atOrigin p c - (atOrigin p c)^p)) (i : ℕ) :
    IsUnit (atOrigin p (c^(p^i)) - (atOrigin p (c^(p^i)))^p) := by
  have z := hc.pow (p^i)
  rw [prime_difference_power hp (scalar_zero p),← pow_mul,Nat.mul_comm p (p^i),pow_mul] at z
  rw [map_pow]
  exact z

theorem middle_order (hp : p.Prime) (nil : (p:R)^a = 0) (c : PowerSeries R) (b : R)
    (hc : IsUnit (atOrigin p c - (atOrigin p c)^p)) (i : ℕ) :
    InitialOrder (p:R) (p^i) (middleAt p c b (i+1)) := by
  unfold middleAt
  rw [dividedAt]
  exact divided_order hp nil (pow_pos hp.pos i) _ _ _ _ (seed_relation hp c b i)
    (iter_order hp nil i) (slope_power hp c hc i)

theorem middle_residue (hp : p.Prime) (nil : (p:R)^a = 0)
    (c : PowerSeries R) (b : R) {i : ℕ} (hi : 0 < i) : atOrigin p (middleAt p c b i) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  unfold middleAt
  rw [dividedAt,dividedH,map_add,map_mul,map_mul,map_mul,map_natCast,scalar_zero,
    (iter_order hp nil j).at_zero (pow_pos hp.pos j),zero_mul,zero_mul,zero_mul,add_zero]
end

section
open PowerSeries
variable {p a i : ℕ} {xs ys zs : List (Option ℕ)}

def TowerCoordinates {R : Type*} [CommRing R] (p a i : ℕ) (xs ys zs : List (Option ℕ))
    (c : PowerSeries R) (b : R) : Prop :=
  Scalable p a xs (blockMap (iterLift p X (i+1)) (middleAt p c b (i+1))) ∧
  Scalable p a ys (blockMap (middleAt p c b (i+1)) (iterLift p X i)) ∧
  SmithCoordinates p a zs (blockMap (iterLift p X i) (iterLift p (tangentSeed p c b) i) * ·)

theorem TowerCoordinates.toInput {R : Type*} [CommRing R] {d : ℕ}
    (hp : p.Prime) (hi : p = 2 → 0 < i) (nil : (p:R)^a = 0)
    (size : Nat.card R = (p^a)^d) (c : PowerSeries R) (b : R)
    (hc : IsUnit (atOrigin p c - (atOrigin p c)^p))
    (s : TowerCoordinates p a i xs ys zs c b) :
    LiftInput p a d (p^i) xs ys zs (iterLift p X i) (iterLift p (tangentSeed p c b) i)
      (c^(p^i)) (middleAt p c b i) := by
  refine ⟨nil,size,iter_order hp nil i,seed_relation hp c b i,slope_power hp c hc i,
    fun h => middle_residue hp nil c b (hi h),?_⟩
  unfold TowerCoordinates middleAt at s
  rw [iterLift_step,dividedAt] at s
  exact s

theorem tangent_recursion {R : ℕ → Type*} [∀ a, CommRing (R a)] {d : ℕ}
    (hp : p.Prime) (hi : p = 2 → 0 < i) (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a)
    (nil : ∀ a, 0 < a → (p:R a)^a = 0) (size : ∀ a, 0 < a → Nat.card (R a) = (p^a)^d)
    (hc : ∀ a, 0 < a → IsUnit (atOrigin p (c a) - (atOrigin p (c a))^p))
    (s : ∀ a, 0 < a → TowerCoordinates p a i xs ys zs (c a) (b a)) :
    (∀ a, 0 < a → SmithCoordinates p a (raiseEntries xs)
      (blockMap (iterLift p X (i+1)) (iterLift p (tangentSeed p (c a) (b a)) (i+1)) * ·)) ∧
    (raiseEntries xs).Perm (List.replicate (d*(p^(i+1)-p^i)) (some 1) ++
      raiseEntries (raiseEntries zs)) := by
  have r := lifted_recursion hp (pow_pos hp.pos i) xs ys zs
    (fun a => iterLift p (X (R := R a)) i)
    (fun a => iterLift p (tangentSeed p (c a) (b a)) i)
    (fun a => (c a)^(p^i)) (fun a => middleAt p (c a) (b a) i)
    (fun a ha => (s a ha).toInput hp hi (nil a ha) (size a ha) _ _ (hc a ha))
  refine ⟨?_,?_⟩
  · intro a ha
    rw [iterLift_step,iterLift_step]
    exact r.1 a ha
  · rw [pow_succ']
    exact r.2
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {p a : ℕ}

/-- No restriction on the tangent, or on the characteristic of R. -/
theorem iter_monomial (hp : p.Prime) (i : ℕ) :
    ∃ v : PowerSeries R, iterLift p X i = X^(p^i) + (p:PowerSeries R)*v := by
  induction i with
  | zero => exact ⟨0,by simp [iterLift_zero]⟩
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih
    let t := iterLift p (X (R := R)) i
    have hd : (p:PowerSeries R) ∣ t^p - (X^(p^i))^p := by
      rw [← geom_sum₂_mul]
      exact dvd_mul_of_dvd_right ⟨v,by dsimp [t]; rw [hv]; ring⟩ _
    obtain ⟨u,hu⟩ := hd
    refine ⟨u+t*(1+t*binTail p t),?_⟩
    rw [iterLift_step,bin_expansion hp,pow_succ,pow_mul]
    change t^p + (p:PowerSeries R)*t*(1+t*binTail p t) = _
    rw [sub_eq_iff_eq_add.mp hu]
    ring

theorem middle_symbol (hp : p.Prime) (c : PowerSeries R) (b : R) (i : ℕ) :
    (∀ j < p^i, (p:R) ∣ coeff j (middleAt p c b (i+1))) ∧
    Ideal.Quotient.mk (Ideal.span {(p:R)}) (coeff (p^i) (middleAt p c b (i+1))) =
        (atOrigin p c - (atOrigin p c)^p)^(p^i) := by
  let f : PowerSeries R := iterLift p X i
  let g := iterLift p (tangentSeed p c b) i
  let k := c^(p^i)
  let D := middleAt p c b i
  let E := dividedU p f g k D
  obtain ⟨v,hv⟩ := iter_monomial (R := R) hp i
  have hf : atOrigin p f = 0 := by
    have hx : atOrigin p (X (R := R)) = 0 := by
      simp [atOrigin]
    dsimp [f]
    rw [hv,map_add,map_pow,hx,zero_pow (pow_pos hp.pos i).ne',map_mul,map_natCast,scalar_zero]
    ring
  have he : atOrigin p E = (atOrigin p c - (atOrigin p c)^p)^(p^i) := by
    rw [(divided_residue (atOrigin p) hp.two_le (scalar_zero p) f g k D
      (seed_relation hp c b i) hf).2.1]
    unfold k
    rw [map_pow,prime_difference_power hp (scalar_zero p),← pow_mul,
      Nat.mul_comm (p^i) p,pow_mul]
  let V := v*E + D*dividedA p g D
  have h : middleAt p c b (i+1) = X^(p^i)*E + PowerSeries.C (p:R)*V := by
    change f*E + (p:PowerSeries R)*D*dividedA p g D = _
    rw [map_natCast,show f = _ from hv]
    unfold V
    ring
  rw [h]
  constructor
  · intro j hj
    rw [map_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_right (by omega),zero_add]
    exact dvd_mul_right _ _
  · rw [map_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply,map_add,map_mul,map_natCast,scalar_zero,zero_mul,add_zero]
    exact he

theorem middle_criterion (hp : p.Prime) (nil : (p:R)^a = 0) (c : PowerSeries R)
    (b : R) (i : ℕ) : InitialOrder (p:R) (p^i) (middleAt p c b (i+1)) ↔
      IsUnit (atOrigin p c - (atOrigin p c)^p) := by
  refine ⟨fun h => ?_,fun hc => middle_order hp nil c b hc i⟩
  have e := h.1.map (Ideal.Quotient.mk (Ideal.span {(p:R)}))
  rw [(middle_symbol hp c b i).2] at e
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos hp.pos i).ne'
  rw [hj,pow_succ'] at e
  exact isUnit_of_mul_isUnit_left e
end


/-! Reduction by one digit. The sizes of kernels are computed before
choosing any Smith coordinates on the intermediate quotients. -/
section
variable {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B}

noncomputable def fibreSplit (sur : Function.Surjective π) (P : B → Prop) :
    {x : A // P (π x)} ≃ {z : A // π z = 0} × {y : B // P y} where
  toFun x := (⟨x.val - Function.surjInv sur (π x.val),by
    rw [map_sub,Function.surjInv_eq sur,sub_self]⟩,⟨π x.val,x.property⟩)
  invFun z := ⟨z.1.val + Function.surjInv sur z.2.val,by
    rw [map_add,z.1.property,zero_add,Function.surjInv_eq sur]
    exact z.2.property⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      change z.1.val + Function.surjInv sur z.2.val -
        Function.surjInv sur (π (z.1.val + Function.surjInv sur z.2.val)) = z.1.val
      rw [map_add,z.1.property,zero_add,Function.surjInv_eq sur,add_sub_cancel_right]
    · apply Subtype.ext
      change π (z.1.val + Function.surjInv sur z.2.val) = z.2.val
      rw [map_add,z.1.property,zero_add,Function.surjInv_eq sur]

theorem fibre_size (sur : Function.Surjective π) :
    Nat.card A = Nat.card {z : A // π z = 0} * Nat.card B := by
  let e : {x : A // True} ≃ A := ⟨Subtype.val,fun x => ⟨x,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  let f : {x : B // True} ≃ B := ⟨Subtype.val,fun x => ⟨x,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  have h := Nat.card_congr (fibreSplit sur (fun _ => True))
  rw [Nat.card_prod,Nat.card_congr e,Nat.card_congr f] at h
  exact h

theorem reduction_kernel {p : ℕ} (sur : Function.Surjective π)
    (ann : ∀ z, (p:A)*z = 0 ↔ π z = 0) (l : A) :
    Nat.card {x : A // (p*l)*x = 0} =
      Nat.card {z : A // π z = 0} * Nat.card {y : B // π l*y = 0} := by
  let e : {x : A // (p*l)*x = 0} ≃ {x : A // π l * π x = 0} :=
    Equiv.subtypeEquivRight fun x => by rw [mul_assoc,ann,map_mul]
  rw [Nat.card_congr (e.trans (fibreSplit sur (fun y => π l*y = 0))),Nat.card_prod]
end

section
open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S] {p a d w : ℕ}
variable (π : R →+* S) (h : PowerSeries R)

noncomputable def blockReduction :
    SeriesBlock h →+* SeriesBlock (PowerSeries.map π h) :=
  Ideal.Quotient.lift (Ideal.span {h}) ((blockMap (PowerSeries.map π h)).comp (PowerSeries.map π))
    (by
      intro z hz
      obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hz
      apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      exact ⟨PowerSeries.map π v,by rw [hv,map_mul]⟩)

theorem blockReduction_mk (z : PowerSeries R) :
    blockReduction π h (blockMap h z) =
      blockMap (PowerSeries.map π h) (PowerSeries.map π z) := rfl

theorem blockReduction_surj (sur : Function.Surjective π) :
    Function.Surjective (blockReduction π h) := by
  intro y
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨v,rfl⟩ := PowerSeries.map_surjective π sur z
  exact ⟨blockMap h v,hz⟩

theorem blockReduction_short (x : Fin w → R) :
    blockReduction π h (shortMap w h x) =
      shortMap w (PowerSeries.map π h) (fun j => π (x j)) := by
  have e : PowerSeries.map π (shortSeries w x) = shortSeries w (fun j => π (x j)) := by
    apply PowerSeries.ext
    intro i
    rw [coeff_map]
    simp only [shortSeries,LinearMap.coe_mk,AddHom.coe_mk,coeff_mk]
    split <;> simp
  change blockReduction π h (blockMap h (shortSeries w x)) =
    blockMap (PowerSeries.map π h) (shortSeries w (fun j => π (x j)))
  rw [blockReduction_mk,e]

theorem InitialOrder.project (ord : InitialOrder (p:R) w h) :
    InitialOrder (p:S) w (PowerSeries.map π h) := by
  constructor
  · rw [coeff_map]
    exact ord.1.map π
  · intro i hi
    rw [coeff_map,← map_natCast π]
    exact map_dvd π (ord.2 i hi)
end

section
open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S] {p a d w : ℕ}
variable {h : PowerSeries R}

theorem block_card (nil : (p:R)^a = 0) (ord : InitialOrder (p:R) w h) :
    Nat.card (SeriesBlock h) = (Nat.card R)^w := by
  rw [← Nat.card_congr (remainderBasis nil ord).toEquiv,Nat.card_fun,Nat.card_fin]

theorem blockReduction_ann (π : R →+* S) (ann : ∀ z, (p:R)*z = 0 ↔ π z = 0)
    (nil : (p:R)^(a+1) = 0) (nil' : (p:S)^a = 0) (ord : InitialOrder (p:R) w h)
    (x : SeriesBlock h) : (p:SeriesBlock h)*x = 0 ↔ blockReduction π h x = 0 := by
  obtain ⟨v,rfl⟩ := (short_bijective nil ord).2 x
  have u := (short_bijective nil ord).1
  have t := (short_bijective nil' (ord.project π h)).1
  have ep : (p:SeriesBlock h)*shortMap w h v = shortMap w h ((p:R) • v) := by
    rw [map_smul,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
  rw [ep,blockReduction_short,← map_zero (shortMap w h),
    ← map_zero (shortMap w (PowerSeries.map π h)),u.eq_iff,t.eq_iff,funext_iff,funext_iff]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,ann]

noncomputable def blockCount (h l : PowerSeries R) :=
  Nat.card {x : SeriesBlock h // blockMap h l*x = 0}

theorem block_lift (hp : 0 < p) (π : R →+* S) (sur : Function.Surjective π)
    (ann : ∀ z, (p:R)*z = 0 ↔ π z = 0)
    (nil : (p:R)^(a+1) = 0) (nil' : (p:S)^a = 0)
    (size : Nat.card R = (p^(a+1))^d) (size' : Nat.card S = (p^a)^d)
    (ord : InitialOrder (p:R) w h) (l : PowerSeries R) :
    blockCount h ((p:PowerSeries R)*l) =
      p^(d*w) * blockCount (PowerSeries.map π h) (PowerSeries.map π l) := by
  have sur' := blockReduction_surj π h sur
  have fibre : Nat.card {z // blockReduction π h z = 0} = p^(d*w) := by
    have e := fibre_size sur'
    rw [block_card nil ord,block_card nil' (ord.project π h),size,size'] at e
    apply Nat.mul_right_cancel (show 0 < ((p^a)^d)^w from
      pow_pos (pow_pos (pow_pos hp _) _) _)
    rw [← e,pow_succ',mul_pow,mul_pow,pow_mul p d w]
  unfold blockCount
  rw [map_mul,map_natCast,reduction_kernel sur' (blockReduction_ann π ann nil nil' ord),
    fibre,blockReduction_mk]

theorem block_exchange {l : PowerSeries R} {v : ℕ}
    (nil : (p:R)^a = 0) (oh : InitialOrder (p:R) w h) (ol : InitialOrder (p:R) v l) :
    blockCount h l = blockCount l h :=
  Nat.card_congr (exchangeEquiv (series_principal nil oh) (series_principal nil ol))

theorem block_associate {l z : PowerSeries R} (u : (PowerSeries R)ˣ)
    (eq : h ∣ l-(u:PowerSeries R)*z) : blockCount h l = blockCount h z := by
  have e : blockMap h (l-(u:PowerSeries R)*z) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr eq
  rw [map_sub,map_mul,sub_eq_zero] at e
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [e,mul_assoc]
  exact (u.isUnit.map (blockMap h)).mul_right_eq_zero
end

section
open PowerSeries
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {p a d q w : ℕ} {π : R →+* S} {σ : S →+* T}

/-- A surjection from precision a+1 to a. The target may be the zero ring. -/
def DigitDrop (p a d : ℕ) (π : R →+* S) : Prop :=
  Function.Surjective π ∧ (∀ z, (p:R)*z = 0 ↔ π z = 0) ∧
  (p:R)^(a+1) = 0 ∧ Nat.card R = (p^(a+1))^d ∧ Nat.card S = (p^a)^d

theorem DigitDrop.nil (r : DigitDrop p a d π) : (p:S)^a = 0 := by
  rw [← map_natCast π,← map_pow,← r.2.1,← pow_succ']
  exact r.2.2.1

theorem DigitDrop.lift {h : PowerSeries R} (r : DigitDrop p a d π)
    (hp : 0 < p) (ord : InitialOrder (p:R) w h) (l : PowerSeries R) :
    blockCount h ((p:PowerSeries R)*l) =
      p^(d*w) * blockCount (PowerSeries.map π h) (PowerSeries.map π l) :=
  block_lift hp π r.1 r.2.1 r.2.2.1 r.nil r.2.2.2.1 r.2.2.2.2 ord l

theorem block_project_associate (π : R →+* S) {h l z : PowerSeries R} (u : PowerSeries R)
    (hu : IsUnit u) (e : h ∣ l-u*z) :
    blockCount (PowerSeries.map π h) (PowerSeries.map π l) =
      blockCount (PowerSeries.map π h) (PowerSeries.map π z) := by
  have e' := map_dvd (PowerSeries.map π) e
  rw [map_sub,map_mul] at e'
  exact block_associate (hu.map (PowerSeries.map π)).unit e'

theorem double_drop (hp : 0 < p) (r : DigitDrop p (a+1) d π) (s : DigitDrop p a d σ)
    {F H f g G : PowerSeries R}
    (oF : InitialOrder (p:R) q F) (oH : InitialOrder (p:R) w H)
    (of' : InitialOrder (p:R) w f)
    (eG : F ∣ G-(p:PowerSeries R)*H) (u v : PowerSeries R)
    (hu : IsUnit u) (hv : IsUnit v)
    (eF : H ∣ F-u*((p:PowerSeries R)*f)) (eH : f ∣ H-v*g) :
    blockCount F G = p^(d*(q+w)) *
      blockCount (PowerSeries.map σ (PowerSeries.map π f)) (PowerSeries.map σ (PowerSeries.map π g)) := by
  have hF := oF.project π F
  have hH := oH.project π H
  have hG : blockCount F G = blockCount F ((p:PowerSeries R)*H) :=
    block_associate 1 (by simpa using eG)
  have e := map_dvd (PowerSeries.map π) eH
  rw [map_sub,map_mul] at e
  rw [hG,r.lift hp oF,block_exchange r.nil hF hH,
    block_project_associate π u hu eF,map_mul,map_natCast,s.lift hp hH,
    block_exchange s.nil (hH.project σ _) ((of'.project π f).project σ _),
    block_project_associate σ _ (hv.map (PowerSeries.map π)) e,
    ← mul_assoc,← pow_add,← Nat.mul_add]

theorem lifted_kernel (hp : p.Prime) (r : DigitDrop p (a+1) d π) (s : DigitDrop p a d σ)
    (hw : 0 < w) (f g k D : PowerSeries R) (eg : g = k*f+p*D)
    (hf : InitialOrder (p:R) w f)
    (hk : IsUnit (atOrigin p k - (atOrigin p k)^p)) (hD : p = 2 → atOrigin p D = 0) :
    blockCount ((1+f)^p-1) ((1+g)^p-1) = p^(d*(p*w+w)) *
      blockCount (PowerSeries.map σ (PowerSeries.map π f)) (PowerSeries.map σ (PowerSeries.map π g)) := by
  have nil := r.2.2.1
  have hH := divided_order hp nil hw f g k D eg hf hk
  obtain ⟨_,ha,⟨l,hl⟩,e⟩ := divided_units (atOrigin p) hp (scalar_zero p)
    (origin_lift_unit nil) f g k D eg (hf.at_zero hw) hk hD
  apply double_drop hp.pos r s (hf.next hp nil) hH hf _ l _ l.isUnit ha hl e
  exact ⟨k^p,by rw [divided_identity hp f g k D eg]; ring⟩
end

section
open PowerSeries
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {p a d i : ℕ} {π : R →+* S} {σ : S →+* T}

noncomputable def tangentCount (p i : ℕ) (c : PowerSeries R) (b : R) :=
  blockCount (iterLift p X i) (iterLift p (tangentSeed p c b) i)

theorem project_lift (π : R →+* S) (p : ℕ) (z : PowerSeries R) (i : ℕ) :
    PowerSeries.map π (iterLift p z i) = iterLift p (PowerSeries.map π z) i := by
  simp only [iterLift,map_sub,map_add,map_pow,map_one]

theorem project_seed (π : R →+* S) (p : ℕ) (c : PowerSeries R) (b : R) :
    PowerSeries.map π (tangentSeed p c b) = tangentSeed p (PowerSeries.map π c) (π b) := by
  simp only [tangentSeed,map_add,map_mul,map_natCast,map_X,map_C]

theorem tangent_kernel (hp : p.Prime) (hi : p = 2 → 0 < i)
    (r : DigitDrop p (a+1) d π) (s : DigitDrop p a d σ)
    (c : PowerSeries R) (b : R) (hc : IsUnit (atOrigin p c - (atOrigin p c)^p)) :
    tangentCount p (i+1) c b = p^(d*(p^(i+1)+p^i)) *
      tangentCount p i (PowerSeries.map σ (PowerSeries.map π c)) (σ (π b)) := by
  have nil := r.2.2.1
  have eq := lifted_kernel hp r s (pow_pos hp.pos i) _ _ _ _ (seed_relation hp c b i)
    (iter_order hp nil i) (slope_power hp c hc i) (fun h => middle_residue hp nil c b (hi h))
  simp only [project_lift,project_seed,map_X] at eq
  unfold tangentCount
  rw [iterLift_step,iterLift_step,pow_succ']
  exact eq

theorem block_vanish {w : ℕ} (nil : (p:R)^a = 0) (h l : PowerSeries R)
    (ord : InitialOrder (p:R) w h) (e : h ∣ l) :
    blockCount h l = (Nat.card R)^w := by
  have z := (series_principal nil ord).2.1 l |>.mpr e
  have k : ∀ x, blockMap h l*x = 0 := by simp [z]
  let v : {x // blockMap h l*x = 0} ≃ SeriesBlock h :=
    ⟨Subtype.val,fun x => ⟨x,k x⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr v).trans (block_card nil ord)

theorem tangent_mod_prime (hp : p.Prime) (hz : (p:R) = 0) (size : Nat.card R = p^d)
    (c : PowerSeries R) (b : R) (i : ℕ) :
    tangentCount p i c b = p^(d*p^i) := by
  have nil : (p:R)^1 = 0 := by rw [pow_one,hz]
  have eq : (p:PowerSeries R) = 0 := by rw [← map_natCast (PowerSeries.C (R := R)),hz,map_zero]
  have hd : iterLift p X i ∣ iterLift p (tangentSeed p c b) i := by
    rw [seed_relation hp c b i,eq,zero_mul,add_zero]
    exact dvd_mul_left _ _
  unfold tangentCount
  rw [block_vanish nil _ _ (iter_order hp nil i) hd,size,← pow_mul]

theorem tangent_precision_zero (p : ℕ) (nil : (p:R)^0 = 0) (c : PowerSeries R)
    (b : R) (i : ℕ) : tangentCount p i c b = 1 := by
  have e : (1:R) = 0 := by simpa using nil
  have z : (1:PowerSeries R) = 0 := by
    rw [← map_one (PowerSeries.C (R := R)),e,map_zero]
  have t : (1:SeriesBlock (iterLift p (X (R := R)) i)) = 0 := by
    rw [← map_one (blockMap _),z,map_zero]
  unfold tangentCount blockCount
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩,⟨0,by rw [mul_zero]⟩⟩
  intro x y
  apply Subtype.ext
  rw [← one_mul x.val,← one_mul y.val,t,zero_mul,zero_mul]
end


/-! Recover the full list over the unramified coefficient ring directly
from the endpoint counts. Its rank is part of the data. -/
theorem recover_with_rank {xs ys : List (Option ℕ)}
    (len : xs.length = ys.length) (eq : ∀ a, truncMass a xs = truncMass a ys) :
    xs.Perm ys := by
  have h : ∀ a, truncMass a (raiseEntries xs) = truncMass a (raiseEntries ys) := by
    rintro (_ | a)
    · simp [truncMass]
    · rw [raise_mass,raise_mass,eq,len]
  have p := truncMass_perm h
  rw [raise_no_units,raise_no_units] at p
  have prev (z : List (Option ℕ)) : (raiseEntries z).map (Option.map Nat.pred) = z := by
    induction z with
    | nil => rfl
    | cons e z ih =>
      unfold raiseEntries at *
      cases e <;> simp [ih]
  simpa only [prev] using p.map (Option.map Nat.pred)

def KernelProfile (p d w : ℕ) (N : ℕ → ℕ) (xs : List (Option ℕ)) : Prop :=
  xs.length = w ∧ ∀ a, N a = p^(d*truncMass a xs)

theorem KernelProfile.unique {p d w : ℕ} {N : ℕ → ℕ} {xs ys : List (Option ℕ)}
    (hp : 2 ≤ p) (hd : 0 < d) (x : KernelProfile p d w N xs) (y : KernelProfile p d w N ys) :
    xs.Perm ys := by
  apply recover_with_rank (x.1.trans y.1.symm)
  intro a
  exact Nat.eq_of_mul_eq_mul_left hd
    (Nat.pow_right_injective hp ((x.2 a).symm.trans (y.2 a)))

def nextProfile (q w : ℕ) (xs : List (Option ℕ)) : List (Option ℕ) :=
  List.replicate (q-w) (some 1) ++ raiseEntries (raiseEntries xs)

theorem nextProfile_length {q w : ℕ} (hle : w ≤ q) {xs : List (Option ℕ)}
    (len : xs.length = w) : (nextProfile q w xs).length = q := by
  simp only [nextProfile,List.length_append,List.length_replicate,raiseEntries,List.length_map,len]
  omega

theorem nextProfile_one {q w : ℕ} (hle : w ≤ q) {xs : List (Option ℕ)}
    (len : xs.length = w) : truncMass 1 (nextProfile q w xs) = q := by
  have e : truncMass 1 (nextProfile q w xs) =
      q-w + truncMass (0+1) (raiseEntries (raiseEntries xs)) := by
    simp [nextProfile,truncMass,List.sum_replicate]
  rw [e,raise_mass]
  have hz : truncMass 0 (raiseEntries xs) = 0 := by simp [truncMass]
  rw [hz]
  simp only [raiseEntries,List.length_map,len]
  omega

theorem nextProfile_two {q w : ℕ} (hle : w ≤ q) {xs : List (Option ℕ)}
    (len : xs.length = w) (a : ℕ) :
    truncMass (a+2) (nextProfile q w xs) = q+w+truncMass a xs := by
  have e : truncMass (a+2) (nextProfile q w xs) =
      q-w + truncMass (a+1+1) (raiseEntries (raiseEntries xs)) := by
    simp [nextProfile,truncMass,List.sum_replicate]
  rw [e,raise_mass,raise_mass]
  simp only [raiseEntries,List.length_map,len]
  omega

theorem KernelProfile.next {p d w q : ℕ} {M N : ℕ → ℕ} {xs : List (Option ℕ)}
    (hle : w ≤ q) (x : KernelProfile p d w N xs)
    (zero : M 0 = 1) (one : M 1 = p^(d*q))
    (step : ∀ a, M (a+2) = p^(d*(q+w)) * N a) :
    KernelProfile p d q M (nextProfile q w xs) := by
  refine ⟨nextProfile_length hle x.1,?_⟩
  rintro (_ | _ | a)
  · simp [zero,truncMass]
  · rw [one,nextProfile_one hle x.1]
  · rw [step,x.2,nextProfile_two hle x.1,Nat.mul_add d (q+w),pow_add]

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d i : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

def TangentTower (p d : ℕ) (π : ∀ a, R (a+1) →+* R a)
    (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a) : Prop :=
  ∀ a, DigitDrop p a d (π a) ∧
    PowerSeries.map (π a) (c (a+1)) = c a ∧ π a (b (a+1)) = b a ∧
    IsUnit (atOrigin p (c (a+1)) - (atOrigin p (c (a+1)))^p)

noncomputable def towerCounts (p i : ℕ) (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a) (a : ℕ) :=
  tangentCount p i (c a) (b a)

theorem TangentTower.zero (s : TangentTower p d π c b) (i : ℕ) :
    towerCounts p i c b 0 = 1 :=
  tangent_precision_zero p (s 0).1.nil _ _ i

theorem TangentTower.one (s : TangentTower p d π c b) (hp : p.Prime) (i : ℕ) :
    towerCounts p i c b 1 = p^(d*p^i) := by
  have r := (s 0).1
  exact tangent_mod_prime hp (by simpa using r.2.2.1)
    (by simpa using r.2.2.2.1) (c 1) (b 1) i

theorem TangentTower.step (s : TangentTower p d π c b) (hp : p.Prime)
    (hi : p = 2 → 0 < i) (a : ℕ) :
    towerCounts p (i+1) c b (a+2) = p^(d*(p^(i+1)+p^i))*towerCounts p i c b a := by
  obtain ⟨r,rc,rb,hc⟩ := s (a+1)
  obtain ⟨t,tc,tb,_⟩ := s a
  unfold towerCounts
  rw [tangent_kernel hp hi r t _ _ hc,rc,rb,tc,tb]

theorem TangentTower.next (s : TangentTower p d π c b) (hp : p.Prime)
    (hi : p = 2 → 0 < i) {xs : List (Option ℕ)}
    (x : KernelProfile p d (p^i) (towerCounts p i c b) xs) :
    KernelProfile p d (p^(i+1)) (towerCounts p (i+1) c b) (nextProfile (p^(i+1)) (p^i) xs) :=
  KernelProfile.next (by rw [pow_succ']; exact Nat.le_mul_of_pos_left _ hp.pos)
    x (s.zero _) (s.one hp _) (s.step hp hi)

theorem tangent_exponents (s : TangentTower p d π c b) (hp : p.Prime) (hd : 0 < d)
    (hi : p = 2 → 0 < i) {xs ys : List (Option ℕ)}
    (x : KernelProfile p d (p^i) (towerCounts p i c b) xs)
    (y : KernelProfile p d (p^(i+1)) (towerCounts p (i+1) c b) ys) :
    ys.Perm (List.replicate ((p-1)*p^i) (some 1) ++ raiseEntries (raiseEntries xs)) := by
  have h := y.unique hp.two_le hd (s.next hp hi x)
  unfold nextProfile at h
  rw [Nat.sub_mul,one_mul,← pow_succ']
  exact h
end

/-- The coefficient ring list, including a possibly infinite last exponent.
The entries with age j have multiplicity (p-1)p^(k-j-1). -/
def towerList (p k : ℕ) (e : Option ℕ) : List (Option ℕ) :=
  (List.range k).flatMap (fun j =>
    List.replicate ((p-1)*p^(k-(j+1))) (some (2*j+1))) ++ [e.map (fun v => v+2*k)]

theorem towerList_step (p i : ℕ) (e : Option ℕ) :
    towerList p (i+1) e = nextProfile (p^(i+1)) (p^i) (towerList p i e) := by
  have m : p^(i+1)-p^i = (p-1)*p^i := by rw [Nat.sub_mul,one_mul,← pow_succ']
  have last : e.map (fun v => v+2*(i+1)) =
      ((e.map (fun v => v+2*i)).map Nat.succ).map Nat.succ := by
    cases e with
    | none => rfl
    | some _ => rfl
  simp only [towerList,nextProfile,raiseEntries,m,List.range_succ_eq_map,List.flatMap_cons,
    List.flatMap_map,List.map_append,List.map_flatMap,List.map_replicate,
    Option.map_some,List.map_cons,List.map_nil,List.append_assoc,last]
  have step : ∀ n : ℕ, 2*(n+1)+1 = (2*n+1).succ.succ := by intro n; omega
  simp only [step,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

theorem towerList_zero (p : ℕ) (e : Option ℕ) : towerList p 0 e = [e] := by
  cases e <;> simp [towerList]

theorem towerList_binary (e : Option ℕ) :
    towerList 2 1 e = [some 1,e.map (fun v => v+2)] := by
  cases e <;> rfl

def repeatedList (d : ℕ) (xs : List (Option ℕ)) :=
  xs.flatMap (fun e => List.replicate d e)

theorem repeated_length (d : ℕ) (xs : List (Option ℕ)) :
    (repeatedList d xs).length = d*xs.length := by
  induction xs with
  | nil => simp [repeatedList]
  | cons e xs ih =>
    unfold repeatedList at *
    rw [List.flatMap_cons,List.length_append,List.length_replicate,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem repeated_mass (a d : ℕ) (xs : List (Option ℕ)) :
    truncMass a (repeatedList d xs) = d*truncMass a xs := by
  induction xs with
  | nil => simp [repeatedList,truncMass]
  | cons e xs ih =>
    unfold repeatedList truncMass at *
    simp only [List.flatMap_cons,List.map_append,List.map_replicate,List.sum_append,
      List.sum_replicate,smul_eq_mul,ih,List.map_cons,List.sum_cons,Nat.mul_add]

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d i : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

def EndpointCoordinates (p d i : ℕ) (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a)
    (xs : List (Option ℕ)) : Prop :=
  ∀ a, 0 < a → SmithCoordinates p a (repeatedList d xs)
    (blockMap (iterLift p X i) (iterLift p (tangentSeed p (c a) (b a)) i) * ·)

theorem EndpointCoordinates.profile {xs : List (Option ℕ)}
    (x : EndpointCoordinates p d i c b xs) (s : TangentTower p d π c b)
    (hp : p.Prime) (hd : 0 < d) :
    KernelProfile p d (p^i) (towerCounts p i c b) xs := by
  have r := (s 0).1
  have len := block_length hp.two_le Nat.one_pos r.2.2.1 (iter_order hp r.2.2.1 i)
    r.2.2.2.1 (x 1 Nat.one_pos)
  rw [repeated_length] at len
  refine ⟨Nat.eq_of_mul_eq_mul_left hd len,?_⟩
  rintro (_ | a)
  · simp [s.zero,truncMass]
  · rw [← repeated_mass]
    exact smith_kernel_card hp.pos (x _ (Nat.succ_pos a))

theorem endpoint_recursion (s : TangentTower p d π c b) (hp : p.Prime) (hd : 0 < d)
    (hi : p = 2 → 0 < i) {xs ys : List (Option ℕ)}
    (x : EndpointCoordinates p d i c b xs) (y : EndpointCoordinates p d (i+1) c b ys) :
    ys.Perm (List.replicate ((p-1)*p^i) (some 1) ++ raiseEntries (raiseEntries xs)) :=
  tangent_exponents s hp hd hi (x.profile s hp hd) (y.profile s hp hd)

theorem TangentTower.propagate (s : TangentTower p d π c b) (hp : p.Prime)
    (hi : p = 2 → 0 < i) {e : Option ℕ}
    (base : KernelProfile p d (p^i) (towerCounts p i c b) (towerList p i e))
    {k : ℕ} (hk : i ≤ k) :
    KernelProfile p d (p^k) (towerCounts p k c b) (towerList p k e) := by
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ j hj ih =>
    rw [towerList_step]
    exact s.next hp (fun ht => (hi ht).trans_le hj) ih

theorem endpoint_closed (s : TangentTower p d π c b) (hp : p.Prime) (hd : 0 < d)
    (hi : p = 2 → 0 < i) {e : Option ℕ}
    (base : KernelProfile p d (p^i) (towerCounts p i c b) (towerList p i e))
    {k : ℕ} (hk : i ≤ k) {xs : List (Option ℕ)} (x : EndpointCoordinates p d k c b xs) :
    xs.Perm (towerList p k e) :=
  (x.profile s hp hd).unique hp.two_le hd (s.propagate hp hi base hk)
end


/-! Scalar kernels from the first nonzero reduction. A nonzero scalar
forces all its annihilators into (p). Multiplication by p then identifies
its kernel with the kernel one digit below. -/
section
variable {A B : Type*} [CommRing A] [CommRing B] {π : A →+* B} {p : ℕ}

noncomputable def scalarCount (z : A) := Nat.card {x : A // z*x = 0}

theorem scalarCount_zero : scalarCount (0:A) = Nat.card A := by
  let v : {x : A // 0*x = 0} ≃ A :=
    ⟨Subtype.val,fun x => ⟨x,zero_mul x⟩,fun _ => rfl,fun _ => rfl⟩
  exact Nat.card_congr v

theorem digit_eq (ann : ∀ z, (p:A)*z = 0 ↔ π z = 0) (x y : A) :
    (p:A)*x = (p:A)*y ↔ π x = π y := by
  rw [← sub_eq_zero,← mul_sub,ann,map_sub,sub_eq_zero]

theorem scalar_drop (sur : Function.Surjective π) (ann : ∀ z, (p:A)*z = 0 ↔ π z = 0)
    (locality : ∀ z : A, IsUnit z ∨ (p:A) ∣ z) (z : A) (hz : z ≠ 0) :
    scalarCount z = scalarCount (π z) := by
  let F : {x : B // π z*x = 0} → {x : A // z*x = 0} :=
    fun x => ⟨(p:A)*Function.surjInv sur x.val,by
      rw [mul_left_comm,ann,map_mul,Function.surjInv_eq sur]
      exact x.property⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y e
      have ee := congrArg Subtype.val e
      change (p:A)*Function.surjInv sur x.val = (p:A)*Function.surjInv sur y.val at ee
      rw [digit_eq ann,Function.surjInv_eq sur,Function.surjInv_eq sur] at ee
      exact Subtype.ext ee
    · intro x
      have h : (p:A) ∣ x.val := by
        rcases locality x.val with u | h
        · exact False.elim (hz (u.mul_left_eq_zero.mp x.property))
        · exact h
      obtain ⟨v,hv⟩ := h
      have hv' : π z * π v = 0 := by
        rw [← map_mul,← ann,mul_left_comm,← hv]
        exact x.property
      refine ⟨⟨π v,hv'⟩,Subtype.ext ?_⟩
      change (p:A)*Function.surjInv sur (π v) = x.val
      rw [hv,digit_eq ann,Function.surjInv_eq sur]
  exact (Nat.card_congr (Equiv.ofBijective F hF)).symm
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
variable {x : ∀ a, R a} {p d : ℕ}

/-- None denotes vanishing to all orders. -/
noncomputable def scalarDepth (x : ∀ a, R a) : Option ℕ := by
  classical
  exact if h : ∃ n, x (n+1) ≠ 0 then some (Nat.find h) else none

theorem zero_below (compat : ∀ a, π a (x (a+1)) = x a)
    {m n : ℕ} (le : m ≤ n) (hn : x n = 0) : x m = 0 := by
  induction n,le using Nat.le_induction with
  | base => exact hn
  | succ n _ ih =>
    apply ih
    rw [← compat n,hn,map_zero]

theorem scalarDepth_spec (compat : ∀ a, π a (x (a+1)) = x a) (x0 : x 0 = 0) (a : ℕ) :
    x a = 0 ↔ a ≤ (scalarDepth x).getD a := by
  classical
  unfold scalarDepth
  split
  · next h =>
    simp only [Option.getD_some]
    constructor
    · intro hz
      by_contra! hn
      exact Nat.find_spec h (zero_below compat hn hz)
    · intro le
      cases a with
      | zero => exact x0
      | succ a =>
        by_contra hn
        have v := Nat.find_min' h hn
        omega
  · next h =>
    simp only [Option.getD_none,le_refl,iff_true]
    cases a with
    | zero => exact x0
    | succ a => exact of_not_not (fun hn => h ⟨a,hn⟩)
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
variable {p d : ℕ}

def UnitOrMultiple (p : ℕ) (R : ℕ → Type*) [∀ a, CommRing (R a)] : Prop :=
  ∀ a, ∀ z : R (a+1), IsUnit z ∨ (p:R (a+1)) ∣ z

theorem precision_zero_eq (s : DigitDrop p 0 d (π 0)) (x : R 0) : x = 0 := by
  have e : (1:R 0) = 0 := by simpa using s.nil
  rw [← one_mul x,e,zero_mul]

theorem scalar_tower (s : ∀ a, DigitDrop p a d (π a)) (loc : UnitOrMultiple p R)
    (x : ∀ a, R a) (compat : ∀ a, π a (x (a+1)) = x a) (a : ℕ) :
    scalarCount (x a) = p^(d*min a ((scalarDepth x).getD a)) := by
  have x0 := precision_zero_eq (π := π) (s 0) (x 0)
  induction a with
  | zero =>
    rw [x0,scalarCount_zero,(s 0).2.2.2.2]
    simp
  | succ a ih =>
    have e := scalarDepth_spec compat x0 (a+1)
    by_cases hz : x (a+1) = 0
    · rw [hz,scalarCount_zero,(s a).2.2.2.1,min_eq_left (e.mp hz),← pow_mul,Nat.mul_comm (a+1)]
    · rw [scalar_drop (s a).1 (s a).2.1 (loc a) _ hz,compat,ih]
      have h := mt e.mpr hz
      have low : min a ((scalarDepth x).getD a) =
          min (a+1) ((scalarDepth x).getD (a+1)) := by
        cases hd : scalarDepth x <;>
          rw [hd] at h <;> simp only [Option.getD_some,Option.getD_none] at h ⊢ <;> omega
      rw [low]
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {p a : ℕ} {h : PowerSeries R}

noncomputable def constantIn (h : PowerSeries R) : R →+* SeriesBlock h :=
  (blockMap h).comp PowerSeries.C

theorem short_constant (x : Fin 1 → R) : shortSeries 1 x = PowerSeries.C (x 0) := by
  apply PowerSeries.ext
  intro j
  cases j with
  | zero => exact (low_short x 0).trans (by simp)
  | succ j => simp [shortSeries]

theorem rank_one_bijective (nil : (p:R)^a = 0) (oh : InitialOrder (p:R) 1 h) :
    Function.Bijective (constantIn h) := by
  have e (x : Fin 1 → R) : shortMap 1 h x = constantIn h (x 0) := by
    change blockMap h (shortSeries 1 x) = _
    rw [short_constant]
    rfl
  have s := short_bijective nil oh
  constructor
  · intro x y eq
    have t : (fun _ : Fin 1 => x) = fun _ => y :=
      s.1 (by rw [e,e]; exact eq)
    exact congrFun t 0
  · intro z
    obtain ⟨x,hx⟩ := s.2 z
    exact ⟨x 0,(e x).symm.trans hx⟩

theorem rank_one_kernel (nil : (p:R)^a = 0) (oh : InitialOrder (p:R) 1 h)
    (g : PowerSeries R) (z : R) (hz : blockMap h g = constantIn h z) :
    blockCount h g = scalarCount z := by
  let e := Equiv.ofBijective (constantIn h) (rank_one_bijective nil oh)
  have spec (x : R) : z*x = 0 ↔ blockMap h g * e x = 0 := by
    have iff := (rank_one_bijective nil oh).1.eq_iff (a := z*x) (b := 0)
    rw [hz,← iff,map_mul,map_zero]
    rfl
  exact (Nat.card_congr (Equiv.subtypeEquiv e spec)).symm

theorem tangent_initial (hp : p.Prime) (nil : (p:R)^a = 0) (c : PowerSeries R) (b : R) :
    tangentCount p 0 c b = scalarCount ((p:R)*b) := by
  have oh := iter_order hp nil 0
  rw [iterLift_zero,pow_zero] at oh
  unfold tangentCount
  rw [iterLift_zero,iterLift_zero]
  apply rank_one_kernel nil oh
  have z : blockMap (X (R := R)) X = 0 := (series_principal nil oh).2.1 X |>.mpr dvd_rfl
  unfold tangentSeed constantIn
  rw [map_add,map_mul,z,mul_zero,zero_add,RingHom.comp_apply,map_mul (PowerSeries.C (R := R)),
    map_natCast]
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

/-- The depth of B-1, where B = 1 + pb. -/
noncomputable def originDepth (p : ℕ) (b : ∀ a, R a) :=
  scalarDepth (fun a => (p:R a)*b a)

theorem TangentTower.initial (s : TangentTower p d π c b) (hp : p.Prime)
    (loc : UnitOrMultiple p R) :
    KernelProfile p d (p^0) (towerCounts p 0 c b) (towerList p 0 (originDepth p b)) := by
  have compat (a : ℕ) : π a ((p:R (a+1))*b (a+1)) = (p:R a)*b a := by
    rw [map_mul,map_natCast,(s a).2.2.1]
  rw [towerList_zero,pow_zero]
  refine ⟨rfl,?_⟩
  intro a
  unfold towerCounts
  rw [tangent_initial hp (s a).1.nil]
  simp only [truncMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,originDepth]
  exact scalar_tower (π := π) (fun i => (s i).1) loc (fun i => (p:R i)*b i) compat a

theorem odd_tangent_counts (s : TangentTower p d π c b) (hp : p.Prime) (odd : p ≠ 2)
    (loc : UnitOrMultiple p R) (k : ℕ) :
    KernelProfile p d (p^k) (towerCounts p k c b) (towerList p k (originDepth p b)) :=
  s.propagate hp (fun he => (odd he).elim) (s.initial hp loc) (Nat.zero_le k)

theorem odd_tangent_exponents (s : TangentTower p d π c b) (hp : p.Prime)
    (hd : 0 < d) (odd : p ≠ 2) (loc : UnitOrMultiple p R)
    {k : ℕ} {xs : List (Option ℕ)} (x : EndpointCoordinates p d k c b xs) :
    xs.Perm (towerList p k (originDepth p b)) :=
  (x.profile s hp hd).unique hp.two_le hd (odd_tangent_counts s hp odd loc k)
end

/-! Lifting the residue field unit criterion uses just adjacent reductions. -/
section
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {p d a : ℕ} {π : R →+* S} {σ : S →+* T}

theorem DigitDrop.size (r : DigitDrop p a d π) (hp : 0 < p) :
    Nat.card {z : R // π z = 0} = p^d := by
  apply Nat.mul_right_cancel (show 0 < Nat.card S by
    rw [r.2.2.2.2]; exact pow_pos (pow_pos hp _) _)
  rw [← fibre_size r.1,r.2.2.2.1,r.2.2.2.2,pow_succ',mul_pow]

theorem DigitDrop.divides (r : DigitDrop p (a+1) d π) (s : DigitDrop p a d σ)
    (hp : 0 < p) (x : R) (hx : π x = 0) : (p:R) ∣ x := by
  let L : {y : S // σ y = 0} → {z : R // π z = 0} :=
    fun y => ⟨(p:R)*Function.surjInv r.1 y.val,by
      rw [map_mul,map_natCast,Function.surjInv_eq r.1,s.2.1]
      exact y.property⟩
  have inj : Function.Injective L := by
    intro y z e
    have h := congrArg Subtype.val e
    change (p:R)*Function.surjInv r.1 y.val = (p:R)*Function.surjInv r.1 z.val at h
    rw [digit_eq r.2.1,Function.surjInv_eq r.1,Function.surjInv_eq r.1] at h
    exact Subtype.ext h
  let _ : Finite {z : R // π z = 0} := Nat.finite_of_card_ne_zero
    (by rw [r.size hp]; exact (pow_pos hp _).ne')
  have bij := (Nat.bijective_iff_injective_and_card L).mpr
    ⟨inj,(s.size hp).trans (r.size hp).symm⟩
  obtain ⟨y,hy⟩ := bij.2 ⟨x,hx⟩
  exact ⟨Function.surjInv r.1 y.val,(congrArg Subtype.val hy).symm⟩

theorem DigitDrop.locality (r : DigitDrop p (a+1) d π) (s : DigitDrop p a d σ)
    (hp : 0 < p) (loc : ∀ y : S, IsUnit y ∨ (p:S) ∣ y) (x : R) :
    IsUnit x ∨ (p:R) ∣ x := by
  rcases loc (π x) with h | ⟨y,hy⟩
  · left
    obtain ⟨v,hv⟩ := r.1 (↑(h.unit⁻¹))
    have hz : π (x*v-1) = 0 := by
      rw [map_sub,map_mul,map_one,hv,sub_eq_zero]
      exact h.unit.mul_inv
    obtain ⟨t,ht⟩ := r.divides s hp _ hz
    have hn : IsNilpotent (x*v-1) := ⟨a+2,by rw [ht,mul_pow,r.2.2.1,zero_mul]⟩
    apply isUnit_of_mul_isUnit_left (y := v)
    rw [show x*v = 1+(x*v-1) by ring]
    exact hn.isUnit_one_add
  · right
    obtain ⟨v,hv⟩ := r.1 y
    have hz : π (x-p*v) = 0 := by rw [map_sub,map_mul,map_natCast,hv,hy,sub_self]
    obtain ⟨t,ht⟩ := r.divides s hp _ hz
    exact ⟨t+v,by rw [mul_add,← ht,sub_add_cancel]⟩
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

theorem tower_locality (s : ∀ a, DigitDrop p a d (π a)) (hp : 0 < p)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) : UnitOrMultiple p R := by
  intro a
  induction a with
  | zero =>
    intro x
    by_cases h : x = 0
    · exact Or.inr (by rw [h]; exact dvd_zero _)
    · exact Or.inl (field x h)
  | succ a ih => exact (s (a+1)).locality (s a) hp ih

theorem odd_tower (s : TangentTower p d π c b) (hp : p.Prime) (odd : p ≠ 2)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (k : ℕ) :
    KernelProfile p d (p^k) (towerCounts p k c b) (towerList p k (originDepth p b)) :=
  odd_tangent_counts s hp odd (tower_locality (π := π) (fun a => (s a).1) hp.pos field) k

theorem odd_endpoint_closed (s : TangentTower p d π c b) (hp : p.Prime) (hd : 0 < d)
    (odd : p ≠ 2) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) {k : ℕ}
    {xs : List (Option ℕ)} (x : EndpointCoordinates p d k c b xs) :
    xs.Perm (towerList p k (originDepth p b)) :=
  (x.profile s hp hd).unique hp.two_le hd (odd_tower s hp odd field k)
end


/-! First positive dyadic index. Use only the samples at 0 and -2 and
reduce to a single scalar, including when the scalar vanishes. -/
section
open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S] {a : ℕ}

theorem linear_order (nil : (2:R)^a = 0) (u z : R) (hu : IsUnit u) (hz : (2:R) ∣ z) :
    InitialOrder (2:R) 1 (PowerSeries.C z + PowerSeries.C u * X) := by
  obtain ⟨b,hb⟩ := hz
  have h := order_from_split (p := 2) nil 1 (PowerSeries.C u) (PowerSeries.C b)
    (hu.map PowerSeries.C)
  rw [hb,map_mul,map_ofNat,add_comm,mul_comm (PowerSeries.C u)]
  simpa only [pow_one,Nat.cast_ofNat] using h

theorem sample_order (nil : (2:R)^a = 0) :
    InitialOrder (2:R) 1 (X+2) := by
  have h := linear_order nil 1 2 isUnit_one dvd_rfl
  rw [map_ofNat,map_one,one_mul,add_comm] at h
  exact h

theorem sample_unique (nil : (2:R)^a = 0) (c : PowerSeries R) :
    ∃! t : R, X+2 ∣ c-PowerSeries.C t := by
  have ord := sample_order nil
  have bij := rank_one_bijective (p := 2) nil ord
  have pr := series_principal nil ord
  have eq (t : R) : X+2 ∣ c-PowerSeries.C t ↔ blockMap (X+2) c = constantIn (X+2) t := by
    rw [← pr.2.1,map_sub,sub_eq_zero]; rfl
  obtain ⟨t,ht⟩ := bij.2 (blockMap (X+2) c)
  refine ⟨t,(eq _).mpr ht.symm,?_⟩
  intro y hy
  exact bij.1 (((eq _).mp hy).symm.trans ht.symm)

theorem sample_origin (c : PowerSeries R) (t : R) (ht : X+2 ∣ c-PowerSeries.C t) :
    atOrigin 2 c = Ideal.Quotient.mk (Ideal.span {(2:R)}) t := by
  obtain ⟨v,hv⟩ := ht
  have e := congrArg (atOrigin 2) hv
  have ex : atOrigin 2 (X (R := R)) = 0 := by simp [atOrigin]
  have z : (2:ModScalar R 2) = 0 := scalar_zero 2
  rw [map_sub,map_mul,map_add,map_ofNat,ex,z,zero_add,zero_mul,sub_eq_zero] at e
  rw [e]
  simp [atOrigin]

noncomputable def binaryA (b : R) := 2*b*(1+b)
noncomputable def binaryE (b t : R) := t*(1+2*b-t)
noncomputable def binaryScalar (b t : R) := 4*b*(1+b)*(b-t)*(1+b-t)

theorem binaryE_unit (nil : (2:R)^a = 0) (c : PowerSeries R) (b t : R)
    (ht : X+2 ∣ c-PowerSeries.C t) (hc : IsUnit (atOrigin 2 c - (atOrigin 2 c)^2)) :
    IsUnit (binaryE b t) := by
  rw [sample_origin c t ht] at hc
  apply scalar_lift_unit (p := 2) nil
  have z : (2:ModScalar R 2) = 0 := scalar_zero 2
  unfold binaryE
  rw [map_mul,map_sub,map_add,map_one,map_mul,map_ofNat,z,zero_mul,add_zero]
  rw [mul_sub,mul_one,← sq]
  exact hc

theorem binary_product (b t : R) :
    binaryA b * (binaryA b - 2*binaryE b t) = binaryScalar b t := by
  unfold binaryA binaryE binaryScalar
  ring

noncomputable def binaryLinear (b t : R) : PowerSeries R :=
  PowerSeries.C (binaryA b) + PowerSeries.C (binaryE b t) * X

theorem binary_order (nil : (2:R)^a = 0) (b t : R) (he : IsUnit (binaryE b t)) :
    InitialOrder (2:R) 1 (binaryLinear b t) :=
  linear_order nil _ _ he ⟨b*(1+b),by unfold binaryA; ring⟩
end

section
open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S] {a d : ℕ} {π : R →+* S}

theorem binary_cyclic :
    iterLift 2 (X (R := R)) 1 = X*(X+2) := by
  unfold iterLift
  rw [pow_one]
  ring

theorem binary_linearization (c : PowerSeries R) (b t : R)
    (ht : X+2 ∣ c-PowerSeries.C t) :
    iterLift 2 (X (R := R)) 1 ∣
      iterLift 2 (tangentSeed 2 c b) 1 - 2*binaryLinear b t := by
  obtain ⟨v,hv⟩ := ht
  rw [binary_cyclic]
  refine ⟨PowerSeries.C t ^ 2 + 2*(1 + 2*PowerSeries.C b + X*PowerSeries.C t)*v +
    X*(X+2)*v^2,?_⟩
  unfold iterLift tangentSeed binaryLinear binaryA binaryE
  rw [sub_eq_iff_eq_add.mp hv,pow_one]
  simp only [map_add,map_mul,map_one,map_sub,map_ofNat,Nat.cast_ofNat]
  ring

theorem binary_linear_kernel (nil : (2:R)^a = 0) (b t : R) (he : IsUnit (binaryE b t)) :
    blockCount (iterLift 2 X 1) (binaryLinear b t) = scalarCount (binaryScalar b t) := by
  have ord := binary_order nil b t he
  have oh := iter_order Nat.prime_two nil 1
  have u : IsUnit (PowerSeries.C (binaryE b t)^2) := (he.map PowerSeries.C).pow _
  have dv : binaryLinear b t ∣ PowerSeries.C (binaryScalar b t) -
      (↑u.unit : PowerSeries R) * iterLift 2 X 1 := by
    refine ⟨PowerSeries.C (binaryA b)-PowerSeries.C (binaryE b t)*X-
      2*PowerSeries.C (binaryE b t),?_⟩
    rw [← binary_product,map_mul,map_sub,map_mul,map_ofNat,u.unit_spec,binary_cyclic]
    unfold binaryLinear
    ring
  rw [block_exchange (p := 2) nil oh ord,← block_associate u.unit dv]
  exact rank_one_kernel (p := 2) nil ord _ _ rfl

theorem binary_project (π : R →+* S) (b t : R) :
    PowerSeries.map π (binaryLinear b t) = binaryLinear (π b) (π t) := by
  simp only [binaryLinear,binaryA,binaryE,map_add,map_mul,map_sub,map_C,map_X,map_one,map_ofNat]

theorem binary_start (s : DigitDrop 2 a d π) (c : PowerSeries R) (b t : R)
    (ht : X+2 ∣ c-PowerSeries.C t) (hc : IsUnit (atOrigin 2 c - (atOrigin 2 c)^2)) :
    tangentCount 2 1 c b = 2^(d*2)*scalarCount (binaryScalar (π b) (π t)) := by
  have nil := s.2.2.1
  have he := (binaryE_unit nil c b t ht hc).map π
  have hu : IsUnit (binaryE (π b) (π t)) := by
    simpa only [binaryE,map_add,map_mul,map_sub,map_one,map_ofNat] using he
  have h : blockCount (iterLift 2 X 1) (iterLift 2 (tangentSeed 2 c b) 1) =
      blockCount (iterLift 2 X 1) (2*binaryLinear b t) :=
    block_associate 1 (by simpa using binary_linearization c b t ht)
  unfold tangentCount
  have l := s.lift (by decide) (iter_order Nat.prime_two nil 1) (binaryLinear b t)
  rw [Nat.cast_ofNat,binary_project,project_lift,map_X,pow_one] at l
  rw [h,l]
  exact congrArg (2^(d*2)*·) (binary_linear_kernel s.nil _ _ hu)
end

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

noncomputable def TangentTower.sample (s : TangentTower 2 d π c b) (a : ℕ) : R a :=
  (sample_unique (s a).1.nil (c a)).exists.choose

theorem TangentTower.sample_spec (s : TangentTower 2 d π c b) (a : ℕ) :
    X+2 ∣ c a - PowerSeries.C (s.sample a) :=
  (sample_unique (s a).1.nil (c a)).exists.choose_spec

theorem TangentTower.sample_compat (s : TangentTower 2 d π c b) (a : ℕ) :
    π a (s.sample (a+1)) = s.sample a := by
  have e := map_dvd (PowerSeries.map (π a)) (s.sample_spec (a+1))
  rw [map_add,map_X,map_ofNat,map_sub,map_C,(s a).2.1] at e
  exact (sample_unique (s a).1.nil (c a)).unique e (s.sample_spec a)

noncomputable def TangentTower.signProduct (s : TangentTower 2 d π c b) (a : ℕ) : R a :=
  b a*(1+b a)*(b a-s.sample a)*(1+b a-s.sample a)

theorem TangentTower.sign_compat (s : TangentTower 2 d π c b) (a : ℕ) :
    π a (s.signProduct (a+1)) = s.signProduct a := by
  simp only [TangentTower.signProduct,map_mul,map_sub,map_add,map_one,s.sample_compat,(s a).2.2.1]

theorem TangentTower.binary_kernel (s : TangentTower 2 d π c b) (a : ℕ) :
    towerCounts 2 1 c b (a+2) = 2^(d*3)*scalarCount (2*s.signProduct a) := by
  have r := s (a+1)
  have e := binary_start r.1 (c (a+2)) (b (a+2)) (s.sample (a+2)) (s.sample_spec _) r.2.2.2
  rw [r.2.2.1,s.sample_compat] at e
  have u := (s a).1
  have t := reduction_kernel u.1 u.2.1 (2*s.signProduct (a+1))
  rw [u.size (by decide),map_mul,map_ofNat,s.sign_compat,Nat.cast_ofNat] at t
  have he : binaryScalar (b (a+1)) (s.sample (a+1)) = 2*(2*s.signProduct (a+1)) := by
    unfold binaryScalar TangentTower.signProduct
    ring
  unfold towerCounts
  rw [e,he]
  unfold scalarCount
  rw [t,← mul_assoc,← pow_add,show d*2+d=d*3 by omega]
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

theorem binary_mass (e : Option ℕ) (a : ℕ) :
    truncMass (a+2) (towerList 2 1 e) = 3 + min a (e.getD a) := by
  rw [towerList_binary]
  cases e <;> simp only [truncMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Option.map_some,Option.map_none,Option.getD_some,Option.getD_none] <;> omega

theorem TangentTower.binary_profile (s : TangentTower 2 d π c b)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) :
    KernelProfile 2 d (2^1) (towerCounts 2 1 c b) (towerList 2 1 (originDepth 2 s.signProduct)) := by
  have loc := tower_locality (π := π) (fun a => (s a).1) (by decide) field
  have compat (a : ℕ) : π a ((2:R (a+1))*s.signProduct (a+1)) = 2*s.signProduct a := by
    rw [map_mul,map_ofNat,s.sign_compat]
  refine ⟨by rw [towerList_binary]; rfl,?_⟩
  rintro (_ | _ | a)
  · simp [s.zero,truncMass]
  · rw [s.one Nat.prime_two,towerList_binary]
    cases originDepth 2 s.signProduct with
    | none => simp [truncMass,Nat.mul_two]
    | some _ => simp [truncMass,Nat.mul_two]
  · rw [s.binary_kernel,binary_mass,Nat.mul_add,pow_add]
    apply congrArg (2^(d*3)*·)
    exact scalar_tower (π := π) (fun j => (s j).1) loc (fun j => 2*s.signProduct j) compat a

theorem dyadic_tower (s : TangentTower 2 d π c b) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    {k : ℕ} (hk : 0 < k) :
    KernelProfile 2 d (2^k) (towerCounts 2 k c b) (towerList 2 k (originDepth 2 s.signProduct)) :=
  s.propagate Nat.prime_two (fun _ => Nat.one_pos) (s.binary_profile field) hk

theorem dyadic_endpoint_closed (s : TangentTower 2 d π c b) (hd : 0 < d)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) {k : ℕ} (hk : 0 < k)
    {xs : List (Option ℕ)} (x : EndpointCoordinates 2 d k c b xs) :
    xs.Perm (towerList 2 k (originDepth 2 s.signProduct)) :=
  (x.profile s Nat.prime_two hd).unique (by decide) hd (dyadic_tower s field hk)
end


/-! The maximum over signs is taken in the extended natural numbers.
In the encoding by Option, none is the largest depth. -/
def depthMax (x y : Option ℕ) :=
  x.bind (fun i => y.map (max i))

theorem depthMax_spec (x y : Option ℕ) (a : ℕ) :
    a ≤ (depthMax x y).getD a ↔ a ≤ x.getD a ∨ a ≤ y.getD a := by
  cases x <;> cases y <;> simp [depthMax,le_max_iff]

theorem depth_ext {x y : Option ℕ}
    (eq : ∀ a, a ≤ x.getD a ↔ a ≤ y.getD a) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some n => have e := eq (n+1); simp at e
  | some n =>
    cases y with
    | none => have e := eq (n+1); simp at e
    | some m =>
      have h := eq n
      have g := eq m
      simp at h g
      rw [Nat.le_antisymm h g]

section
variable {R : Type*} [CommRing R] {a : ℕ}

theorem unit_choice (nil : (2:R)^a = 0) (loc : ∀ z : R, IsUnit z ∨ (2:R) ∣ z)
    (x y : R) (h : IsUnit (x-y)) : IsUnit x ∨ IsUnit y := by
  rcases loc x with hx | hx
  · exact Or.inl hx
  rcases loc y with hy | hy
  · exact Or.inr hy
  obtain ⟨z,hz⟩ := dvd_sub hx hy
  rw [hz] at h
  have hu : IsUnit (2:R) := isUnit_of_mul_isUnit_left h
  have h0 := hu.pow a
  rw [nil] at h0
  left
  exact isUnit_of_mul_isUnit_left (y := 0) (by rw [mul_zero]; exact h0)

theorem split_zero (r x y : R) (h : IsUnit x ∨ IsUnit y) :
    r*(x*y) = 0 ↔ r*x = 0 ∨ r*y = 0 := by
  constructor
  · intro z
    rcases h with hx | hy
    · rw [mul_left_comm] at z
      exact Or.inr (hx.mul_right_eq_zero.mp z)
    · rw [← mul_assoc] at z
      exact Or.inl (hy.mul_left_eq_zero.mp z)
  · rintro (hx | hy)
    · rw [← mul_assoc,hx,zero_mul]
    · rw [mul_left_comm,hy,mul_zero]

theorem pair_units (x y z w : R)
    (hxz : IsUnit x ∨ IsUnit z) (hxw : IsUnit x ∨ IsUnit w)
    (hyz : IsUnit y ∨ IsUnit z) (hyw : IsUnit y ∨ IsUnit w) :
    IsUnit (x*y) ∨ IsUnit (z*w) := by
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit y
    · exact Or.inl (hx.mul hy)
    · exact Or.inr ((hyz.resolve_left hy).mul (hyw.resolve_left hy))
  · exact Or.inr ((hxz.resolve_left hx).mul (hxw.resolve_left hx))

theorem sign_zero (nil : (2:R)^a = 0) (loc : ∀ z : R, IsUnit z ∨ (2:R) ∣ z)
    (b t : R) (ht : IsUnit t) (hl : IsUnit (1-t)) (hr : IsUnit (1+t)) :
    2*(b*(1+b)*(b-t)*(1+b-t)) = 0 ↔
      (2*b = 0 ∨ 2*(1+b) = 0) ∨ (2*(b-t) = 0 ∨ 2*(1+b-t) = 0) := by
  have pair := unit_choice nil loc
  have h₁ : IsUnit b ∨ IsUnit (1+b) :=
    pair _ _ (by rw [show b-(1+b) = -1 by ring]; exact isUnit_one.neg)
  have h₂ : IsUnit (b-t) ∨ IsUnit (1+b-t) :=
    pair _ _ (by rw [show b-t-(1+b-t) = -1 by ring]; exact isUnit_one.neg)
  have cross : IsUnit (b*(1+b)) ∨ IsUnit ((b-t)*(1+b-t)) := by
    apply pair_units
    · exact pair _ _ (by rw [show b-(b-t) = t by ring]; exact ht)
    · exact pair _ _ (by rw [show b-(1+b-t) = -(1-t) by ring]; exact hl.neg)
    · exact pair _ _ (by rw [show 1+b-(b-t) = 1+t by ring]; exact hr)
    · exact pair _ _ (by rw [show 1+b-(1+b-t) = t by ring]; exact ht)
  rw [mul_assoc (b*(1+b)),split_zero _ _ _ cross,split_zero _ _ _ h₁,split_zero _ _ _ h₂]
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

noncomputable def signedMaximum (b t : ∀ a, R a) :=
  depthMax (depthMax (scalarDepth (fun a => 1+2*b a-1))
    (scalarDepth (fun a => 1+2*b a+1)))
    (depthMax (scalarDepth (fun a => 1+2*b a-2*t a-1))
    (scalarDepth (fun a => 1+2*b a-2*t a+1)))

theorem signedMaximum_spec (s : TangentTower 2 d π c b) (a : ℕ) :
    a ≤ (signedMaximum b s.sample).getD a ↔
      (2*b a = 0 ∨ 2*(1+b a) = 0) ∨
      (2*(b a-s.sample a) = 0 ∨ 2*(1+b a-s.sample a) = 0) := by
  have spec (z : ∀ j, R j) (hz : ∀ j, π j (z (j+1)) = z j) :
      a ≤ (scalarDepth z).getD a ↔ z a = 0 :=
    (scalarDepth_spec hz (precision_zero_eq (π := π) (s 0).1 _) a).symm
  have h₁ := spec (fun j => 1+2*b j-1) (by
    intro j; rw [map_sub,map_add,map_one,map_mul,map_ofNat,(s j).2.2.1])
  have h₂ := spec (fun j => 1+2*b j+1) (by
    intro j; rw [map_add,map_add,map_one,map_mul,map_ofNat,(s j).2.2.1])
  have h₃ := spec (fun j => 1+2*b j-2*s.sample j-1) (by
    intro j; rw [map_sub,map_sub,map_add,map_one,map_mul,map_mul,map_ofNat,(s j).2.2.1,
      s.sample_compat])
  have h₄ := spec (fun j => 1+2*b j-2*s.sample j+1) (by
    intro j; rw [map_add,map_sub,map_add,map_one,map_mul,map_mul,map_ofNat,(s j).2.2.1,
      s.sample_compat])
  unfold signedMaximum
  rw [depthMax_spec,depthMax_spec,depthMax_spec,h₁,h₂,h₃,h₄,
    show 1+2*b a-1 = 2*b a by ring,show 1+2*b a+1 = 2*(1+b a) by ring,
    show 1+2*b a-2*s.sample a-1 = 2*(b a-s.sample a) by ring,
    show 1+2*b a-2*s.sample a+1 = 2*(1+b a-s.sample a) by ring]

theorem TangentTower.sample_units (s : TangentTower 2 d π c b) (a : ℕ) :
    IsUnit (s.sample (a+1)) ∧ IsUnit (1-s.sample (a+1)) ∧ IsUnit (1+s.sample (a+1)) := by
  let t := s.sample (a+1)
  have he (z : R (a+1)) := binaryE_unit (s a).1.2.2.1 (c (a+1)) z t
    (s.sample_spec _) (s a).2.2.2
  have h : IsUnit (t*(1-t)) := by simpa [binaryE] using he 0
  have h' : IsUnit (t*(1+t)) := by
    have e := he t
    unfold binaryE at e
    rw [show 1+2*t-t = 1+t by ring] at e
    exact e
  exact ⟨isUnit_of_mul_isUnit_left h,isUnit_of_mul_isUnit_right h,isUnit_of_mul_isUnit_right h'⟩

theorem TangentTower.signed_depth (s : TangentTower 2 d π c b)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) :
    originDepth 2 s.signProduct = signedMaximum b s.sample := by
  have compat (a : ℕ) : π a ((2:R (a+1))*s.signProduct (a+1)) = 2*s.signProduct a := by
    rw [map_mul,map_ofNat,s.sign_compat]
  have loc := tower_locality (π := π) (fun a => (s a).1) (by decide) field
  apply depth_ext
  rintro (_ | a)
  · simp
  · have h := scalarDepth_spec (x := fun j => 2*s.signProduct j) compat
      (precision_zero_eq (π := π) (s 0).1 _) (a+1)
    obtain ⟨ht,hl,hr⟩ := s.sample_units a
    rw [signedMaximum_spec s]
    exact h.symm.trans (sign_zero (s a).1.2.2.1 (loc a) _ _ ht hl hr)

theorem signed_tower (s : TangentTower 2 d π c b) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    {k : ℕ} (hk : 0 < k) :
    KernelProfile 2 d (2^k) (towerCounts 2 k c b) (towerList 2 k (signedMaximum b s.sample)) := by
  rw [← s.signed_depth field]
  exact dyadic_tower s field hk

theorem signed_endpoint (s : TangentTower 2 d π c b) (hd : 0 < d)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) {k : ℕ} (hk : 0 < k)
    {xs : List (Option ℕ)} (x : EndpointCoordinates 2 d k c b xs) :
    xs.Perm (towerList 2 k (signedMaximum b s.sample)) :=
  (x.profile s Nat.prime_two hd).unique (by decide) hd (signed_tower s field hk)
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

/-- Permitted signs for equal indices: only (+,+) at k = 0 or p odd. -/
noncomputable def TangentTower.localDepth (s : TangentTower p d π c b) (k : ℕ) : Option ℕ :=
  if e : p = 2 ∧ 0 < k then
    signedMaximum b (TangentTower.sample (show TangentTower 2 d π c b from e.1 ▸ s))
  else originDepth p b

theorem equal_kernel_formula (s : TangentTower p d π c b) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (k : ℕ) :
    KernelProfile p d (p^k) (towerCounts p k c b) (towerList p k (s.localDepth k)) := by
  cases k with
  | zero =>
    rw [TangentTower.localDepth,dite_eq_right (fun e => (Nat.lt_irrefl 0) e.2)]
    exact s.initial hp (tower_locality (π := π) (fun a => (s a).1) hp.pos field)
  | succ k =>
    by_cases h : p = 2
    · subst p
      rw [TangentTower.localDepth,dite_eq_left ⟨rfl,Nat.succ_pos _⟩]
      exact signed_tower s field (Nat.succ_pos k)
    · rw [TangentTower.localDepth,dite_eq_right (fun he => h he.1)]
      exact odd_tower s hp h field _

theorem equal_endpoint_formula (s : TangentTower p d π c b) (hp : p.Prime) (hd : 0 < d)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    {k : ℕ} {xs : List (Option ℕ)} (x : EndpointCoordinates p d k c b xs) :
    xs.Perm (towerList p k (s.localDepth k)) :=
  (x.profile s hp hd).unique hp.two_le hd (equal_kernel_formula s hp field k)
end


/-! Unequal local indices. Each extra p-th power on the longer
side costs one digit, even when the other relation is held fixed. -/
section
open PowerSeries
variable {R S : Type*} [CommRing R] [CommRing S] {p a d w : ℕ}
variable {π : R →+* S} {h z : PowerSeries R}

theorem slope_unit (hp : p.Prime) (nil : (p:R)^a = 0) (c : PowerSeries R)
    (hc : IsUnit (atOrigin p c - (atOrigin p c)^p)) : IsUnit c := by
  apply origin_lift_unit nil
  have e : atOrigin p c - (atOrigin p c)^p =
      atOrigin p c * (1-(atOrigin p c)^(p-1)) := by
    rw [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel hp.pos]
  rw [e] at hc
  exact isUnit_of_mul_isUnit_left hc

theorem seed_order (hp : p.Prime) (nil : (p:R)^a = 0) (c : PowerSeries R) (b : R)
    (hc : IsUnit (atOrigin p c - (atOrigin p c)^p)) (j : ℕ) :
    InitialOrder (p:R) (p^j) (iterLift p (tangentSeed p c b) j) := by
  obtain ⟨v,hv⟩ := iter_monomial (R := R) hp j
  rw [seed_relation hp c b j,hv]
  have e : c^(p^j)*(X^(p^j) + (p:PowerSeries R)*v) + (p:PowerSeries R)*middleAt p c b j =
      X^(p^j)*c^(p^j) + (p:PowerSeries R)*(c^(p^j)*v+middleAt p c b j) := by ring
  rw [e]
  exact order_from_split nil _ _ _ ((slope_unit hp nil c hc).pow _)

theorem iter_dvd (hp : p.Prime) (z : PowerSeries R) {i j : ℕ} (le : i ≤ j) :
    iterLift p z i ∣ iterLift p z j := by
  induction j,le using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    apply dvd_trans ih
    rw [iterLift_step,bin_expansion hp]
    exact dvd_add (dvd_pow_self _ hp.ne_zero)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem raise_relation (hp : p.Prime) (nil : (p:R)^a = 0)
    (oh : InitialOrder (p:R) w h) (hw : 0 < w)
    (D : PowerSeries R) (div : h ∣ z - (p:PowerSeries R)*D) (hd : p = 2 → atOrigin p D = 0) :
    blockCount h ((1+z)^p-1) = blockCount h ((p:PowerSeries R)*z) := by
  obtain ⟨v,hv⟩ := div
  have e : z = v*h + (p:PowerSeries R)*D := by rw [mul_comm v]; exact sub_eq_iff_eq_add.mp hv
  have ha := (divided_residue (atOrigin p) hp.two_le (scalar_zero p) h z v D e
    (oh.at_zero hw)).2.2 hd
  have u := origin_lift_unit nil (dividedA p z D) (by rw [ha]; exact isUnit_one)
  apply block_associate u.unit
  refine ⟨v*z*z^(p-2),?_⟩
  rw [u.unit_spec,bin_expansion hp,show z^p = z*z*z^(p-2) by
    rw [← sq,← pow_add,show 2+(p-2)=p by have := hp.two_le; omega]]
  unfold dividedA
  rw [e]
  ring

theorem raised_count (hp : p.Prime) (r : DigitDrop p a d π)
    (oh : InitialOrder (p:R) w h) (hw : 0 < w)
    (D : PowerSeries R) (div : h ∣ z - (p:PowerSeries R)*D) (hd : p = 2 → atOrigin p D = 0) :
    blockCount h ((1+z)^p-1) =
      p^(d*w)*blockCount (PowerSeries.map π h) (PowerSeries.map π z) := by
  rw [raise_relation hp r.2.2.1 oh hw D div hd,r.lift hp.pos oh]
end

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d i j : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

noncomputable def mixedCounts (p s r : ℕ) (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a)
    (a : ℕ) :=
  blockCount (iterLift p X s) (iterLift p (tangentSeed p (c a) (b a)) r)

theorem TangentTower.mixed_zero (t : TangentTower p d π c b) (s r : ℕ) :
    mixedCounts p s r c b 0 = 1 := by
  have e : (1:R 0) = 0 := precision_zero_eq (π := π) (t 0).1 _
  have z : (1:PowerSeries (R 0)) = 0 := by
    rw [← map_one (PowerSeries.C (R := R 0)),e,map_zero]
  have v : (1:SeriesBlock (iterLift p (X (R := R 0)) s)) = 0 := by
    rw [← map_one (blockMap _),z,map_zero]
  unfold mixedCounts blockCount
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩,⟨0,by rw [mul_zero]⟩⟩
  intro x y
  apply Subtype.ext
  rw [← one_mul x.val,← one_mul y.val,v,zero_mul,zero_mul]

theorem TangentTower.right_step (t : TangentTower p d π c b) (hp : p.Prime)
    (le : i ≤ j) (hj : p = 2 → 0 < j) (a : ℕ) :
    mixedCounts p i (j+1) c b (a+1) = p^(d*p^i)*mixedCounts p i j c b a := by
  obtain ⟨r,hc,hb,_⟩ := t a
  have nil := r.2.2.1
  let u := c (a+1)
  let v := b (a+1)
  have eq : iterLift p X i ∣ iterLift p (tangentSeed p u v) j -
      (p:PowerSeries (R (a+1)))*middleAt p u v j := by
    rw [seed_relation hp u v j,add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (iter_dvd hp _ le) _
  have e := raised_count hp r (iter_order hp nil i) (pow_pos hp.pos i) _ eq
    (fun h => middle_residue hp nil u v (hj h))
  unfold u v at e
  rw [project_lift,project_lift,project_seed,map_X,hc,hb] at e
  unfold mixedCounts
  rw [iterLift_step]
  exact e

theorem TangentTower.left_step (t : TangentTower p d π c b) (hp : p.Prime)
    (le : i ≤ j) (hj : p = 2 → 0 < j) (a : ℕ) :
    mixedCounts p (j+1) i c b (a+1) = p^(d*p^i)*mixedCounts p j i c b a := by
  obtain ⟨r,hc,hb,hk⟩ := t a
  have nil := r.2.2.1
  let u := c (a+1)
  let v := b (a+1)
  let k := ((slope_unit hp nil u hk).pow (p^j)).unit
  let K : PowerSeries (R (a+1)) := ↑k⁻¹
  have inv : K*u^(p^j) = 1 := k.inv_mul
  let D := -K*middleAt p u v j
  have eq : iterLift p (tangentSeed p u v) i ∣
      iterLift p X j - (p:PowerSeries (R (a+1)))*D := by
    have e : iterLift p X j - (p:PowerSeries (R (a+1)))*D =
        K * iterLift p (tangentSeed p u v) j := by
      rw [seed_relation hp u v j,mul_add,← mul_assoc K (u^(p^j)),inv]
      unfold D
      ring
    rw [e]
    exact dvd_mul_of_dvd_right (iter_dvd hp _ le) _
  have hd (h : p = 2) : atOrigin p D = 0 := by
    unfold D
    rw [map_mul,middle_residue hp nil u v (hj h),mul_zero]
  have ord := seed_order hp nil u v hk i
  have e := raised_count hp r ord (pow_pos hp.pos i) D eq hd
  rw [block_exchange r.nil (ord.project (π a) _) ((iter_order hp nil j).project (π a) _)] at e
  unfold u v at e ord
  rw [project_lift,project_lift,project_seed,map_X,hc,hb] at e
  unfold mixedCounts
  rw [block_exchange nil (iter_order hp nil (j+1)) ord,iterLift_step]
  exact e
end

def shiftEntries (n : ℕ) (xs : List (Option ℕ)) := xs.map (Option.map fun v => v+n)

theorem shiftEntries_zero (xs : List (Option ℕ)) : shiftEntries 0 xs = xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e <;> exact congrArg (List.cons _) ih

theorem shiftEntries_step (n : ℕ) (xs : List (Option ℕ)) :
    shiftEntries (n+1) xs = raiseEntries (shiftEntries n xs) := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e <;> exact congrArg (List.cons _) ih

section
variable {p d w u : ℕ} {N M : ℕ → ℕ} {xs : List (Option ℕ)}

theorem KernelProfile.bump (x : KernelProfile p d w N xs) (zero : M 0 = 1)
    (step : ∀ a, M (a+1) = p^(d*w)*N a) :
    KernelProfile p d w M (raiseEntries xs) := by
  refine ⟨by simp [raiseEntries,x.1],?_⟩
  rintro (_|a)
  · simp [zero,truncMass]
  · rw [step,x.2,raise_mass,x.1,Nat.mul_add,pow_add]

theorem KernelProfile.pad (x : KernelProfile p d w N xs) (le : w ≤ u) :
    KernelProfile p d u N (List.replicate (u-w) (some 0) ++ xs) := by
  refine ⟨by simp [x.1,Nat.sub_add_cancel le],?_⟩
  intro a
  rw [x.2]
  simp [truncMass,List.sum_replicate]
end

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d i j : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

theorem TangentTower.away (t : TangentTower p d π c b) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (hi : p = 2 → 0 < i) (le : i ≤ j) :
    KernelProfile p d (p^i) (mixedCounts p i j c b)
      (shiftEntries (j-i) (towerList p i (t.localDepth i))) ∧
    KernelProfile p d (p^i) (mixedCounts p j i c b)
      (shiftEntries (j-i) (towerList p i (t.localDepth i))) := by
  induction j,le using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,shiftEntries_zero]
    exact ⟨equal_kernel_formula t hp field i,equal_kernel_formula t hp field i⟩
  | succ j le ih =>
    rw [show j+1-i=j-i+1 by omega,shiftEntries_step]
    have hj : p = 2 → 0 < j := fun h => (hi h).trans_le le
    exact ⟨ih.1.bump (t.mixed_zero _ _) (t.right_step hp le hj),
      ih.2.bump (t.mixed_zero _ _) (t.left_step hp le hj)⟩

noncomputable def TangentTower.mixedList (t : TangentTower p d π c b) (s r : ℕ) :=
  List.replicate (p^s-p^min s r) (some 0) ++
    shiftEntries (max s r-min s r) (towerList p (min s r) (t.localDepth (min s r)))

theorem mixed_kernel_formula (t : TangentTower p d π c b) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (s r : ℕ) (hk : p = 2 → 0 < min s r) :
    KernelProfile p d (p^s) (mixedCounts p s r c b) (t.mixedList s r) := by
  unfold TangentTower.mixedList
  rcases le_total s r with le | le
  · rw [min_eq_left le,max_eq_right le]
    rw [min_eq_left le] at hk
    exact (t.away hp field hk le).1.pad le_rfl
  · rw [min_eq_right le,max_eq_left le]
    rw [min_eq_right le] at hk
    exact (t.away hp field hk le).2.pad (Nat.pow_le_pow_right hp.pos le)

def MixedCoordinates (p d s r : ℕ) (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a)
    (xs : List (Option ℕ)) : Prop :=
  ∀ a, 0 < a → SmithCoordinates p a (repeatedList d xs)
    (blockMap (iterLift p X s) (iterLift p (tangentSeed p (c a) (b a)) r) * ·)

theorem MixedCoordinates.profile {xs : List (Option ℕ)}
    (x : MixedCoordinates p d i j c b xs) (t : TangentTower p d π c b)
    (hp : p.Prime) (hd : 0 < d) :
    KernelProfile p d (p^i) (mixedCounts p i j c b) xs := by
  have r := (t 0).1
  have len := block_length hp.two_le Nat.one_pos r.2.2.1 (iter_order hp r.2.2.1 i)
    r.2.2.2.1 (x 1 Nat.one_pos)
  rw [repeated_length] at len
  refine ⟨Nat.eq_of_mul_eq_mul_left hd len,?_⟩
  rintro (_ | a)
  · simp [t.mixed_zero,truncMass]
  · rw [← repeated_mass]
    exact smith_kernel_card hp.pos (x _ (Nat.succ_pos a))

theorem mixed_endpoint_formula (t : TangentTower p d π c b) (hp : p.Prime) (hd : 0 < d)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (hk : p = 2 → 0 < min i j)
    {xs : List (Option ℕ)} (x : MixedCoordinates p d i j c b xs) :
    xs.Perm (t.mixedList i j) :=
  (x.profile t hp hd).unique hp.two_le hd (mixed_kernel_formula t hp field i j hk)
end


/-! When just one dyadic index is zero, there are exactly two signs.
Compute both first steps without adjoining an implicit root. -/
section
open PowerSeries
variable {R : Type*} [CommRing R] {a : ℕ}

theorem axis_right (nil : (2:R)^a = 0) (c : PowerSeries R) (b : R) :
    blockCount (iterLift 2 X 0) (iterLift 2 (tangentSeed 2 c b) 1) =
      scalarCount (2*(2*(b*(1+b)))) := by
  have o := iter_order Nat.prime_two nil 0
  rw [pow_zero] at o
  have h : iterLift 2 X 0 ∣ iterLift 2 (tangentSeed 2 c b) 1 -
      (↑(1 : (PowerSeries R)ˣ) : PowerSeries R) * PowerSeries.C (2*(2*(b*(1+b)))) := by
    rw [iterLift_zero,iterLift_step,iterLift_zero]
    refine ⟨c * (2+4*PowerSeries.C b+c*X),?_⟩
    simp only [tangentSeed,map_mul,map_ofNat,map_add,map_one,Units.val_one,Nat.cast_ofNat]
    ring
  rw [block_associate 1 h]
  exact rank_one_kernel (p := 2) nil o _ _ rfl

theorem axis_left (nil : (2:R)^a = 0) (c : PowerSeries R) (b t : R)
    (ht : X+2 ∣ c-PowerSeries.C t)
    (hc : IsUnit (atOrigin 2 c - (atOrigin 2 c)^2)) :
    blockCount (iterLift 2 X 1) (iterLift 2 (tangentSeed 2 c b) 0) =
      scalarCount (2*(2*(b*(b-t)))) := by
  have o := seed_order Nat.prime_two nil c b hc 0
  rw [pow_zero] at o
  have u := slope_unit Nat.prime_two nil c hc
  obtain ⟨v,hv⟩ := ht
  let D := c-2*v
  have du : IsUnit D := by
    apply origin_lift_unit (p := 2) nil
    have z : (2:ModScalar R 2) = 0 := scalar_zero 2
    unfold D
    rw [map_sub,map_mul,map_ofNat,z,zero_mul,sub_zero]
    exact u.map _
  have unit := u.mul du
  have dv : iterLift 2 (tangentSeed 2 c b) 0 ∣ PowerSeries.C (2*(2*(b*(b-t)))) -
      (↑unit.unit : PowerSeries R)*iterLift 2 X 1 := by
    refine ⟨tangentSeed 2 c b - c*X - D*(X+2),?_⟩
    rw [iterLift_zero,binary_cyclic,unit.unit_spec,map_mul,map_mul,map_ofNat,map_mul,
      map_sub,show PowerSeries.C t = c-(X+2)*v by rw [← hv]; ring]
    unfold D tangentSeed
    rw [Nat.cast_ofNat]
    ring
  rw [block_exchange (p := 2) nil (iter_order Nat.prime_two nil 1) o,
    ← block_associate unit.unit dv]
  exact rank_one_kernel (p := 2) nil o _ _ rfl
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

noncomputable def pairDepth (b y : ∀ a, R a) :=
  depthMax (originDepth 2 b) (originDepth 2 y)

theorem TangentTower.axis_first (t : TangentTower 2 d π c b)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (y : ∀ a, R a)
    (hy : ∀ a, π a (y (a+1)) = y a)
    (hunit : ∀ a, IsUnit (b (a+1)-y (a+1))) :
    KernelProfile 2 d 1 (fun a => scalarCount (2*(2*(b a*y a))))
      (shiftEntries 1 [pairDepth b y]) := by
  have loc := tower_locality (π := π) (fun a => (t a).1) (by decide) field
  have pr (z : ∀ a, R a) (hz : ∀ a, π a (z (a+1)) = z a) (a : ℕ) :
      a ≤ (originDepth 2 z).getD a ↔ 2*z a = 0 := by
    have comp (i : ℕ) : π i ((↑(2:ℕ):R (i+1))*z (i+1)) = (↑(2:ℕ):R i)*z i := by
      rw [map_mul,map_natCast,hz]
    simpa only [originDepth,Nat.cast_ofNat] using
      (scalarDepth_spec (x := fun i => (↑(2:ℕ):R i)*z i) comp
        (precision_zero_eq (π := π) (t 0).1 _) a).symm
  let z : ∀ a, R a := fun a => 2*(b a*y a)
  have compat (a : ℕ) : π a (z (a+1)) = z a := by
    unfold z
    rw [map_mul,map_mul,map_ofNat,(t a).2.2.1,hy]
  have dep : scalarDepth z = pairDepth b y := by
    apply depth_ext
    rintro (_|a)
    · simp
    · rw [← scalarDepth_spec compat (precision_zero_eq (π := π) (t 0).1 _),
        pairDepth,depthMax_spec,pr b (fun i => (t i).2.2.1),pr y hy]
      exact split_zero _ _ _ (unit_choice (t a).1.2.2.1 (loc a) _ _ (hunit a))
  have core : KernelProfile 2 d 1 (fun a => scalarCount (z a)) [pairDepth b y] := by
    refine ⟨rfl,?_⟩
    intro a
    rw [← dep]
    simpa only [truncMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
      scalar_tower (π := π) (fun i => (t i).1) loc z compat a
  rw [shiftEntries_step 0,shiftEntries_zero]
  apply core.bump
  · rw [precision_zero_eq (π := π) (t 0).1 (2*z 0),scalarCount_zero,(t 0).1.2.2.2.2]
    simp
  · intro a
    have r := (t a).1
    have h := reduction_kernel r.1 r.2.1 (z (a+1))
    rw [r.size (by decide),compat,Nat.cast_ofNat] at h
    rw [Nat.mul_one]
    exact h

noncomputable def rightDepth (b : ∀ a, R a) := pairDepth b (fun i => 1+b i)
noncomputable def TangentTower.leftDepth (t : TangentTower 2 d π c b) :=
  pairDepth b (fun i => b i-t.sample i)

theorem TangentTower.axes (t : TangentTower 2 d π c b)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (j : ℕ) :
    KernelProfile 2 d 1 (mixedCounts 2 0 (j+1) c b)
      (shiftEntries (j+1) [rightDepth b]) ∧
    KernelProfile 2 d 1 (mixedCounts 2 (j+1) 0 c b)
      (shiftEntries (j+1) [t.leftDepth]) := by
  induction j with
  | zero =>
    constructor
    · have e : mixedCounts 2 0 1 c b = fun a => scalarCount (2*(2*(b a*(1+b a)))) := by
        funext a
        exact axis_right (t a).1.nil _ _
      rw [e]
      exact t.axis_first field (fun i => 1+b i)
        (fun a => by rw [map_add,map_one,(t a).2.2.1])
        (fun a => by rw [show b (a+1)-(1+b (a+1)) = -1 by ring]; exact isUnit_one.neg)
    · have e : mixedCounts 2 1 0 c b =
          fun a => scalarCount (2*(2*(b a*(b a-t.sample a)))) := by
        funext a
        cases a with
        | zero =>
          rw [t.mixed_zero,precision_zero_eq (π := π) (t 0).1 (2*(2*(b 0*(b 0-t.sample 0)))),
            scalarCount_zero,(t 0).1.2.2.2.2]
          simp
        | succ a => exact axis_left (t a).1.2.2.1 _ _ _ (t.sample_spec _) (t a).2.2.2
      rw [e]
      exact t.axis_first field (fun i => b i-t.sample i)
        (fun a => by rw [map_sub,(t a).2.2.1,t.sample_compat])
        (fun a => by rw [sub_sub_cancel]; exact (t.sample_units a).1)
  | succ j ih =>
    rw [shiftEntries_step (j+1),shiftEntries_step (j+1)]
    exact ⟨ih.1.bump (t.mixed_zero _ _) (t.right_step Nat.prime_two (Nat.zero_le _) (fun _ => Nat.succ_pos _)),
      ih.2.bump (t.mixed_zero _ _) (t.left_step Nat.prime_two (Nat.zero_le _) (fun _ => Nat.succ_pos _))⟩
end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

/-- Both axes use the two allowed signs. At the origin there is just one. -/
noncomputable def TangentTower.fullList (t : TangentTower p d π c b) (s r : ℕ) :=
  if h : p = 2 then
    match s,r with
    | 0,j+1 => shiftEntries (j+1) [rightDepth b]
    | j+1,0 => List.replicate (2^(j+1)-1) (some 0) ++
        shiftEntries (j+1) [(show TangentTower 2 d π c b from h ▸ t).leftDepth]
    | _,_ => t.mixedList s r
  else t.mixedList s r

theorem all_kernel_formula (t : TangentTower p d π c b) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (s r : ℕ) :
    KernelProfile p d (p^s) (mixedCounts p s r c b) (t.fullList s r) := by
  by_cases h : p = 2
  · subst p
    rw [TangentTower.fullList,dite_eq_left rfl]
    cases s with
    | zero =>
      cases r with
      | zero =>
        have e := equal_kernel_formula t hp field 0
        change KernelProfile 2 d (2^0) (mixedCounts 2 0 0 c b) (t.mixedList 0 0)
        simp only [TangentTower.mixedList,min_self,max_self,Nat.sub_self,List.replicate_zero,
          List.nil_append,shiftEntries_zero]
        exact e
      | succ j => exact (t.axes field j).1
    | succ i =>
      cases r with
      | zero => exact (t.axes field i).2.pad (u := 2^(i+1)) (pow_pos (by decide : 0 < (2:ℕ)) (i+1))
      | succ j => exact mixed_kernel_formula t hp field _ _ (fun _ => by omega)
  · rw [TangentTower.fullList,dite_eq_right h]
    exact mixed_kernel_formula t hp field s r (fun e => (h e).elim)

theorem all_endpoint_formula (t : TangentTower p d π c b) (hp : p.Prime) (hd : 0 < d)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) {s r : ℕ} {xs : List (Option ℕ)}
    (x : MixedCoordinates p d s r c b xs) :
    xs.Perm (t.fullList s r) :=
  (x.profile t hp hd).unique hp.two_le hd (all_kernel_formula t hp field s r)
end


/-! Different orders on the two sides of an odd prime step.
All formulas below preserve actual zero entries (none). -/
def contactStep (a b q : ℕ) (xs : List (Option ℕ)) :=
  List.replicate (q-b) (some 1) ++ List.replicate (b-a) (some 2) ++
    raiseEntries (raiseEntries xs)

def exchangeTail (q b : ℕ) (xs : List (Option ℕ)) :=
  List.replicate (q-b) (some 1) ++ raiseEntries xs

theorem contact_pad (a b q : ℕ) (xs : List (Option ℕ)) :
    nextProfile q b (List.replicate (b-a) (some 0) ++ xs) = contactStep a b q xs := by
  simp [nextProfile,contactStep,raiseEntries,List.append_assoc]

theorem contact_reverse (a b u v : ℕ) (xs : List (Option ℕ)) :
    exchangeTail v u (contactStep a b u xs) =
      contactStep b u v (exchangeTail b a xs) := by
  simp [exchangeTail,contactStep,raiseEntries,List.append_assoc]

theorem KernelProfile.contact {a b p d q : ℕ} {M N : ℕ → ℕ} {xs : List (Option ℕ)}
    (ab : a ≤ b) (bq : b ≤ q) (x : KernelProfile p d a N xs)
    (zero : M 0 = 1) (one : M 1 = p^(d*q))
    (step : ∀ i, M (i+2) = p^(d*(q+b))*N i) :
    KernelProfile p d q M (contactStep a b q xs) := by
  rw [← contact_pad]
  exact (x.pad ab).next bq zero one step

theorem contact_length {a b q : ℕ} (ab : a ≤ b) (bq : b ≤ q)
    {xs : List (Option ℕ)} (len : xs.length = a) :
    (contactStep a b q xs).length = q := by
  simp only [contactStep,List.length_append,List.length_replicate,raiseEntries,List.length_map,len]
  omega

theorem high_contact_reverse (p u e w : ℕ) (xs : List (Option ℕ)) :
    exchangeTail (p*u*(p*w)) (e*(p*w)) (contactStep (e*w) (p*u*w) (e*(p*w)) xs) =
      contactStep (u*(p*w)) (e*(p*w)) (p*u*(p*w)) (exchangeTail (p*u*w) (e*w) xs) := by
  rw [show u*(p*w) = p*u*w by ring]
  exact contact_reverse _ _ _ _ _


/-! Contact at the truncation limit. Keep a unit witness when factoring
off all the powers of p. At two the initial divided series must vanish
at the residue origin. -/
section
open PowerSeries
variable {R : Type*} [CommRing R] {p a w : ℕ} {h z D : PowerSeries R}

theorem full_contact_unit (hp : p.Prime) (nil : (p:R)^a = 0)
    (oh : InitialOrder (p:R) w h) (hw : 0 < w)
    (div : h ∣ z - (p:PowerSeries R)*D) (hd : p = 2 → atOrigin p D = 0) (r : ℕ) :
    ∃ u : (PowerSeries R)ˣ, h ∣ iterLift p z r - (u:PowerSeries R)*((p:PowerSeries R)^(r+1)*D) := by
  induction r with
  | zero =>
    refine ⟨1,?_⟩
    rw [iterLift_zero,Units.val_one,one_mul,Nat.zero_add,pow_one]
    exact div
  | succ r ih =>
    obtain ⟨u,v,hv⟩ := ih
    let l := iterLift p z r
    let d := (u:PowerSeries R)*((p:PowerSeries R)^r*D)
    have e : l = v*h + (p:PowerSeries R)*d := by
      unfold l d
      rw [sub_eq_iff_eq_add.mp hv,pow_succ]
      ring
    have h0 (h2 : p = 2) : atOrigin p d = 0 := by
      unfold d
      rw [map_mul,map_mul,hd h2,mul_zero,mul_zero]
    have ha := (divided_residue (atOrigin p) hp.two_le (scalar_zero p) h l v d e
      (oh.at_zero hw)).2.2 h0
    have U := origin_lift_unit nil (dividedA p l d) (by rw [ha]; exact isUnit_one)
    have q : (1+l)^p-1 = dividedA p l d*((p:PowerSeries R)*l) + h*(v*l*l^(p-2)) := by
      rw [bin_expansion hp,show l^p = l*l*l^(p-2) by
        rw [← sq,← pow_add,show 2+(p-2)=p by have := hp.two_le; omega]]
      unfold dividedA
      rw [e]
      ring
    refine ⟨U.unit*u,dividedA p l d*(p:PowerSeries R)*v + v*l*l^(p-2),?_⟩
    rw [iterLift_step,Units.val_mul,U.unit_spec,q]
    rw [show l = h*v + (u:PowerSeries R)*((p:PowerSeries R)^(r+1)*D) from sub_eq_iff_eq_add.mp hv]
    rw [pow_succ _ (r+1)]
    ring

theorem full_contact_count (hp : p.Prime) (nil : (p:R)^a = 0)
    (oh : InitialOrder (p:R) w h) (hw : 0 < w)
    (div : h ∣ z - (p:PowerSeries R)*D) (hd : p = 2 → atOrigin p D = 0) (r : ℕ) :
    blockCount h (iterLift p z r) = blockCount h ((p:PowerSeries R)^(r+1)*D) := by
  obtain ⟨u,e⟩ := full_contact_unit hp nil oh hw div hd r
  exact block_associate u e
end


/-! Kernel computation for a remaining pair of relations at any finite
precision. A step either lowers the precision or lowers the rank. -/
section
open PowerSeries
variable {R : Type*} [CommRing R] {p a w : ℕ} {h : PowerSeries R}

theorem remainder_cases (nil : (p:R)^a = 0) (oh : InitialOrder (p:R) w h)
    (loc : ∀ x : R, IsUnit x ∨ (p:R) ∣ x) (z : PowerSeries R) :
    (∃ v < w, ∃ T : PowerSeries R, h ∣ z-T ∧ InitialOrder (p:R) v T) ∨
    (∃ D : PowerSeries R, h ∣ z-(p:PowerSeries R)*D) := by
  classical
  obtain ⟨x,hx⟩ := (short_bijective nil oh).2 (blockMap h z)
  let T := shortSeries w x
  have dv : h ∣ z-T := by
    apply (series_principal nil oh).2.1 _ |>.mp
    rw [map_sub,sub_eq_zero]
    exact hx.symm
  by_cases ex : ∃ v, v < w ∧ IsUnit (coeff v T)
  · left
    obtain ⟨hv,hu⟩ := Nat.find_spec ex
    refine ⟨Nat.find ex,hv,T,dv,hu,?_⟩
    intro i hi
    exact (loc _).resolve_left (fun u => Nat.find_min ex hi ⟨hi.trans hv,u⟩)
  · right
    have all (i : ℕ) : (p:R) ∣ coeff i T := by
      by_cases hi : i < w
      · exact (loc _).resolve_left (fun u => ex ⟨i,hi,u⟩)
      · simp [T,shortSeries,hi]
    choose y hy using all
    refine ⟨PowerSeries.mk y,?_⟩
    have e : (p:PowerSeries R)*PowerSeries.mk y = T := by
      apply PowerSeries.ext
      intro i
      rw [← map_natCast (PowerSeries.C (R := R)) p,coeff_C_mul,coeff_mk,← hy]
    rw [e]
    exact dv
end

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a}

/-- The last two indices are the base-p kernel logarithm divided by d
and the number of steps in the calculation. -/
inductive KernelTrace (p : ℕ) (π : ∀ a, R (a+1) →+* R a) :
    (a w : ℕ) → PowerSeries (R a) → PowerSeries (R a) → ℕ → ℕ → Prop
  | done {w} {h z : PowerSeries (R 0)} : KernelTrace p π 0 w h z 0 0
  | drop {a w m n} {h z D : PowerSeries (R (a+1))}
      (dvd : h ∣ z-(p:PowerSeries (R (a+1)))*D)
      (tail : KernelTrace p π a w (PowerSeries.map (π a) h) (PowerSeries.map (π a) D) m n) :
      KernelTrace p π (a+1) w h z (w+m) (n+1)
  | swap {a w v m n} {h z T : PowerSeries (R (a+1))}
      (lt : v < w) (dvd : h ∣ z-T) (ord : InitialOrder (p:R (a+1)) v T)
      (tail : KernelTrace p π (a+1) v T h m n) :
      KernelTrace p π (a+1) w h z m (n+1)

theorem trace_exists (r : ∀ i, DigitDrop p i d (π i)) (loc : UnitOrMultiple p R)
    (a w : ℕ) (h z : PowerSeries (R a)) (oh : InitialOrder (p:R a) w h) :
    ∃ m n, KernelTrace p π a w h z m n := by
  suffices aux : ∀ k a w, a+w ≤ k → ∀ h z : PowerSeries (R a),
      InitialOrder (p:R a) w h → ∃ m n, KernelTrace p π a w h z m n from
    aux (a+w) a w le_rfl h z oh
  intro k
  induction k with
  | zero =>
    rintro (_|i) v hv f g hf
    · exact ⟨_,_,.done⟩
    · omega
  | succ k ih =>
    rintro (_|i) v hv f g hf
    · exact ⟨_,_,.done⟩
    rcases remainder_cases (r i).2.2.1 hf (loc i) g with ⟨l,lt,T,dv,ot⟩|⟨D,dv⟩
    · obtain ⟨m,n,tr⟩ := ih (i+1) l (by omega) T f ot
      exact ⟨_,_,.swap lt dv ot tr⟩
    · obtain ⟨m,n,tr⟩ := ih i v (by omega) _ (PowerSeries.map (π i) D) (hf.project (π i) _)
      exact ⟨_,_,.drop dv tr⟩
end

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d a w m n : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {h z : PowerSeries (R a)}

theorem KernelTrace.sound (tr : KernelTrace p π a w h z m n)
    (r : ∀ i, DigitDrop p i d (π i)) (hp : 0 < p)
    (oh : InitialOrder (p:R a) w h) :
    blockCount h z = p^(d*m) ∧ n ≤ a+w ∧ m ≤ a*w := by
  induction tr with
  | @done w h z =>
    have size : Nat.card (SeriesBlock h) = 1 := by
      rw [block_card (r 0).nil oh,(r 0).2.2.2.2]
      simp
    obtain ⟨sub,_⟩ := Nat.card_eq_one_iff_unique.mp size
    have e : blockCount h z = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨0,mul_zero _⟩⟩
    simp [e]
  | @drop i w m n h z D dv tail ih =>
    obtain ⟨e,steps,bnd⟩ := ih (oh.project (π i) _)
    have eq : blockCount h z = blockCount h ((p:PowerSeries (R (i+1)))*D) :=
      block_associate 1 (by simpa using dv)
    rw [eq,(r i).lift hp oh,e,Nat.mul_add,pow_add,Nat.succ_mul]
    exact ⟨rfl,by omega,by omega⟩
  | @swap i w v m n h z T lt dv ot tail ih =>
    obtain ⟨e,steps,bnd⟩ := ih ot
    have eq : blockCount h z = blockCount h T := block_associate 1 (by simpa using dv)
    rw [eq,block_exchange (r i).2.2.1 oh ot,e]
    exact ⟨rfl,by omega,bnd.trans (Nat.mul_le_mul_left _ lt.le)⟩

theorem KernelTrace.unique (tr : KernelTrace p π a w h z m n)
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime) (hd : 0 < d)
    (oh : InitialOrder (p:R a) w h)
    {m' n' : ℕ} (tr' : KernelTrace p π a w h z m' n') : m = m' :=
  Nat.eq_of_mul_eq_mul_left hd
    (Nat.pow_right_injective hp.two_le
      ((tr.sound r hp.pos oh).1.symm.trans (tr'.sound r hp.pos oh).1))

theorem kernel_algorithm (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (oh : InitialOrder (p:R a) w h) (z : PowerSeries (R a)) :
    ∃ m n, KernelTrace p π a w h z m n ∧
      blockCount h z = p^(d*m) ∧ n ≤ a+w ∧ m ≤ a*w := by
  obtain ⟨m,n,tr⟩ := trace_exists r (tower_locality r hp.pos field) a w h z oh
  exact ⟨m,n,tr,tr.sound r hp.pos oh⟩
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {a w : ℕ} {h z D : PowerSeries R}

/-- The first dyadic multiplier need only be a unit. This includes
the case in which both signed constants have depth one. -/
theorem full_contact_binary (nil : (2:R)^a = 0) (oh : InitialOrder (2:R) w h)
    (hw : 0 < w) (div : h ∣ z-2*D) (hd : IsUnit (1+atOrigin 2 D)) (r : ℕ) :
    blockCount h (iterLift 2 z r) = blockCount h (2^(r+1)*D) := by
  cases r with
  | zero =>
    rw [iterLift_zero,Nat.zero_add,pow_one]
    exact block_associate 1 (by simpa using div)
  | succ r =>
    let y := 2*D*(1+D)
    have dd : h ∣ iterLift 2 z 1 - (↑(2:ℕ):PowerSeries R)*y := by
      obtain ⟨v,hv⟩ := div
      refine ⟨v*(2+z+2*D),?_⟩
      rw [iterLift_step,iterLift_zero,Nat.cast_ofNat,sub_eq_iff_eq_add.mp hv]
      unfold y
      ring
    have hy : atOrigin 2 y = 0 := by
      have zero : (2:ModScalar R 2) = 0 := scalar_zero 2
      unfold y
      rw [map_mul,map_mul,map_ofNat,zero,zero_mul,zero_mul]
    have eq : iterLift 2 z (r+1) = iterLift 2 (iterLift 2 z 1) r := by
      unfold iterLift
      rw [pow_one,show 1+((1+z)^2-1) = (1+z)^2 by ring,pow_succ',pow_mul]
    have k := origin_lift_unit (p := 2) nil (1+D) (by rw [map_add,map_one]; exact hd)
    rw [eq,full_contact_count Nat.prime_two nil oh hw dd (fun _ => hy) r]
    apply block_associate k.unit
    rw [k.unit_spec,Nat.cast_ofNat,pow_succ _ (r+1)]
    unfold y
    convert dvd_zero h using 1
    ring
end


/-! The coefficient tower in standard additive coordinates.
The multiplication table in the chosen basis is not needed here. -/
noncomputable def primeDrop (p a : ℕ) : ZMod (p^(a+1)) →+* ZMod (p^a) :=
  ZMod.castHom (show p^a ∣ p^(a+1) from pow_dvd_pow p (Nat.le_succ a)) _

theorem primeDrop_surj (p a : ℕ) : Function.Surjective (primeDrop p a) :=
  ZMod.castHom_surjective _

theorem primeDrop_ann {p : ℕ} (hp : 0 < p) (a : ℕ) (x : ZMod (p^(a+1))) :
    (p:ZMod (p^(a+1)))*x = 0 ↔ primeDrop p a x = 0 := by
  have : NeZero p := ⟨hp.ne'⟩
  have key (i : ℕ) : (p:ZMod (p^(a+1)))*i = 0 ↔
      primeDrop p a (i:ZMod (p^(a+1))) = 0 := by
    rw [map_natCast,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
    rw [pow_succ']
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hp, Nat.mul_dvd_mul_left _⟩
  simpa only [ZMod.natCast_zmod_val] using key x.val

theorem prime_digitDrop {p : ℕ} (hp : 0 < p) (a : ℕ) :
    DigitDrop p a 1 (primeDrop p a) := by
  have : NeZero p := ⟨hp.ne'⟩
  refine ⟨primeDrop_surj _ _,primeDrop_ann hp a,?_,?_,?_⟩
  · rw [← Nat.cast_pow,ZMod.natCast_self]
  · rw [Nat.card_eq_fintype_card,ZMod.card,pow_one]
  · rw [Nat.card_eq_fintype_card,ZMod.card,pow_one]

theorem prime_one_field {p : ℕ} (hp : p.Prime) (x : ZMod (p^1)) (hx : x ≠ 0) :
    IsUnit x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have unit (i : ℕ) (hi : (i : ZMod (p^1)) ≠ 0) : IsUnit (i : ZMod (p^1)) := by
    rw [ZMod.isUnit_iff_coprime,pow_one,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    rw [Ne,ZMod.natCast_eq_zero_iff,pow_one] at hi
    exact hi
  simpa only [ZMod.natCast_zmod_val] using unit x.val (by rwa [ZMod.natCast_zmod_val])

theorem prime_kernel_algorithm {p a w : ℕ} (hp : p.Prime)
    {h : PowerSeries (ZMod (p^a))} (oh : InitialOrder (p:ZMod (p^a)) w h)
    (z : PowerSeries (ZMod (p^a))) :
    ∃ m n, KernelTrace p (R := fun i => ZMod (p^i)) (primeDrop p) a w h z m n ∧
      blockCount h z = p^m ∧ n ≤ a+w ∧ m ≤ a*w := by
  simpa only [one_mul] using kernel_algorithm (R := fun i => ZMod (p^i))
    (π := primeDrop p) (prime_digitDrop hp.pos) hp (prime_one_field hp) oh z

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a}

def DigitCoordinates (p d : ℕ) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))) : Prop :=
  ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j)

theorem digit_card (hp : 0 < p) (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))) (a : ℕ) :
    Nat.card (R a) = (p^a)^d := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [Nat.card_congr (e a).toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]

theorem DigitCoordinates.drop {e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))}
    (co : DigitCoordinates p d π e) (hp : 0 < p) (a : ℕ) :
    DigitDrop p a d (π a) := by
  refine ⟨?_,?_,?_,digit_card hp e _,digit_card hp e _⟩
  · intro x
    choose y hy using fun j => primeDrop_surj p a (e a x j)
    refine ⟨(e (a+1)).symm y,?_⟩
    apply (e a).injective
    funext j
    rw [co a _ j,AddEquiv.apply_symm_apply,hy]
  · intro x
    rw [← (e (a+1)).injective.eq_iff (a := _*x),map_zero,
      ← (e a).injective.eq_iff (a := π a x),map_zero,funext_iff,funext_iff]
    apply forall_congr'
    intro j
    rw [← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul,co,Pi.zero_apply,Pi.zero_apply]
    exact primeDrop_ann hp _ _
  · have z : (↑(p^(a+1)) : ZMod (p^(a+1))) = 0 := ZMod.natCast_self _
    apply (e (a+1)).injective
    rw [← Nat.cast_pow,← mul_one (↑(p^(a+1)) : R (a+1)),← nsmul_eq_mul,map_nsmul,map_zero]
    funext j
    rw [Pi.smul_apply,nsmul_eq_mul,z,zero_mul]
    rfl

theorem tower_unit_at_one (r : ∀ i, DigitDrop p i d (π i)) (hp : 0 < p)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (x : ∀ i, R i) (comp : ∀ i, π i (x (i+1)) = x i) (ne : x 1 ≠ 0) (a : ℕ) :
    IsUnit (x (a+1)) := by
  have nd (j : ℕ) : ¬(p:R (j+1)) ∣ x (j+1) := by
    induction j with
    | zero =>
      have e : (p:R 1) = 0 := by simpa using (r 0).2.2.1
      simpa [e] using ne
    | succ i ih =>
      intro h
      have t := map_dvd (π (i+1)) h
      rw [map_natCast,comp] at t
      exact ih t
  exact (tower_locality r hp field a _).resolve_right (nd a)
end

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
variable {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))}
variable {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

theorem DigitCoordinates.tower (co : DigitCoordinates p d π e) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (hb : ∀ a, π a (b (a+1)) = b a)
    (hne : constantCoeff (c 1) ≠ (constantCoeff (c 1))^p) :
    TangentTower p d π c b := by
  let x : ∀ i, R i := fun i => constantCoeff (c i) - (constantCoeff (c i))^p
  have comp (i : ℕ) : π i (x (i+1)) = x i := by
    have t := congrArg (coeff 0) (hc i)
    rw [coeff_map,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply] at t
    unfold x
    rw [map_sub,map_pow,t]
  intro a
  refine ⟨co.drop hp.pos a,hc a,hb a,?_⟩
  have hu := tower_unit_at_one (co.drop hp.pos) hp.pos field x comp (sub_ne_zero.mpr hne) a
  have v := hu.map (Ideal.Quotient.mk (Ideal.span {(p:R (a+1))}))
  unfold x at v
  rw [map_sub,map_pow] at v
  exact v

theorem coordinates_kernel_formula (co : DigitCoordinates p d π e) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (hb : ∀ a, π a (b (a+1)) = b a)
    (hne : constantCoeff (c 1) ≠ (constantCoeff (c 1))^p) (s r : ℕ) :
    KernelProfile p d (p^s) (mixedCounts p s r c b)
      ((co.tower hp field hc hb hne).fullList s r) :=
  all_kernel_formula (co.tower hp field hc hb hne) hp field s r
end


/-! The dyadic component for the two primitive cube roots. -/
section
open PowerSeries

abbrev CubeRing (a : ℕ) := QuadraticAlgebra (ZMod (2^a)) (-1) (-1)

noncomputable def cubeDrop (a : ℕ) : CubeRing (a+1) →+* CubeRing a where
  toFun z := ⟨primeDrop 2 a z.re, primeDrop 2 a z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · exact map_one (primeDrop 2 a)
    · exact map_zero (primeDrop 2 a)
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

noncomputable def cubeDigits (a : ℕ) : CubeRing a ≃+ (Fin 2 → ZMod (2^a)) :=
  (QuadraticAlgebra.linearEquivTuple _ _).toAddEquiv

theorem cube_coordinates : DigitCoordinates 2 2 cubeDrop cubeDigits :=
  fun _ _ => Fin.forall_fin_two.2 ⟨rfl, rfl⟩

theorem cube_field (x : CubeRing 1) (hx : x ≠ 0) : IsUnit x := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,QuadraticAlgebra.norm_def]
  apply prime_one_field Nat.prime_two
  have nz : ∀ u v : ZMod (2^1), u*u + (-1)*u*v - (-1)*v*v = 0 → u = 0 ∧ v = 0 := by
    decide
  intro h
  obtain ⟨e,f⟩ := nz _ _ h
  exact hx (QuadraticAlgebra.ext e f)

noncomputable def cubeOmega (a : ℕ) : CubeRing a := QuadraticAlgebra.omega

theorem cube_square (a : ℕ) : cubeOmega a ^ 2 = -1 - cubeOmega a := by
  rw [sq,cubeOmega,QuadraticAlgebra.omega_mul_omega_eq_mk]
  change (⟨-1,-1⟩ : CubeRing a) = -(⟨1,0⟩ : CubeRing a) - ⟨0,1⟩
  ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem cube_cube (a : ℕ) : cubeOmega a ^ 3 = 1 := by
  rw [pow_succ,cube_square,sub_mul,← sq,cube_square]
  ring

theorem cube_four (a : ℕ) : (cubeOmega a ^ 2)^2 = cubeOmega a := by
  rw [← pow_mul,show 2*2=3+1 by rfl,pow_succ,cube_cube,one_mul]

theorem cube_reduction (a : ℕ) : cubeDrop a (cubeOmega (a+1)) = cubeOmega a := by
  ext <;> simp [cubeDrop,cubeOmega]

noncomputable def cubeC (a : ℕ) : PowerSeries (CubeRing a) :=
  PowerSeries.C (cubeOmega a ^ 2)

noncomputable def cubeB (a : ℕ) : CubeRing a := -1

theorem cube_tower : TangentTower 2 2 cubeDrop cubeC cubeB := by
  apply cube_coordinates.tower Nat.prime_two cube_field
  · intro a
    rw [cubeC,cubeC,map_C,map_pow,cube_reduction]
  · intro a
    simp [cubeB]
  · rw [cubeC,constantCoeff_C,cube_four,cube_square]
    intro h
    have he := congrArg QuadraticAlgebra.re h
    simp [cubeOmega,QuadraticAlgebra.re_one] at he

theorem cube_normalization (a : ℕ) :
    PowerSeries.C (cubeOmega a ^ 2) * (1 + tangentSeed 2 (cubeC a) (cubeB a)) =
      1 + PowerSeries.C (cubeOmega a) * (1 + X) := by
  let u := PowerSeries.C (cubeOmega a)
  have e : u^2 = -1-u := by
    unfold u
    rw [← map_pow,cube_square,map_sub,map_neg,map_one]
  have v : (u^2)^2 = u := by
    unfold u
    rw [← map_pow,← map_pow,cube_four]
  unfold tangentSeed cubeB cubeC
  rw [map_pow,map_neg,map_one,Nat.cast_ofNat]
  change u^2 * (1 + (u^2*X + 2 * -1)) = 1 + u * (1 + X)
  calc
    _ = (u^2)^2 * X - u^2 := by ring
    _ = _ := by rw [v,e]; ring

theorem cube_kernel_formula (s r : ℕ) :
    KernelProfile 2 2 (2^s) (mixedCounts 2 s r cubeC cubeB)
      (cube_tower.fullList s r) :=
  all_kernel_formula cube_tower Nat.prime_two cube_field s r

theorem dyadic_odd_factor {R : Type*} [CommRing R] {a : ℕ}
    (nil : ((2:ℕ):R)^a = 0) (h z : PowerSeries R) (e : atOrigin 2 z = 1)
    {t : ℕ} (ht : Odd t) :
    blockCount h (z^t-1) = blockCount h (z-1) := by
  have hu : IsUnit (∑ j ∈ Finset.range t, z^j) := by
    apply origin_lift_unit nil
    have v : (t:ModScalar R 2) = 1 := by
      obtain ⟨k,hk⟩ := ht
      rw [hk,Nat.cast_add,Nat.cast_mul,scalar_zero,zero_mul,zero_add,Nat.cast_one]
    simp [map_sum,e,v]
  apply block_associate hu.unit
  rw [hu.unit_spec,geom_sum_mul,sub_self]
  exact dvd_zero _

noncomputable def cubeReturn (s d a : ℕ) :=
  blockCount (iterLift 2 X s)
    ((1 + PowerSeries.C (cubeOmega a) * (1 + X))^d - 1)

theorem cube_return (s r : ℕ) {u : ℕ} (hu : Odd u) :
    cubeReturn s (3*2^r*u) = mixedCounts 2 s r cubeC cubeB := by
  funext a
  let y := 1 + tangentSeed 2 (cubeC a) (cubeB a)
  have ey : atOrigin 2 y = 1 := by
    have ex : atOrigin 2 (X (R := CubeRing a)) = 0 := by simp [atOrigin]
    simp only [y,tangentSeed,map_add,map_one,map_mul,ex,map_natCast,scalar_zero]
    ring
  have ec : PowerSeries.C (cubeOmega a ^ 2)^3 = 1 := by
    rw [← map_pow,← pow_mul,Nat.mul_comm 2 3,pow_mul,cube_cube,one_pow,map_one]
  unfold cubeReturn mixedCounts
  rw [← cube_normalization]
  change blockCount _ ((PowerSeries.C (cubeOmega a ^ 2)*y)^(3*2^r*u)-1) = _
  rw [pow_mul,pow_mul,mul_pow,ec,one_mul,← pow_mul y, Nat.mul_comm 3 (2^r),pow_mul,
    ← pow_mul (y^(2^r))]
  exact dyadic_odd_factor (cube_tower a).1.nil _ (y^(2^r)) (by rw [map_pow,ey,one_pow])
    (show Odd (3*u) from (show Odd 3 from ⟨1,rfl⟩).mul hu)

theorem cube_return_profile (s r : ℕ) {u : ℕ} (hu : Odd u) :
    KernelProfile 2 2 (2^s) (cubeReturn s (3*2^r*u)) (cube_tower.fullList s r) := by
  rw [cube_return s r hu]
  exact cube_kernel_formula _ _
end


/-! Explicit lengths on the primitive dyadic component. -/
section

theorem first_depth {R : ℕ → Type*} [∀ a, CommRing (R a)] (x : ∀ a, R a)
    (h : x 1 = 0) (k : x 2 ≠ 0) : scalarDepth x = some 1 := by
  classical
  have t : ∃ n, x (n+1) ≠ 0 := ⟨1,k⟩
  unfold scalarDepth
  rw [dite_eq_left t]
  congr 1
  refine Nat.le_antisymm (Nat.find_min' t (m := 1) k) ?_
  have ne := Nat.find_spec t
  by_contra! he
  rw [show Nat.find t = 0 by omega] at ne
  exact ne h

theorem cube_sample (a : ℕ) : cube_tower.sample a = cubeOmega a ^ 2 := by
  apply (sample_unique (cube_tower a).1.nil (cubeC a)).unique (cube_tower.sample_spec a)
  rw [cubeC,sub_self]
  exact dvd_zero _

theorem cube_origin : originDepth 2 cubeB = some 1 := by
  apply first_depth
  · rw [show ((2:ℕ):CubeRing 1) = 0 by simpa using (cube_tower 0).1.2.2.1,zero_mul]
  · intro h
    have e := congrArg QuadraticAlgebra.re h
    exact (by decide : (2:ZMod (2^2)) * (-1) ≠ 0) e

theorem cube_left : cube_tower.leftDepth = some 1 := by
  have eq : (fun a => cubeB a - cube_tower.sample a) = cubeOmega := by
    funext a
    rw [cubeB,cube_sample,cube_square]
    ring
  have h : originDepth 2 cubeOmega = some 1 := by
    apply first_depth
    · rw [show ((2:ℕ):CubeRing 1) = 0 by simpa using (cube_tower 0).1.2.2.1,zero_mul]
    · intro k
      have e := congrArg QuadraticAlgebra.im k
      exact (by decide : (2:ZMod (2^2)) * 1 ≠ 0) e
  rw [TangentTower.leftDepth,pairDepth,eq,cube_origin,h]
  rfl

theorem cube_right : rightDepth cubeB = none := by
  have h : originDepth 2 (fun a => 1+cubeB a) = none := by
    unfold originDepth scalarDepth
    simp [cubeB]
  rw [rightDepth,pairDepth,cube_origin,h]
  rfl

theorem cube_signed : signedMaximum cubeB cube_tower.sample = none := by
  apply depth_ext
  intro a
  rw [signedMaximum_spec cube_tower]
  simp [cubeB]

theorem cube_list (s r : ℕ) :
    cube_tower.fullList s r =
      List.replicate (2^s-2^min s r) (some 0) ++
        shiftEntries (max s r-min s r) (towerList 2 (min s r)
          (if r = 0 then some 1 else none)) := by
  cases s <;> cases r <;>
    simp [TangentTower.fullList,TangentTower.mixedList,TangentTower.localDepth,
      cube_origin,cube_right,cube_left,cube_signed,towerList_zero]

end

theorem shifted_mass_range (a u : ℕ) (m e : ℕ → ℕ) (k : ℕ) :
    truncMass a (shiftEntries u ((List.range k).flatMap fun j =>
      List.replicate (m j) (some (e j)))) =
    ∑ j ∈ Finset.range k, m j * min a (e j+u) := by
  induction k with
  | zero => simp [shiftEntries,truncMass]
  | succ k ih =>
    rw [Finset.sum_range_succ,← ih,List.range_succ]
    simp [shiftEntries,truncMass,List.sum_replicate]

theorem tower_mass_closed (p s r a : ℕ) (z : Option ℕ) :
    truncMass a (shiftEntries (max s r-min s r) (towerList p (min s r) z)) =
      (∑ i ∈ Finset.range (min s r),
        (p-1)*p^i*min a (s+r+1-2*(i+1))) +
        min a ((z.map fun n => n+(s+r)).getD a) := by
  have add : ∀ xs ys, truncMass a (shiftEntries (max s r-min s r) (xs++ys)) =
      truncMass a (shiftEntries (max s r-min s r) xs) +
      truncMass a (shiftEntries (max s r-min s r) ys) := by
    intros
    simp [truncMass,shiftEntries]
  unfold towerList
  rw [add,shifted_mass_range]
  congr 1
  · rw [← Finset.sum_range_reflect (fun j => (p-1)*p^(min s r-(j+1)) *
      min a (2*j+1+(max s r-min s r)))]
    apply Finset.sum_congr rfl
    intro i hi
    have lt := Finset.mem_range.mp hi
    rw [show min s r-(min s r-1-i+1) = i by omega,
      show 2*(min s r-1-i)+1+(max s r-min s r) = s+r+1-2*(i+1) by omega]
  · cases z with
    | none => simp [shiftEntries,truncMass]
    | some n =>
      simp [shiftEntries,truncMass,show n+2*min s r+(max s r-min s r) = n+(s+r) by omega]

def cubeExponent (a s r : ℕ) : ℕ :=
  if r = 0 then 2*min a (s+1)
  else 2*a + ∑ j ∈ Finset.range (min s r), 2^(j+1) * min a (s+r+1-2*(j+1))

theorem cube_mass (a s r : ℕ) :
    2 * truncMass a (cube_tower.fullList s r) = cubeExponent a s r := by
  have pad (k : ℕ) (xs : List (Option ℕ)) :
      truncMass a (List.replicate k (some 0) ++ xs) = truncMass a xs := by
    simp [truncMass,List.sum_replicate]
  rw [cube_list,pad,tower_mass_closed,cubeExponent]
  by_cases h : r = 0
  · simp [h, Nat.add_comm 1 s]
  · simp only [ite_eq_right h, Option.map_none,Option.getD_none,min_self,
      show 2-1=1 by rfl,one_mul]
    rw [Nat.add_comm _ a,Nat.mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ',Nat.mul_assoc]

theorem cube_return_closed (a s r : ℕ) {u : ℕ} (hu : Odd u) :
    cubeReturn s (3*2^r*u) a = 2^cubeExponent a s r := by
  rw [(cube_return_profile s r hu).2,cube_mass]


/-! Primary coordinates on the original labelled words of length 3 * 2^s. -/
section
variable {a s : ℕ}

theorem three_unit (a : ℕ) : IsUnit (3:Letters a) := by
  convert odd_unit (1:Letters a) using 1
  ring

noncomputable def thirdPart (a : ℕ) (z : Letters a) := (↑((three_unit a).unit⁻¹) : Letters a)*z

theorem three_third (a : ℕ) (z : Letters a) : 3*thirdPart a z = z := by
  unfold thirdPart
  exact (three_unit a).unit.mul_inv_cancel_left z

noncomputable def tripleSplit (a : ℕ) :
    (ZMod 3 → Letters a) ≃ Letters a × CubeRing a where
  toFun x := (x 0+x 1+x 2, ⟨x 0-x 1,x 2-x 1⟩)
  invFun p :=
    let v := thirdPart a (p.1-p.2.re-p.2.im)
    fun i => if i = 0 then p.2.re+v else if i = 1 then v else p.2.im+v
  left_inv x := by
    have h : thirdPart a (x 0+x 1+x 2-(x 0-x 1)-(x 2-x 1)) = x 1 := by
      apply (three_unit a).mul_right_inj.mp
      rw [three_third]
      ring
    funext i
    rcases (show ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 by decide) i with e | e | e <;>
      rw [e] <;> simp [h,show (2:ZMod 3) ≠ 0 by decide,show (2:ZMod 3) ≠ 1 by decide]
  right_inv p := by
    let v := thirdPart a (p.1-p.2.re-p.2.im)
    have h : 3*v = p.1-p.2.re-p.2.im := three_third _ _
    apply Prod.ext
    · change p.2.re+v+v+(p.2.im+v) = p.1
      calc
        _ = p.2.re+p.2.im+3*v := by ring
        _ = _ := by rw [h]; ring
    · change (⟨p.2.re+v-v,p.2.im+v-v⟩ : CubeRing a) = p.2
      simp

theorem triple_action (x y : ZMod 3 → Letters a) :
    tripleSplit a (fun j => x j + y (j+1)) =
      ((tripleSplit a x).1+(tripleSplit a y).1,
       (tripleSplit a x).2+cubeOmega a*(tripleSplit a y).2) := by
  apply Prod.ext
  · change x 0+y 1+(x 1+y 2)+(x 2+y 0) = x 0+x 1+x 2+(y 0+y 1+y 2)
    ring
  · apply QuadraticAlgebra.ext
    · change x 0+y 1-(x 1+y 2) = x 0-x 1 + (0*(y 0-y 1) + (-1)*1*(y 2-y 1))
      ring
    · change x 2+y 0-(x 1+y 2) =
        x 2-x 1 + (0*(y 2-y 1) + 1*(y 0-y 1) + (-1)*1*(y 2-y 1))
      ring

noncomputable def address (s : ℕ) : ZMod (3*2^s) ≃+* ZMod 3 × ZMod (2^s) :=
  ZMod.chineseRemainder ((show Nat.Coprime 3 2 by decide).pow_right s)

noncomputable def sliceEquiv (a s : ℕ) :
    State a s ≃ (ZMod (2^s) → ZMod 3 → Letters a) where
  toFun x i j := x ((address s).symm (j,i))
  invFun y n := y (address s n).2 (address s n).1
  left_inv x := by funext n; simp
  right_inv y := by funext i j; simp

noncomputable def primaryEquiv (a s : ℕ) :
    State a s ≃ (ZMod (2^s) → Letters a) × (ZMod (2^s) → CubeRing a) :=
  ((sliceEquiv a s).trans (Equiv.arrowCongr (Equiv.refl _) (tripleSplit a))).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

def weighted {R : Type*} [CommRing R] {q : ℕ} (z : R) (x : ZMod q → R) :=
  fun i => x i + z*x (i+1)

theorem primary_step (x : State a s) :
    primaryEquiv a s (step x) =
      (weighted 1 (primaryEquiv a s x).1, weighted (cubeOmega a) (primaryEquiv a s x).2) := by
  let y := sliceEquiv a s x
  have e (i : ZMod (2^s)) : sliceEquiv a s (step x) i = fun j => y i j + y (i+1) (j+1) := by
    funext j
    change x ((address s).symm (j,i)) + x ((address s).symm (j,i) + 1) =
      x ((address s).symm (j,i)) + x ((address s).symm (j+1,i+1))
    rw [show (j+1,i+1) = (j,i)+(1:ZMod 3 × ZMod (2^s)) by rfl,map_add,map_one]
  apply Prod.ext
  · funext i
    change (tripleSplit a (sliceEquiv a s (step x) i)).1 =
      (tripleSplit a (y i)).1+1*(tripleSplit a (y (i+1))).1
    rw [e,triple_action,one_mul]
  · funext i
    change (tripleSplit a (sliceEquiv a s (step x) i)).2 =
      (tripleSplit a (y i)).2+cubeOmega a*(tripleSplit a (y (i+1))).2
    rw [e,triple_action]
end

section
variable {a s : ℕ}

theorem primary_zero (a s : ℕ) : primaryEquiv a s 0 = (0,0) := by
  apply Prod.ext
  · funext i
    change (0:Letters a)+0+0 = 0
    simp
  · funext i
    change (⟨0-0,0-0⟩ : CubeRing a) = 0
    ext <;> simp

theorem primary_iter (x : State a s) (h : ℕ) :
    primaryEquiv a s (step^[h] x) =
      ((weighted 1)^[h] (primaryEquiv a s x).1,
       (weighted (cubeOmega a))^[h] (primaryEquiv a s x).2) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [iterate_succ_apply',primary_step,ih,iterate_succ_apply',iterate_succ_apply']

noncomputable def weightedFixed {R : Type*} [CommRing R] (z : R) (q d : ℕ) :=
  Nat.card {v : ZMod q → R // IsPeriodicPt (weighted z) d v}

noncomputable def weightedKernel {R : Type*} [CommRing R] (z : R) (q h : ℕ) :=
  Nat.card {v : ZMod q → R // (weighted z)^[h] v = 0}

theorem primary_fixed (a s d : ℕ) :
    F a s d = weightedFixed (1:Letters a) (2^s) d * weightedFixed (cubeOmega a) (2^s) d := by
  have test (x : State a s) : IsPeriodicPt step d x ↔
      IsPeriodicPt (weighted 1) d (primaryEquiv a s x).1 ∧
      IsPeriodicPt (weighted (cubeOmega a)) d (primaryEquiv a s x).2 := by
    change step^[d] x = x ↔ _
    rw [← (primaryEquiv a s).injective.eq_iff,primary_iter]
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  let u := Equiv.subtypeEquiv (p := IsPeriodicPt step d)
    (q := fun y => IsPeriodicPt (weighted 1) d y.1 ∧ IsPeriodicPt (weighted (cubeOmega a)) d y.2)
    (primaryEquiv a s) test
  unfold F weightedFixed
  rw [← Nat.card_prod]
  exact Nat.card_congr (u.trans Equiv.subtypeProdEquivProd)

theorem primary_kernel (a s h : ℕ) :
    K a s h = weightedKernel (1:Letters a) (2^s) h * weightedKernel (cubeOmega a) (2^s) h := by
  have test (x : State a s) : step^[h] x = 0 ↔
      (weighted 1)^[h] (primaryEquiv a s x).1 = 0 ∧
      (weighted (cubeOmega a))^[h] (primaryEquiv a s x).2 = 0 := by
    rw [← (primaryEquiv a s).injective.eq_iff,primary_iter,primary_zero,Prod.mk.injEq]
  let u := Equiv.subtypeEquiv (p := fun x => step^[h] x = 0)
    (q := fun y => (weighted 1)^[h] y.1 = 0 ∧ (weighted (cubeOmega a))^[h] y.2 = 0)
    (primaryEquiv a s) test
  unfold K weightedKernel
  rw [← Nat.card_prod]
  exact Nat.card_congr (u.trans (Equiv.subtypeProdEquivProd
    (p := fun x : ZMod (2^s) → Letters a => (weighted 1)^[h] x = 0)
    (q := fun x : ZMod (2^s) → CubeRing a => (weighted (cubeOmega a))^[h] x = 0)))
end


/-! An explicit change of basis from labelled sites to a series block. -/
section
open PowerSeries
variable {R : Type*} [CommRing R] {q : ℕ}

noncomputable def cycleRel (R : Type*) [CommRing R] (q : ℕ) : PowerSeries R := (1+X)^q-1

noncomputable def cycleRoot (R : Type*) [CommRing R] (q : ℕ) :=
  blockMap (cycleRel R q) (1+X)

theorem cycleRoot_pow (R : Type*) [CommRing R] (q : ℕ) : cycleRoot R q ^ q = 1 := by
  have e : blockMap (cycleRel R q) (cycleRel R q) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  unfold cycleRoot
  rw [← map_pow]
  apply sub_eq_zero.mp
  rw [← map_one (blockMap (cycleRel R q)),← map_sub]
  exact e

theorem cycle_expand (x : Fin q → R) :
    shortSeries q x = ∑ j, PowerSeries.C (x j) * X^j.val := by
  ext i
  rw [map_sum]
  by_cases h : i < q
  · rw [Finset.sum_eq_single (⟨i,h⟩ : Fin q)]
    · simp [shortSeries,h,coeff_C_mul]
    · intro j _ ne
      have d : i ≠ j.val := fun e => ne (Fin.ext e.symm)
      simp [coeff_C_mul,coeff_X_pow,d]
    · simp
  · have e (j : Fin q) : i ≠ j.val := fun t => h (t.symm ▸ j.isLt)
    simp [shortSeries,h,coeff_C_mul,coeff_X_pow,e]

variable [NeZero q]

theorem cycleRoot_succ (R : Type*) [CommRing R] (i : ZMod q) :
    cycleRoot R q ^ (i+1).val = cycleRoot R q * cycleRoot R q ^ i.val := by
  let t := cycleRoot R q
  have e (j : ℕ) : t^(j%q) = t^j := by
    calc
      _ = t^(j%q) * (t^q)^(j/q) := by rw [show t^q = 1 from cycleRoot_pow _ _,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [show i+1 = ((↑(i.val+1)):ZMod q) by simp,ZMod.val_natCast,e,pow_succ']

noncomputable def siteMap (R : Type*) [CommRing R] (q : ℕ) [NeZero q] :
    (ZMod q → R) →+ SeriesBlock (cycleRel R q) where
  toFun x := ∑ i : ZMod q, constantIn (cycleRel R q) (x (-i)) * cycleRoot R q ^ i.val
  map_zero' := by simp
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]

theorem site_const (z : R) : constantIn (cycleRel R q) z ∈ (siteMap R q).range := by
  refine ⟨fun i => if i=0 then z else 0,?_⟩
  change (∑ i : ZMod q, constantIn (cycleRel R q) (if -i=0 then z else 0) *
    cycleRoot R q ^ i.val) = _
  rw [Finset.sum_eq_single (0 : ZMod q)]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

theorem site_shift (x : ZMod q → R) :
    siteMap R q (fun i => x (i+1)) = cycleRoot R q * siteMap R q x := by
  let f := fun i : ZMod q => constantIn (cycleRel R q) (x (-i+1)) * cycleRoot R q ^ i.val
  change (∑ i, f i) = cycleRoot R q *
    ∑ i : ZMod q, constantIn (cycleRel R q) (x (-i)) * cycleRoot R q ^ i.val
  rw [← Equiv.sum_comp (Equiv.addRight (1:ZMod q)) f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change constantIn (cycleRel R q) (x (-(i+1)+1)) * cycleRoot R q ^ (i+1).val = _
  rw [show -(i+1)+1 = -i by ring,cycleRoot_succ]
  ring

theorem site_monomial (z : R) (i : ℕ) :
    blockMap (cycleRel R q) (PowerSeries.C z * X^i) ∈ (siteMap R q).range := by
  induction i with
  | zero =>
    rw [pow_zero,mul_one]
    exact site_const z
  | succ i ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨(fun j => x (j+1))-x,?_⟩
    rw [map_sub,site_shift,hx,cycleRoot,← map_mul,← map_sub]
    congr 1
    rw [pow_succ]
    ring

theorem site_surjective {c : R} {a : ℕ} (nil : c^a = 0)
    (ord : InitialOrder c q (cycleRel R q)) : Surjective (siteMap R q) := by
  intro y
  obtain ⟨x,rfl⟩ := (short_bijective nil ord).2 y
  change blockMap (cycleRel R q) (shortSeries q x) ∈ (siteMap R q).range
  rw [cycle_expand,map_sum]
  exact AddSubgroup.sum_mem _ fun _ _ => site_monomial _ _

theorem site_bijective [Finite R] {p a : ℕ} (nil : (p:R)^a = 0)
    (ord : InitialOrder (p:R) q (cycleRel R q)) : Bijective (siteMap R q) := by
  rw [Nat.bijective_iff_surjective_and_card]
  refine ⟨site_surjective nil ord,?_⟩
  rw [block_card nil ord,Nat.card_fun,Nat.card_eq_fintype_card (α := ZMod q),ZMod.card]
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {q : ℕ} [NeZero q]

noncomputable def weightedSeries (z : R) : PowerSeries R := 1+PowerSeries.C z*(1+X)

theorem site_scale (z : R) (x : ZMod q → R) :
    siteMap R q (fun i => z*x i) = constantIn (cycleRel R q) z * siteMap R q x := by
  change (∑ i : ZMod q, constantIn (cycleRel R q) (z*x (-i)) * cycleRoot R q ^ i.val) =
    constantIn (cycleRel R q) z *
      ∑ i : ZMod q, constantIn (cycleRel R q) (x (-i)) * cycleRoot R q ^ i.val
  simp [Finset.mul_sum,mul_assoc]

theorem site_step (z : R) (x : ZMod q → R) :
    siteMap R q (weighted z x) = blockMap (cycleRel R q) (weightedSeries z)*siteMap R q x := by
  change siteMap R q (x + fun i => z*x (i+1)) = _
  rw [map_add,site_scale z (fun i => x (i+1)),site_shift,weightedSeries,map_add,map_one,map_mul]
  change _ = (1+constantIn (cycleRel R q) z*cycleRoot R q)*siteMap R q x
  ring

theorem site_iter (z : R) (x : ZMod q → R) (h : ℕ) :
    siteMap R q ((weighted z)^[h] x) = blockMap (cycleRel R q) (weightedSeries z ^ h) *
      siteMap R q x := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [iterate_succ_apply',site_step,ih,pow_succ',map_mul,mul_assoc]

variable [Finite R] {p a : ℕ}

theorem weighted_fixed_count (nil : (p:R)^a = 0)
    (ord : InitialOrder (p:R) q (cycleRel R q)) (z : R) (d : ℕ) :
    weightedFixed z q d = blockCount (cycleRel R q) (weightedSeries z ^ d - 1) := by
  let e := Equiv.ofBijective (siteMap R q) (site_bijective nil ord)
  unfold weightedFixed blockCount
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  change (weighted z)^[d] x = x ↔
    blockMap (cycleRel R q) (weightedSeries z ^ d - 1) * siteMap R q x = 0
  rw [← (site_bijective nil ord).1.eq_iff,site_iter,map_sub,map_one,sub_mul,one_mul,sub_eq_zero]

theorem weighted_kernel_count (nil : (p:R)^a = 0)
    (ord : InitialOrder (p:R) q (cycleRel R q)) (z : R) (h : ℕ) :
    weightedKernel z q h = blockCount (cycleRel R q) (weightedSeries z ^ h) := by
  let e := Equiv.ofBijective (siteMap R q) (site_bijective nil ord)
  unfold weightedKernel blockCount
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  change (weighted z)^[h] x = 0 ↔
    blockMap (cycleRel R q) (weightedSeries z ^ h) * siteMap R q x = 0
  rw [← (site_bijective nil ord).1.eq_iff,site_iter,map_zero]
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {p a : ℕ}

theorem prime_site_counts [Finite R] (hp : p.Prime) (nil : (p:R)^a = 0)
    (s : ℕ) (z : R) (n : ℕ) :
    weightedFixed z (p^s) n = blockCount (iterLift p X s) (weightedSeries z ^ n - 1) ∧
    weightedKernel z (p^s) n = blockCount (iterLift p X s) (weightedSeries z ^ n) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have ord : InitialOrder (p:R) (p^s) (cycleRel R (p^s)) := iter_order hp nil s
  exact ⟨weighted_fixed_count nil ord z n,weighted_kernel_count nil ord z n⟩

theorem block_unit_count (h z : PowerSeries R) (hz : IsUnit z) : blockCount h z = 1 := by
  have u := hz.map (blockMap h)
  unfold blockCount
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩,⟨0,mul_zero _⟩⟩
  intro x y
  exact Subtype.ext (u.mul_right_inj.mp (x.property.trans y.property.symm))
end


/-! Return and kernel factors on the labelled system, without coordinate hypotheses. -/
section
open PowerSeries

theorem base_fixed (a s : ℕ) {d : ℕ} (hd : 0 < d) :
    weightedFixed (1:Letters a) (2^s) d = 1 := by
  have nil := (prime_digitDrop (p := 2) (by decide) a).nil
  rw [(prime_site_counts Nat.prime_two nil s 1 d).1]
  apply block_unit_count
  apply origin_lift_unit nil
  have e : atOrigin 2 (weightedSeries (1:Letters a)) = 0 := by
    have ex : atOrigin 2 (X (R := Letters a)) = 0 := by simp [atOrigin]
    rw [weightedSeries,map_one,map_add,map_mul,map_one,map_add,map_one,ex,add_zero,one_mul]
    rw [one_add_one_eq_two]
    simpa using (scalar_zero (R := Letters a) 2)
  rw [map_sub,map_pow,e,zero_pow hd.ne',map_one,zero_sub]
  exact isUnit_one.neg

theorem cube_invertible (a : ℕ) : IsUnit (weightedSeries (cubeOmega a)) := by
  apply isUnit_iff_constantCoeff.mpr
  rw [weightedSeries,map_add,map_one,map_mul,constantCoeff_C,map_add,map_one,constantCoeff_X,
    add_zero,mul_one]
  have e : 1 + cubeOmega a = -(cubeOmega a ^ 2) := by rw [cube_square]; ring
  rw [e]
  have u : IsUnit (cubeOmega a) := by
    apply isUnit_of_mul_isUnit_left (y := cubeOmega a^2)
    rw [← pow_succ',cube_cube]
    exact isUnit_one
  exact (u.pow 2).neg

theorem cube_kernel_one (a s h : ℕ) : weightedKernel (cubeOmega a) (2^s) h = 1 := by
  let _ : Finite (CubeRing a) := Finite.of_injective (cubeDigits a) (cubeDigits a).injective
  rw [(prime_site_counts Nat.prime_two (cube_tower a).1.nil s (cubeOmega a) h).2]
  exact block_unit_count _ _ ((cube_invertible a).pow h)

theorem K_local (a s h : ℕ) :
    K a s h = blockCount (iterLift 2 (X (R := Letters a)) s) ((2+X)^h) := by
  have nil := (prime_digitDrop (p := 2) (by decide) a).nil
  rw [primary_kernel,cube_kernel_one,mul_one,(prime_site_counts Nat.prime_two nil s 1 h).2]
  have e : weightedSeries (1:Letters a) = 2+X := by
    rw [weightedSeries,map_one]
    ring
  rw [e]

theorem F_local (a s : ℕ) {d : ℕ} (hd : 0 < d) :
    F a s d = cubeReturn s d a := by
  let _ : Finite (CubeRing a) := Finite.of_injective (cubeDigits a) (cubeDigits a).injective
  rw [primary_fixed,base_fixed a s hd,one_mul,
    (prime_site_counts Nat.prime_two (cube_tower a).1.nil s (cubeOmega a) d).1]
  rfl

theorem F_cube (a s r : ℕ) {u : ℕ} (hu : Odd u) :
    F a s (3*2^r*u) = 2^cubeExponent a s r := by
  have pos : 0 < u := by obtain ⟨k,hk⟩ := hu; omega
  rw [F_local a s (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) pos),
    cube_return_closed a s r hu]

theorem F_full (a s : ℕ) {d : ℕ} (hd : 0 < d) :
    F a s d = if 3 ∣ d then 2^cubeExponent a s (d.factorization 2) else 1 := by
  split
  · next h =>
      obtain ⟨t,rfl⟩ := h
      have ht : t ≠ 0 := by omega
      have ht' : Odd (ordCompl[2] t) := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ht)
      have eq : (3*t).factorization 2 = t.factorization 2 := by
        rw [Nat.factorization_mul (by decide) ht,add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3),zero_add]
      rw [eq,← F_cube a s _ ht',Nat.mul_assoc,Nat.ordProj_mul_ordCompl_eq_self]
  · next h => exact F_noncubic a s hd h

theorem F_layer (a s r : ℕ) : F a s (3*2^r) = 2^cubeExponent a s r := by
  simpa only [Nat.mul_one] using F_cube a s r (show Odd 1 from ⟨0,rfl⟩)

theorem C_layers (a s : ℕ) :
    C a s 1 = 1 ∧ C a s 3 = 2^cubeExponent a s 0-1 ∧
    (∀ r, C a s (3*2^(r+1)) = 2^cubeExponent a s (r+1)-2^cubeExponent a s r) ∧
    (∀ d, d ≠ 1 → (∀ r, d ≠ 3*2^r) → C a s d = 0) := by
  refine ⟨C_one _ _,?_,?_,C_other a s⟩
  · rw [C_three,← F_layer a s 0,pow_zero,mul_one]
  · intro r
    rw [C_double,F_layer,F_layer]
end


/-! Counting fibres under perturbations that gain one digit. -/
section
variable {V : Type*} [AddCommGroup V] {W : Type*}

theorem digit_permutation [Finite V] (N : ℕ) (E : ℕ → V → V → Prop)
    (base : ∀ x y, E 0 x y) (top : ∀ x y, E N x y → x = y)
    (affine : ∀ i a b t, E i a b → E i (t-a) (t-b))
    (f : V → V) (gain : ∀ i x y, i < N → E i x y → E (i+1) (f x) (f y)) :
    Bijective (fun x => x + f x) := by
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨?_,rfl⟩
  intro x y h
  change x + f x = y + f y at h
  have same (i : ℕ) (hi : i ≤ N) : E i x y := by
    induction i with
    | zero => exact base x y
    | succ i ih =>
      have e := affine _ _ _ (x+f x) (gain i x y hi (ih (by omega)))
      rw [add_sub_cancel_right,h,add_sub_cancel_right] at e
      exact e
  exact top x y (same N le_rfl)

omit [AddCommGroup V] in
theorem fibre_equiv_card (pi : V → W) (move : V ≃ V) (dest : W → W)
    (inj : Injective dest) (action : ∀ v, pi (move v) = dest (pi v)) (x : W) :
    Nat.card {v // pi v = x} = Nat.card {v // pi v = dest x} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv move
  intro v
  rw [action,inj.eq_iff]

theorem homogeneous_fibres (pi : V → W) (N : ℕ) [Finite V]
    (E : ℕ → V → V → Prop) (D : ℕ → W → W → Prop)
    [AddCommGroup W]
    (base : ∀ x y, E 0 x y) (top : ∀ x y, E N x y → x = y)
    (affine : ∀ i a b t, E i a b → E i (t-a) (t-b))
    (base' : ∀ x y, D 0 x y) (top' : ∀ x y, D N x y → x = y)
    (affine' : ∀ i a b t, D i a b → D i (t-a) (t-b)) [Finite W]
    (trans : ∀ x y : W, ∃ (f : V → V) (g : W → W),
      (∀ i u v, i < N → E i u v → E (i+1) (f u) (f v)) ∧
      (∀ i u v, i < N → D i u v → D (i+1) (g u) (g v)) ∧
      (∀ v, pi (v+f v) = pi v + g (pi v)) ∧ x+g x=y)
    (x y : W) : Nat.card {v // pi v = x} = Nat.card {v // pi v = y} := by
  obtain ⟨f,g,hf,hg,act,e⟩ := trans x y
  rw [← e]
  exact fibre_equiv_card pi
    (Equiv.ofBijective _ (digit_permutation N E base top affine f hf))
    _ (digit_permutation N D base' top' affine' g hg).1 act x

theorem scalar_obstruction : ∀ y : ZMod 3, y^2 + 1 ≠ 0 := by decide
end

/-! Restrict a power kernel to a shorter word, without extending the alphabet. -/
section
variable {m n : ℕ} [NeZero n]

theorem constant_by_one {A : Type*} (x : ZMod n → A) (e : ∀ i, x (i+1) = x i)
    (j : ZMod n) : x j = x 0 := by
  have f (k : ℕ) : x k = x 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,e,ih]
  simpa only [ZMod.natCast_zmod_val] using f j.val

theorem odd_kernel_const (hn : Odd n) (h : ℕ) (x : Word m n) (hx : step^[h] x = 0)
    (j : ZMod n) : x j = x 0 := by
  induction h generalizing x j with
  | zero =>
    change x = 0 at hx
    simp [hx]
  | succ h ih =>
    rw [iterate_succ_apply] at hx
    have e (i : ZMod n) : x (i+2) = x i := by
      have u := (ih _ hx (i+1)).trans (ih _ hx i).symm
      change x (i+1) + x (i+1+1) = x i + x (i+1) at u
      rw [add_assoc,one_add_one_eq_two] at u
      exact add_left_cancel (u.trans (add_comm _ _))
    have unit : IsUnit (2 : ZMod n) := by
      simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)
    obtain ⟨u, hu⟩ := unit
    obtain ⟨k, rfl⟩ : ∃ k, (2:ZMod n)*k = j :=
      ⟨↑(u⁻¹)*j, by rw [← hu,← mul_assoc,Units.mul_inv,one_mul]⟩
    simpa using constant_by_one (fun i : ZMod n => x (2*i))
      (fun i => by rw [mul_add,mul_one,e]) k

theorem kernel_odd (hn : Odd n) (m h : ℕ) :
    kernelCount m n h = Nat.card {z : ZMod m // (2:ZMod m)^h*z = 0} := by
  have iter (z : ZMod m) (d : ℕ) :
      step^[d] (fun _ : ZMod n => z) = fun _ => (2:ZMod m)^d*z := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [iterate_succ_apply',ih,pow_succ',mul_assoc,two_mul]
      rfl
  let f : {z : ZMod m // (2:ZMod m)^h*z = 0} → {x : Word m n // step^[h] x = 0} :=
    fun z => ⟨fun _ => z.val,by rw [iter]; funext i; exact z.property⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · exact fun _ _ he => Subtype.ext (congrFun (congrArg Subtype.val he) 0)
  · rintro ⟨x,hx⟩
    have eq : x = fun _ => x 0 := funext (odd_kernel_const hn h x hx)
    rw [eq,iter] at hx
    exact ⟨⟨x 0,congrFun hx 0⟩,Subtype.ext eq.symm⟩

theorem kernel_odd_prime (hn : Odd n) {p : ℕ} (hp : p.Prime) (a h : ℕ) :
    kernelCount (p^a) n h = p^(if p = 2 then min a h else 0) := by
  rw [kernel_odd hn]
  split
  · subst p
    simpa using scalar_smith_card 2 a h (by decide)
  · rename_i ne
    have u : IsUnit (2 : ZMod (p^a)) := by
      simpa using (ZMod.isUnit_iff_coprime 2 (p^a)).mpr
        ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two ne)).pow_right a)
    rw [pow_zero]
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩,⟨0,mul_zero _⟩⟩
    intro x y
    exact Subtype.ext ((u.pow h).mul_right_inj.mp (x.property.trans y.property.symm))

theorem sign_succ {R : Type*} [CommRing R] (hn : Even n) (i : ZMod n) :
    (-1:R)^(i+1).val = -((-1:R)^i.val) := by
  have e (j : ℕ) : (-1:R)^(j%n) = (-1:R)^j := by
    calc
      _ = (-1:R)^(j%n) * ((-1:R)^n)^(j/n) := by rw [hn.neg_one_pow,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  rw [show i+1 = ((↑(i.val+1)):ZMod n) by simp,ZMod.val_natCast,e,pow_succ',neg_one_mul]

theorem signed_kernel (hn : Even n) (m h : ℕ) :
    kernelCount m n h = weightedKernel (-1:ZMod m) n h := by
  let f : Word m n → Word m n := fun x i => (-1:ZMod m)^i.val*x i
  have inv : Involutive f := by
    intro x
    funext i
    change (-1:ZMod m)^i.val*((-1:ZMod m)^i.val*x i) = x i
    rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  have act : Semiconj f step (weighted (-1)) := by
    intro x
    funext i
    change (-1:ZMod m)^i.val*(x i + x (i+1)) =
      (-1:ZMod m)^i.val*x i + (-1)*((-1:ZMod m)^(i+1).val*x (i+1))
    rw [sign_succ hn,mul_add,neg_one_mul,neg_mul,neg_neg]
  have at0 : f 0 = 0 := by funext i; simp [f]
  unfold kernelCount weightedKernel
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.ofBijective f inv.bijective)
  intro x
  change step^[h] x = 0 ↔ (weighted (-1))^[h] (f x) = 0
  rw [← act.iterate_right h x,← inv.injective.eq_iff (a := step^[h] x),at0]
end

section
variable {R : Type*} [CommRing R] {b n q : ℕ} [NeZero n]

omit [NeZero n] in
theorem drift_iter (x : ZMod n → R) (v : R)
    (drift : ∀ i, x (i+q) - x i = v) (j : ZMod n) (k : ℕ) :
    x (j+↑(k*q:ℕ)) = x j + k*v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.cast_add,← add_assoc,sub_eq_iff_eq_add.mp (drift _),ih,Nat.cast_succ]
    ring

theorem diff_kernel_period (len : n = b*q) (unit : IsUnit (b:R))
    (h : ℕ) (x : ZMod n → R) (hx : (weighted (-1))^[h] x = 0) (i : ZMod n) :
    x (i+q) = x i := by
  induction h generalizing x i with
  | zero =>
    change x = 0 at hx
    simp [hx]
  | succ h ih =>
    rw [iterate_succ_apply] at hx
    let d := fun j : ZMod n => x (j+q) - x j
    have one (j : ZMod n) : d (j+1) = d j := by
      have e := ih _ hx j
      change x (j+q) + -1*x (j+q+1) = x j + -1*x (j+1) at e
      rw [neg_one_mul,neg_one_mul,← sub_eq_add_neg,← sub_eq_add_neg,add_right_comm] at e
      change x (j+1+q) - x (j+1) = x (j+q) - x j
      have t := sub_eq_iff_eq_add.mp e
      rw [t]
      ring
    have zero := drift_iter (q := q) x (d 0) (constant_by_one d one) i b
    rw [← len,ZMod.natCast_self,add_zero,eq_comm,add_eq_left] at zero
    exact sub_eq_zero.mp ((constant_by_one d one i).trans (unit.mul_right_eq_zero.mp zero))

theorem diff_kernel_reduce [NeZero q] (len : n = b*q) (unit : IsUnit (b:R)) (h : ℕ) :
    weightedKernel (-1:R) n h = weightedKernel (-1:R) q h := by
  have dv : q ∣ n := ⟨b, by rw [len,Nat.mul_comm]⟩
  let pi := ZMod.castHom dv (ZMod q)
  let rep := fun x : ZMod q → R => x ∘ pi
  have sur : Surjective pi := ZMod.castHom_surjective dv
  have inj : Injective rep := sur.injective_comp_right
  have sc : Semiconj rep (weighted (-1)) (weighted (-1)) := by
    intro x
    funext i
    simp [rep,weighted]
  have equiv (x : ZMod q → R) :
      (weighted (-1))^[h] (rep x) = 0 ↔ (weighted (-1))^[h] x = 0 := by
    rw [← sc.iterate_right h x,← inj.eq_iff (b := 0)]
    rfl
  let f : {x : ZMod q → R // (weighted (-1))^[h] x = 0} →
      {x : ZMod n → R // (weighted (-1))^[h] x = 0} :=
    fun x => ⟨rep x.val,(equiv _).mpr x.property⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · exact fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  · rintro ⟨x,hx⟩
    have same (i j : ZMod n) (e : pi i = pi j) : x i = x j := by
      have div : q ∣ (i-j).val := by
        rw [← ZMod.natCast_eq_zero_iff,← map_natCast pi,ZMod.natCast_zmod_val,map_sub,e,sub_self]
      obtain ⟨k,hk⟩ := div
      have diff := drift_iter (q := q) x 0
        (fun t => sub_eq_zero.mpr (diff_kernel_period len unit h x hx t)) j k
      rw [Nat.mul_comm,← hk,ZMod.natCast_zmod_val,add_sub_cancel, mul_zero,add_zero] at diff
      exact diff
    let y := x ∘ surjInv sur
    have e : rep y = x := funext fun i => same _ _ (surjInv_eq sur (pi i))
    exact ⟨⟨y,(equiv y).mp (by rw [e]; exact hx)⟩,Subtype.ext e⟩
end

section
open PowerSeries

noncomputable def diffCount (p a s h : ℕ) :=
  blockCount (iterLift p (X (R := ZMod (p^a))) s) (X^h)

theorem kernel_even_prime {n p b s : ℕ} [NeZero n] (hn : Even n)
    (hp : p.Prime) (len : n = b*p^s) (hb : ¬p ∣ b) (a h : ℕ) :
    kernelCount (p^a) n h = diffCount p a s h := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have unit : IsUnit (b:ZMod (p^a)) :=
    (ZMod.isUnit_iff_coprime b _).mpr (((hp.coprime_iff_not_dvd.mpr hb).symm).pow_right a)
  have nil := (prime_digitDrop hp.pos a).nil
  rw [signed_kernel hn,diff_kernel_reduce len unit,(prime_site_counts hp nil s (-1) h).2]
  unfold diffCount
  apply block_associate ((-1: (PowerSeries (ZMod (p^a)))ˣ)^h)
  rw [weightedSeries,map_neg,map_one,show (↑((-1:(PowerSeries (ZMod (p^a)))ˣ)^h) :
    PowerSeries (ZMod (p^a))) = (-1)^h by simp,← mul_pow]
  rw [show (1:PowerSeries (ZMod (p^a))) + -1*(1+X) = -1*X by ring,sub_self]
  exact dvd_zero _

theorem K_diff (a s h : ℕ) : K a (s+1) h = diffCount 2 a (s+1) h := by
  have hn : Even (3*2^(s+1)) := by
    rw [pow_succ,← Nat.mul_assoc,Nat.mul_two]
    exact ⟨_,rfl⟩
  exact kernel_even_prime hn Nat.prime_two (b := 3) rfl (by decide) a h

theorem diff_time_zero (p a s : ℕ) : diffCount p a s 0 = 1 := by
  unfold diffCount
  apply block_unit_count
  rw [pow_zero]
  exact isUnit_one

theorem diff_size_one {p : ℕ} (hp : p.Prime) (a : ℕ) {h : ℕ} (hh : 0 < h) :
    diffCount p a 0 h = p^a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have nil := (prime_digitDrop hp.pos a).nil
  unfold diffCount
  rw [block_vanish nil _ _ (iter_order hp nil 0)
    (by rw [iterLift_zero]; exact dvd_pow_self _ hh.ne'),Nat.card_eq_fintype_card,
    ZMod.card,pow_zero,pow_one]

theorem diff_precision_zero {p : ℕ} (hp : p.Prime) (s h : ℕ) :
    diffCount p 0 s h = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have nil := (prime_digitDrop hp.pos 0).nil
  have z : (1:PowerSeries (ZMod (p^0))) = 0 := by
    rw [← map_one (PowerSeries.C (R := ZMod (p^0))),show (1:ZMod (p^0)) = 0 by
      rw [pow_zero] at nil; exact nil,map_zero]
  unfold diffCount
  rw [block_vanish nil _ _ (iter_order hp nil s) (by
    have e : (X (R := ZMod (p^0)))^h = 0 := by rw [← one_mul (X^h), z,zero_mul]
    rw [e]; exact dvd_zero _),Nat.card_eq_fintype_card,ZMod.card,pow_zero,one_pow]
end

/-! A finite kernel comparison by counting solutions of a two-term relation. -/
section
variable {R : Type*} [CommRing R]

theorem relation_size {c t : R} (exactness : ∀ x, c*x = 0 ↔ t ∣ x) (f : R) :
    Nat.card {z : R × R // f*z.1 = t*z.2} = scalarCount (c*f) * scalarCount t := by
  let U := {x : R // c*f*x = 0}
  have pick (x : U) : ∃ y, f*x.val = t*y :=
    (exactness _).mp (by rw [← mul_assoc]; exact x.property)
  choose g hg using pick
  let e : U × {y : R // t*y = 0} → {z : R × R // f*z.1 = t*z.2} :=
    fun z => ⟨(z.1.val,g z.1 + z.2.val),by
      change f*z.1.val = t*(g z.1 + z.2.val)
      rw [mul_add,z.2.property,add_zero,hg]⟩
  have bij : Bijective e := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ he
      have eq : (x.val,g x + y.val) = (x'.val,g x' + y'.val) := congrArg Subtype.val he
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      have t : x = x' := Subtype.ext a
      subst x'
      exact Prod.ext rfl (Subtype.ext (add_left_cancel b))
    · rintro ⟨⟨x,y⟩,h⟩
      change f*x = t*y at h
      let v : U := ⟨x,by rw [mul_assoc]; exact (exactness _).mpr ⟨y,h⟩⟩
      refine ⟨(v,⟨y-g v,?_⟩),Subtype.ext (Prod.ext rfl ?_)⟩
      · rw [mul_sub,← hg,← h,show v.val = x from rfl,sub_self]
      · exact add_sub_cancel _ _
  exact (Nat.card_congr (Equiv.ofBijective e bij).symm).trans (Nat.card_prod _ _)

theorem relation_change (f t v d u : R) (unit : IsUnit u) (ht : t = u*v + f*d) :
    Nat.card {z : R × R // f*z.1 = t*z.2} =
      Nat.card {z : R × R // f*z.1 = v*z.2} := by
  obtain ⟨w,rfl⟩ := unit
  let e : R × R ≃ R × R :=
    { toFun z := (z.1 - d*z.2, ↑w*z.2)
      invFun z := (z.1 + d*(↑(w⁻¹)*z.2),↑(w⁻¹)*z.2)
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by rintro ⟨x,y⟩; simp }
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  rintro ⟨x,y⟩
  change f*x = t*y ↔ f*(x-d*y) = v*(↑w*y)
  rw [ht,add_mul,mul_sub,sub_eq_iff_eq_add,mul_assoc f,mul_assoc,mul_left_comm (↑w) v y]

theorem relation_compare [Finite R] {c t k v : R}
    (first : ∀ x, c*x = 0 ↔ t ∣ x) (second : ∀ x, k*x = 0 ↔ v ∣ x)
    (size : scalarCount c = scalarCount k) (f d u : R) (unit : IsUnit u)
    (ht : t = u*v + f*d) : scalarCount (c*f) = scalarCount (k*f) := by
  have special := relation_change 1 t v (t-v) 1 isUnit_one (by ring)
  rw [relation_size first,relation_size second,mul_one,mul_one,size] at special
  have : Nonempty {x : R // k*x = 0} := ⟨⟨0,mul_zero _⟩⟩
  have equal := Nat.mul_left_cancel (show 0 < scalarCount k from Nat.card_pos) special
  have eq := relation_change f t v d u unit ht
  rw [relation_size first,relation_size second,equal] at eq
  have : Nonempty {x : R // v*x = 0} := ⟨⟨0,mul_zero _⟩⟩
  exact Nat.mul_right_cancel (show 0 < scalarCount v from Nat.card_pos) eq
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {h : ℕ} {c t : PowerSeries R}

theorem cut_cancel (a : PowerSeries R) :
    X^(h+1) ∣ X*a ↔ X^h ∣ a := by
  rw [pow_succ']
  exact ⟨fun ⟨b,hb⟩ => ⟨b,X_mul_injective (hb.trans (mul_assoc _ _ _))⟩,
    fun h => mul_dvd_mul_left _ h⟩

theorem cut_eq (f x y : PowerSeries R) :
    blockMap f x = blockMap f y ↔ f ∣ x-y := by
  rw [← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_dvd _ _

theorem cut_generator
    (head : ∀ z, constantCoeff c*z = 0 ↔ constantCoeff t ∣ z)
    (zero : X^h ∣ c*t) (x : PowerSeries R) (hx : X^h ∣ c*x) :
    ∃ y, X^h ∣ x-t*y := by
  induction h generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ h ih =>
    have z : constantCoeff c * constantCoeff x = 0 := by
      rw [← map_mul,← X_dvd_iff]
      exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero h)) hx
    obtain ⟨b,hb⟩ := (head _).mp z
    have div : X ∣ x-t*PowerSeries.C b := by
      rw [X_dvd_iff,map_sub,map_mul,constantCoeff_C,hb,sub_self]
    obtain ⟨v,hv⟩ := div
    have e : X^h ∣ c*v := by
      rw [← cut_cancel,mul_left_comm,← hv,mul_sub,← mul_assoc]
      exact dvd_sub hx (dvd_mul_of_dvd_left zero _)
    obtain ⟨w,hw⟩ := ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ h)) zero) v e
    refine ⟨PowerSeries.C b+X*w,?_⟩
    rw [mul_add,← sub_sub,hv,mul_left_comm t X,← mul_sub,cut_cancel]
    exact hw

theorem cut_ann
    (head : ∀ z, constantCoeff c*z = 0 ↔ constantCoeff t ∣ z)
    (zero : X^h ∣ c*t) (x : SeriesBlock (X^h : PowerSeries R)) :
    blockMap (X^h) c*x = 0 ↔ blockMap (X^h) t ∣ x := by
  constructor
  · obtain ⟨v,rfl⟩ := (show Surjective (blockMap (X^h : PowerSeries R)) from
      Ideal.Quotient.mk_surjective) x
    rw [← map_mul]
    intro e
    obtain ⟨w,hw⟩ := cut_generator head zero v ((Ideal.Quotient.eq_zero_iff_dvd _ _).mp e)
    exact ⟨blockMap (X^h) w,by rw [← map_mul,cut_eq]; exact hw⟩
  · rintro ⟨y,rfl⟩
    have e : blockMap (X^h) (c*t) = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr zero
    rw [← mul_assoc,← map_mul,e,zero_mul]
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {h : ℕ} {c t : PowerSeries R}

theorem cut_size_succ
    (head : ∀ z, constantCoeff c*z = 0 ↔ constantCoeff t ∣ z)
    (zero : X^(h+1) ∣ c*t) :
    blockCount (X^(h+1)) c = scalarCount (constantCoeff c) * blockCount (X^h) c := by
  let A := {z : R // constantCoeff c*z = 0}
  let B := {z : SeriesBlock (X^h : PowerSeries R) // blockMap (X^h) c*z = 0}
  have pick (z : A) : ∃ b, z.val = constantCoeff t*b := (head _).mp z.property
  choose g hg using pick
  let s := fun z : A => t * PowerSeries.C (g z)
  have origin (z : A) : constantCoeff (s z) = z.val := by
    unfold s
    rw [map_mul,constantCoeff_C,← hg]
  have killed (z : A) : X^(h+1) ∣ c*s z := by
    unfold s
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left zero _
  have pick' (z : B) : ∃ v, blockMap (X^h) v = z.val := Ideal.Quotient.mk_surjective _
  choose r hr using pick'
  have tail (v : PowerSeries R) : X^h ∣ c*v ↔ blockMap (X^h) c*blockMap (X^h) v = 0 := by
    rw [← map_mul]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).symm
  let E : A × B → {y : SeriesBlock (X^(h+1) : PowerSeries R) //
      blockMap (X^(h+1)) c*y = 0} := fun z =>
    ⟨blockMap (X^(h+1)) (s z.1 + X*r z.2),by
      rw [← map_mul]
      apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      rw [mul_add,mul_left_comm c X]
      exact dvd_add (killed _) (cut_cancel _ |>.mpr ((tail _).mpr (by rw [hr]; exact z.2.property)))⟩
  have bij : Bijective E := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ eq
      have e : blockMap (X^(h+1)) (s x + X*r y) =
          blockMap (X^(h+1)) (s x' + X*r y') := congrArg Subtype.val eq
      rw [cut_eq] at e
      have a := X_dvd_iff.mp (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero h)) e)
      simp only [map_sub,map_add,map_mul,origin,constantCoeff_X,zero_mul,add_zero,
        sub_eq_zero] at a
      have u : x = x' := Subtype.ext a
      subst x'
      rw [add_sub_add_left_eq_sub,← mul_sub,cut_cancel,← cut_eq,hr,hr] at e
      exact Prod.ext rfl (Subtype.ext e)
    · rintro ⟨v,hv⟩
      obtain ⟨l,rfl⟩ := (show Surjective (blockMap (X^(h+1) : PowerSeries R)) from
        Ideal.Quotient.mk_surjective) v
      rw [← map_mul] at hv
      have dv := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp hv
      let x : A := ⟨constantCoeff l,by
        rw [← map_mul,← X_dvd_iff]
        exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero h)) dv⟩
      have e : X ∣ l-s x := by rw [X_dvd_iff,map_sub,origin]; exact sub_self _
      obtain ⟨j,hj⟩ := e
      have b : X^h ∣ c*j := by
        rw [← cut_cancel,mul_left_comm,← hj,mul_sub]
        exact dvd_sub dv (killed _)
      let y : B := ⟨blockMap (X^h) j,(tail _).mp b⟩
      refine ⟨(x,y),Subtype.ext ?_⟩
      change blockMap (X^(h+1)) (s x + X*r y) = blockMap (X^(h+1)) l
      have q : l = s x + X*j := by rw [← hj,add_sub_cancel]
      rw [q,cut_eq,add_sub_add_left_eq_sub,← mul_sub,cut_cancel,← cut_eq,hr]
  exact (Nat.card_congr (Equiv.ofBijective E bij).symm).trans (Nat.card_prod _ _)

theorem cut_size
    (head : ∀ z, constantCoeff c*z = 0 ↔ constantCoeff t ∣ z)
    (zero : X^h ∣ c*t) :
    blockCount (X^h) c = scalarCount (constantCoeff c)^h := by
  induction h with
  | zero =>
    rw [pow_zero,pow_zero]
    have o : InitialOrder ((0:ℕ):R) 0 (1:PowerSeries R) := by
      exact ⟨by simp,by intros; omega⟩
    rw [block_vanish (p := 0) (show ((0:ℕ):R)^1 = 0 by simp) _ _ o (one_dvd _),pow_zero]
  | succ h ih =>
    rw [cut_size_succ head zero,ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ h)) zero),pow_succ']
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {h p a : ℕ}

theorem monomial_order (b : R) (j : ℕ) : InitialOrder b j (X^j) := by
  refine ⟨by simp,fun i hi => ?_⟩
  rw [coeff_X_pow,ite_eq_right hi.ne]
  exact dvd_zero _

theorem cut_compare [Finite R] {c t f d u : PowerSeries R}
    (head : ∀ z, (p:R)*z = 0 ↔ (p:R)^a ∣ z)
    (nil : (p:R)^(a+1) = 0)
    (hc : constantCoeff c = (p:R)) (ht : constantCoeff t = (p:R)^a)
    (zero : X^h ∣ c*t) (unit : IsUnit u) (decomp : t = u*(p:PowerSeries R)^a + f*d) :
    blockCount (X^h) (c*f) = blockCount (X^h) ((p:PowerSeries R)*f) := by
  have e : ∀ z, constantCoeff c*z = 0 ↔ constantCoeff t ∣ z := by rwa [hc,ht]
  have b : ∀ z, constantCoeff (p:PowerSeries R)*z = 0 ↔
      constantCoeff ((p:PowerSeries R)^a) ∣ z := by rwa [map_pow,map_natCast]
  have hz : X^h ∣ (p:PowerSeries R)*(p:PowerSeries R)^a := by
    rw [← pow_succ',← map_natCast (PowerSeries.C (R := R)),← map_pow,nil,map_zero]
    exact dvd_zero _
  have equal : blockCount (X^h) c = blockCount (X^h) (p:PowerSeries R) := by
    rw [cut_size e zero,cut_size b hz,hc,map_natCast]
  have : Finite (SeriesBlock (X^h : PowerSeries R)) :=
    Finite.of_surjective _ (short_bijective nil (monomial_order _ h)).2
  unfold blockCount
  rw [map_mul,map_mul]
  exact relation_compare (cut_ann e zero) (cut_ann b hz) equal (blockMap (X^h) f)
    (blockMap (X^h) d) (blockMap (X^h) u) (unit.map _) (by rw [decomp,map_add,map_mul,map_mul])

theorem prime_head (hp : 0 < p) (a : ℕ) (z : ZMod (p^(a+1))) :
    (p:ZMod (p^(a+1)))*z = 0 ↔ (p:ZMod (p^(a+1)))^a ∣ z := by
  have : NeZero p := ⟨hp.ne'⟩
  constructor
  · intro e
    have ev : p^a ∣ z.val := by
      rw [← ZMod.natCast_eq_zero_iff,← map_natCast (primeDrop p a),ZMod.natCast_zmod_val,
        ← primeDrop_ann hp]
      exact e
    rw [← ZMod.natCast_zmod_val z,← Nat.cast_pow]
    exact Nat.cast_dvd_cast ev
  · rintro ⟨x,rfl⟩
    rw [← mul_assoc,← pow_succ',← Nat.cast_pow,ZMod.natCast_self,zero_mul]

theorem diff_low (hp : p.Prime) {s : ℕ}
    {c t d u : PowerSeries (ZMod (p^(a+1)))}
    (fac : iterLift p X (s+1) = c * iterLift p X s)
    (hc : constantCoeff c = p) (ht : constantCoeff t = (p:ZMod (p^(a+1)))^a)
    (zero : X^h ∣ c*t) (unit : IsUnit u) (dec : t = u*(p:PowerSeries (ZMod (p^(a+1))))^a +
      iterLift p X s*d) :
    diffCount p (a+1) (s+1) h = p^h * diffCount p a s h := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have dr := prime_digitDrop hp.pos a
  have nil := dr.2.2.1
  unfold diffCount
  rw [block_exchange nil (iter_order hp nil (s+1)) (monomial_order _ h),fac,
    cut_compare (prime_head hp.pos a) nil hc ht zero unit dec,
    dr.lift hp.pos (monomial_order _ h),one_mul,map_pow,map_X,project_lift,map_X,
    block_exchange dr.nil (monomial_order _ h) (iter_order hp dr.nil s)]
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {p : ℕ}

theorem lift_origin (p s : ℕ) : constantCoeff (iterLift p (X (R := R)) s) = 0 := by
  simp [iterLift]

theorem cyclotomic_cut (hp : p.Prime) (s : ℕ) :
    ∃ U D : PowerSeries R, constantCoeff U = 1 ∧
      X^((p-1)*p^s) + (p:PowerSeries R)*U = (p:PowerSeries R) + iterLift p X s*D ∧
      iterLift p X (s+1) = (X^((p-1)*p^s) + (p:PowerSeries R)*U)*iterLift p X s := by
  let f := iterLift p (X (R := R)) s
  let W := (p-1)*p^s
  have hf : constantCoeff f = 0 := lift_origin p s
  have j : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hw : 0 < W := Nat.mul_pos j (pow_pos hp.pos _)
  let D := f^(p-2) + (p:PowerSeries R)*binTail p f
  have e : (p:PowerSeries R) + f*D = f^(p-1) + (p:PowerSeries R)*(1+f*binTail p f) := by
    have h : f^(p-1) = f*f^(p-2) := by
      rw [← pow_succ',show p-2+1 = p-1 by omega]
    unfold D
    rw [h]
    ring
  have dv : (p:PowerSeries R) ∣ (p:PowerSeries R) + f*D - X^W := by
    rw [e,add_sub_right_comm]
    apply dvd_add _ (dvd_mul_right _ _)
    unfold W
    rw [Nat.mul_comm,pow_mul,← geom_sum₂_mul]
    obtain ⟨v,hv⟩ := iter_monomial (R := R) hp s
    exact dvd_mul_of_dvd_right ⟨v,by unfold f; rw [hv]; ring⟩ _
  obtain ⟨V,hV⟩ := dv
  have hv : (p:R)*constantCoeff V = p := by
    have cv := congrArg constantCoeff hV
    simpa [hf,zero_pow hw.ne'] using cv.symm
  let U := V - PowerSeries.C (constantCoeff V) + 1
  have hu : X^W + (p:PowerSeries R)*U = (p:PowerSeries R) + f*D := by
    have z : (p:PowerSeries R)*PowerSeries.C (constantCoeff V) = p := by
      rw [← map_natCast (PowerSeries.C (R := R)),← map_mul,hv]
    unfold U
    rw [mul_add,mul_sub,z,← hV]
    ring
  refine ⟨U,D,by simp [U],hu,?_⟩
  rw [iterLift_step,bin_expansion hp]
  change f^p + (p:PowerSeries R)*f*(1+f*binTail p f) = (X^W + (p:PowerSeries R)*U)*f
  have hm : f^(p-1)*f = f^p := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
  rw [hu,e,add_mul,hm]
  ring
end

section
open PowerSeries
variable {R : Type*} [CommRing R] {W p a s h : ℕ}

theorem cut_geometric {U D f : PowerSeries R} (hu : constantCoeff U = 1)
    (e : X^W + (p:PowerSeries R)*U = (p:PowerSeries R) + f*D) (a : ℕ) :
    ∃ t u d : PowerSeries R, constantCoeff u = 1 ∧ t = u*(p:PowerSeries R)^a + f*d ∧
      (X^W + (p:PowerSeries R)*U)*t =
        ((p:PowerSeries R)*U)^(a+1) - (-(X^W))^(a+1) := by
  induction a with
  | zero =>
    refine ⟨1,1,0,map_one _,by simp,?_⟩
    ring
  | succ a ih =>
    obtain ⟨t,u,d,cu,td,eq⟩ := ih
    let t' := ((p:PowerSeries R)*U)^(a+1)-X^W*t
    let u' := U^(a+1)+(U-1)*u
    let d' := (p:PowerSeries R)*(U-1)*d-D*t
    refine ⟨t',u',d',by simp [u',hu],?_,?_⟩
    · have w : (X:PowerSeries R)^W = f*D - (p:PowerSeries R)*(U-1) := by
        rw [eq_sub_iff_add_eq,mul_sub,mul_one,← add_sub_assoc,e,add_sub_cancel_left]
      unfold t' u' d'
      rw [w,td,mul_pow,pow_succ (p:PowerSeries R) a]
      ring
    · unfold t'
      rw [pow_succ _ (a+1),pow_succ (-(X^W)) (a+1)]
      calc
        _ = ((p:PowerSeries R)*U)^(a+1)*((p:PowerSeries R)*U) +
            X^W*(((p:PowerSeries R)*U)^(a+1) - (X^W + (p:PowerSeries R)*U)*t) := by ring
        _ = _ := by rw [eq]; ring

theorem diff_low_closed (hp : p.Prime) (bound : h ≤ (a+1)*((p-1)*p^s)) :
    diffCount p (a+1) (s+1) h = p^h * diffCount p a s h := by
  obtain ⟨U,D,hu,eq,fac⟩ := cyclotomic_cut (R := ZMod (p^(a+1))) hp s
  obtain ⟨t,u,d,cu,td,prod⟩ := cut_geometric hu eq a
  refine diff_low hp fac ?_ ?_ ?_ (isUnit_iff_constantCoeff.mpr (by rw [cu]; exact isUnit_one)) td
  · rw [eq,map_add,map_natCast,map_mul,lift_origin,zero_mul,add_zero]
  · rw [td,map_add,map_mul,map_mul,lift_origin,zero_mul,add_zero,map_pow,map_natCast,cu,one_mul]
  · have nil : (p:PowerSeries (ZMod (p^(a+1))))^(a+1) = 0 := by
      rw [← Nat.cast_pow,← map_natCast (PowerSeries.C (R := ZMod (p^(a+1)))),
        ZMod.natCast_self,map_zero]
    rw [prod,mul_pow,nil,zero_mul,zero_sub,neg_pow,← pow_mul]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by rw [Nat.mul_comm]; exact bound)) _)
end

/-! Above the cutoff, cancel the cyclotomic factor and count the last digit. -/
section
open PowerSeries
variable {R : Type*} [CommRing R] {p a w W : ℕ}

theorem cancel_block {f c : PowerSeries R} (nil : (p:R)^a = 0)
    (ofc : InitialOrder (p:R) (W+w) (c*f)) (of' : InitialOrder (p:R) w f)
    (oc : InitialOrder (p:R) W c) (size : Nat.card R = p^a) (hp : 0 < p)
    (g : PowerSeries R) :
    blockCount (c*f) (c*g) = p^(a*W) * blockCount f g := by
  let pi : SeriesBlock (c*f) →+* SeriesBlock f :=
    Ideal.Quotient.lift (Ideal.span {c*f}) (blockMap f) (by
      intro x hx
      apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      exact dvd_trans (dvd_mul_left f c) (Ideal.mem_span_singleton.mp hx))
  have mk (x : PowerSeries R) : pi (blockMap (c*f) x) = blockMap f x := rfl
  have sur : Surjective pi := by
    intro y
    obtain ⟨x,rfl⟩ := (series_principal nil of').1 y
    exact ⟨_,mk x⟩
  have fibre : Nat.card {x // pi x = 0} = p^(a*W) := by
    apply Nat.mul_right_cancel (show 0 < (p^a)^w from pow_pos (pow_pos hp a) w)
    have e := fibre_size sur
    rw [block_card nil ofc,block_card nil of',size] at e
    rw [← e,pow_add,pow_mul]
  have test (y : SeriesBlock (c*f)) :
      blockMap (c*f) (c*g)*y = 0 ↔ blockMap f g*pi y = 0 := by
    obtain ⟨x,rfl⟩ := (series_principal nil ofc).1 y
    rw [mk,← map_mul,← map_mul,(series_principal nil ofc).2.1,
      (series_principal nil of').2.1,mul_assoc]
    refine ⟨fun ⟨z,hz⟩ => ⟨z,?_⟩,fun h => mul_dvd_mul_left _ h⟩
    exact (series_principal nil oc).2.2 (hz.trans (mul_assoc _ _ _))
  let E := (Equiv.subtypeEquivRight test).trans
    (fibreSplit sur (fun y => blockMap f g*y = 0))
  unfold blockCount
  rw [Nat.card_congr E,Nat.card_prod,fibre]
end

section
open PowerSeries
variable {p : ℕ}

theorem diff_first_digit (hp : p.Prime) (s e : ℕ) :
    diffCount p 1 s e = p^min e (p^s) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have nil := (prime_digitDrop hp.pos 1).nil
  have z : (p:PowerSeries (ZMod (p^1))) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := ZMod (p^1))),show (p:ZMod (p^1)) = 0 by
      simpa only [pow_one] using nil,map_zero]
  obtain ⟨v,hv⟩ := iter_monomial (R := ZMod (p^1)) hp s
  rw [z,zero_mul,add_zero] at hv
  unfold diffCount
  rw [hv]
  rcases le_total e (p^s) with h|h
  · rw [block_exchange nil (monomial_order _ _) (monomial_order _ _),
      block_vanish nil _ _ (monomial_order _ _) (pow_dvd_pow X h),
      Nat.card_eq_fintype_card,ZMod.card,pow_one,min_eq_left h]
  · rw [block_vanish nil _ _ (monomial_order _ _) (pow_dvd_pow X h),
      Nat.card_eq_fintype_card,ZMod.card,pow_one,min_eq_right h]

theorem diff_last_digit (hp : p.Prime) (s e a : ℕ) :
    blockCount (iterLift p (X (R := ZMod (p^(a+1)))) s)
      ((p:PowerSeries (ZMod (p^(a+1))))^a*X^e) = p^(a*p^s + min e (p^s)) := by
  induction a with
  | zero =>
    rw [pow_zero,one_mul,Nat.zero_mul,Nat.zero_add (min e (p^s))]
    exact diff_first_digit hp s e
  | succ a ih =>
    have dr := prime_digitDrop hp.pos (a+1)
    rw [pow_succ' (p:PowerSeries (ZMod (p^(a+1+1)))),mul_assoc,dr.lift hp.pos (iter_order hp dr.2.2.1 s),
      project_lift,map_X,map_mul,map_pow,map_natCast,map_pow,map_X,ih,one_mul,
      ← pow_add,Nat.succ_mul]
    congr 1
    omega
end

section
open PowerSeries
variable {p : ℕ}

theorem diff_high_closed (hp : p.Prime) (a s e : ℕ) :
    diffCount p (a+1) (s+1) ((a+1)*((p-1)*p^s) + e) =
      p^((a+1)*((p-1)*p^s) + (a*p^s + min e (p^s))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let R := ZMod (p^(a+1))
  let w := p^s
  let W := (p-1)*w
  let f := iterLift p (X (R := R)) s
  obtain ⟨U,D,hu,eq,fac⟩ := cyclotomic_cut (R := R) hp s
  let c := X^W + (p:PowerSeries R)*U
  obtain ⟨t,u,d,cu,td,prod⟩ := cut_geometric hu eq a
  have nil : (p:R)^(a+1) = 0 := (prime_digitDrop hp.pos (a+1)).nil
  have oc : InitialOrder (p:R) W c := by
    simpa only [mul_one] using order_from_split nil W (1:PowerSeries R) U isUnit_one
  have ew : W+w = p^(s+1) := by
    unfold W w
    rw [← Nat.succ_mul,show (p-1).succ = p by have := hp.pos; omega,pow_succ']
  have ofc : InitialOrder (p:R) (W+w) (c*f) := by
    rw [ew]
    change InitialOrder _ _ ((X^((p-1)*p^s)+(p:PowerSeries R)*U)*iterLift p X s)
    rw [← fac]
    exact iter_order hp nil (s+1)
  have size : Nat.card R = p^(a+1) := by unfold R; rw [Nat.card_eq_fintype_card,ZMod.card]
  have nil' : (p:PowerSeries R)^(a+1) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := R)),← map_pow,nil,map_zero]
  have ex : c*t = -((-1:PowerSeries R)^(a+1))*X^((a+1)*W) := by
    unfold c W w
    rw [prod,mul_pow,nil',zero_mul,zero_sub,neg_pow,← pow_mul,Nat.mul_comm (a+1),neg_mul]
  have hu' : IsUnit (-((-1:PowerSeries R)^(a+1))) := (isUnit_one.neg.pow _).neg
  have associate : blockCount (c*f) (c*(t*X^e)) =
      blockCount (c*f) (X^((a+1)*W+e)) := by
    apply block_associate hu'.unit
    rw [hu'.unit_spec,← mul_assoc,ex,pow_add (X (R := R)) ((a+1)*W) e,mul_assoc,sub_self]
    exact dvd_zero _
  have hu'' : IsUnit u := isUnit_iff_constantCoeff.mpr (by rw [cu]; exact isUnit_one)
  have short : blockCount f (t*X^e) = blockCount f ((p:PowerSeries R)^a*X^e) := by
    apply block_associate hu''.unit
    refine ⟨d*X^e,?_⟩
    rw [hu''.unit_spec,td]
    unfold f
    ring
  unfold diffCount
  rw [fac,← associate,cancel_block nil ofc (iter_order hp nil s) oc size hp.pos,short,
    diff_last_digit hp,← pow_add]
end

section
variable {p s a h : ℕ}

theorem diff_count_closed (hp : p.Prime) (a s : ℕ) (hh : 0 < h) :
    diffCount p a s h = p^powerLength p h a s := by
  induction s generalizing a with
  | zero => rw [diff_size_one hp a hh,powerLength]
  | succ s ih =>
    cases a with
    | zero => rw [diff_precision_zero hp,powerLength,pow_zero]
    | succ a =>
      let W := (p-1)*p^s
      have width : (1+(a+1)*(p-1))*p^s = (a+1)*W+p^s := by unfold W; ring
      rw [powerLength,width]
      by_cases small : h ≤ (a+1)*W
      · rw [diff_low_closed hp small,ih a,min_eq_left (Nat.le_add_right_of_le small),pow_add]
      · have u : (1+a*(p-1))*p^(s-1) ≤ h := by
          have v : (1+a*(p-1))*p^(s-1) ≤ ((a+1)*(p-1))*p^s := by
            apply Nat.mul_le_mul _ (Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _))
            rw [Nat.add_mul,one_mul]
            have := hp.two_le
            omega
          rw [Nat.mul_assoc] at v
          exact le_trans v (le_of_not_ge small)
        rw [power_length_saturated hp.pos h a s u]
        obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
        rw [diff_high_closed hp]
        congr 1
        change (a+1)*W+(a*p^s+min e (p^s)) = _
        omega

theorem diff_recursion (hp : p.Prime) (a s : ℕ) (hh : 0 < h) :
    diffCount p (a+1) (s+1) h =
      p^min h ((1+(a+1)*(p-1))*p^s)*diffCount p a s h := by
  rw [diff_count_closed hp _ _ hh,diff_count_closed hp _ _ hh,powerLength,pow_add]

theorem kernel_even_closed {n b : ℕ} [NeZero n] (hn : Even n)
    (hp : p.Prime) (len : n = b*p^s) (hb : ¬p ∣ b) (a : ℕ) (hh : 0 < h) :
    kernelCount (p^a) n h = p^(a-s +
      ∑ i ∈ Finset.range (min a s), min h ((1+(a-i)*(p-1))*p^(s-1-i))) := by
  rw [kernel_even_prime hn hp len hb,diff_count_closed hp _ _ hh,power_length_expansion]

theorem kernel_start (m n : ℕ) : kernelCount m n 0 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩,⟨0,rfl⟩⟩

theorem K_complete (a s h : ℕ) :
    K a s h = if h = 0 then 1 else
      if s = 0 then 2^min a h else 2^powerLength 2 h a s := by
  by_cases e : h = 0
  · subst h
    rw [ite_eq_left rfl]
    exact kernel_start _ _
  rw [ite_eq_right e]
  cases s with
  | zero => rw [ite_eq_left rfl,K_three]
  | succ s => rw [ite_eq_right (Nat.succ_ne_zero s),K_diff,diff_count_closed Nat.prime_two _ _
      (Nat.pos_of_ne_zero e)]
end

section
variable {p a s h k : ℕ}

theorem power_length_time (p a s : ℕ) (hk : h ≤ k) :
    powerLength p h a s ≤ powerLength p k a s := by
  induction s generalizing a with
  | zero => simp [powerLength]
  | succ s ih =>
    cases a with
    | zero => simp [powerLength]
    | succ a =>
      rw [powerLength,powerLength]
      exact Nat.add_le_add (min_le_min_right _ hk) (ih _)

theorem diff_saturated (hp : p.Prime) (hh : 0 < h)
    (bound : (1+a*(p-1))*p^(s-1) ≤ h) :
    diffCount p a s h = p^(a*p^s) := by
  rw [diff_count_closed hp _ _ hh,power_length_saturated hp.pos h a s bound]

theorem diff_growth (hp : p.Prime) (ha : 0 < a) :
    diffCount p a (s+1) h < diffCount p a (s+1) (h+1) ↔ h < (1+a*(p-1))*p^s := by
  cases a with
  | zero => omega
  | succ a =>
    by_cases b : h < (1+(a+1)*(p-1))*p^s
    · refine ⟨fun _ => b,fun _ => ?_⟩
      rw [diff_count_closed hp _ _ (Nat.succ_pos h),powerLength,min_eq_left b]
      by_cases z : h = 0
      · subst h
        rw [diff_time_zero]
        exact Nat.one_lt_pow (by omega) hp.one_lt
      · rw [diff_count_closed hp _ _ (Nat.pos_of_ne_zero z),powerLength,
          min_eq_left (Nat.le_of_lt b)]
        exact Nat.pow_lt_pow_right hp.one_lt
          (Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_self h) (power_length_time _ _ _ (Nat.le_succ h)))
    · have low : 0 < (1+(a+1)*(p-1))*p^s :=
        Nat.mul_pos (by omega) (pow_pos hp.pos _)
      have bd : (1+(a+1)*(p-1))*p^(s+1-1) ≤ h := by rw [Nat.add_sub_cancel]; omega
      rw [diff_saturated hp (low.trans_le (le_of_not_gt b)) bd,
        diff_saturated hp (Nat.succ_pos h) (Nat.le_succ_of_le bd)]
      exact iff_of_false (lt_irrefl _) b

theorem kernel_even_growth {n b : ℕ} [NeZero n] (hn : Even n) (hp : p.Prime)
    (len : n = b*p^s) (hb : ¬p ∣ b) (ha : 0 < a) :
    kernelCount (p^a) n h < kernelCount (p^a) n (h+1) ↔
      h < (if s = 0 then 1 else (1+a*(p-1))*p^(s-1)) := by
  rw [kernel_even_prime hn hp len hb,kernel_even_prime hn hp len hb]
  cases s with
  | zero =>
    rw [ite_eq_left rfl,diff_size_one hp a (Nat.succ_pos h)]
    cases h with
    | zero =>
      rw [diff_time_zero]
      exact iff_of_true (Nat.one_lt_pow ha.ne' hp.one_lt) (by decide)
    | succ h =>
      rw [diff_size_one hp a (Nat.succ_pos h)]
      exact iff_of_false (lt_irrefl _) (by omega)
  | succ s =>
    rw [ite_eq_right (Nat.succ_ne_zero s),Nat.add_sub_cancel]
    exact diff_growth hp ha

theorem kernel_odd_growth {n : ℕ} [NeZero n] (hn : Odd n) (hp : p.Prime) (a h : ℕ) :
    kernelCount (p^a) n h < kernelCount (p^a) n (h+1) ↔
      h < (if p = 2 then a else 0) := by
  rw [kernel_odd_prime hn hp,kernel_odd_prime hn hp,Nat.pow_lt_pow_iff_right hp.one_lt]
  split <;> omega
end

section
variable {n p b s h : ℕ} [NeZero n]

theorem kernel_even_saturated (hn : Even n) (hp : p.Prime) (len : n = b*p^s)
    (hb : ¬p ∣ b) (a : ℕ)
    (bound : (if s = 0 then 1 else (1+a*(p-1))*p^(s-1)) ≤ h) :
    kernelCount (p^a) n h = p^(a*p^s) := by
  rw [kernel_even_prime hn hp len hb]
  cases s with
  | zero =>
    rw [ite_eq_left rfl] at bound
    rw [diff_size_one hp a bound,pow_zero,mul_one]
  | succ s =>
    rw [ite_eq_right (Nat.succ_ne_zero _)] at bound
    exact diff_saturated hp ((Nat.mul_pos (by omega) (pow_pos hp.pos _)).trans_le bound) bound

theorem kernel_odd_saturated (hn : Odd n) (hp : p.Prime) (a : ℕ)
    (bound : (if p = 2 then a else 0) ≤ h) :
    kernelCount (p^a) n h = p^(if p = 2 then a else 0) := by
  rw [kernel_odd_prime hn hp]
  by_cases e : p = 2
  · rw [ite_eq_left e] at bound
    rw [ite_eq_left e,ite_eq_left e,min_eq_left bound]
  · rw [ite_eq_right e,ite_eq_right e]
end

/-! Assemble all prime powers, including the empty product at modulus one. -/
theorem prime_product (f : ℕ → ℕ) (one : f 1 = 1)
    (mul : ∀ u v : ℕ, Nat.Coprime u v → f (u*v) = f u * f v)
    (m : ℕ) [NeZero m] :
    f m = ∏ p ∈ m.primeFactors, f (p^m.factorization p) := by
  have group (s : Finset ℕ) (primes : ∀ p ∈ s, Nat.Prime p) :
      f (∏ p ∈ s, p^m.factorization p) = ∏ p ∈ s, f (p^m.factorization p) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using one
    | @insert p s fresh ih =>
      have hp := primes p (Finset.mem_insert_self _ _)
      have prime (q) (hq : q ∈ s) := primes q (Finset.mem_insert_of_mem hq)
      have cp : Nat.Coprime p (∏ q ∈ s, q^m.factorization q) := by
        apply Finset.prod_induction _ (Nat.Coprime p)
          (fun _ _ he hf => he.mul_right hf) (Nat.coprime_one_right _)
        intro q hq
        exact ((Nat.coprime_primes hp (prime q hq)).mpr (by
          intro e; exact fresh (e.symm ▸ hq))).pow_right _
      rw [Finset.prod_insert fresh,Finset.prod_insert fresh,mul _ _ (cp.pow_left _),ih prime]
  exact (congrArg f (Nat.prod_primeFactors_pow_factorization (NeZero.ne m))).trans
    (group _ (fun _ hp => Nat.prime_of_mem_primeFactors hp))

theorem kernel_mod_one (n h : ℕ) : kernelCount 1 n h = 1 := by
  have : Nonempty {x : Word 1 n // step^[h] x = 0} := ⟨⟨0,Subsingleton.elim _ _⟩⟩
  exact Nat.card_unique

theorem fixed_mod_one (n d : ℕ) : fixedCount 1 n d = 1 := by
  have : Nonempty {x : Word 1 n // IsPeriodicPt step d x} := ⟨⟨0,Subsingleton.elim _ _⟩⟩
  exact Nat.card_unique

theorem fixed_prime_factors (m n d : ℕ) [NeZero m] :
    fixedCount m n d = ∏ p ∈ m.primeFactors, fixedCount (p^m.factorization p) n d :=
  prime_product (fun a => fixedCount a n d) (fixed_mod_one n d)
    (fun _ _ cp => fixedCount_crt cp n d) m

theorem kernel_prime_factors (m n h : ℕ) [NeZero m] :
    kernelCount m n h = ∏ p ∈ m.primeFactors, kernelCount (p^m.factorization p) n h :=
  prime_product (fun a => kernelCount a n h) (kernel_mod_one n h)
    (fun _ _ cp => kernelCount_crt cp n h) m

noncomputable def tailExponent (p a n h : ℕ) :=
  if h = 0 then 0 else if Even n then
    let s := n.factorization p
    a-s + ∑ i ∈ Finset.range (min a s), min h ((1+(a-i)*(p-1))*p^(s-1-i))
  else if p = 2 then min a h else 0

theorem kernel_prime_closed {p : ℕ} (hp : p.Prime) (a n h : ℕ) [NeZero n] :
    kernelCount (p^a) n h = p^tailExponent p a n h := by
  unfold tailExponent
  by_cases e : h = 0
  · subst h
    rw [ite_eq_left rfl,kernel_start,pow_zero]
  rw [ite_eq_right e]
  by_cases ev : Even n
  · rw [ite_eq_left ev]
    exact kernel_even_closed ev hp
      ((Nat.ordProj_mul_ordCompl_eq_self n p).symm.trans (Nat.mul_comm _ _))
      (Nat.not_dvd_ordCompl hp (NeZero.ne n)) a (Nat.pos_of_ne_zero e)
  · rw [ite_eq_right ev]
    exact kernel_odd_prime (Nat.not_even_iff_odd.mp ev) hp a h

theorem kernel_full (m n h : ℕ) [NeZero m] [NeZero n] :
    kernelCount m n h =
      ∏ p ∈ m.primeFactors, p^tailExponent p (m.factorization p) n h := by
  rw [kernel_prime_factors]
  exact Finset.prod_congr rfl fun _ hp =>
    kernel_prime_closed (Nat.prime_of_mem_primeFactors hp) _ _ _

/-! Recover the expression indexed by the individual factors. -/
theorem clipped_columns {W : ℕ} (hw : 0 < W) (a u : ℕ) :
    (∑ i ∈ Finset.range (min W u), min a (1+(u-1-i)/W)) = min (a*W) u := by
  induction a generalizing u with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul]
    by_cases low : u ≤ W
    · rw [min_eq_right low,min_eq_right (by omega : u ≤ a*W + W)]
      calc
        _ = ∑ _i ∈ Finset.range u, (1:ℕ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Nat.div_eq_of_lt (by omega : u-1-i < W)]
          omega
        _ = u := by simp
    · let k := min W (u-W)
      let f := fun i => min (a+1) (1+(u-1-i)/W)
      have top : (∑ i ∈ Finset.range k, f i) = min (a*W) (u-W) + k := by
        rw [← ih]
        calc
          _ = ∑ i ∈ Finset.range k, (min a (1+(u-W-1-i)/W) + 1) := by
            apply Finset.sum_congr rfl
            intro i hi
            have e := Finset.mem_range.mp hi
            unfold k at e
            have b : u-1-i = u-W-1-i+W := by omega
            unfold f
            rw [b,Nat.add_div_right _ hw]
            omega
          _ = _ := by rw [Finset.sum_add_distrib]; simp [k]
      have rest : (∑ i ∈ Finset.range (W-k), f (k+i)) = W-k := by
        calc
          _ = ∑ _i ∈ Finset.range (W-k), (1:ℕ) := by
            apply Finset.sum_congr rfl
            intro i hi
            have e := Finset.mem_range.mp hi
            have b : u-1-(k+i) < W := by unfold k at *; omega
            unfold f
            rw [Nat.div_eq_of_lt b]
            omega
          _ = _ := by simp
      rw [min_eq_left (by omega : W ≤ u)]
      change (∑ i ∈ Finset.range W, f i) = _
      have eq := Finset.sum_range_add f k (W-k)
      have k_le : k ≤ W := min_le_left _ _
      rw [show k+(W-k) = W by omega,top,rest] at eq
      omega

theorem clipped_group {W : ℕ} (hw : 0 < W) (a b u : ℕ) :
    (∑ i ∈ Finset.range (min W u), min a (b+1+(u-1-i)/W)) =
      min a b * min W u + min ((a-b)*W) u := by
  calc
    _ = ∑ i ∈ Finset.range (min W u), (min a b + min (a-b) (1+(u-1-i)/W)) := by
      apply Finset.sum_congr rfl
      intro i _
      generalize (u-1-i)/W = v
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib,clipped_columns hw,Finset.sum_const,Finset.card_range,
        Nat.nsmul_eq_mul,Nat.mul_comm (min W u)]

noncomputable def tailTerm (p a s h i : ℕ) :=
  let l := Nat.log p (i+1)
  min a (s-l + (h-1-(i+1))/((p-1)*p^l))

noncomputable def individualLength (p a s h : ℕ) :=
  a + ∑ i ∈ Finset.range (min (h-1) (p^s-1)), tailTerm p a s h i

theorem individual_step {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (a s : ℕ) :
    individualLength p (a+1) (s+1) h =
      min h ((1+(a+1)*(p-1))*p^s) + individualLength p a s h := by
  let w := p^s
  let W := (p-1)*w
  let u := h-w
  let k := min (h-1) (w-1)
  have hw : 0 < w := pow_pos hp.pos _
  have hW : 0 < W := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hw
  have size : p^(s+1) = w+W := by
    unfold W w
    rw [Nat.add_comm (p^s) ((p-1)*p^s),← Nat.succ_mul,show (p-1).succ = p by have := hp.pos; omega,pow_succ']
  have bound : min (h-1) (p^(s+1)-1) = k + min W u := by
    rw [size]
    unfold k u
    omega
  have old : (∑ i ∈ Finset.range k, tailTerm p (a+1) (s+1) h i) =
      (∑ i ∈ Finset.range k, tailTerm p a s h i) + k := by
    calc
      _ = ∑ i ∈ Finset.range k, (tailTerm p a s h i + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have ilt := Finset.mem_range.mp hi
        unfold k at ilt
        have lt : i+1 < p^s := show i+1 < w by omega
        have l : Nat.log p (i+1) < s := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero i) lt
        unfold tailTerm
        dsimp only
        rw [show s+1-Nat.log p (i+1) = (s-Nat.log p (i+1))+1 by omega]
        omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have top : (∑ i ∈ Finset.range (min W u), tailTerm p (a+1) (s+1) h (k+i)) =
      min ((a+1)*W) u := by
    rw [← clipped_columns hW]
    apply Finset.sum_congr rfl
    intro i hi
    have ilt := Finset.mem_range.mp hi
    have sub : k+i+1 = w+i := by unfold k u at *; omega
    have upper : w+i < p^(s+1) := by rw [size]; omega
    have log := Nat.log_eq_of_pow_le_of_lt_pow (show p^s ≤ w+i from Nat.le_add_right _ _) upper
    unfold tailTerm
    dsimp only
    rw [sub,log,show s+1-s = 1 by omega,show h-1-(w+i) = u-1-i by unfold u; omega]
  have width : (1+(a+1)*(p-1))*p^s = w+(a+1)*W := by unfold W w; ring
  unfold individualLength
  rw [bound,Finset.sum_range_add,old,top,width]
  change a+1 + ((∑ i ∈ Finset.range k, tailTerm p a s h i) + k + min ((a+1)*W) u) =
    min h (w+(a+1)*W) + (a + ∑ i ∈ Finset.range k, tailTerm p a s h i)
  have t : 1+k + min ((a+1)*W) u = min h (w+(a+1)*W) := by unfold k u; omega
  omega

theorem individual_formula {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (a s : ℕ) :
    individualLength p a s h = powerLength p h a s := by
  induction s generalizing a with
  | zero => simp [individualLength,powerLength]
  | succ s ih =>
    cases a with
    | zero => simp [individualLength,tailTerm,powerLength]
    | succ a => rw [individual_step hp hh,ih,powerLength]

theorem individual_group {p s j : ℕ} (hp : p.Prime) (hj : j+1 ≤ s) (a h : ℕ) :
    (∑ i ∈ Finset.range (min ((p-1)*p^j) (h-p^j)), tailTerm p a s h (p^j-1+i)) =
      min a (s-(j+1)) * min ((p-1)*p^j) (h-p^j) +
        min ((a-(s-(j+1)))*((p-1)*p^j)) (h-p^j) := by
  have hw : 0 < p^j := pow_pos hp.pos _
  have hW := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hw
  rw [← clipped_group hW]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have sub : p^j-1+i+1 = p^j+i := by omega
  have upper : p^j+i < p^(j+1) := by
    have e : p^(j+1) = (p-1)*p^j + p^j := by
      rw [← Nat.succ_mul,show (p-1).succ = p by have := hp.pos; omega,pow_succ']
    rw [e]
    omega
  have log := Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right (p^j) i) upper
  unfold tailTerm
  dsimp only
  rw [sub,log,show s-j = s-(j+1)+1 by omega,show h-1-(p^j+i) = h-p^j-1-i by omega]

theorem K_individual (a s h : ℕ) :
    K a s h = if h = 0 then 1 else if s = 0 then 2^min a h else
      2^(a + ∑ i ∈ Finset.range (min (h-1) (2^s-1)),
        min a (s-Nat.log 2 (i+1) + (h-1-(i+1))/2^Nat.log 2 (i+1))) := by
  rw [K_complete]
  by_cases hh : h = 0
  · rw [ite_eq_left hh,ite_eq_left hh]
  rw [← individual_formula Nat.prime_two (Nat.pos_of_ne_zero hh) a s]
  simp only [individualLength,tailTerm,show 2-1 = (1:ℕ) from rfl,one_mul]


/-! Exact support of the original joint distribution. -/
noncomputable def lastHeight (a s : ℕ) :=
  if s = 0 then a else (a+1)*2^(s-1)

noncomputable def lastLayer (a s : ℕ) :=
  if s = 0 then min 1 (a-1) else s+a-1

theorem cube_growth (a s r : ℕ) (ha : 0 < a) :
    cubeExponent a s r < cubeExponent a s (r+1) ↔ r < lastLayer a s := by
  unfold lastLayer cubeExponent
  by_cases z : s = 0
  · subst s
    cases r <;> simp
  rw [ite_eq_right z,ite_eq_right (Nat.succ_ne_zero r)]
  by_cases zero : r = 0
  · subst r
    have u : min s 1 = 1 := by omega
    simp only [ite_true,u,Finset.sum_range_one,zero_add,pow_one]
    omega
  rw [ite_eq_right zero,Nat.add_lt_add_iff_left]
  let term := fun k i : ℕ => 2^(i+1)*min a (s+k+1-2*(i+1))
  have mono (i : ℕ) : term r i ≤ term (r+1) i :=
    Nat.mul_le_mul_left _ (by omega)
  change (∑ i ∈ Finset.range (min s r), term r i) <
    (∑ i ∈ Finset.range (min s (r+1)), term (r+1) i) ↔ _
  by_cases h : r < s
  · rw [min_eq_right h.le,min_eq_right h,Finset.sum_range_succ]
    have le := Finset.sum_le_sum (s := Finset.range r) (fun i _ => mono i)
    have pos : 0 < term (r+1) r := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    exact iff_of_true (by omega) (by omega)
  have l : s ≤ r := le_of_not_gt h
  rw [min_eq_left l,min_eq_left (Nat.le_succ_of_le l)]
  by_cases pos : r < s+a-1
  · refine iff_of_true (Finset.sum_lt_sum (fun i _ => mono i) ?_) pos
    refine ⟨s-1,Finset.mem_range.mpr (by omega),?_⟩
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have eq : (∑ i ∈ Finset.range s, term r i) =
      ∑ i ∈ Finset.range s, term (r+1) i := by
    apply Finset.sum_congr rfl
    intro i hi
    have ilt := Finset.mem_range.mp hi
    unfold term
    congr 1
    omega
  rw [eq]
  exact iff_of_false (lt_irrefl _) pos

theorem C_layer_positive {a : ℕ} (ha : 0 < a) (s r : ℕ) :
    0 < C a s (3*2^r) ↔ r ≤ lastLayer a s := by
  cases r with
  | zero =>
    rw [pow_zero,mul_one,(C_layers a s).2.1]
    have h : 0 < cubeExponent a s 0 := by simp only [cubeExponent,ite_true]; omega
    exact iff_of_true (Nat.sub_pos_of_lt (Nat.one_lt_pow h.ne' (by decide))) (Nat.zero_le _)
  | succ r =>
    rw [(C_layers a s).2.2.1 r,← show r < lastLayer a s ↔ r+1 ≤ lastLayer a s from Iff.rfl,
      ← cube_growth a s r ha,← Nat.pow_lt_pow_iff_right (n := cubeExponent a s r) (m := cubeExponent a s (r+1)) (by decide : 1 < 2)]
    omega

theorem C_support {a : ℕ} (ha : 0 < a) (s d : ℕ) :
    0 < C a s d ↔ d = 1 ∨ ∃ r ≤ lastLayer a s, d = 3*2^r := by
  constructor
  · intro hc
    by_cases one : d = 1
    · exact Or.inl one
    right
    by_cases e : ∃ r, d = 3*2^r
    · obtain ⟨r,rfl⟩ := e
      exact ⟨r,(C_layer_positive ha s r).mp hc,rfl⟩
    · rw [C_other a s d one (fun r he => e ⟨r,he⟩)] at hc
      omega
  · rintro (rfl | ⟨r,le,rfl⟩)
    · rw [C_one]; exact Nat.one_pos
    · exact (C_layer_positive ha s r).mpr le

noncomputable def tailRow (a s h : ℕ) :=
  K a s h - (if h = 0 then 0 else K a s (h-1))

theorem K_growth {a : ℕ} (ha : 0 < a) (s h : ℕ) :
    K a s h < K a s (h+1) ↔ h < lastHeight a s := by
  cases s with
  | zero =>
    rw [K_three,K_three,Nat.pow_lt_pow_iff_right (by decide : 1 < 2),lastHeight,ite_eq_left rfl]
    omega
  | succ s =>
    rw [K_diff,K_diff,diff_growth Nat.prime_two ha,lastHeight,ite_eq_right (Nat.succ_ne_zero _),
      Nat.add_sub_cancel,show 2-1 = (1:ℕ) from rfl,Nat.mul_one,Nat.add_comm 1 a]

theorem row_support {a : ℕ} (ha : 0 < a) (s h : ℕ) :
    0 < tailRow a s h ↔ h ≤ lastHeight a s := by
  cases h with
  | zero => simp [tailRow,K_complete]
  | succ h =>
    rw [tailRow,ite_eq_right (Nat.succ_ne_zero h),Nat.add_sub_cancel]
    exact (show 0 < K a s (h+1)-K a s h ↔ K a s h < K a s (h+1) by omega).trans
      (K_growth ha s h)

theorem joint_support {a : ℕ} (ha : 0 < a) (s h d : ℕ) :
    0 < count a s h d ↔ h ≤ lastHeight a s ∧
      (d = 1 ∨ ∃ r ≤ lastLayer a s, d = 3*2^r) := by
  rw [count_diff,← C_support ha,← row_support ha]
  change 0 < tailRow a s h*C a s d ↔ _
  exact ⟨fun e => ⟨Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at e; omega),
    Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at e; omega)⟩,fun e => Nat.mul_pos e.1 e.2⟩

theorem six_column (a : ℕ) (ha : 0 < a) : 0 < C a 0 6 ↔ 2 ≤ a := by
  have e := C_layer_positive ha 0 1
  rw [lastLayer,ite_eq_left rfl,show 3*2^1 = 6 from rfl] at e
  omega

def tailCount (a s h : ℕ) :=
  if h = 0 then 1 else if s = 0 then 2^min a h else
    2^(a-s + ∑ i ∈ Finset.range (min a s), min h ((1+(a-i))*2^(s-1-i)))

theorem tailCount_eq (a s h : ℕ) : K a s h = tailCount a s h := by
  rw [K_complete,power_length_expansion,show 2-1 = 1 from rfl]
  simp only [tailCount,mul_one]

noncomputable def columnCount (a s d : ℕ) :=
  let r := d.factorization 2
  if d = 1 then 1 else if d = 3*2^r then
    2^cubeExponent a s r - (if r = 0 then 1 else 2^cubeExponent a s (r-1))
  else 0

theorem cube_index (r : ℕ) : (3*2^r).factorization 2 = r := by
  rw [Nat.factorization_mul (by decide) (Nat.two_pow_pos r).ne',add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3),
    Nat.factorization_pow_self Nat.prime_two,zero_add]

theorem columnCount_eq (a s d : ℕ) : C a s d = columnCount a s d := by
  unfold columnCount
  dsimp only
  by_cases one : d = 1
  · subst d
    rw [ite_eq_left rfl,C_one]
  rw [ite_eq_right one]
  by_cases layer : ∃ r, d = 3*2^r
  · obtain ⟨r,rfl⟩ := layer
    rw [cube_index,ite_eq_left rfl]
    cases r with
    | zero => rw [ite_eq_left rfl,pow_zero,mul_one,(C_layers a s).2.1]
    | succ r => rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,(C_layers a s).2.2.1]
  · have e (r) : d ≠ 3*2^r := fun h => layer ⟨r,h⟩
    rw [ite_eq_right (e _),C_other a s d one e]

theorem joint_closed (a s h d : ℕ) :
    count a s h d =
      (tailCount a s h - (if h = 0 then 0 else tailCount a s (h-1))) * columnCount a s d := by
  rw [count_diff,tailCount_eq,tailCount_eq,columnCount_eq]

theorem row_partial (a s k : ℕ) :
    (∑ i ∈ Finset.range (k+1), tailRow a s i) = K a s k := by
  induction k with
  | zero => simp [tailRow]
  | succ k ih =>
    have le : K a s k ≤ K a s (k+1) := by
      let f : {x : State a s // step^[k] x = 0} → {x : State a s // step^[k+1] x = 0} :=
        fun x => ⟨x.val,zero_later x.property (Nat.le_succ k)⟩
      exact Nat.card_le_card_of_injective f fun _ _ eq => by
        have same := congrArg Subtype.val eq
        exact Subtype.ext same
    rw [Finset.sum_range_succ,ih,tailRow,ite_eq_right (Nat.succ_ne_zero k),Nat.add_sub_cancel,
      Nat.add_sub_of_le le]

theorem rows_total (a s : ℕ) :
    (∑ i ∈ Finset.range (lastHeight a s+1), tailRow a s i) = 2^(a*2^s) := by
  rw [row_partial,lastHeight]
  cases s with
  | zero => rw [ite_eq_left rfl,K_three,min_self,pow_zero,mul_one]
  | succ s =>
    rw [ite_eq_right (Nat.succ_ne_zero s),K_diff]
    apply diff_saturated Nat.prime_two
    · exact Nat.mul_pos (Nat.succ_pos a) (Nat.two_pow_pos _)
    · rw [show 2-1 = (1:ℕ) from rfl,mul_one,Nat.add_comm 1 a]

theorem columns_partial (a s k : ℕ) :
    C a s 1 + (∑ r ∈ Finset.range (k+1), C a s (3*2^r)) = F a s (3*2^k) := by
  induction k with
  | zero =>
    have le : 1 ≤ F a s 3 := by
      have e := F_layer a s 0
      rw [pow_zero,mul_one] at e
      rw [e]
      exact Nat.two_pow_pos _
    rw [Finset.sum_range_one,pow_zero,mul_one,C_one,C_three,Nat.add_sub_of_le le]
  | succ k ih =>
    have le : F a s (3*2^k) ≤ F a s (3*2^(k+1)) := by
      have dv : 3*2^k ∣ 3*2^(k+1) := Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_succ k))
      let f : {x : State a s // IsPeriodicPt step (3*2^k) x} →
          {x : State a s // IsPeriodicPt step (3*2^(k+1)) x} :=
        fun x => ⟨x.val,x.property.trans_dvd dv⟩
      exact Nat.card_le_card_of_injective f fun _ _ eq => by
        have same := congrArg Subtype.val eq
        exact Subtype.ext same
    rw [Finset.sum_range_succ,← add_assoc,ih,C_double,Nat.add_sub_of_le le]

theorem cube_sum (a s : ℕ) :
    2*a + ∑ i ∈ Finset.range s, 2^(i+1)*a = 2*a*2^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ,← add_assoc,ih,pow_succ]
    ring

theorem cube_saturated (a s : ℕ) (ha : 0 < a) :
    cubeExponent a s (lastLayer a s) = 2*a*2^s := by
  unfold lastLayer cubeExponent
  by_cases z : s = 0
  · subst s
    rw [ite_eq_left rfl,pow_zero,mul_one]
    split
    · omega
    · simp
  rw [ite_eq_right z,ite_eq_right (show s+a-1 ≠ 0 by omega),min_eq_left (show s ≤ s+a-1 by omega),
    ← cube_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have k := Finset.mem_range.mp hi
  rw [min_eq_left (by omega : a ≤ s+(s+a-1)+1-2*(i+1))]

theorem columns_total (a s : ℕ) (ha : 0 < a) :
    C a s 1 + (∑ r ∈ Finset.range (lastLayer a s+1), C a s (3*2^r)) = 2^(2*a*2^s) := by
  rw [columns_partial,F_layer,cube_saturated a s ha]

theorem joint_total (a s : ℕ) (ha : 0 < a) :
    (∑ h ∈ Finset.range (lastHeight a s+1),
      (count a s h 1 + ∑ r ∈ Finset.range (lastLayer a s+1), count a s h (3*2^r))) =
      Nat.card (State a s) := by
  have row (h : ℕ) :
      count a s h 1 + (∑ r ∈ Finset.range (lastLayer a s+1), count a s h (3*2^r)) =
        tailRow a s h * 2^(2*a*2^s) := by
    rw [← columns_total a s ha,Nat.mul_add,Finset.mul_sum]
    simp only [count_diff,tailRow]
  simp_rw [row]
  rw [← Finset.sum_mul,rows_total,← pow_add,Nat.card_fun,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,ZMod.card,ZMod.card,← pow_mul]
  congr 1
  ring

/-- Each labelled periodic point is a cycle together with one position in it. -/
theorem exact_cycle_count (m n d : ℕ) :
    exactCount m n d =
      d * Nat.card (Set.range (fun x : {x : Word m n // ExactPeriod x d} =>
        periodicOrbit step x.val)) := by
  let A := {x : Word m n // ExactPeriod x d}
  let orb : A → Cycle (Word m n) := fun x => periodicOrbit step x.val
  let B := Set.range orb
  have lift (b : B) : ∃ x : A, orb x = b.val := b.property
  choose rep hr using lift
  have per (x : A) : x.val ∈ periodicPts step := ⟨d,x.property.1,x.property.returns⟩
  let f : Fin d × B → A := fun z =>
    ⟨step^[z.1.val] (rep z.2).val,(rep z.2).property.1,
      (minimalPeriod_apply_iterate (per _) _).trans (rep z.2).property.2⟩
  have proj (i : Fin d) (b : B) : orb (f (i,b)) = b.val :=
    (periodicOrbit_apply_iterate_eq (per (rep b)) i.val).trans (hr b)
  have bij : Bijective f := by
    constructor
    · rintro ⟨i,b⟩ ⟨j,c⟩ e
      have bc : b = c := Subtype.ext ((proj i b).symm.trans ((congrArg orb e).trans (proj j c)))
      subst c
      have lt (k : Fin d) : k.val < minimalPeriod step (rep b).val := by
        rw [(rep b).property.2]; exact k.isLt
      have h : step^[i.val] (rep b).val = step^[j.val] (rep b).val := congrArg Subtype.val e
      exact Prod.ext (Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod (lt i) (lt j)).mp h)) rfl
    · intro x
      let b : B := ⟨orb x,⟨x,rfl⟩⟩
      have mem : x.val ∈ orb (rep b) := by
        rw [hr]
        exact self_mem_periodicOrbit (per x)
      obtain ⟨k,hk⟩ := (mem_periodicOrbit_iff (per (rep b))).mp mem
      exact ⟨(⟨k%d,Nat.mod_lt _ x.property.1⟩,b),
        Subtype.ext (((rep b).property.returns.iterate_mod_apply k).trans hk)⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij).symm).trans
    (by rw [Nat.card_prod,Nat.card_fin])

theorem exact_dvd (m n d : ℕ) : d ∣ exactCount m n d :=
  ⟨_,exact_cycle_count m n d⟩


/-! A chain ring with missing unit determinants for circulants of order two. -/
abbrev DualTwo := QuadraticAlgebra (ZMod 2) 0 0

noncomputable def epsTwo : DualTwo := ⟨0,1⟩

theorem dual_two_four : Nat.card DualTwo = 4 := by
  let e : DualTwo ≃ (ZMod 2 × ZMod 2) :=
    ⟨fun x => (x.re,x.im),fun z => ⟨z.1,z.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]

theorem dual_two_square (x : DualTwo) : x^2 = ⟨x.re,0⟩ := by
  have e : ∀ a b : ZMod 2, a*a=a ∧ a*b+b*a=0 := by decide
  rw [sq]
  apply QuadraticAlgebra.ext
  · simpa using (e x.re x.im).1
  · simpa [mul_comm x.im x.re] using (e x.re x.im).2

theorem dual_two_cases (x : DualTwo) : IsUnit x ∨ x = 0 ∨ x = epsTwo := by
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases two x.re with hr|hr
  · right
    rcases two x.im with hi|hi
    · exact Or.inl (QuadraticAlgebra.ext hr hi)
    · exact Or.inr (QuadraticAlgebra.ext hr hi)
  · left
    have one : x*x = 1 := by rw [← sq,dual_two_square,hr]; rfl
    exact ⟨⟨x,x,one,one⟩,rfl⟩

theorem dual_two_ideals (I : Ideal DualTwo) :
    I = ⊥ ∨ I = Ideal.span {epsTwo} ∨ I = ⊤ := by
  by_cases top : I = ⊤
  · exact Or.inr (Or.inr top)
  have narrow (x : DualTwo) (hx : x ∈ I) : x = 0 ∨ x = epsTwo :=
    (dual_two_cases x).resolve_left (fun u => top (I.eq_top_of_isUnit_mem hx u))
  by_cases hit : epsTwo ∈ I
  · right; left
    apply le_antisymm
    · intro x hx
      rcases narrow x hx with rfl|rfl
      · exact Ideal.zero_mem _
      · exact Ideal.subset_span (Set.mem_singleton _)
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hit)
  · left
    apply le_bot_iff.mp
    intro x hx
    have e := (narrow x hx).resolve_right (fun he => hit (he ▸ hx))
    rw [e]
    exact Ideal.zero_mem _

theorem dual_two_det (x y : DualTwo) : x*x-y*y = ⟨x.re-y.re,0⟩ := by
  rw [← sq,← sq,dual_two_square,dual_two_square]
  apply QuadraticAlgebra.ext <;> simp

theorem dual_two_counts :
    Nat.card {z : DualTwo × DualTwo // z.1*z.1-z.2*z.2=1} = 8 ∧
    Nat.card {z : DualTwo × DualTwo // z.1*z.1-z.2*z.2=1+epsTwo} = 0 := by
  constructor
  · let e : {z : DualTwo × DualTwo // z.1*z.1-z.2*z.2=1} ≃ (ZMod 2 × ZMod 2 × ZMod 2) :=
      { toFun z := (z.val.2.re,z.val.1.im,z.val.2.im)
        invFun w := ⟨(⟨1+w.1,w.2.1⟩,⟨w.1,w.2.2⟩),by
          rw [dual_two_det]; apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]⟩
        left_inv z := by
          have hz := z.property
          rw [dual_two_det] at hz
          have hr : z.val.1.re-z.val.2.re = 1 := congrArg QuadraticAlgebra.re hz
          exact Subtype.ext (Prod.ext (QuadraticAlgebra.ext (sub_eq_iff_eq_add.mp hr).symm rfl) rfl)
        right_inv _ := rfl }
    rw [Nat.card_congr e,Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]
  · have : IsEmpty {z : DualTwo × DualTwo // z.1*z.1-z.2*z.2=1+epsTwo} := by
      refine ⟨fun z => ?_⟩
      have hz := z.property
      rw [dual_two_det] at hz
      have hi := congrArg QuadraticAlgebra.im hz
      simp [epsTwo,QuadraticAlgebra.im_one] at hi
    simp

theorem dual_two_units : epsTwo ≠ 0 ∧ epsTwo^2 = 0 ∧ IsUnit (1+epsTwo) := by
  have h : (1+epsTwo)^2 = 1 := by
    rw [dual_two_square]; apply QuadraticAlgebra.ext <;> simp [epsTwo,QuadraticAlgebra.im_one]
  refine ⟨fun e => ?_,dual_two_square _,?_⟩
  · exact one_ne_zero (show (1:ZMod 2) = 0 from congrArg QuadraticAlgebra.im e)
  · rw [sq] at h
    exact ⟨⟨_,_,h,h⟩,rfl⟩

/-! Normalized p-power returns in a group ring at finite precision. -/
section
variable {R : Type*} [CommRing R] {p i : ℕ}

noncomputable def normLayer (p i : ℕ) (x : R) : R :=
  x * dividedA p ((p:R)*((p:R)^i*x)) ((p:R)^i*x)

noncomputable def normBranch (p : ℕ) (x : R) : ℕ → R
  | 0 => x
  | i+1 => normLayer p i (normBranch p x i)

theorem norm_layer_identity (hp : p.Prime) (i : ℕ) (x : R) :
    (1+(p:R)^(i+1)*x)^p-1 = (p:R)^(i+2)*normLayer p i x := by
  have e := hp.two_le
  rw [bin_expansion hp,show (p:R)^(i+1)*x = p*((p:R)^i*x) by rw [pow_succ']; ring]
  let z := (p:R)*((p:R)^i*x)
  rw [show z^p = z*z*z^(p-2) by rw [← sq,← pow_add,show 2+(p-2)=p by omega]]
  unfold normLayer dividedA
  dsimp [z]
  rw [pow_add (p:R) i 2]
  ring

theorem norm_branch_identity (hp : p.Prime) (r : ℕ) (x : R) :
    (1+(p:R)*x)^(p^r) = 1+(p:R)^(r+1)*normBranch p x r := by
  induction r with
  | zero => simp [normBranch]
  | succ i ih =>
    rw [pow_succ p i,pow_mul,ih,normBranch,← norm_layer_identity hp]
    ring

theorem norm_layer_two (x : R) : normLayer 2 0 x = x+x^2 := by
  simp [normLayer,dividedA,binTail]
  ring

noncomputable def normDelta (p i : ℕ) (x : R) : R :=
  let u := (p:R)^i*x
  u*binTail p (p*u) + if p = 2 then (p:R)^(i-1)*x else u*u*(p*u)^(p-3)

theorem norm_layer_split (hp : p.Prime) (ok : p ≠ 2 ∨ i ≠ 0) (x : R) :
    normLayer p i x = x*(1+(p:R)*normDelta p i x) := by
  unfold normLayer dividedA normDelta
  dsimp only
  split
  · rename_i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ok.resolve_left (not_not.mpr h))
    rw [show p-2=0 by omega,pow_zero,Nat.succ_sub_one,pow_succ' (p:R) j]
    ring
  · have := hp.two_le
    rw [show p-2=p-3+1 by omega,pow_succ' ((p:R)*((p:R)^i*x))]
    ring

theorem norm_delta_diff (p i : ℕ) (x y : R) :
    x-y ∣ x*normDelta p i x-y*normDelta p i y := by
  let I : Ideal R := Ideal.span {x-y}
  have ex : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I := I)).mp
  by_cases h : p = 2 <;>
    simp [normDelta,binTail,h,ex]

theorem norm_unit (nil : IsNilpotent (p:R)) (x : R) : IsUnit (1+p*x) := by
  apply IsNilpotent.isUnit_one_add
  obtain ⟨a,h⟩ := nil
  exact ⟨a,by rw [mul_pow,h,zero_mul]⟩

theorem norm_layer_inj (hp : p.Prime) (ok : p ≠ 2 ∨ i ≠ 0)
    (nil : IsNilpotent (p:R)) : Function.Injective (normLayer p i : R → R) := by
  intro x y e
  obtain ⟨v,hv⟩ := norm_delta_diff p i x y
  have eq : (x-y)*(1+p*v) = normLayer p i x - normLayer p i y := by
    rw [norm_layer_split hp ok,norm_layer_split hp ok]
    linear_combination -(p:R)*hv
  rw [e,sub_self] at eq
  exact sub_eq_zero.mp ((norm_unit nil v).mul_left_eq_zero.mp eq)

theorem norm_branch_odd [Finite R] (hp : p.Prime) (odd : p ≠ 2)
    (nil : IsNilpotent (p:R)) (r : ℕ) :
    Function.Bijective (fun x : R => normBranch p x r) := by
  suffices h : Function.Injective (fun x : R => normBranch p x r) from
    ⟨h,Finite.injective_iff_surjective.mp h⟩
  induction r with
  | zero => exact fun _ _ e => e
  | succ i ih =>
    intro x y e
    apply ih
    exact norm_layer_inj hp (.inl odd) nil (i := i) e

theorem norm_branch_associate (hp : p.Prime) (nil : IsNilpotent (p:R)) (x : R)
    (r : ℕ) : ∃ u : Rˣ, normBranch p x (r+1) = normBranch p x 1 * (u:R) := by
  induction r with
  | zero => exact ⟨1,by rw [Units.val_one,mul_one]⟩
  | succ r ih =>
    obtain ⟨u,hu⟩ := ih
    let e := norm_unit nil (normDelta p (r+1) (normBranch p x (r+1)))
    refine ⟨u*e.unit,?_⟩
    rw [normBranch,norm_layer_split hp (.inr (Nat.succ_ne_zero _)),Units.val_mul,
      e.unit_spec,← mul_assoc,← hu]

theorem norm_branch_two [IsLocalRing R] (nil : IsNilpotent (2:R)) (x y : R) (r : ℕ) :
    normBranch 2 x (r+1) = normBranch 2 y (r+1) ↔ x = y ∨ x = -1-y := by
  induction r with
  | zero =>
    simp only [normBranch,norm_layer_two]
    constructor
    · intro e
      have z : (x-y)*(1+x+y) = 0 := by linear_combination e
      have h : IsUnit ((x-y)+(1+x+y)) := by
        rw [show x-y+(1+x+y) = 1+((2:ℕ):R)*x by push_cast; ring]
        exact norm_unit (p := 2) (by simpa using nil) _
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with a|b
      · right
        have ha := a.mul_right_eq_zero.mp z
        linear_combination ha
      · exact Or.inl (sub_eq_zero.mp (b.mul_left_eq_zero.mp z))
    · rintro (rfl|rfl) <;> ring
  | succ r ih =>
    change normLayer 2 (r+1) _ = normLayer 2 (r+1) _ ↔ _
    rw [(norm_layer_inj Nat.prime_two (Or.inr (Nat.succ_ne_zero r))
      (show IsNilpotent ((2:ℕ):R) by simpa using nil)).eq_iff,ih]

theorem norm_branch_two_count [IsLocalRing R] (nil : IsNilpotent (2:R)) (y : R) (r : ℕ) :
    Nat.card {x : R // normBranch 2 x (r+1) = normBranch 2 y (r+1)} = 2 := by
  have ne : y ≠ -1-y := by
    intro h
    have u := norm_unit (p := 2) (show IsNilpotent ((2:ℕ):R) by simpa using nil) y
    apply u.ne_zero
    push_cast
    linear_combination h
  let f : Bool → {x : R // normBranch 2 x (r+1) = normBranch 2 y (r+1)} :=
    fun b => if b then ⟨y,rfl⟩ else ⟨-1-y,(norm_branch_two nil _ _ r).mpr (Or.inr rfl)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      cases a <;> cases b <;> simp_all [f]
    · rintro ⟨x,h⟩
      rcases (norm_branch_two nil x y r).mp h with rfl|rfl
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card]
  rfl

theorem norm_branch_map {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (x : R) (r : ℕ) :
    f (normBranch p x r) = normBranch p (f x) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [normBranch,normLayer,dividedA,binTail,map_mul,map_natCast,map_pow,
      map_add,map_one,map_sum,ih]

theorem norm_branch_residue {S : Type*} [CommRing S] (f : R →+* S) (hp : p.Prime)
    (h : (p:S) = 0) (x : R) (r : ℕ) :
    f (normBranch p x (r+1)) = if p = 2 then f x + (f x)^2 else f x := by
  rw [norm_branch_map]
  induction r with
  | zero =>
    rw [normBranch]
    by_cases e : p = 2
    · simp [e,norm_layer_two,normBranch]
    · rw [norm_layer_split hp (.inl e),h,zero_mul,add_zero,mul_one,normBranch]
      simp [e]
  | succ r ih =>
    rw [normBranch,norm_layer_split hp (.inr (Nat.succ_ne_zero r)),h,
      zero_mul,add_zero,mul_one,ih]
end

/-! Simultaneous valuation thresholds for branches with one uniformizer each. -/
section
open Finset
variable {ι : Type*} [DecidableEq ι]

noncomputable def twiceScore (d : ι → ι → ℕ) (u : ι → ℕ) (s : Finset ι) : ℤ :=
  2*(∑ i ∈ s, u i : ℕ) - (∑ i ∈ s, ∑ j ∈ s, d i j : ℕ)

variable {d : ι → ι → ℕ} {u : ι → ℕ} {s : Finset ι} {i k : ι}

theorem score_insert (symm : ∀ x y, d x y = d y x) (diag : ∀ x, d x x = 0)
    (u : ι → ℕ) (hi : i ∉ s) :
    twiceScore d u (insert i s) =
      twiceScore d u s + 2*((u i : ℤ) - (∑ j ∈ s, d i j : ℕ)) := by
  have ex : (∑ j ∈ s, d j i) = ∑ j ∈ s, d i j :=
    Finset.sum_congr rfl (fun j _ => symm j i)
  simp only [twiceScore,Finset.sum_insert hi,diag,Nat.zero_add,
    Finset.sum_add_distrib,ex,Nat.cast_add]
  ring

theorem score_bounds (symm : ∀ x y, d x y = d y x) (diag : ∀ x, d x x = 0)
    (best : ∀ t, twiceScore d u t ≤ twiceScore d u s) :
    (∀ i ∈ s, ∑ j ∈ s.erase i, d i j ≤ u i) ∧
    (∀ k ∉ s, u k ≤ ∑ j ∈ s, d k j) ∧
    (∀ i ∈ s, ∀ k ∉ s,
      u k ≤ (∑ j ∈ s.erase i, d k j) + (u i - ∑ j ∈ s.erase i, d i j)) := by
  have eq (i : ι) (_hi : i ∈ s) := score_insert symm diag u (notMem_erase i s)
  constructor
  · intro j hj
    have h := eq j hj
    rw [insert_erase hj] at h
    have := best (s.erase j)
    omega
  constructor
  · intro j hj
    have h := best (insert j s)
    rw [score_insert symm diag u hj] at h
    omega
  · intro j hj k hk
    have h := best (insert k (s.erase j))
    rw [score_insert symm diag u (fun e => hk (mem_erase.mp e).2)] at h
    have a := eq j hj
    rw [insert_erase hj] at a
    omega

omit [DecidableEq ι] in
theorem score_max [Fintype ι] (d : ι → ι → ℕ) (u : ι → ℕ) :
    ∃ s, ∀ t, twiceScore d u t ≤ twiceScore d u s := by
  obtain ⟨a,_,h⟩ := exists_max_image (univ : Finset (Finset ι)) (twiceScore d u)
    ⟨∅,mem_univ _⟩
  exact ⟨a,fun t => h t (mem_univ _)⟩

variable {R : Type*} [CommRing R] {S : ι → Type*} [∀ i, CommRing (S i)]
    [∀ i, IsDomain (S i)]

structure BranchData (R : Type*) [CommRing R] (S : ι → Type*) [∀ i, CommRing (S i)]
    (d : ι → ι → ℕ) where
  ev : ∀ i, R →+* S i
  h : ι → R
  z : ι → R
  pi : ∀ i, S i
  ne : ∀ i, pi i ≠ 0
  symm : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0
  onto : ∀ i, Function.Surjective (ev i)
  ker : ∀ i x, ev i x = 0 ↔ h i ∣ x
  param : ∀ i, ev i (z i) = pi i
  van : ∀ i j, pi j ∣ ev j (z i)
  hit : ∀ i j, i ≠ j → ∃ a : (S i)ˣ, ev i (h j) = pi i ^ d i j * (a:S i)

variable (b : BranchData R S d)

omit [DecidableEq ι] [∀ i, IsDomain (S i)] in
theorem BranchData.eval_prod (hi : i ∉ s) :
    ∃ a : (S i)ˣ, b.ev i (∏ j ∈ s, b.h j) =
      b.pi i ^ (∑ j ∈ s, d i j) * (a:S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert j t hj ih =>
    simp only [mem_insert,not_or] at hi
    obtain ⟨v,hv⟩ := b.hit i j hi.1
    obtain ⟨w,hw⟩ := ih hi.2
    refine ⟨v*w,?_⟩
    rw [prod_insert hj,sum_insert hj,map_mul,hv,hw,pow_add,Units.val_mul]
    ring

omit [DecidableEq ι] in
theorem BranchData.common (x : R) (hx : ∀ i ∈ s, b.ev i x = 0) :
    ∏ j ∈ s, b.h j ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    obtain ⟨v,hv⟩ := ih (fun j hj => hx j (mem_insert_of_mem hj))
    obtain ⟨a,ha⟩ := b.eval_prod hi
    have e := hx i (mem_insert_self i t)
    rw [hv,map_mul,ha] at e
    have h := (b.ker i v).mp ((mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (pow_ne_zero _ (b.ne _)) a.ne_zero))
    obtain ⟨c,hc⟩ := h
    refine ⟨c,?_⟩
    rw [hv,hc,prod_insert hi]
    ring

omit [∀ i, IsDomain (S i)] in
theorem BranchData.lift_term (i : ι) (_hi : i ∈ s) (x : R)
    (bound : ∑ j ∈ s.erase i, d i j ≤ u i) (hx : b.pi i ^ u i ∣ b.ev i x) :
    ∃ y : R, b.ev i y = b.ev i x ∧ (∀ j ∈ s.erase i, b.ev j y = 0) ∧
      ∀ k ∉ s, b.pi k ^ ((∑ j ∈ s.erase i, d k j) +
        (u i - ∑ j ∈ s.erase i, d i j)) ∣ b.ev k y := by
  let m := u i - ∑ j ∈ s.erase i, d i j
  obtain ⟨a,ha⟩ := b.eval_prod (notMem_erase i s)
  obtain ⟨v,hv⟩ := hx
  obtain ⟨t,ht⟩ := b.onto i ((↑(a⁻¹):S i)*v)
  refine ⟨(∏ j ∈ s.erase i, b.h j)*b.z i^m*t,?_,?_,?_⟩
  · rw [map_mul,map_mul,map_pow,ha,b.param,ht,hv]
    have e : (∑ j ∈ s.erase i, d i j) + m = u i := Nat.add_sub_of_le bound
    conv => rhs; rw [← e,pow_add]
    calc
      _ = (b.pi i ^ (∑ j ∈ s.erase i, d i j) * b.pi i ^ m)*((a:S i)*a⁻¹)*v := by ring
      _ = _ := by simp
  · intro j hj
    rw [map_mul,map_mul,(b.ker j _).mpr (dvd_prod_of_mem _ hj),zero_mul,zero_mul]
  · intro k hk
    obtain ⟨w,hw⟩ := b.eval_prod (show k ∉ s.erase i from fun e => hk (mem_erase.mp e).2)
    rw [map_mul,map_mul,map_pow,hw,pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_right _ _) (pow_dvd_pow_of_dvd (b.van i k) _)) _

theorem BranchData.extrapolate (budget : ∀ i ∈ s, ∑ j ∈ s.erase i, d i j ≤ u i)
    (k : ι) (hk : k ∉ s) (n : ℕ) (extra : n ≤ ∑ j ∈ s, d k j)
    (swap : ∀ i ∈ s, n ≤ (∑ j ∈ s.erase i, d k j) + (u i - ∑ j ∈ s.erase i, d i j))
    (x : R) (good : ∀ i ∈ s, b.pi i ^ u i ∣ b.ev i x) :
    b.pi k ^ n ∣ b.ev k x := by
  have term (i : ι) : ∃ y : R, i ∈ s → b.ev i y = b.ev i x ∧
      (∀ j ∈ s.erase i, b.ev j y = 0) ∧ b.pi k ^ n ∣ b.ev k y := by
    by_cases hi : i ∈ s
    · obtain ⟨y,e,c,g⟩ := b.lift_term (u := u) i hi x (budget i hi) (good i hi)
      exact ⟨y,fun _ => ⟨e,c,dvd_trans (pow_dvd_pow _ (swap i hi)) (g k hk)⟩⟩
    · exact ⟨0,fun a => (hi a).elim⟩
  choose y hy using term
  have res : ∏ j ∈ s, b.h j ∣ x - ∑ i ∈ s, y i := by
    apply b.common
    intro i hi
    rw [map_sub,map_sum,sum_eq_single_of_mem i hi, (hy i hi).1,sub_self]
    intro j hj h
    exact (hy j hj).2.1 i (mem_erase.mpr ⟨Ne.symm h,hi⟩)
  obtain ⟨v,hv⟩ := res
  obtain ⟨a,ha⟩ := b.eval_prod hk
  rw [sub_eq_iff_eq_add.mp hv,map_add,map_mul,ha,map_sum]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ extra) _) _
  · exact Finset.dvd_sum (fun i hi => (hy i hi).2.2)

theorem BranchData.redundant (best : ∀ t, twiceScore d u t ≤ twiceScore d u s) (x : R) :
    (∀ i, b.pi i ^ u i ∣ b.ev i x) ↔ ∀ i ∈ s, b.pi i ^ u i ∣ b.ev i x := by
  refine ⟨fun h i _ => h i,?_⟩
  intro good k
  obtain ⟨budget,extra,swap⟩ := score_bounds b.symm b.diag best
  by_cases hk : k ∈ s
  · exact good k hk
  · exact b.extrapolate budget k hk _ (extra k hk) (fun i hi => swap i hi k hk) x good

noncomputable def BranchData.cut (u : ι → ℕ) (s : Finset ι) : Ideal R :=
  ⨅ i ∈ s, Ideal.comap (b.ev i) (Ideal.span {b.pi i ^ u i})

omit [DecidableEq ι] [∀ i, IsDomain (S i)] in
theorem BranchData.mem_cut (u : ι → ℕ) (s : Finset ι) (x : R) :
    x ∈ b.cut u s ↔ ∀ i ∈ s, b.pi i ^ u i ∣ b.ev i x := by
  simp only [BranchData.cut,Ideal.mem_iInf,Ideal.mem_comap,Ideal.mem_span_singleton]

omit [DecidableEq ι] in
theorem threshold_card {A : Type*} [CommRing A] [IsDomain A]
    (I J : Ideal R) (f : R →+* A) (a c : A) (ne : a ≠ 0)
    (spec : ∀ x, x ∈ J ↔ x ∈ I ∧ a*c ∣ f x)
    (image : ∀ z, (∃ x ∈ I, f x = z) ↔ a ∣ z) :
    Nat.card (R ⧸ J) = Nat.card (R ⧸ I) * Nat.card (A ⧸ Ideal.span {c}) := by
  have ex (z : A) : ∃ x ∈ I, f x = a*z := (image _).mpr (dvd_mul_right _ _)
  choose v hv av using ex
  let K := Ideal.span {c}
  let g : (R ⧸ I) × (A ⧸ K) → R ⧸ J :=
    fun p => Ideal.Quotient.mk J (p.1.out + v p.2.out)
  have changeV (z w : A) :
      Ideal.Quotient.mk J (v z) = Ideal.Quotient.mk J (v w) ↔
        Ideal.Quotient.mk K z = Ideal.Quotient.mk K w := by
    rw [Ideal.Quotient.eq,spec,Ideal.Quotient.eq,and_iff_right (I.sub_mem (hv z) (hv w)),
      map_sub,av,av,← mul_sub,mul_dvd_mul_iff_left ne]
    exact Ideal.mem_span_singleton.symm
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨x,z⟩ ⟨y,w⟩ h
      change Ideal.Quotient.mk J (x.out + v z.out) = Ideal.Quotient.mk J (y.out + v w.out) at h
      have e := (spec _ |>.mp (Ideal.Quotient.eq.mp h)).1
      have e1 := (Ideal.Quotient.eq (I := I)).mpr e
      rw [map_add,map_add,Ideal.Quotient.mk_out,Ideal.Quotient.mk_out,
        Ideal.Quotient.eq_zero_iff_mem.mpr (hv _),Ideal.Quotient.eq_zero_iff_mem.mpr (hv _),
        add_zero,add_zero] at e1
      subst y
      rw [map_add,map_add,add_right_inj,changeV,Ideal.Quotient.mk_out,Ideal.Quotient.mk_out] at h
      subst w
      rfl
    · intro y
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      let z := Ideal.Quotient.mk I x
      have e : x-z.out ∈ I := Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out z).symm
      obtain ⟨t,ht⟩ := (image _).mp ⟨_,e,rfl⟩
      let w := Ideal.Quotient.mk K t
      refine ⟨(z,w),?_⟩
      change Ideal.Quotient.mk J (z.out + v w.out) = _
      rw [map_add,(changeV _ t).mpr (Ideal.Quotient.mk_out w)]
      have ey : x-z.out-v t ∈ J := by
        rw [spec,map_sub,av,ht,sub_self]
        exact ⟨I.sub_mem e (hv t),dvd_zero _⟩
      have eh := (Ideal.Quotient.eq (I := J)).mpr ey
      rw [map_sub] at eh
      exact (sub_eq_iff_eq_add'.mp eh).symm
  exact (Nat.card_congr (Equiv.ofBijective g bij)).symm.trans (Nat.card_prod _ _)

theorem BranchData.image_step (hi : i ∉ s)
    (budget : ∀ j ∈ insert i s, ∑ k ∈ (insert i s).erase j, d j k ≤ u j) :
    (∀ j ∈ s, ∑ k ∈ s.erase j, d j k ≤ u j) ∧
    ∀ z, (∃ x ∈ b.cut u s, b.ev i x = z) ↔ b.pi i ^ (∑ j ∈ s, d i j) ∣ z := by
  have bd (j : ι) (hj : j ∈ s) :
      d i j + ∑ k ∈ s.erase j, d j k ≤ u j := by
    have e := budget j (mem_insert_of_mem hj)
    have ne : j ≠ i := by rintro rfl; exact hi hj
    rw [erase_insert_of_ne ne.symm,sum_insert (show i ∉ s.erase j from fun h => hi (mem_erase.mp h).2),
      b.symm j i] at e
    exact e
  have sb (j : ι) (hj : j ∈ s) : ∑ k ∈ s.erase j, d j k ≤ u j :=
    le_trans (Nat.le_add_left _ _) (bd j hj)
  refine ⟨sb,?_⟩
  intro z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine b.extrapolate sb i hi _ le_rfl ?_ x ((b.mem_cut _ _ _).mp hx)
    intro j hj
    have := bd j hj
    have := sum_erase_add s (d i) hj
    omega
  · rintro ⟨w,rfl⟩
    obtain ⟨v,hv⟩ := b.eval_prod hi
    obtain ⟨y,hy⟩ := b.onto i ((↑(v⁻¹):S i)*w)
    refine ⟨(∏ j ∈ s, b.h j)*y,?_,?_⟩
    · rw [b.mem_cut]
      intro j hj
      rw [map_mul,(b.ker j _).mpr (dvd_prod_of_mem _ hj),zero_mul]
      exact dvd_zero _
    · rw [map_mul,hv,hy,← mul_assoc, mul_assoc _ (v:S i),Units.mul_inv,mul_one]

theorem BranchData.saturated (Q : ℕ)
    (sizes : ∀ i j, Nat.card (S i ⧸ Ideal.span {b.pi i ^ j}) = Q^j)
    (budget : ∀ i ∈ s, ∑ j ∈ s.erase i, d i j ≤ u i) :
    ∃ l : ℕ, twiceScore d u s = 2*(l : ℤ) ∧ Nat.card (R ⧸ b.cut u s) = Q^l := by
  induction s using Finset.induction_on with
  | empty =>
    have e : b.cut u ∅ = ⊤ := by ext x; simp [b.mem_cut]
    refine ⟨0,by simp [twiceScore],?_⟩
    rw [e,pow_zero]
    have : Subsingleton (R ⧸ (⊤ : Ideal R)) := by
      constructor
      intro a b
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq.mpr (Submodule.mem_top)
    exact Nat.card_eq_one_iff_unique.mpr ⟨this,inferInstance⟩
  | @insert i t hi ih =>
    obtain ⟨sb,im⟩ := b.image_step hi budget
    obtain ⟨l,hl,sz⟩ := ih sb
    have ei := budget i (mem_insert_self i t)
    rw [erase_insert hi] at ei
    let m := u i - ∑ j ∈ t, d i j
    refine ⟨l+m,?_,?_⟩
    · rw [score_insert b.symm b.diag u hi,hl]
      dsimp [m]
      omega
    · have e : (∑ j ∈ t, d i j) + m = u i := Nat.add_sub_of_le ei
      rw [threshold_card (b.cut u t) (b.cut u (insert i t)) (b.ev i) _
        (b.pi i^m) (pow_ne_zero _ (b.ne i)) _ im,sz,sizes,pow_add]
      intro x
      rw [← pow_add,e,b.mem_cut,b.mem_cut,Finset.forall_mem_insert,and_comm]

theorem BranchData.threshold [Fintype ι] (Q : ℕ)
    (sizes : ∀ i j, Nat.card (S i ⧸ Ideal.span {b.pi i ^ j}) = Q^j) (u : ι → ℕ) :
    ∃ l : ℕ, Nat.card (R ⧸ b.cut u univ) = Q^l ∧
      (∀ t, twiceScore d u t ≤ 2*(l:ℤ)) ∧ ∃ t, twiceScore d u t = 2*(l:ℤ) := by
  obtain ⟨s,hs⟩ := score_max d u
  have h : b.cut u univ = b.cut u s := by
    ext x
    rw [b.mem_cut,b.mem_cut]
    simpa only [Finset.mem_univ,forall_true_left] using b.redundant hs x
  obtain ⟨l,hl,sz⟩ := b.saturated Q sizes (score_bounds b.symm b.diag hs).1
  rw [h]
  exact ⟨l,sz,fun t => (hs t).trans_eq hl,s,hl⟩
end

/-! Agreement of a unit rule with one commuting perturbation. -/
section
open Finset
variable {R : Type*} [CommRing R] {p t : ℕ}

theorem norm_time_unit (nil : IsNilpotent (p:R)) (ht : IsUnit (t:R))
    (x : R) (h : (p:R) ∣ x-1) : IsUnit (∑ i ∈ range t, x^i) := by
  let I := Ideal.span {(p:R)}
  let f := Ideal.Quotient.mk I
  have e : f x = 1 := by
    rw [← map_one f]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)
  have v : f (∑ i ∈ range t, x^i) = f (t:R) := by simp [map_sum,e]
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp v)
  rw [sub_eq_iff_eq_add.mp hu,show p*u+(t:R) =
      (t:R)*(1+p*(u*(↑(ht.unit⁻¹):R))) by
        rw [mul_add,mul_one,show (t:R)*(p*(u*(↑(ht.unit⁻¹):R))) =
            p*u*((t:R)*(↑(ht.unit⁻¹):R)) by ring]
        rw [IsUnit.mul_val_inv ht,mul_one,add_comm]]
  exact ht.mul (norm_unit nil _)

theorem agreement_power (hp : p.Prime) (nil : IsNilpotent (p:R)) (ht : IsUnit (t:R))
    (b : R) (hb : IsUnit b) (w x : R) (r : ℕ) :
    (b*(1+p*w))^(p^r*t)*x = b^(p^r*t)*x ↔
    normBranch p w r*((p:R)^(r+1)*x) = 0 := by
  rw [mul_pow,mul_assoc,(hb.pow _).mul_right_inj,pow_mul (1+(p:R)*w)]
  let z := (1+(p:R)*w)^(p^r)
  have ez : z - 1 = (p:R)^(r+1)*normBranch p w r := by
    rw [show z = _ from norm_branch_identity hp r w,add_sub_cancel_left]
  have hz := norm_time_unit nil ht z (ez ▸ dvd_mul_of_dvd_left
    (dvd_pow_self _ (Nat.succ_ne_zero _)) _)
  change z^t*x = x ↔ _
  rw [← sub_eq_zero,show z^t*x-x = (z^t-1)*x by ring,← geom_sum_mul, mul_assoc,
    hz.mul_right_eq_zero,ez]
  ring_nf

theorem agreement_ordinary (hp : p.Prime) (nil : IsNilpotent (p:R)) (ht : IsUnit (t:R))
    (b : R) (hb : IsUnit b) (w x : R) (r : ℕ) (h : p ≠ 2 ∨ r = 0) :
    (b*(1+p*w))^(p^r*t)*x = b^(p^r*t)*x ↔ w*((p:R)^(r+1)*x) = 0 := by
  rw [agreement_power hp nil ht b hb]
  cases r with
  | zero => rfl
  | succ r =>
    obtain ⟨v,hv⟩ := norm_branch_associate hp nil w r
    have e := h.resolve_right (Nat.succ_ne_zero _)
    have step : normBranch p w 1 = w*(1+(p:R)*normDelta p 0 w) :=
      norm_layer_split hp (.inl e) w
    rw [hv,step,mul_comm _ (v:R),mul_assoc,v.isUnit.mul_right_eq_zero,
      mul_comm w,mul_assoc,(norm_unit nil _).mul_right_eq_zero]

theorem agreement_binary [IsLocalRing R] (nil : IsNilpotent (2:R)) (ht : IsUnit (t:R))
    (b : R) (hb : IsUnit b) (w x : R) (r : ℕ) :
    (b*(1+2*w))^(2^(r+1)*t)*x = b^(2^(r+1)*t)*x ↔
      w*(2^(r+2)*x) = 0 ∨ (1+w)*(2^(r+2)*x) = 0 := by
  have h : IsNilpotent ((2:ℕ):R) := by simpa using nil
  obtain ⟨v,hv⟩ := norm_branch_associate Nat.prime_two h w r
  have e := agreement_power Nat.prime_two h ht b hb w x (r+1)
  have step : normBranch 2 w 1 = w*(1+w) := (norm_layer_two w).trans (by ring)
  rw [hv,step,Nat.cast_ofNat,mul_comm _ (v:R),mul_assoc,v.isUnit.mul_right_eq_zero] at e
  rw [e]
  have un : IsUnit (-w+(1+w)) := by simp
  constructor
  · intro hz
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add un with hu|hu
    · have uw : IsUnit w := by simpa using hu.neg
      rw [mul_assoc,uw.mul_right_eq_zero] at hz
      exact Or.inr hz
    · rw [mul_comm w,mul_assoc,hu.mul_right_eq_zero] at hz
      exact Or.inl hz
  · rintro (a|a)
    · rw [mul_comm w,mul_assoc,a,mul_zero]
    · rw [mul_assoc,a,mul_zero]

theorem span_ann_card (y : R) :
    Nat.card {w : R // w*y = 0} * Nat.card (Set.range (fun w : R => w*y)) = Nat.card R := by
  let f := AddMonoidHom.mulRight y
  have e := f.ker.card_mul_index
  have k : f.ker.index = Nat.card f.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv
  rw [k] at e
  exact e

theorem binary_ann_card [Finite R] [DecidableEq R] (y : R) :
    Nat.card {w : R // w*y = 0 ∨ (1+w)*y = 0} * Nat.card (Set.range (fun w : R => w*y)) =
      (if y = 0 then 1 else 2) * Nat.card R := by
  classical
  by_cases h : y = 0
  · subst y
    simp
  let A : Set R := {w | w*y = 0}
  let B : Set R := {w | (1+w)*y = 0}
  have dis : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro w hw hk
    change w*y = 0 at hw
    change (1+w)*y = 0 at hk
    rw [add_mul,one_mul,hw,add_zero] at hk
    exact h hk
  let e : B ≃ A :=
    { toFun v := ⟨1+v.val,v.property⟩
      invFun v := ⟨v.val-1,by
        change (1+(v.val-1))*y = 0
        rw [show 1+(v.val-1)=v.val by ring]
        exact v.property⟩
      left_inv v := Subtype.ext (show 1+v.val-1=v.val by ring)
      right_inv v := Subtype.ext (show 1+(v.val-1)=v.val by ring) }
  change Nat.card (A ∪ B : Set R) * _ = _
  rw [Nat.card_congr (Equiv.Set.union dis),Nat.card_sum,Nat.card_congr e,add_mul]
  have c : Nat.card A * Nat.card (Set.range (fun w : R => w*y)) = Nat.card R := span_ann_card y
  simp only [c,h,ite_false,two_mul]

theorem agreement_card [Finite R] [DecidableEq R] [IsLocalRing R]
    (hp : p.Prime) (nil : IsNilpotent (p:R)) (ht : IsUnit (t:R))
    (b : R) (hb : IsUnit b) (x : R) (r : ℕ) :
    Nat.card {w : R // (b*(1+p*w))^(p^r*t)*x = b^(p^r*t)*x} *
      Nat.card (Set.range (fun w : R => w*((p:R)^(r+1)*x))) =
      (if p = 2 ∧ r ≠ 0 ∧ (p:R)^(r+1)*x ≠ 0 then 2 else 1) * Nat.card R := by
  classical
  by_cases ordinary : p ≠ 2 ∨ r = 0
  · have a := agreement_ordinary hp nil ht b hb
    have eq (w : R) := a w x r ordinary
    have e : ¬ (p = 2 ∧ r ≠ 0 ∧ (p:R)^(r+1)*x ≠ 0) := by tauto
    simp only [eq,e,ite_false,one_mul]
    exact span_ann_card _
  · push Not at ordinary
    obtain ⟨rfl,nr⟩ := ordinary
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nr
    have h : IsNilpotent (2:R) := by simpa using nil
    have eq (w : R) := agreement_binary h ht b hb w x j
    simp only [Nat.cast_ofNat,eq,ne_eq,Nat.succ_ne_zero,not_false_eq_true,true_and]
    have k := binary_ann_card ((2:R)^(j+2)*x)
    split_ifs at * <;> exact k
end

/-! Checking simultaneous odd-prime observations and the periodicity hypothesis. -/
section
theorem odd_joint_test {V I T : Type*} (f : V → I → T) (i : I)
    (same : ∀ v j, f v j = f v i) (H : I → T) :
    (∀ v, f v = H ↔ f v i = H i ∧ ∀ j, H j = H i) ∧
    ((∀ j, H j = H i) → Nat.card {v // f v = H} = Nat.card {v // f v i = H i}) ∧
    ((∃ j, H j ≠ H i) → Nat.card {v // f v = H} = 0) := by
  have e (v) : f v = H ↔ f v i = H i ∧ ∀ j, H j = H i := by
    constructor
    · rintro rfl
      exact ⟨rfl,same v⟩
    · rintro ⟨h,k⟩
      exact funext fun j => (same v j).trans (h.trans (k j).symm)
  refine ⟨e,?_,?_⟩
  · intro h
    have eq : (fun v => f v = H) = (fun v => f v i = H i) :=
      funext fun v => propext ((e v).trans (and_iff_left h))
    exact congrArg (fun q => Nat.card (Subtype q)) eq
  · rintro ⟨j,h⟩
    have : IsEmpty {v // f v = H} := ⟨fun v => h (((e v.val).mp v.property).2 j)⟩
    simp

theorem agreement_transient (n : ℕ) (pos : 0 < n) :
    let x : Word 8 3 := fun _ => 1
    let perturb : Word 8 3 → Word 8 3 := fun v => step v + 2 • v
    (step^[n] x = perturb^[n] x ↔ 3 ≤ n) ∧ ¬Function.IsPeriodicPt step n x := by
  intro x perturb
  have e (k : ℕ) :
      step^[k] x = (fun _ => (2:ZMod 8)^k) ∧
      perturb^[k] x = (fun _ => (4:ZMod 8)^k) := by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' perturb,ih.1,ih.2]
      constructor
      · funext j
        simp only [step,pow_succ]
        ring
      · funext j
        simp only [perturb,step,Pi.add_apply,two_smul,pow_succ]
        ring
  change (_ ↔ _) ∧ step^[n] x ≠ x
  rw [(e n).1,(e n).2]
  have z : ((2:ZMod 8)^n = 4^n ↔ 3 ≤ n) ∧ (2:ZMod 8)^n ≠ 1 := by
    by_cases low : n < 3
    · have en : n = 1 ∨ n = 2 := by omega
      rcases en with rfl|rfl <;> decide
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
      rw [pow_add,pow_add,show (2:ZMod 8)^3=0 by decide,show (4:ZMod 8)^3=0 by decide,
        zero_mul,zero_mul]
      exact ⟨iff_of_true rfl (by omega),by decide⟩
  exact ⟨⟨fun h => z.1.mp (congrFun h 0),fun h => funext fun _ => z.1.mpr h⟩,
    fun h => z.2 (congrFun h 0)⟩
end

/-- At a primitive cube root, the coordinates of B in the basis (1,T)
are the two differences against its quadratic coefficient. -/
theorem fifth_zero_count :
    Nat.card {v : ZMod 5 × ZMod 5 × ZMod 5 //
      v.1 - v.2.2 = 0 ∧ v.2.1 - v.2.2 = 0} = 5 := by
  let e : {v : ZMod 5 × ZMod 5 × ZMod 5 //
        v.1 - v.2.2 = 0 ∧ v.2.1 - v.2.2 = 0} ≃ ZMod 5 :=
    { toFun v := v.val.2.2
      invFun a := ⟨(a,a,a),sub_self _,sub_self _⟩
      left_inv v := Subtype.ext (Prod.ext (sub_eq_zero.mp v.property.1).symm
        (Prod.ext (sub_eq_zero.mp v.property.2).symm rfl))
      right_inv _ := rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,ZMod.card]


/-! Observing signed orbit records. Level j denotes depth at least j+2.
The two sets encode the signs admitted by types 10 and 01. -/
inductive ViewKind
  | common | first | second | total

structure SignedLayers (ι : Type*) where
  A : Finset ι
  B : Finset ι
  live : ℕ → Finset ι

section
open ViewKind
variable {ι : Type*} [DecidableEq ι]

def orbitMass (w : ι → ℕ) (S : Finset ι) := ∑ i ∈ S, w i

def SignedLayers.valid (x : SignedLayers ι) (w : ι → ℕ) : Prop :=
  x.A ⊆ x.live 0 ∧ x.B ⊆ x.live 0 ∧
    (∀ i, w i = 2 → i ∈ x.live 0) ∧ ∀ j k, j ≤ k → x.live k ⊆ x.live j

def SignedLayers.visible (x : SignedLayers ι) (j : ℕ) : ViewKind → Finset ι
  | common => (x.A ∩ x.live j) ∩ (x.B ∩ x.live j)
  | first => x.A ∩ x.live j
  | second => x.B ∩ x.live j
  | total => x.live j

def readLayers (w : ι → ℕ) (J : ℕ → Prop) (M : ViewKind → Prop)
    (x y : SignedLayers ι) : Prop :=
  ∀ k, M k → ∀ j, J j → orbitMass w (x.visible j k) = orbitMass w (y.visible j k)

def determinesLayers (w : ι → ℕ) (J : ℕ → Prop) (M : ViewKind → Prop) : Prop :=
  ∀ x y : SignedLayers ι, x.valid w → y.valid w →
    readLayers w J M x y → readLayers w J (fun _ => True) x y

variable [Fintype ι]

def atTwo (A B : Finset ι) : SignedLayers ι :=
  ⟨A,B,fun j => if j = 0 then Finset.univ else ∅⟩

omit [DecidableEq ι] in
theorem atTwo_valid (w : ι → ℕ) (A B : Finset ι) : (atTwo A B).valid w := by
  refine ⟨by simp [atTwo],by simp [atTwo],by simp [atTwo],?_⟩
  intro j k h
  by_cases e : k = 0
  · rw [show j = k by omega]
  · simp [atTwo,e]

theorem atTwo_read (w : ι → ℕ) {J : ℕ → Prop} (base : J 0)
    (M : ViewKind → Prop) (A B C D : Finset ι) :
    readLayers w J M (atTwo A B) (atTwo C D) ↔
      (M first → orbitMass w A = orbitMass w C) ∧
      (M second → orbitMass w B = orbitMass w D) ∧
      (M common → orbitMass w (A ∩ B) = orbitMass w (C ∩ D)) := by
  constructor
  · intro h
    exact ⟨fun p => by simpa [SignedLayers.visible,atTwo] using h first p 0 base,
      fun p => by simpa [SignedLayers.visible,atTwo] using h second p 0 base,
      fun p => by simpa [SignedLayers.visible,atTwo] using h common p 0 base⟩
  · rintro ⟨l,r,c⟩ k hk j _
    by_cases e : j = 0
    · subst j
      cases k with
      | first => simpa [SignedLayers.visible,atTwo] using l hk
      | second => simpa [SignedLayers.visible,atTwo] using r hk
      | common => simpa [SignedLayers.visible,atTwo] using c hk
      | total => rfl
    · cases k <;> simp [SignedLayers.visible,atTwo,e]

/-- The only way a type-11 profile can be constant is that only
the first threshold is retained and every orbit is compulsory. -/
theorem total_forced (w : ι → ℕ) [Nonempty ι] (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w → x.A = ∅ → x.B = ∅ →
      y.A = ∅ → y.B = ∅ → ∀ j, J j → orbitMass w (x.live j) = orbitMass w (y.live j)) ↔
    (∀ j, J j → j = 0) ∧ ∀ i, w i = 2 := by
  constructor
  · intro same
    let full : SignedLayers ι := ⟨∅,∅,fun _ => Finset.univ⟩
    have ok : full.valid w := by simp [SignedLayers.valid,full]
    have all (x : SignedLayers ι) (v : x.valid w) (ea : x.A = ∅) (eb : x.B = ∅)
        (j : ℕ) (hj : J j) : x.live j = Finset.univ :=
      weight_strict w hw _ _ (Finset.subset_univ _)
        (same x full v ok ea eb rfl rfl j hj)
    constructor
    · intro j hj
      by_contra ne
      obtain ⟨i⟩ := ‹Nonempty ι›
      have t : i ∈ (atTwo (ι := ι) ∅ ∅).live j := by
        rw [all _ (atTwo_valid w _ _) rfl rfl j hj]
        exact Finset.mem_univ _
      simp [atTwo,ne] at t
    · intro i
      by_contra ne
      let x : SignedLayers ι := ⟨∅,∅,fun _ => Finset.univ.erase i⟩
      have v : x.valid w := by
        refine ⟨Finset.empty_subset _,Finset.empty_subset _,?_,fun _ _ _ => Finset.Subset.refl _⟩
        intro a ha
        exact Finset.mem_erase.mpr ⟨fun h => ne (h ▸ ha),Finset.mem_univ _⟩
      have hi : i ∈ x.live 0 := by
        rw [all x v rfl rfl 0 base]
        exact Finset.mem_univ _
      exact (Finset.mem_erase.mp hi).1 rfl
  · rintro ⟨j0,forced⟩ x y u v _ _ _ _ j hj
    rw [j0 j hj]
    exact congrArg (orbitMass w) (Finset.ext fun i =>
      iff_of_true (u.2.2.1 i (forced i)) (v.2.2.1 i (forced i)))

/-- Exact criterion for determining all threshold profiles at two. -/
theorem signed_minimum (w : ι → ℕ) [Nonempty ι] (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    determinesLayers w J M ↔ M first ∧ M second ∧
      (M total ∨ ((∀ j, J j → j = 0) ∧ ∀ i, w i = 2)) ∧
      (M common ∨ Function.Injective (orbitMass w)) := by
  constructor
  · intro det
    have force (A B C D : Finset ι) (a : M first → orbitMass w A = orbitMass w C)
        (b : M second → orbitMass w B = orbitMass w D)
        (c : M common → orbitMass w (A ∩ B) = orbitMass w (C ∩ D)) :=
      (atTwo_read w base (fun _ => True) A B C D).mp
        (det _ _ (atTwo_valid w A B) (atTwo_valid w C D)
          ((atTwo_read w base M A B C D).mpr ⟨a,b,c⟩))
    obtain ⟨i⟩ := ‹Nonempty ι›
    have neq : orbitMass w {i} ≠ orbitMass w ∅ := by
      simpa [orbitMass] using (hw i).ne'
    refine ⟨?_,?_,?_,?_⟩
    · by_contra h
      exact neq ((force {i} ∅ ∅ ∅ (fun p => (h p).elim) (fun _ => rfl)
        (fun _ => by simp)).1 trivial)
    · by_contra h
      exact neq ((force ∅ {i} ∅ ∅ (fun _ => rfl) (fun p => (h p).elim)
        (fun _ => by simp)).2.1 trivial)
    · by_cases p : M total
      · exact Or.inl p
      right
      apply (total_forced w hw base).mp
      intro x y u v xa xb ya yb
      refine det x y u v ?_ total trivial
      intro k hk j _
      cases k with
      | total => exact (p hk).elim
      | _ => simp [SignedLayers.visible,xa,xb,ya,yb]
    · by_cases p : M common
      · exact Or.inl p
      right
      apply (intersection_observable w hw).mp
      intro A B C D a b
      exact (force A B C D (fun _ => a) (fun _ => b) (fun h => (p h).elim)).2.2 trivial
  · rintro ⟨a,b,t,c⟩ x y u v h k _ j hj
    cases k with
    | first => exact h first a j hj
    | second => exact h second b j hj
    | total =>
      rcases t with p | ⟨j0,forced⟩
      · exact h total p j hj
      rw [j0 j hj]
      exact congrArg (orbitMass w) (Finset.ext fun i =>
        iff_of_true (u.2.2.1 i (forced i)) (v.2.2.1 i (forced i)))
    | common =>
      rcases c with p | inj
      · exact h common p j hj
      exact (intersection_observable w hw).mpr inj _ _ _ _
        (h first a j hj) (h second b j hj)

/-- Knowing all four profiles recovers exactly the active sign records,
capped by the observed levels, iff subset masses are injective. -/
theorem signed_identifies (w : ι → ℕ) {J : ℕ → Prop} (base : J 0) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w →
      readLayers w J (fun _ => True) x y →
        x.A = y.A ∧ x.B = y.B ∧ ∀ j, J j → x.live j = y.live j) ↔
    Function.Injective (orbitMass w) := by
  constructor
  · intro recover A C e
    exact (recover _ _ (atTwo_valid w A ∅) (atTwo_valid w C ∅)
      ((atTwo_read w base _ _ _ _ _).mpr
        ⟨fun _ => e,fun _ => rfl,fun _ => by simp⟩)).1
  · intro inj x y u v h
    have l := inj (h first trivial 0 base)
    have r := inj (h second trivial 0 base)
    exact ⟨by simpa only [SignedLayers.visible,Finset.inter_eq_left.mpr u.1,
             Finset.inter_eq_left.mpr v.1] using l,
           by simpa only [SignedLayers.visible,Finset.inter_eq_left.mpr u.2.1,
             Finset.inter_eq_left.mpr v.2.1] using r,
           fun j hj => inj (h total trivial j hj)⟩

omit [Fintype ι] in
theorem signed_empty (w : ι → ℕ) [IsEmpty ι] (J : ℕ → Prop) (M : ViewKind → Prop) :
    determinesLayers w J M := by
  intro x y _ _ _ k _ j _
  exact congrArg (orbitMass w) (Finset.ext fun i => isEmptyElim i)

omit [Fintype ι] [DecidableEq ι] in
theorem odd_minimum (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) →
       (∀ j k, j ≤ k → y k ⊆ y j) →
       (∀ k, M k → ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) →
        ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) ↔
    (IsEmpty ι ∨ ∃ k, M k) := by
  constructor
  · intro h
    by_cases some : ∃ k, M k
    · exact Or.inr some
    left
    constructor
    intro i
    have e := h (fun _ => {i}) (fun _ => ∅)
      (fun _ _ _ => Finset.Subset.refl _) (fun _ _ _ => Finset.Subset.refl _)
      (fun k p => (some ⟨k,p⟩).elim) 0 base
    exact (hw i).ne' (by simpa [orbitMass] using e)
  · rintro (empty | ⟨k,p⟩) x y _ _ h j hj
    · exact congrArg (orbitMass w) (Finset.ext fun i => (empty.false i).elim)
    · exact h k p j hj

omit [Fintype ι] [DecidableEq ι] in
theorem odd_identifies (w : ι → ℕ) {J : ℕ → Prop} (base : J 0) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) →
       (∀ j k, j ≤ k → y k ⊆ y j) →
       (∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) →
        ∀ j, J j → x j = y j) ↔ Function.Injective (orbitMass w) := by
  constructor
  · intro h A B e
    exact h (fun _ => A) (fun _ => B) (fun _ _ _ => Finset.Subset.refl _)
      (fun _ _ _ => Finset.Subset.refl _) (fun _ _ => e) 0 base
  · exact fun inj _ _ _ _ h j hj => inj (h j hj)

/-- Finite height h counts the thresholds 2,...,h+1 reached.
Zero represents an empty record. None represents infinite depth. -/
def reachesDepth (h : Option ℕ) (j : ℕ) : Prop := j < h.getD (j+1)

omit [Fintype ι] [DecidableEq ι] in
theorem layers_to_depths (L : ℕ → Finset ι) :
    (∀ j k, j ≤ k → L k ⊆ L j) ↔
    ∃! d : ι → Option ℕ, ∀ i j, i ∈ L j ↔ reachesDepth (d i) j := by
  constructor
  · intro h
    classical
    have exist (i : ι) : ∃ d, ∀ j, i ∈ L j ↔ reachesDepth d j := by
      by_cases e : ∃ j, i ∉ L j
      · refine ⟨some (Nat.find e),fun j => ?_⟩
        change i ∈ L j ↔ j < Nat.find e
        exact ⟨fun hj => Nat.lt_of_not_ge (fun le => Nat.find_spec e (h _ _ le hj)),
          fun lt => Classical.not_not.mp (Nat.find_min e lt)⟩
      · exact ⟨none,fun j => iff_of_true (Classical.byContradiction fun p => e ⟨j,p⟩) (Nat.lt_succ_self _)⟩
    refine ⟨fun i => (exist i).choose,fun i => (exist i).choose_spec,?_⟩
    intro y hy
    funext i
    have eq (j) := (hy i j).symm.trans ((exist i).choose_spec j)
    generalize y i = a at *
    generalize (exist i).choose = b at *
    cases a <;> cases b with
    | none =>
      first | rfl
            | rename_i n
              exact (Nat.lt_irrefl n ((eq n).mpr (Nat.lt_succ_self n))).elim
    | some m =>
      first | exact (Nat.lt_irrefl m ((eq m).mp (Nat.lt_succ_self m))).elim
            | rename_i n
              have le : n ≤ m := Nat.le_of_not_gt fun lt => Nat.lt_irrefl m ((eq m).mp lt)
              have ge : m ≤ n := Nat.le_of_not_gt fun lt => Nat.lt_irrefl n ((eq n).mpr lt)
              rw [Nat.le_antisymm le ge]
  · rintro ⟨d,p,_⟩ j k le i hi
    rw [p] at hi ⊢
    cases e : d i <;> simp [e,reachesDepth] at hi ⊢
    omega

theorem reaches_truncated (c : ℕ) (a b : Option ℕ) :
    (∀ j, j < c → (reachesDepth a j ↔ reachesDepth b j)) ↔
    min c (a.getD c) = min c (b.getD c) := by
  have test (d : Option ℕ) (j : ℕ) (hj : j < c) :
      reachesDepth d j ↔ j < min c (d.getD c) := by
    cases d <;> simp [reachesDepth,hj]
  constructor
  · intro h
    have e (j : ℕ) (hj : j < c) := (test a j hj).symm.trans ((h j hj).trans (test b j hj))
    have le := e (min c (a.getD c))
    have ge := e (min c (b.getD c))
    omega
  · intro h j hj
    rw [test a j hj,test b j hj,h]
end


/-! A translated digit at each orbit can depend on the entire past.
Surjectivity at one digit yields exact finite counts for every tuple
of orbit events, with the same number of unused coefficient choices. -/
section
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem split_digit (F : V →+ W) (onto : Function.Surjective F) :
    ∃ e : V ≃ F.ker × W, ∀ v, (e v).2 = F v := by
  choose s hs using onto
  let e : V ≃ F.ker × W :=
    { toFun v := (⟨v - s (F v),by
        change F (v - s (F v)) = 0
        rw [map_sub,hs,sub_self]⟩,F v)
      invFun z := z.1.val + s z.2
      left_inv v := sub_add_cancel _ _
      right_inv z := by
        have h : F (z.1.val + s z.2) = z.2 := by
          rw [map_add,show F z.1.val = 0 from z.1.property,hs,zero_add]
        apply Prod.ext _ h
        apply Subtype.ext
        change z.1.val + s z.2 - s (F (z.1.val + s z.2)) = z.1.val
        rw [h,add_sub_cancel_right] }
  exact ⟨e,fun _ => rfl⟩

theorem translate_digits [Finite V] {n : ℕ} (F : V →+ W) (onto : Function.Surjective F)
    (a : (Fin n → V) → Fin n → W)
    (past : ∀ x y j, (∀ i : Fin n, i < j → x i = y i) → a x j = a y j) :
    ∃ e : (Fin n → V) ≃ (Fin n → F.ker) × (Fin n → W),
      ∀ x j, (e x).2 j = F (x j) + a x j := by
  obtain ⟨d,hd⟩ := split_digit F onto
  choose s hs using onto
  let B (j : ℕ) (x y : Fin n → V) := ∀ i : Fin n, i.val < j → x i = y i
  let f (x : Fin n → V) (j) := s (a x j)
  have bij : Function.Bijective (fun x => x + f x) := by
    refine digit_permutation n B (fun _ _ _ h => (Nat.not_lt_zero _ h).elim)
      (fun _ _ h => funext fun i => h i i.isLt) ?_ f ?_
    · intro j x y t h i hi
      simp only [Pi.sub_apply,h i hi]
    · intro k x y _ h j hj
      exact congrArg s (past x y j (fun i hi => h i (by change i.val < j.val at hi; omega)))
  let e := (Equiv.ofBijective _ bij).trans
    ((Equiv.arrowCongr (Equiv.refl (Fin n)) d).trans
      (Equiv.arrowProdEquivProdArrow _ _ _))
  refine ⟨e,fun x j => ?_⟩
  change (d (x j + s (a x j))).2 = _
  rw [hd,map_add,hs]
end

section
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Finite V]
    {K : ι → Type*} [∀ i, AddCommGroup (K i)]

theorem digit_events {n : ℕ} (F : V →+ ((i : ι) → K i)) (onto : Function.Surjective F)
    (a : (Fin n → V) → Fin n → ((i : ι) → K i))
    (past : ∀ x y j, (∀ k : Fin n, k < j → x k = y k) → a x j = a y j)
    (E : (i : ι) → (Fin n → K i) → Prop) :
    Nat.card {x : Fin n → V // ∀ i, E i (fun j => F (x j) i + a x j i)} =
      Nat.card F.ker ^ n * ∏ i, Nat.card {v // E i v} := by
  obtain ⟨e,he⟩ := translate_digits F onto a past
  let d := e.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.piComm (fun (_ : Fin n) i => K i)))
  let P (_ : Fin n → F.ker) := True
  let R (z : ∀ i, Fin n → K i) := ∀ i, E i (z i)
  have eq (x : Fin n → V) :
      (∀ i, E i (fun j => F (x j) i + a x j i)) ↔ P (d x).1 ∧ R (d x).2 := by
    have h (i : ι) : (d x).2 i = (fun j => F (x j) i + a x j i) :=
      funext fun j => congrFun (he x j) i
    simp only [P,R,h,true_and]
  let split := (Equiv.subtypeEquiv d eq).trans
    ((Equiv.subtypeProdEquivProd (p := P) (q := R)).trans
      (Equiv.prodCongr (Equiv.subtypeUnivEquiv (fun _ => trivial))
        (Equiv.subtypePiEquivPi (p := E))))
  rw [Nat.card_congr split,Nat.card_prod,Nat.card_pi (β := fun i => {v // E i v}),
    Nat.card_fun,Nat.card_fin]
end

section
variable {K : Type*}

theorem head_tail_card (n : ℕ) (P : K → Prop) (R : (Fin n → K) → Prop) :
    Nat.card {z : Fin (n+1) → K // P (z 0) ∧ R (Fin.tail z)} =
      Nat.card {b // P b} * Nat.card {t // R t} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (((Equiv.subtypeEquiv (Fin.consEquiv (fun _ : Fin (n+1) => K)).symm
    (p := fun z => P (z 0) ∧ R (Fin.tail z))
    (q := fun z => P z.1 ∧ R z.2) (fun _ => Iff.rfl))).trans Equiv.subtypeProdEquivProd)

variable [Field K] [DecidableEq K]

def zeroRun : (n : ℕ) → (Fin n → K) → ℕ
  | 0, _ => 0
  | n+1, z => if z 0 = 0 then zeroRun n (Fin.tail z) + 1 else 0

theorem zeroRun_le {n : ℕ} (z : Fin n → K) : zeroRun n z ≤ n := by
  induction n with
  | zero => simp [zeroRun]
  | succ n ih =>
    simp only [zeroRun]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _

variable [Fintype K]

theorem zeroRun_card (n k : ℕ) (le : k ≤ n) :
    Nat.card {z : Fin n → K // zeroRun n z = k} =
      if k = n then 1 else (Fintype.card K - 1) * Fintype.card K ^ (n-k-1) := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun z : Fin 0 → K => zeroRun 0 z = 0)
      (fun _ => rfl)),Nat.card_fun,Nat.card_fin]
    simp
  | succ n ih =>
    cases k with
    | zero =>
      have eq (z : Fin (n+1) → K) : zeroRun (n+1) z = 0 ↔
          z 0 ≠ 0 ∧ (fun _ : Fin n → K => True) (Fin.tail z) := by
        simp [zeroRun]
      have nz : Nat.card {x : K // x ≠ 0} = Fintype.card K - 1 := by
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x : K => x = 0),
          Fintype.card_subtype_eq]
      rw [Nat.card_congr (Equiv.subtypeEquivRight eq),head_tail_card n (fun x : K => x ≠ 0)
        (fun _ => True),nz,Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : Fin n → K => True)
        (fun _ => trivial)),Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]
      simp
    | succ k =>
      have eq (z : Fin (n+1) → K) : zeroRun (n+1) z = k+1 ↔
          z 0 = 0 ∧ zeroRun n (Fin.tail z) = k := by
        by_cases p : z 0 = 0 <;> simp [zeroRun,p]
      have one : Nat.card {x : K // x = 0} = 1 := by
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype_eq]
      rw [Nat.card_congr (Equiv.subtypeEquivRight eq),head_tail_card n (fun x : K => x = 0)
        (fun t => zeroRun n t = k),one,one_mul,ih k (Nat.le_of_succ_le_succ le)]
      simp
end

/-- A nonempty record specifies a sign and k further cancellations
after the first. At precision m+2, k=m means reaching the cap. -/
abbrev LiftChoice (S : Type*) (m : ℕ) := Option (S × Fin (m+1))

section
variable {K S : Type*} [Field K] [DecidableEq K] {m : ℕ}

def liftEvent (f : S → K) (r : LiftChoice S m) (z : Fin (m+1) → K) : Prop :=
  match r with
  | none => ¬∃ s, f s + z 0 = 0
  | some (s,k) => f s + z 0 = 0 ∧ zeroRun m (Fin.tail z) = k.val

def liftMultiplicity (Q e : ℕ) (r : LiftChoice S m) : ℕ :=
  match r with
  | none => (Q-e)*Q^m
  | some (_,k) => if k.val = m then 1 else (Q-1)*Q^(m-k.val-1)

theorem liftEvent_unique (f : S → K) (inj : Function.Injective f) (z : Fin (m+1) → K) :
    ∃! r : LiftChoice S m, liftEvent f r z := by
  classical
  by_cases h : ∃ s, f s + z 0 = 0
  · obtain ⟨s,hs⟩ := h
    let k : Fin (m+1) := ⟨zeroRun m (Fin.tail z),Nat.lt_succ_of_le (zeroRun_le _)⟩
    refine ⟨some (s,k),⟨hs,rfl⟩,?_⟩
    rintro (_ | ⟨t,l⟩) hr
    · exact (hr ⟨s,hs⟩).elim
    · change f t + z 0 = 0 ∧ zeroRun m (Fin.tail z) = l.val at hr
      exact congrArg some (Prod.ext (inj (add_right_cancel (hr.1.trans hs.symm)))
        (Fin.ext hr.2.symm))
  · refine ⟨none,h,?_⟩
    rintro (_ | ⟨s,k⟩) hr
    · rfl
    · change f s + z 0 = 0 ∧ _ at hr
      exact (h ⟨s,hr.1⟩).elim

theorem liftEvent_card [Fintype K] [Fintype S] (f : S → K) (inj : Function.Injective f)
    (r : LiftChoice S m) :
    Nat.card {z // liftEvent f r z} = liftMultiplicity (Fintype.card K) (Fintype.card S) r := by
  cases r with
  | none =>
    let P := fun x : K => ¬∃ s, f s + x = 0
    have h (z : Fin (m+1) → K) : liftEvent f none z ↔ P (z 0) ∧ True := by
      exact ⟨fun t => ⟨t,trivial⟩,fun t => t.1⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight h),head_tail_card m P (fun _ => True),
      Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : Fin m → K => True) (fun _ => trivial)),
      Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := K)]
    exact congrArg (fun t => t * Fintype.card K ^ m) (avoiding_digits f inj)
  | some sk =>
    obtain ⟨s,k⟩ := sk
    have one : Nat.card {x : K // f s + x = 0} = 1 := by
      have h (x : K) : f s + x = 0 ↔ x = -f s :=
        ⟨fun e => add_left_cancel (e.trans (add_neg_cancel _).symm),fun e => by rw [e,add_neg_cancel]⟩
      rw [Nat.card_congr (Equiv.subtypeEquivRight h),Nat.card_eq_fintype_card,Fintype.card_subtype_eq]
    change Nat.card {z : Fin (m+1) → K // f s + z 0 = 0 ∧ zeroRun m (Fin.tail z) = k.val} = _
    rw [head_tail_card m (fun x => f s + x = 0) (fun t => zeroRun m t = k.val),
      one,one_mul,zeroRun_card m k.val (Nat.le_of_lt_succ k.isLt)]
    rfl
end

theorem lift_joint_card {ι V S : Type*} [Fintype ι] [Fintype S]
    [AddCommGroup V] [Finite V] {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (K i)] {m : ℕ}
    (F : V →+ ((i : ι) → K i)) (onto : Function.Surjective F)
    (a : (Fin (m+1) → V) → Fin (m+1) → ((i : ι) → K i))
    (past : ∀ x y j, (∀ k : Fin (m+1), k < j → x k = y k) → a x j = a y j)
    (f : ∀ i, S → K i) (inj : ∀ i, Function.Injective (f i)) (r : ι → LiftChoice S m) :
    Nat.card {x : Fin (m+1) → V //
        ∀ i, liftEvent (f i) (r i) (fun j => F (x j) i + a x j i)} =
      Nat.card F.ker ^ (m+1) *
        ∏ i, liftMultiplicity (Fintype.card (K i)) (Fintype.card S) (r i) ∧
    Nat.card (Fin (m+1) → V) =
      Nat.card F.ker ^ (m+1) * ∏ i, Fintype.card (K i) ^ (m+1) := by
  constructor
  · rw [digit_events F onto a past (fun i => liftEvent (f i) (r i))]
    exact congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ => liftEvent_card (f i) (inj i) (r i)))
  · have h := digit_events F onto a past (fun _ _ => True)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : Fin (m+1) → V => ∀ _ : ι, True)
      (fun _ _ => trivial))] at h
    rw [h]
    refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
    intro i _
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : Fin (m+1) → K i => True)
      (fun _ => trivial)),Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card]


/-! A single unlabelled frequency detects sufficient randomization. -/
section
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem digit_fibre_size (F : V →+ W) (b : W) (hb : b ∈ F.range) :
    Nat.card {x // F x = b} * Nat.card F.range = Nat.card V := by
  obtain ⟨e,_⟩ := split_digit F.rangeRestrict F.rangeRestrict_surjective
  obtain ⟨z,rfl⟩ := AddMonoidHom.mem_range.mp hb
  let d : {x // F x = F z} ≃ F.rangeRestrict.ker :=
    { toFun x := ⟨x.val - z,by
        apply Subtype.ext
        change F (x.val - z) = 0
        rw [map_sub,x.property,sub_self]⟩
      invFun y := ⟨y.val + z,by
        have h : F y.val = 0 := congrArg Subtype.val y.property
        rw [map_add,h,zero_add]⟩
      left_inv _ := Subtype.ext (sub_add_cancel _ _)
      right_inv _ := Subtype.ext (add_sub_cancel_right _ _) }
  rw [Nat.card_congr d,← Nat.card_prod]
  exact Nat.card_congr e.symm

theorem digit_single_event [Finite V] [Finite W] (F : V →+ W) (b : W) :
    Nat.card {x // F x = b} * Nat.card W = Nat.card V ↔ Function.Surjective F := by
  constructor
  · intro h
    by_cases hb : b ∈ F.range
    · have pos : Nonempty {x // F x = b} := by
        obtain ⟨v,hv⟩ := AddMonoidHom.mem_range.mp hb
        exact ⟨v,hv⟩
      have eq := Nat.eq_of_mul_eq_mul_left Nat.card_pos ((digit_fibre_size F b hb).trans h.symm)
      have bij := (Nat.bijective_iff_injective_and_card F.range.subtype).mpr
        ⟨Subtype.val_injective,eq⟩
      intro w
      obtain ⟨v,hv⟩ := bij.2 w
      rw [← hv]
      exact AddMonoidHom.mem_range.mp v.property
    · have empty : IsEmpty {x // F x = b} := ⟨fun x => hb (AddMonoidHom.mem_range.mpr ⟨x,x.property⟩)⟩
      simp at h
      exact ((Nat.card_pos (α := V)).ne h).elim
  · intro onto
    let d : F.range ≃ W := Equiv.ofBijective F.range.subtype
      ⟨Subtype.val_injective,fun w => ⟨⟨w,AddMonoidHom.mem_range.mpr (onto w)⟩,rfl⟩⟩
    rw [← Nat.card_congr d]
    exact digit_fibre_size F b (AddMonoidHom.mem_range.mpr (onto b))
end

theorem full_weight_test {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Finite V] {K : ι → Type*}
    [∀ i, AddCommGroup (K i)] [∀ i, Finite (K i)]
    (p : ℕ) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (size : ∀ i, Nat.card (K i) = p ^ w i)
    (F : V →+ ((i : ι) → K i)) (b : ∀ i, K i)
    (S : V → Finset ι) (hit : ∀ x i, i ∈ S x ↔ F x i = b i) :
    Nat.card {x // orbitMass w (S x) = orbitMass w Finset.univ} *
        p ^ orbitMass w Finset.univ = Nat.card V ↔ Function.Surjective F := by
  have point (x : V) : orbitMass w (S x) = orbitMass w Finset.univ ↔ F x = b := by
    constructor
    · intro eq
      have all := weight_strict w hw (S x) Finset.univ (Finset.subset_univ _) eq
      exact funext fun i => (hit x i).mp (all.symm ▸ Finset.mem_univ i)
    · intro eq
      have all : S x = Finset.univ := Finset.ext fun i =>
        iff_of_true ((hit x i).mpr (congrFun eq i)) (Finset.mem_univ i)
      rw [all]
  have card : Nat.card (∀ i, K i) = p ^ orbitMass w Finset.univ := by
    rw [Nat.card_pi,show (∏ i, Nat.card (K i)) = ∏ i, p ^ w i from
      Finset.prod_congr rfl (fun i _ => size i),Finset.prod_pow_eq_pow_sum]
    rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight point),← card]
  exact digit_single_event F b

theorem digit_budget {V W : Type*} [Finite V] [AddCommGroup V] [AddCommGroup W]
    {p t d : ℕ} (hp : 1 < p) (source : Nat.card V = p^t) (target : Nat.card W = p^d)
    (F : V →+ W) (onto : Function.Surjective F) :
    d ≤ t ∧ (d = t → Function.Bijective F) := by
  have h := Nat.card_le_card_of_surjective F onto
  rw [source,target] at h
  refine ⟨(Nat.pow_le_pow_iff_right hp).mp h,fun e => ?_⟩
  exact (Nat.bijective_iff_surjective_and_card F).mpr ⟨onto,by rw [target,source,e]⟩

/-- At the minimal number of random coefficients, each tuple of translated
digit sequences has a unique inverse with identical congruence precision. -/
theorem translated_isometry {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Finite V] [Finite W] {n : ℕ} (F : V →+ W) (bij : Function.Bijective F)
    (a : (Fin n → V) → Fin n → W)
    (past : ∀ x y j, (∀ i : Fin n, i < j → x i = y i) → a x j = a y j) :
    let T := fun (x : Fin n → V) j => F (x j) + a x j
    Function.Bijective T ∧ ∀ x y t, (∀ j : Fin n, j.val < t → T x j = T y j) ↔
      (∀ j : Fin n, j.val < t → x j = y j) := by
  intro T
  have h (x y : Fin n → V) (t : ℕ) :
      (∀ j : Fin n, j.val < t → T x j = T y j) ↔
      (∀ j : Fin n, j.val < t → x j = y j) := by
    constructor
    · induction t with
      | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
      | succ t ih =>
        intro eq j hj
        have small := ih (fun k hk => eq k (by omega))
        have off := past x y j (fun i hi => small i (by change i.val < j.val at hi; omega))
        have out := eq j hj
        simp only [T,off] at out
        exact bij.1 (add_right_cancel out)
    · intro eq j hj
      have off := past x y j (fun i hi => eq i (Nat.lt_trans hi hj))
      simp only [T,off,eq j hj]
  refine ⟨(Nat.bijective_iff_injective_and_card T).mpr ⟨?_,?_⟩,h⟩
  · intro x y eq
    exact funext fun j => (h x y n).mp (fun i _ => congrFun eq i) j j.isLt
  · rw [Nat.card_fun,Nat.card_fun,Nat.card_congr (Equiv.ofBijective F bij)]


/-! Reduction of the kernel of a square local block to a scalar
annihilator, over an arbitrary commutative ring at finite precision. -/
section
open Matrix
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem matrix_kernel_det (A : Matrix I I R) {x : I → R} (zero : A *ᵥ x = 0) (i : I) :
    A.det * x i = 0 := by
  simpa [Matrix.adjugate_mul,Matrix.smul_mulVec] using
    congrArg (fun z => (A.adjugate *ᵥ z) i) zero

theorem matrix_unit_kernel (A : Matrix I I R) (unit : IsUnit A.det)
    {x : I → R} (zero : A *ᵥ x = 0) : x = 0 := by
  funext i
  exact unit.mul_left_cancel (by rw [matrix_kernel_det A zero i,Pi.zero_apply,mul_zero])

theorem matrix_kernel_pivot (A : Matrix I I R) (i : I) (v : I → R)
    (unit : IsUnit (A.cramer v i)) {x : I → R} (zero : A *ᵥ x = 0) (off : x i = 0) :
    x = 0 := by
  rw [cramer_apply] at unit
  apply matrix_unit_kernel _ unit
  rw [← zero]
  funext j
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k = i
  · subst k
    simp [off]
  · change A.updateCol i v j k * x k = A j k * x k
    rw [updateCol_ne h]

theorem matrix_kernel_equiv (A : Matrix I I R) (i : I) (v : I → R)
    (unit : IsUnit (A.cramer v i)) :
    ∃ e : {x // A *ᵥ x = 0} ≃ {t : R // A.det * t = 0}, ∀ x, (e x).val = x.val i := by
  let g : {x // A *ᵥ x = 0} → {t : R // A.det * t = 0} :=
    fun x => ⟨x.val i,matrix_kernel_det A x.property i⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y eq
      have same : x.val i = y.val i := congrArg Subtype.val eq
      exact Subtype.ext (sub_eq_zero.mp (matrix_kernel_pivot A i v unit
        (x := x.val - y.val) (by rw [mulVec_sub,x.property,y.property,sub_zero])
        (sub_eq_zero.mpr same)))
    · intro t
      obtain ⟨u,hu⟩ := unit
      let c := t.val * ↑u⁻¹
      have z : A.det * c = 0 := by rw [show c = t.val * ↑u⁻¹ from rfl,← mul_assoc,t.property,zero_mul]
      have h : A *ᵥ (c • A.cramer v) = 0 := by
        rw [mulVec_smul,mulVec_cramer,smul_smul,mul_comm,z,zero_smul]
      refine ⟨⟨_,h⟩,Subtype.ext ?_⟩
      change c * A.cramer v i = t.val
      rw [← hu,show c = t.val * ↑u⁻¹ from rfl,mul_assoc,Units.inv_mul,mul_one]
  exact ⟨Equiv.ofBijective g bij,fun _ => rfl⟩

variable {B : Type*} [CommRing B]
variable (D : B →+ B) (rule : ∀ x y, D (x*y) = D x * y + x * D y)
omit [Fintype I] in
include rule in
theorem deriv_columns (s : Finset I) (f : I → B) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (f i) else f i := by
  induction s using Finset.induction_on with
  | empty =>
    have h := rule 1 1
    simp at h
    simp [h]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,rule,ih,Finset.sum_insert ha,Finset.prod_insert ha,
      ite_eq_left rfl,Finset.mul_sum]
    congr 1
    · exact congrArg (D (f a) * ·) (Finset.prod_congr rfl fun i hi => by
        rw [ite_eq_right (show i ≠ a from fun e => ha (e ▸ hi))])
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert ha,ite_eq_right (show a ≠ j from fun e => ha (e.symm ▸ hj))]

include rule in
theorem determinant_derivation (A : Matrix I I B) :
    D A.det = ∑ i, (A.updateCol i (fun j => D (A j i))).det := by
  simp only [Matrix.det_apply',← zsmul_eq_mul,map_sum,map_zsmul,
    deriv_columns D rule,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : k = i
  · subst k
    simp
  · simp [h]

include rule in
theorem evaluated_simple_kernel [IsLocalRing R] (φ : B →+* R) (A : Matrix I I B)
    (unit : IsUnit (φ (D A.det))) :
    ∃ i : I, ∃ e : {x // (φ.mapMatrix A) *ᵥ x = 0} ≃ {t : R // φ A.det * t = 0},
      ∀ x, (e x).val = x.val i := by
  rw [determinant_derivation D rule,map_sum] at unit
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum unit
  let v (j : I) := φ (D (A j i))
  have piv : IsUnit ((φ.mapMatrix A).cramer v i) := by
    rw [Matrix.cramer_apply]
    rw [RingHom.map_det] at hi
    have eq : φ.mapMatrix (A.updateCol i (fun j => D (A j i))) =
        (φ.mapMatrix A).updateCol i v := by
      ext j k
      by_cases h : k = i
      · subst k
        simp [v]
      · simp [h]
    rwa [eq] at hi
  rw [RingHom.map_det φ A]
  exact ⟨i,matrix_kernel_equiv _ i v piv⟩

theorem polynomial_kernel_card [IsLocalRing R] (φ : Polynomial B →+* R)
    (A : Matrix I I (Polynomial B)) (unit : IsUnit (φ (Polynomial.derivative A.det))) :
    Nat.card {x // (φ.mapMatrix A) *ᵥ x = 0} =
    Nat.card {t : R // φ A.det * t = 0} := by
  obtain ⟨_,e,_⟩ := evaluated_simple_kernel Polynomial.derivative.toAddMonoidHom
    (fun _ _ => Polynomial.derivative_mul) φ A unit
  exact Nat.card_congr e

theorem evaluated_unit_card (φ : B →+* R) (A : Matrix I I B) (unit : IsUnit (φ A.det)) :
    Nat.card {x // (φ.mapMatrix A) *ᵥ x = 0} = 1 := by
  rw [RingHom.map_det] at unit
  have eq (x : I → R) : (φ.mapMatrix A) *ᵥ x = 0 ↔ x = 0 :=
    ⟨fun h => matrix_unit_kernel _ unit h,fun h => by rw [h,mulVec_zero]⟩
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),Nat.card_eq_fintype_card,Fintype.card_subtype_eq]

/-- A root in the same local residue class identifies the principal
factor at evaluation, even over a coefficient ring with zero divisors. -/
theorem simple_value_factor [IsLocalRing R] (φ : Polynomial B →+* R)
    (G : Polynomial B) (u : B) (root : G.IsRoot u)
    (near : ¬IsUnit (φ Polynomial.X - φ (Polynomial.C u)))
    (unit : IsUnit (φ (Polynomial.derivative G))) :
    ∃ z : R, IsUnit z ∧ φ G = z * (φ Polynomial.X - φ (Polynomial.C u)) := by
  obtain ⟨H,h⟩ := Polynomial.dvd_iff_isRoot.mpr root
  rw [h,Polynomial.derivative_mul,Polynomial.derivative_X_sub_C,one_mul,
    map_add,map_mul,map_sub] at unit
  refine ⟨φ H,?_,by rw [h,map_mul,map_sub,mul_comm]⟩
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add unit).resolve_right
    (fun k => near (IsUnit.mul_iff.mp k).1)

theorem signed_value_depth [IsLocalRing R] (φ : Polynomial B →+* R)
    (G : Polynomial B) (u : B) (root : G.IsRoot u)
    (near : ¬IsUnit (φ Polynomial.X - φ (Polynomial.C u)))
    (unit : IsUnit (φ (Polynomial.derivative G))) (p : R) (a : ℕ) :
    p^a ∣ φ G ↔ p^a ∣ φ Polynomial.X - φ (Polynomial.C u) := by
  obtain ⟨z,hz,eq⟩ := simple_value_factor φ G u root near unit
  rw [eq,mul_comm,hz.dvd_mul_right]

theorem matrix_root_kernel [IsLocalRing R] (φ : Polynomial B →+* R)
    (A : Matrix I I (Polynomial B)) (u : B) (root : A.det.IsRoot u)
    (near : ¬IsUnit (φ Polynomial.X - φ (Polynomial.C u)))
    (unit : IsUnit (φ (Polynomial.derivative A.det))) :
    Nat.card {x // (φ.mapMatrix A) *ᵥ x = 0} =
    Nat.card {t : R // (φ Polynomial.X - φ (Polynomial.C u)) * t = 0} := by
  obtain ⟨z,hz,eq⟩ := simple_value_factor φ A.det u root near unit
  rw [polynomial_kernel_card φ A unit]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro t
  rw [eq,mul_assoc]
  exact ⟨fun h => hz.mul_left_cancel (h.trans (mul_zero z).symm),
    fun h => by rw [h,mul_zero]⟩

end


/-! Time elimination in the cyclic power series presentation.
The shifted time variable T has T^q = 1, where q = p^r. -/
section
open PowerSeries
variable {R : Type*} [CommRing R]

noncomputable def cycleAug (R : Type*) [CommRing R] (q : ℕ) :
    SeriesBlock (cycleRel R q) →+* R :=
  Ideal.Quotient.lift _ constantCoeff (by
    intro f hf
    obtain ⟨h,rfl⟩ := Ideal.mem_span_singleton.mp hf
    simp [cycleRel])

theorem cycleAug_block (q : ℕ) (g : PowerSeries R) :
    cycleAug R q (blockMap (cycleRel R q) g) = constantCoeff g := rfl

theorem cycleAug_unit (q : ℕ) (x : SeriesBlock (cycleRel R q)) :
    IsUnit x ↔ IsUnit (cycleAug R q x) := by
  constructor
  · exact fun h => h.map _
  · obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective x
    rw [← hf]
    exact fun h => (PowerSeries.isUnit_iff_constantCoeff.mpr
      (show IsUnit (constantCoeff f) from h)).map (blockMap _)

theorem cycle_local [IsLocalRing R] (q : ℕ) :
    IsLocalRing (SeriesBlock (cycleRel R q)) := by
  let _ := (cycleAug R q).domain_nontrivial
  exact IsLocalRing.of_surjective' (blockMap _) Ideal.Quotient.mk_surjective

noncomputable def timeEval (R : Type*) [CommRing R] (q : ℕ) :
    Polynomial R →+* SeriesBlock (cycleRel R q) :=
  Polynomial.eval₂RingHom (constantIn (cycleRel R q)) (cycleRoot R q)

theorem timeEval_X (q : ℕ) : timeEval R q Polynomial.X = cycleRoot R q :=
  Polynomial.eval₂_X _ _

theorem timeEval_C (q : ℕ) (c : R) :
    timeEval R q (Polynomial.C c) = constantIn (cycleRel R q) c :=
  Polynomial.eval₂_C _ _

theorem timeEval_aug (q : ℕ) (P : Polynomial R) :
    cycleAug R q (timeEval R q P) = P.eval 1 := by
  have eq : (cycleAug R q).comp (timeEval R q) = Polynomial.evalRingHom 1 := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,timeEval_C]
      change constantCoeff (PowerSeries.C a) = Polynomial.eval 1 (Polynomial.C a)
      simp
    · rw [RingHom.comp_apply,timeEval_X,cycleRoot,cycleAug_block]
      change _ = Polynomial.eval (1:R) Polynomial.X
      simp
  exact DFunLike.congr_fun eq P

theorem cyclic_scalar_count (u : R) (q : ℕ) [NeZero q] :
    Nat.card {x : ZMod q → R // ∀ i, x (i+1) = u * x i} =
      Nat.card {t : R // (u^q - 1) * t = 0} := by
  let f : R → R := fun t => u * t
  have powers (n : ℕ) (x : R) : f^[n] x = u^n*x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ',mul_assoc]
  refine Nat.card_congr ((cyclicEquiv q f).trans (Equiv.subtypeEquivRight ?_))
  intro x
  change f^[q] x = x ↔ _
  rw [powers,sub_mul,one_mul,sub_eq_zero]

theorem time_factor_count [Finite R] {p a : ℕ} (hp : p.Prime) (nil : (p:R)^a = 0)
    (r : ℕ) (u : R) :
    Nat.card {x : SeriesBlock (cycleRel R (p^r)) //
        (cycleRoot R (p^r) - constantIn (cycleRel R (p^r)) u) * x = 0} =
      Nat.card {t : R // (u^(p^r) - 1) * t = 0} := by
  have _ : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have bij := site_bijective nil (show InitialOrder (p:R) (p^r) (cycleRel R (p^r))
    from iter_order hp nil r)
  rw [← cyclic_scalar_count u (p^r)]
  symm
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.ofBijective _ bij)
  intro x
  change (∀ i, x (i+1) = u*x i) ↔
    (cycleRoot R (p^r) - constantIn (cycleRel R (p^r)) u) * siteMap R (p^r) x = 0
  rw [sub_mul,sub_eq_zero,← site_shift,← site_scale,bij.1.eq_iff,funext_iff]

theorem matrix_time_count [Finite R] [IsLocalRing R] {p a : ℕ} (hp : p.Prime)
    (nil : (p:R)^a = 0) (r : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Polynomial R)) (u : R) (root : A.det.IsRoot u)
    (near : ¬IsUnit (1-u)) (simple : IsUnit (A.det.derivative.eval 1)) :
    Nat.card {x // ((timeEval R (p^r)).mapMatrix A).mulVec x = 0} =
      Nat.card {t : R // (u^(p^r) - 1) * t = 0} := by
  have _ := cycle_local (R := R) (p^r)
  have small : ¬IsUnit (timeEval R (p^r) Polynomial.X -
      timeEval R (p^r) (Polynomial.C u)) := by
    rw [cycleAug_unit,map_sub,timeEval_aug,timeEval_aug,Polynomial.eval_X,Polynomial.eval_C]
    exact near
  have unit : IsUnit (timeEval R (p^r) A.det.derivative) := by
    rwa [cycleAug_unit,timeEval_aug]
  rw [matrix_root_kernel _ _ _ root small unit,timeEval_X,timeEval_C]
  exact time_factor_count hp nil r u

theorem matrix_time_unit {q : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Polynomial R)) (unit : IsUnit (A.det.eval 1)) :
    Nat.card {x // ((timeEval R q).mapMatrix A).mulVec x = 0} = 1 := by
  apply evaluated_unit_card
  rwa [cycleAug_unit,timeEval_aug]

theorem cycle_finite [Finite R] {p a : ℕ} (hp : p.Prime) (nil : (p:R)^a = 0) (s : ℕ) :
    Finite (SeriesBlock (cycleRel R (p^s))) := by
  have _ : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact Finite.of_surjective _ (site_bijective nil
    (show InitialOrder (p:R) (p^s) (cycleRel R (p^s)) from iter_order hp nil s)).2

theorem cycle_nil {p a q : ℕ} (nil : (p:R)^a = 0) :
    (p : SeriesBlock (cycleRel R q))^a = 0 := by
  simpa using congrArg (constantIn (cycleRel R q)) nil

abbrev CyclicBlock (R : Type*) [CommRing R] (q : ℕ) :=
  SeriesBlock (cycleRel R q)

noncomputable def spatialEval (R : Type*) [CommRing R] (q : ℕ) :
    Polynomial (PowerSeries R) →+* Polynomial (CyclicBlock R q) :=
  Polynomial.mapRingHom (blockMap (cycleRel R q))

theorem spatial_origin (q : ℕ) (P : Polynomial (PowerSeries R)) :
    IsUnit ((spatialEval R q P).eval 1) ↔ IsUnit (constantCoeff (P.eval 1)) := by
  change IsUnit (Polynomial.eval 1 (P.map (blockMap (cycleRel R q)))) ↔ _
  have e := Polynomial.eval_map_apply (p := P) (blockMap (cycleRel R q)) 1
  rw [map_one] at e
  rw [e,cycleAug_unit,cycleAug_block]

theorem spatial_simple (q : ℕ) (P : Polynomial (PowerSeries R)) :
    IsUnit ((spatialEval R q P).derivative.eval 1) ↔
    IsUnit (constantCoeff (P.derivative.eval 1)) := by
  change IsUnit ((P.map (blockMap (cycleRel R q))).derivative.eval 1) ↔ _
  rw [Polynomial.derivative_map]
  exact spatial_origin q P.derivative

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def shiftBlockCount (n d : ℕ) (A : Matrix I I (Polynomial (PowerSeries R))) :=
  Nat.card {x // ((timeEval (CyclicBlock R n) d).mapMatrix
    ((spatialEval R n).mapMatrix A)).mulVec x = 0}

theorem shift_block_unit (n d : ℕ) (A : Matrix I I (Polynomial (PowerSeries R)))
    (unit : IsUnit (constantCoeff (A.det.eval 1))) :
    shiftBlockCount n d A = 1 := by
  apply matrix_time_unit
  rw [← RingHom.map_det,spatial_origin]
  exact unit

theorem shift_block_count [Finite R] [IsLocalRing R] {p a : ℕ}
    (hp : p.Prime) (nil : (p:R)^a = 0) (s r : ℕ)
    (A : Matrix I I (Polynomial (PowerSeries R))) (U : PowerSeries R)
    (root : A.det.IsRoot U) (near : ¬IsUnit (1-constantCoeff U))
    (simple : IsUnit (constantCoeff (A.det.derivative.eval 1))) :
    shiftBlockCount (p^s) (p^r) A = blockCount (cycleRel R (p^s)) (U^(p^r)-1) := by
  have _ := cycle_finite hp nil s
  have _ := cycle_local (R := R) (p^s)
  let f := blockMap (cycleRel R (p^s))
  let M := (spatialEval R (p^s)).mapMatrix A
  have hroot : M.det.IsRoot (f U) := by
    unfold M
    rw [← RingHom.map_det]
    exact Polynomial.IsRoot.map f root
  have hsimple : IsUnit (M.det.derivative.eval 1) := by
    unfold M
    rwa [← RingHom.map_det,spatial_simple]
  have hn : ¬IsUnit (1-f U) := by
    rwa [cycleAug_unit,map_sub,map_one,cycleAug_block]
  unfold shiftBlockCount blockCount
  rw [map_sub,map_pow,map_one]
  exact matrix_time_count hp (cycle_nil nil) r M (f U) hroot hn hsimple

end

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

theorem tower_level (drops : ∀ a, DigitDrop p a d (π a)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (a : ℕ) :
    Finite (R (a+1)) ∧ IsLocalRing (R (a+1)) := by
  have big : 1 < Nat.card (R (a+1)) := by
    rw [(drops a).2.2.2.1]
    exact Nat.one_lt_pow hd.ne' (Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt)
  have _ : Nontrivial (R (a+1)) := by
    by_contra h
    exact big.ne' (Nat.card_eq_one_iff_unique.mpr
      ⟨not_nontrivial_iff_subsingleton.mp h, inferInstance⟩)
  refine ⟨Nat.finite_of_card_ne_zero (lt_trans Nat.zero_lt_one big).ne',
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_⟩
  intro z
  rcases tower_locality drops hp.pos field a z with h | ⟨y,rfl⟩
  · exact .inl h
  · have nil : IsNilpotent ((p:R (a+1)) * y) :=
      ⟨a+1,by rw [mul_pow,(drops a).2.2.1,zero_mul]⟩
    exact .inr nil.isUnit_one_sub

theorem shift_block_profile (t : TangentTower p d π c b) (hp : p.Prime) (hd : 0 < d)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (s r a : ℕ)
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Polynomial (PowerSeries (R (a+1)))))
    (root : A.det.IsRoot (1 + tangentSeed p (c (a+1)) (b (a+1))))
    (simple : IsUnit (constantCoeff (A.det.derivative.eval 1))) :
    shiftBlockCount (p^s) (p^r) A = p^(d*truncMass (a+1) (t.fullList s r)) := by
  have drops : ∀ i, DigitDrop p i d (π i) := fun i => (t i).1
  obtain ⟨fin,loc⟩ := tower_level drops hp hd field a
  have nil := (drops a).2.2.1
  have near : ¬IsUnit (1-constantCoeff (1+tangentSeed p (c (a+1)) (b (a+1)))) := by
    have hn : IsNilpotent ((p:R (a+1)) * b (a+1)) :=
      ⟨a+1,by rw [mul_pow,nil,zero_mul]⟩
    simpa [tangentSeed] using hn.neg.not_isUnit
  rw [shift_block_count hp nil s r A _ root near simple]
  exact (all_kernel_formula t hp field s r).2 (a+1)

end


/-! Simple roots at all precisions. The parameter t is p for the constant
term and X for the formal series. No domain or separability assumption. -/
section
variable {S : Type*} [CommRing S]

theorem linear_difference (G : Polynomial S) (u v : S) :
    ∃ w : S, G.eval u - G.eval v =
      (u-v) * (G.derivative.eval v + (u-v)*w) := by
  have root : (G - Polynomial.C (G.eval v)).IsRoot v :=
    by simp [Polynomial.IsRoot]
  obtain ⟨H,h⟩ := Polynomial.dvd_iff_isRoot.mpr root
  have der : G.derivative.eval v = H.eval v := by
    have e := congrArg (fun q : Polynomial S => q.derivative.eval v) h
    simpa [Polynomial.derivative_mul] using e
  obtain ⟨w,hw⟩ := Polynomial.sub_dvd_eval_sub u v H
  use w
  rw [der,← hw,add_sub_cancel]
  simpa using congrArg (Polynomial.eval u) h

theorem simple_approximation (G : Polynomial S) (t x : S)
    (close : t ∣ G.eval x) (simple : IsUnit (G.derivative.eval x)) (n : ℕ) :
    ∃ u, t ∣ u-x ∧ t^(n+1) ∣ G.eval u := by
  induction n with
  | zero => exact ⟨x, by simp, by simpa using close⟩
  | succ n ih =>
    obtain ⟨v,hv,hg⟩ := ih
    let j := -(G.eval v) * ↑simple.unit⁻¹
    have hj : t^(n+1) ∣ j := dvd_mul_of_dvd_left (dvd_neg.mpr hg) _
    have small : t ∣ j := (dvd_pow_self t (Nat.succ_ne_zero n)).trans hj
    refine ⟨v+j, by rw [add_sub_right_comm]; exact dvd_add hv small, ?_⟩
    obtain ⟨w,hw⟩ := linear_difference G (v+j) v
    rw [add_sub_cancel_left] at hw
    have cancel : j * G.derivative.eval x = -(G.eval v) := by
      unfold j
      rw [mul_assoc,simple.val_inv_mul,mul_one]
    have hd := hv.trans (Polynomial.sub_dvd_eval_sub v x G.derivative)
    have diff : G.eval (v+j) =
        j * (G.derivative.eval v - G.derivative.eval x + j*w) := by
      rw [sub_eq_iff_eq_add.mp hw,mul_add,mul_add,mul_sub,cancel]
      ring
    rw [diff,pow_succ]
    exact mul_dvd_mul hj (dvd_add hd (dvd_mul_of_dvd_left small w))

theorem simple_precision [IsLocalRing S] (G : Polynomial S) {x t u v : S}
    (small : ¬IsUnit t) (simple : IsUnit (G.derivative.eval x))
    (hu : t ∣ u-x) (hv : t ∣ v-x) (q : S) :
    q ∣ G.eval u - G.eval v ↔ q ∣ u-v := by
  obtain ⟨w,eq⟩ := linear_difference G u v
  have huv : t ∣ u-v := by simpa using dvd_sub hu hv
  have diff : t ∣ G.derivative.eval x - (G.derivative.eval v + (u-v)*w) := by
    rw [← sub_sub]
    exact dvd_sub ((by simpa using (dvd_neg.mpr hv) : t ∣ x-v).trans
      (Polynomial.sub_dvd_eval_sub x v G.derivative)) (dvd_mul_of_dvd_left huv w)
  have H : IsUnit (G.derivative.eval v + (u-v)*w) := by
    obtain ⟨y,hy⟩ := diff
    rw [sub_eq_iff_eq_add.mp hy] at simple
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add simple).resolve_left
      (fun h => small (IsUnit.mul_iff.mp h).1)
  rw [eq,H.dvd_mul_right]

theorem nilpotent_root (G : Polynomial S) {t : S} (nil : IsNilpotent t)
    (x : S) (close : t ∣ G.eval x) (simple : IsUnit (G.derivative.eval x)) :
    ∃ u, t ∣ u-x ∧ G.IsRoot u := by
  obtain ⟨a,ha⟩ := nil
  obtain ⟨u,h,e⟩ := simple_approximation G t x close simple a
  rw [pow_succ,ha,zero_mul,zero_dvd_iff] at e
  exact ⟨u,h,e⟩

open PowerSeries

theorem series_root [IsLocalRing S] (G : Polynomial (PowerSeries S)) (x : PowerSeries S)
    (close : X ∣ G.eval x) (simple : IsUnit (G.derivative.eval x)) :
    ∃ U, X ∣ U-x ∧ G.IsRoot U := by
  choose v hv dv using simple_approximation G X x close simple
  let U := PowerSeries.mk fun n => coeff n (v n)
  have agrees (n : ℕ) : X^(n+1) ∣ U-v n := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    have h : X^(m+1) ∣ v m - v n := by
      apply (simple_precision G (by simp [PowerSeries.isUnit_iff_constantCoeff])
        simple (hv m) (hv n) _).mp
      exact dvd_sub (dv m) ((pow_dvd_pow _ (by omega : m+1 ≤ n+1)).trans (dv n))
    have e := X_pow_dvd_iff.mp h m (Nat.lt_succ_self m)
    simpa [U,coeff_mk] using e
  refine ⟨U,?_,?_⟩
  · simpa using dvd_add (agrees 0) (by simpa using hv 0 : X^(0+1) ∣ v 0 - x)
  · change G.eval U = 0
    ext n
    have h : X^(n+1) ∣ G.eval U := (dvd_sub_left (dv n)).mp
      ((agrees n).trans (Polynomial.sub_dvd_eval_sub U (v n) G))
    simpa using X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)

theorem origin_value (G : Polynomial (PowerSeries S)) :
    (G.map constantCoeff).eval 1 = constantCoeff (G.eval 1) := by
  simp

theorem near_simple [IsLocalRing S] (G : Polynomial S) {x t v : S}
    (small : ¬IsUnit t) (simple : IsUnit (G.derivative.eval x))
    (hv : t ∣ v-x) : IsUnit (G.derivative.eval v) := by
  have diff : t ∣ G.derivative.eval x - G.derivative.eval v :=
    (by simpa using (dvd_neg.mpr hv) : t ∣ x-v).trans
      (Polynomial.sub_dvd_eval_sub x v G.derivative)
  obtain ⟨y,hy⟩ := diff
  rw [sub_eq_iff_eq_add.mp hy] at simple
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add simple).resolve_left
    (fun h => small (IsUnit.mul_iff.mp h).1)

theorem local_implicit [IsLocalRing S] (G : Polynomial (PowerSeries S)) {p : ℕ}
    (nil : IsNilpotent (p:S)) (close : (p:S) ∣ constantCoeff (G.eval 1))
    (simple : IsUnit (constantCoeff (G.derivative.eval 1))) :
    ∃! U, (p:S) ∣ constantCoeff U - 1 ∧ G.IsRoot U := by
  let H := G.map constantCoeff
  have c : (p:S) ∣ H.eval 1 := by unfold H; rwa [origin_value]
  have h : IsUnit (H.derivative.eval 1) := by
    unfold H
    rwa [Polynomial.derivative_map,origin_value]
  obtain ⟨B,hB,root⟩ := nilpotent_root H nil 1 c h
  have e (P : Polynomial (PowerSeries S)) :
      constantCoeff (P.eval (PowerSeries.C B)) = (P.map constantCoeff).eval B := by
    rw [← Polynomial.eval_map_apply]
    simp
  have closeX : X ∣ G.eval (PowerSeries.C B) := by rw [X_dvd_iff,e]; exact root
  have simpleX : IsUnit (G.derivative.eval (PowerSeries.C B)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,e,← Polynomial.derivative_map]
    exact near_simple H nil.not_isUnit h hB
  obtain ⟨U,hU,eU⟩ := series_root G _ closeX simpleX
  have u0 : constantCoeff U = B := by simpa [X_dvd_iff,sub_eq_zero] using hU
  refine ⟨U,⟨by rwa [u0],eU⟩,?_⟩
  rintro V ⟨hV,eV⟩
  have v0 : constantCoeff V = B := by
    have rV : H.eval (constantCoeff V) = 0 := Polynomial.IsRoot.map _ eV
    have rB : H.eval B = 0 := root
    have hv := simple_precision H nil.not_isUnit h hV hB 0
    simpa [rV,rB,sub_eq_zero] using hv
  have hV' : X ∣ V - PowerSeries.C B := by simp [X_dvd_iff,v0]
  have hv := simple_precision G (by simp [PowerSeries.isUnit_iff_constantCoeff])
    simpleX hV' hU 0
  simpa [show G.eval V = 0 from eV,show G.eval U = 0 from eU,sub_eq_zero] using hv
end

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
  {π : ∀ a, R (a+1) →+* R a}

theorem implicit_family (drops : ∀ a, DigitDrop p a d (π a)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (G : ∀ a, Polynomial (PowerSeries (R a)))
    (compat : ∀ a, (G (a+1)).map (PowerSeries.map (π a)) = G a)
    (close : ∀ a, (p:R (a+1)) ∣ constantCoeff ((G (a+1)).eval 1))
    (simple : ∀ a, IsUnit (constantCoeff ((G (a+1)).derivative.eval 1))) :
    ∃ U : ∀ a, PowerSeries (R a), (∀ a, PowerSeries.map (π a) (U (a+1)) = U a) ∧
      (∀ a, (p:R a) ∣ constantCoeff (U a) - 1) ∧ (∀ a, (G a).IsRoot (U a)) := by
  have unique (a : ℕ) : ∃! U, (p:R a) ∣ constantCoeff U - 1 ∧ (G a).IsRoot U := by
    cases a with
    | zero =>
      have collapse (F : PowerSeries (R 0)) : F = 0 := by
        ext i
        rw [map_zero]
        exact precision_zero_eq (drops 0) _
      refine ⟨0,⟨?_,collapse _⟩,fun V _ => collapse V⟩
      rw [map_zero,precision_zero_eq (drops 0) 1,sub_zero]
      exact dvd_zero _
    | succ a =>
      obtain ⟨_,loc⟩ := tower_level drops hp hd field a
      exact local_implicit _ ⟨a+1,(drops a).2.2.1⟩ (close a) (simple a)
  choose U hU using fun a => (unique a).exists
  refine ⟨U,?_,fun a => (hU a).1,fun a => (hU a).2⟩
  intro a
  refine (unique a).unique ⟨?_,?_⟩ (hU a)
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
    simpa using map_dvd (π a) (hU (a+1)).1
  · rw [← compat a]
    exact Polynomial.IsRoot.map _ (hU (a+1)).2

end


/-! From first derivatives of the normalized determinant to the kernel profile. -/
section
open PowerSeries

theorem first_order_root {S : Type*} [CommRing S] (G : Polynomial (PowerSeries S))
    (U : PowerSeries S) (hU : G.IsRoot U) (origin : constantCoeff U = 1) :
    coeff 1 (G.eval 1) + coeff 1 U * constantCoeff (G.derivative.eval 1) = 0 := by
  obtain ⟨w,hw⟩ := linear_difference G U 1
  have h := congrArg (coeff 1) hw
  have e : -(coeff 1 (G.eval 1)) = coeff 1 U * constantCoeff (G.derivative.eval 1) := by
    simpa [show G.eval U = 0 from hU,coeff_one_mul,origin] using h
  rw [← e,add_neg_cancel]

variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))}

theorem divided_coordinate (drops : ∀ i, DigitDrop p i d (π i)) (x : ∀ a, R a)
    (comp : ∀ a, π a (x (a+1)) = x a) (dv : ∀ a, (p:R a) ∣ x a) :
    ∃! b : ∀ a, R a, (∀ a, π a (b (a+1)) = b a) ∧ ∀ a, x a = p * b a := by
  choose z hz using dv
  let b : ∀ a, R a := fun a => π a (z (a+1))
  have hb (a : ℕ) : x a = p * b a := by
    rw [← comp a,hz,map_mul,map_natCast]
  have eq (a : ℕ) (v : R (a+1)) (h : x (a+1) = p*v) : π a v = b a := by
    change π a v = π a (z (a+1))
    rw [← sub_eq_zero,← map_sub,← (drops a).2.1,mul_sub,← h,← hz,sub_self]
  refine ⟨b,⟨fun a => eq a _ (hb _),hb⟩,?_⟩
  rintro c ⟨hc,ec⟩
  funext a
  rw [← hc a,eq a _ (ec _)]

theorem decompose_root (drops : ∀ i, DigitDrop p i d (π i))
    (U : ∀ a, PowerSeries (R a)) (comp : ∀ a, PowerSeries.map (π a) (U (a+1)) = U a)
    (dv : ∀ a, (p:R a) ∣ constantCoeff (U a) - 1) :
    ∃ (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a),
      (∀ a, PowerSeries.map (π a) (c (a+1)) = c a) ∧ (∀ a, π a (b (a+1)) = b a) ∧
      (∀ a, U a = 1 + tangentSeed p (c a) (b a)) ∧
      (∀ a, coeff 1 (U a) = constantCoeff (c a)) := by
  have cc (a : ℕ) : π a (constantCoeff (U (a+1))) = constantCoeff (U a) := by
    rw [← coeff_zero_eq_constantCoeff_apply,← coeff_map,comp,coeff_zero_eq_constantCoeff_apply]
  obtain ⟨b,hb,eb⟩ := (divided_coordinate drops (fun a => constantCoeff (U a)-1)
    (fun a => by rw [map_sub,cc,map_one]) dv).exists
  have hv (a : ℕ) : X ∣ U a - PowerSeries.C (constantCoeff (U a)) := by simp [X_dvd_iff]
  choose c hc using hv
  have hc' (a : ℕ) : c a * X = U a - PowerSeries.C (constantCoeff (U a)) :=
    (mul_comm _ _).trans (hc a).symm
  refine ⟨c,b,?_,hb,?_,?_⟩
  · intro a
    apply PowerSeries.mul_X_cancel
    rw [← map_X (π a),← map_mul,hc',map_sub,comp,map_C,cc,map_X,hc']
  · intro a
    have h : constantCoeff (U a) = ↑p * b a + 1 := sub_eq_iff_eq_add.mp (eb a)
    rw [tangentSeed,hc',h,map_add,map_one,map_mul,map_natCast]
    ring
  · intro a
    have h := congrArg (coeff (0+1)) (hc' a)
    rw [coeff_succ_mul_X,coeff_zero_eq_constantCoeff_apply,map_sub,
      coeff_C_of_ne_zero (by decide),sub_zero] at h
    exact h.symm

theorem tower_dvd_at_one (drops : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (x : ∀ a, R a) (comp : ∀ a, π a (x (a+1)) = x a) (zero : x 1 = 0) (a : ℕ) :
    (p:R (a+1)) ∣ x (a+1) := by
  have non (j : ℕ) : ¬IsUnit (x (j+1)) := by
    induction j with
    | zero =>
      obtain ⟨_,loc⟩ := tower_level drops hp hd field 0
      rw [zero]
      exact not_isUnit_zero
    | succ j ih =>
      intro h
      exact ih (by rw [← comp (j+1)]; exact h.map _)
  exact (tower_locality drops hp.pos field a _).resolve_left (non a)

theorem origin_compat (G : ∀ a, Polynomial (PowerSeries (R a)))
    (comp : ∀ a, (G (a+1)).map (PowerSeries.map (π a)) = G a) (a : ℕ) :
    π a (constantCoeff ((G (a+1)).eval 1)) = constantCoeff ((G a).eval 1) := by
  have h := Polynomial.eval_map_apply (p := G (a+1)) (PowerSeries.map (π a)) 1
  rw [comp,map_one] at h
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_map,← h,coeff_zero_eq_constantCoeff_apply]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A is written in local coordinates X = ζ(1+x), Y = ηT. Only the
residue determinant is tested for vanishing and transversality. -/
theorem normalized_matrix_profile (co : DigitCoordinates p d π e) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (outside : ∀ z : R 1, z = z^p →
      coeff 1 ((A 1).det.eval 1) + z * constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) :
    ∃ (c : ∀ a, PowerSeries (R a)) (b : ∀ a, R a) (t : TangentTower p d π c b),
      (∀ a, (A a).det.IsRoot (1 + tangentSeed p (c a) (b a))) ∧
      (∀ s r a, shiftBlockCount (p^s) (p^r) (A (a+1)) =
        p^(d*truncMass (a+1) (t.fullList s r))) := by
  have drops := co.drop hp.pos
  let G := fun a => (A a).det
  have c0 := origin_compat G (π := π) comp
  have cd := origin_compat (fun a => (G a).derivative) (π := π)
    (fun a => by rw [← Polynomial.derivative_map,show (G (a+1)).map _ = _ from comp a])
  have dv := tower_dvd_at_one drops hp hd field (fun a => constantCoeff ((G a).eval 1)) c0 zero
  have unit := tower_unit_at_one drops hp.pos field
    (fun a => constantCoeff ((G a).derivative.eval 1)) cd simple
  obtain ⟨U,hU,near,root⟩ := implicit_family drops hp hd field G comp dv unit
  obtain ⟨c,b,hc,hb,eu,slope⟩ := decompose_root drops U hU near
  have origin : constantCoeff (U 1) = 1 := by
    have e0 : (p:R 1) = 0 := by simpa using (drops 0).2.2.1
    simpa [e0,sub_eq_zero] using near 1
  have hne : constantCoeff (c 1) ≠ constantCoeff (c 1) ^ p := by
    intro h
    apply outside _ h
    rw [← slope]
    exact first_order_root _ _ (root 1) origin
  have t := co.tower hp field hc hb hne
  have rt (a : ℕ) : (A a).det.IsRoot (1 + tangentSeed p (c a) (b a)) := by
    rw [← eu]
    exact root a
  exact ⟨c,b,t,rt,fun s r a =>
    shift_block_profile t hp hd field s r a (A (a+1)) (rt _) (unit a)⟩

end


/-! Read the terminal depth directly from signed determinant tests. -/
section
open PowerSeries
variable {S : Type*} [CommRing S]

theorem local_sign_test [IsLocalRing S] (G : Polynomial (PowerSeries S))
    {p : ℕ} (nil : IsNilpotent (p:S)) (c : PowerSeries S) (b : S)
    (root : G.IsRoot (1+tangentSeed p c b)) (simple : IsUnit (constantCoeff (G.derivative.eval 1)))
    (v : PowerSeries S) (near : (p:S) ∣ constantCoeff v - 1) (q : PowerSeries S) :
    q ∣ G.eval v ↔ q ∣ 1+tangentSeed p c b - v := by
  have der : IsUnit (G.derivative.eval v) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,← Polynomial.eval_map_apply (p := G.derivative) constantCoeff v,← Polynomial.derivative_map]
    exact near_simple (G.map constantCoeff) (x := 1) nil.not_isUnit
      (by rw [Polynomial.derivative_map,origin_value]; exact simple) near
  have small : ¬IsUnit (v - (1+tangentSeed p c b)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h : (p:S) ∣ constantCoeff (v - (1+tangentSeed p c b)) := by
      simpa [tangentSeed,sub_sub] using dvd_sub near (dvd_mul_right (p:S) b)
    obtain ⟨w,hw⟩ := h
    rw [hw]
    exact fun hu => nil.not_isUnit (IsUnit.mul_iff.mp hu).1
  let f := Polynomial.evalRingHom v
  have sm : ¬IsUnit (f Polynomial.X - f (Polynomial.C (1+tangentSeed p c b))) := by
    simpa [f] using small
  obtain ⟨z,hz,eq⟩ := simple_value_factor f G _ root sm der
  have e : G.eval v = z * (v - (1+tangentSeed p c b)) := by simpa [f] using eq
  rw [e,mul_comm,hz.dvd_mul_right,← dvd_neg,neg_sub]

theorem neg_sample_test {a : ℕ} (nil : (2:S)^a = 0) (c : PowerSeries S) (b t v : S)
    (sample : X+2 ∣ c-PowerSeries.C t) :
    X+2 ∣ 1+tangentSeed 2 c b - PowerSeries.C v ↔ 1+2*b-2*t-v = 0 := by
  let f := 1+tangentSeed 2 c b - PowerSeries.C v
  have ds : X+2 ∣ f - PowerSeries.C (1+2*b-2*t-v) := by
    obtain ⟨w,hw⟩ := sample
    refine ⟨w*X + PowerSeries.C t,?_⟩
    simp only [f,tangentSeed,Nat.cast_ofNat,map_add,map_sub,map_one,map_mul,map_ofNat]
    rw [sub_eq_iff_eq_add.mp hw]
    ring
  constructor
  · intro h
    exact (sample_unique nil f).unique ds (by simpa [f] using h)
  · intro h
    rw [h,map_zero,sub_zero] at ds
    exact ds
end

section
open PowerSeries

/-- X and X+2 represent the evaluations x=0 and x=-2. -/
def signedZero {S : Type*} [CommRing S] (p s r : ℕ) (G : Polynomial (PowerSeries S)) : Prop :=
  if p = 2 then
    match s,r with
    | 0,0 => X ∣ G.eval 1
    | 0,_+1 => X ∣ G.eval 1 ∨ X ∣ G.eval (-1)
    | _+1,0 => X ∣ G.eval 1 ∨ X+2 ∣ G.eval 1
    | _+1,_+1 => (X ∣ G.eval 1 ∨ X ∣ G.eval (-1)) ∨
      (X+2 ∣ G.eval 1 ∨ X+2 ∣ G.eval (-1))
  else X ∣ G.eval 1

variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ} {π : ∀ a, R (a+1) →+* R a}
  {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

theorem origin_test (t : TangentTower p d π c b)
    {a : ℕ} [IsLocalRing (R (a+1))] (G : Polynomial (PowerSeries (R (a+1))))
    (root : G.IsRoot (1+tangentSeed p (c (a+1)) (b (a+1))))
    (simple : IsUnit (constantCoeff (G.derivative.eval 1))) :
    X ∣ G.eval 1 ↔ a+1 ≤ (originDepth p b).getD (a+1) := by
  have nil : IsNilpotent (p:R (a+1)) := ⟨a+1,(t a).1.2.2.1⟩
  have comp (i : ℕ) : π i (p*b (i+1)) = (p:R i)*b i := by
    rw [map_mul,map_natCast,(t i).2.2.1]
  rw [local_sign_test G nil _ _ root simple 1 (by simp),X_dvd_iff,originDepth,
    ← scalarDepth_spec (x := fun i => (p:R i)*b i) comp (precision_zero_eq (t 0).1 _)]
  simp [tangentSeed]

theorem binary_tests (t : TangentTower 2 d π c b)
    {a : ℕ} [IsLocalRing (R (a+1))] (G : Polynomial (PowerSeries (R (a+1))))
    (root : G.IsRoot (1+tangentSeed 2 (c (a+1)) (b (a+1))))
    (simple : IsUnit (constantCoeff (G.derivative.eval 1))) :
    (X ∣ G.eval 1 ↔ 2*b (a+1) = 0) ∧
    (X ∣ G.eval (-1) ↔ 2*(1+b (a+1)) = 0) ∧
    (X+2 ∣ G.eval 1 ↔ 2*(b (a+1)-t.sample (a+1)) = 0) ∧
    (X+2 ∣ G.eval (-1) ↔ 2*(1+b (a+1)-t.sample (a+1)) = 0) := by
  have nil : IsNilpotent (↑(2:ℕ):R (a+1)) := ⟨a+1,(t a).1.2.2.1⟩
  have pos := local_sign_test G nil _ _ root simple 1 (by simp)
  have neg := local_sign_test G nil _ _ root simple (-1) (by
    rw [map_neg,map_one,Nat.cast_ofNat,show (-1:R (a+1))-1 = -2 by ring]
    exact dvd_neg.mpr dvd_rfl)
  have ev := neg_sample_test (a := a+1) (by exact (t a).1.2.2.1) (c (a+1))
    (b (a+1)) (t.sample (a+1))
  have plus := ev 1 (t.sample_spec _)
  have minus := ev (-1) (t.sample_spec _)
  rw [map_one] at plus
  rw [map_neg,map_one] at minus
  rw [pos,neg,pos,neg,plus,minus,X_dvd_iff,X_dvd_iff]
  simp only [tangentSeed,map_sub,map_neg,map_one,map_add,map_mul,constantCoeff_X,
    mul_zero,zero_add,map_ofNat,Nat.cast_ofNat,constantCoeff_C]
  refine ⟨?_,?_,?_,?_⟩ <;> apply iff_of_eq <;> congr 1 <;> ring
end

section
open PowerSeries

def localEntries (p s r : ℕ) (z : Option ℕ) :=
  List.replicate (p^s - p^min s r) (some 0) ++
    shiftEntries (max s r-min s r) (towerList p (min s r) z)

variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ} {π : ∀ a, R (a+1) →+* R a}
  {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

theorem binary_terminal (t : TangentTower 2 d π c b) (s r : ℕ)
    (G : ∀ a, Polynomial (PowerSeries (R a)))
    (root : ∀ a, (G a).IsRoot (1+tangentSeed 2 (c a) (b a)))
    (simple : ∀ a, IsUnit (constantCoeff ((G (a+1)).derivative.eval 1)))
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) :
    ∃ z, t.fullList s r = localEntries 2 s r z ∧
      ∀ a : ℕ, signedZero 2 s r (G (a+1)) ↔ a+1 ≤ z.getD (a+1) := by
  have loc (a : ℕ) : IsLocalRing (R (a+1)) :=
    (tower_level (π := π) (fun i => (t i).1) Nat.prime_two hd field a).2
  have spec (x : ∀ a, R a) (comp : ∀ a, π a (x (a+1)) = x a) (a : ℕ) :
      a+1 ≤ (originDepth 2 x).getD (a+1) ↔ 2*x (a+1) = 0 := by
    have e (i : ℕ) : π i ((↑(2:ℕ):R (i+1))*x (i+1)) = (↑(2:ℕ):R i)*x i := by
      rw [map_mul,map_natCast,comp]
    exact (scalarDepth_spec (x := fun i => (↑(2:ℕ):R i)*x i) e
      (precision_zero_eq (t 0).1 _) (a+1)).symm
  have base := spec b (fun i => (t i).2.2.1)
  cases s <;> cases r
  · refine ⟨originDepth 2 b,by simp [TangentTower.fullList,TangentTower.mixedList,
      TangentTower.localDepth,localEntries],?_⟩
    intro a
    have _ := loc a
    exact origin_test t _ (root _) (simple a)
  · refine ⟨rightDepth b,by simp [TangentTower.fullList,localEntries,towerList_zero],?_⟩
    intro a
    have _ := loc a
    obtain ⟨pp,pn,_⟩ := binary_tests t _ (root _) (simple a)
    simp only [signedZero,ite_true,pp,pn,rightDepth,pairDepth,depthMax_spec,base,
      spec (fun i => 1+b i) (fun i => by rw [map_add,map_one,(t i).2.2.1])]
  · refine ⟨t.leftDepth,by simp [TangentTower.fullList,localEntries,towerList_zero],?_⟩
    intro a
    have _ := loc a
    obtain ⟨pp,_,np,_⟩ := binary_tests t _ (root _) (simple a)
    simp only [signedZero,ite_true,pp,np,TangentTower.leftDepth,pairDepth,depthMax_spec,base,
      spec (fun i => b i-t.sample i) (fun i => by rw [map_sub,(t i).2.2.1,t.sample_compat])]
  · refine ⟨signedMaximum b t.sample,by simp [TangentTower.fullList,TangentTower.mixedList,
      TangentTower.localDepth,localEntries],?_⟩
    intro a
    have _ := loc a
    obtain ⟨pp,pn,np,nn⟩ := binary_tests t _ (root _) (simple a)
    simp only [signedZero,ite_true,pp,pn,np,nn,signedMaximum_spec t]
end

section
open PowerSeries
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I]

/-- No implicit series in either the hypotheses or the conclusion. -/
theorem signed_matrix_profile (co : DigitCoordinates p d π e) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (outside : ∀ z : R 1, z = z^p →
      coeff 1 ((A 1).det.eval 1) + z * constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) :
    ∀ s r, ∃ z : Option ℕ,
      (∀ a : ℕ, signedZero p s r (A (a+1)).det ↔ a+1 ≤ z.getD (a+1)) ∧
      (∀ a, shiftBlockCount (p^s) (p^r) (A (a+1)) =
        p^(d*truncMass (a+1) (localEntries p s r z))) := by
  intro s r
  obtain ⟨c,b,t,root,count⟩ := normalized_matrix_profile co hp hd field A comp zero simple outside
  have cd := origin_compat (fun a => (A a).det.derivative) (π := π)
    (fun a => by rw [← Polynomial.derivative_map,comp])
  have unit := tower_unit_at_one (co.drop hp.pos) hp.pos field
    (fun a => constantCoeff ((A a).det.derivative.eval 1)) cd simple
  by_cases h : p = 2
  · subst p
    obtain ⟨z,list,test⟩ := binary_terminal t s r (fun i => (A i).det) root unit hd field
    exact ⟨z,test,fun a => by rw [← list]; exact count s r a⟩
  · refine ⟨originDepth p b,?_,?_⟩
    · intro a
      have _ := (tower_level (co.drop hp.pos) hp hd field a).2
      simpa [signedZero,h] using origin_test t _ (root (a+1)) (unit a)
    · intro a
      simpa [TangentTower.fullList,h,TangentTower.mixedList,TangentTower.localDepth,
        localEntries] using count s r a
end

end Ducci
