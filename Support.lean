module

public import Ducci

@[expose] public section

namespace Ducci

open Function Finset

/-! The regular cycle criterion for finite abelian groups, applied to the
subgroup of words returning at time d. The proof separates commuting tests
by the norm of a cyclic group of order invertible on the additive group. -/

namespace RegularCycle

variable {G : Type*} [AddCommGroup G] (f : G →+ G)

def it (k : ℕ) : G →+ G where
  toFun := f^[k]
  map_zero' := (show IsFixedPt f 0 from map_zero f).isPeriodicPt k
  map_add' x y := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply', ih, map_add]

theorem it_comm (k j : ℕ) (x : G) : it f k (it f j x) = it f j (it f k x) := by
  change f^[k] (f^[j] x) = f^[j] (f^[k] x)
  rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply]

def normMap (e q : ℕ) : G →+ G where
  toFun x := ∑ i ∈ range q, it f (e*i) x
  map_zero' := by simp
  map_add' x y := by simp only [map_add, sum_add_distrib]

theorem norm_comm (e q k : ℕ) (x : G) :
    normMap f e q (it f k x) = it f k (normMap f e q x) := by
  change (∑ i ∈ range q, it f (e*i) (it f k x)) = it f k (∑ i ∈ range q, it f (e*i) x)
  rw [map_sum]
  exact sum_congr rfl fun i _ => it_comm f _ _ x

theorem norm_fixed {e q : ℕ} {x : G} (hx : it f (e*q) x = x) :
    it f e (normMap f e q x) = normMap f e q x := by
  let b := fun i : ℕ => it f (e*i) x
  have shift (i : ℕ) : it f e (b i) = b (i+1) := by
    change f^[e] (f^[e*i] x) = f^[e*(i+1)] x
    rw [← iterate_add_apply, Nat.mul_succ, Nat.add_comm]
  have h0 : b 0 = x := rfl
  have hq : b q = x := hx
  change it f e (∑ i ∈ range q, b i) = ∑ i ∈ range q, b i
  rw [map_sum]
  simp only [shift]
  apply add_right_cancel (b := x)
  calc
    _ = ∑ i ∈ range (q+1), b i := by rw [sum_range_succ', h0]
    _ = _ := by rw [sum_range_succ, hq]

theorem norm_scalar {e : ℕ} (q : ℕ) {x : G} (hx : it f e x = x) :
    normMap f e q x = q • x := by
  have each (i : ℕ) : it f (e*i) x = x :=
    (show IsPeriodicPt f e x from hx).mul_const i
  change (∑ i ∈ range q, it f (e*i) x) = _
  simp only [each, sum_const, card_range]

def Stable (H : AddSubgroup G) := ∀ k : ℕ, ∀ x ∈ H, it f k x ∈ H

theorem norm_mem {H : AddSubgroup G} (hH : Stable f H) (e q : ℕ) {x : G} (hx : x ∈ H) :
    normMap f e q x ∈ H :=
  H.sum_mem (t := range q) (fun i _ => hH (e*i) x hx)

def fixed (e : ℕ) := (it f e - AddMonoidHom.id G).ker

theorem mem_fixed {e : ℕ} {x : G} : x ∈ fixed f e ↔ it f e x = x := by
  change it f e x - x = 0 ↔ _
  exact sub_eq_zero

theorem stable_fixed (e : ℕ) : Stable f (fixed f e) := by
  intro k x hx
  rw [mem_fixed] at hx ⊢
  rw [it_comm, hx]


/-- A point simultaneously detects nontriviality and all the requested
powers. The time z may be arbitrary. For each other test e the scalar q
with e*q = d is required to act injectively. -/
theorem detect {d z : ℕ} (s : Finset ℕ)
    (units : ∀ e ∈ s, ∃ q : ℕ, e*q = d ∧ Injective (fun x : G => q • x))
    (H : AddSubgroup G) (stable : Stable f H) (ret : ∀ x ∈ H, it f d x = x) :
    ∃ x ∈ H, (x = 0 → ∀ y ∈ H, y = 0) ∧
      ∀ k ∈ insert z s, it f k x = x → ∀ y ∈ H, it f k y = y := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty =>
    by_cases trivial : ∀ y ∈ H, y = 0
    · refine ⟨0, H.zero_mem, fun _ => trivial, fun k _ _ y hy => ?_⟩
      rw [trivial y hy, map_zero]
    by_cases all : ∀ y ∈ H, it f z y = y
    · push Not at trivial
      obtain ⟨x, hx, nz⟩ := trivial
      refine ⟨x, hx, fun eq => (nz eq).elim, fun k hk _ => ?_⟩
      have : k = z := by simpa using hk
      exact this.symm ▸ all
    push Not at all
    obtain ⟨x, hx, move⟩ := all
    refine ⟨x, hx, ?_, ?_⟩
    · intro eq
      exact (move (by rw [eq, map_zero])).elim
    · intro k hk eq
      have : k = z := by simpa using hk
      subst k
      exact (move eq).elim
  | @insert e s _ ih =>
    obtain ⟨q, hq, inj⟩ := units e (mem_insert_self _ _)
    have rest := fun k (hk : k ∈ s) => units k (mem_insert_of_mem hk)
    let S := normMap f e q
    let P := H ⊓ fixed f e
    let Q := H ⊓ S.ker
    have pstable : Stable f P := fun k y hy =>
      ⟨stable k y hy.1, stable_fixed f e k y hy.2⟩
    have qstable : Stable f Q := by
      intro k y hy
      refine ⟨stable k y hy.1, ?_⟩
      change normMap f e q (it f k y) = 0
      rw [norm_comm, show normMap f e q y = 0 from hy.2, map_zero]
    have zero {y : G} (hp : y ∈ P) (hQ : y ∈ Q) : y = 0 := by
      apply inj
      change q • y = q • (0 : G)
      rw [smul_zero, ← norm_scalar f q ((mem_fixed f).mp hp.2)]
      exact hQ.2
    have split (y : G) (hy : y ∈ H) : S y ∈ P ∧ q • y - S y ∈ Q := by
      have hy' := norm_mem f stable e q hy
      have fix : it f e (S y) = S y := norm_fixed f (by rw [hq, ret y hy])
      refine ⟨⟨hy', (mem_fixed f).mpr fix⟩, H.sub_mem (H.nsmul_mem hy q) hy', ?_⟩
      change S (q • y - S y) = 0
      rw [map_sub, map_nsmul, show S (S y) = q • S y from norm_scalar f q fix, sub_self]
    obtain ⟨u, hu, un, ut⟩ := ih rest P pstable (fun y hy => ret y hy.1)
    obtain ⟨v, hv, vn, vt⟩ := ih rest Q qstable (fun y hy => ret y hy.1)
    have separate {a b : G} (ha : a ∈ P) (hb : b ∈ Q) (h : a+b = 0) :
        a = 0 ∧ b = 0 := by
      have hn := eq_neg_of_add_eq_zero_left h
      have h0 := zero ha (hn.symm ▸ Q.neg_mem hb)
      exact ⟨h0, by simpa [h0] using h⟩
    refine ⟨u+v, H.add_mem hu.1 hv.1, ?_, ?_⟩
    · intro eq y hy
      obtain ⟨eu, ev⟩ := separate hu hv eq
      obtain ⟨a, b⟩ := split y hy
      have h := vn ev _ b
      rw [un eu _ a, sub_zero] at h
      exact inj (h.trans (smul_zero q).symm)
    · intro k hk eq y hy
      obtain ⟨a, b⟩ := split y hy
      have sub : (it f k u - u) + (it f k v - v) = 0 := by
        rw [sub_add_sub_comm, ← map_add, eq, sub_self]
      obtain ⟨h1, h2⟩ := separate (P.sub_mem (pstable k u hu) hu)
        (Q.sub_mem (qstable k v hv) hv) sub
      have up := sub_eq_zero.mp h1
      have vp := sub_eq_zero.mp h2
      have parts : it f k (S y) = S y ∧ it f k (q • y - S y) = q • y - S y := by
        by_cases hke : k = e
        · subst k
          have h0 := zero (y := v) ⟨hv.1, (mem_fixed f).mpr vp⟩ hv
          exact ⟨(mem_fixed f).mp a.2, by rw [vn h0 _ b, map_zero]⟩
        have hk' : k ∈ insert z s := by
          simp only [mem_insert] at hk ⊢
          exact hk.imp_right fun h => h.resolve_left hke
        exact ⟨ut k hk' up _ a, vt k hk' vp _ b⟩
      have h := parts.2
      rw [map_sub, map_nsmul, parts.1] at h
      exact inj (sub_left_inj.mp h)

end RegularCycle

variable {m n p a d : ℕ}

def HasDetector (m n d : ℕ) := ∃ x : Word m n, IsPeriodicPt step d x ∧
    ∀ q ∈ d.primeFactors, IsPeriodicPt step (d / q) x →
      ∀ y : Word m n, IsPeriodicPt step d y → IsPeriodicPt step (d / q) y

open RegularCycle in
theorem prime_detector (hp : p.Prime) (a n d : ℕ) : HasDetector (p^a) n d := by
  let f : Word (p^a) n →+ Word (p^a) n :=
    { toFun := step
      map_zero' := (fixed_iff_zero _).mpr rfl
      map_add' := fun x y => iter_add 1 x y }
  let s := (d.primeFactors.erase p).image (fun q => d / q)
  have units (e : ℕ) (he : e ∈ s) :
      ∃ q : ℕ, e*q = d ∧ Injective (fun x : Word (p^a) n => q • x) := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp he
    obtain ⟨ne, mem⟩ := mem_erase.mp hq
    have co := ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors mem) hp).mpr ne).pow_right a
    have unit := (ZMod.isUnit_iff_coprime q (p^a)).mpr co
    refine ⟨q, Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors mem), ?_⟩
    intro x y eq
    funext i
    apply unit.mul_right_inj.mp
    simpa only [Pi.smul_apply, nsmul_eq_mul] using congrFun eq i
  obtain ⟨x, hx, _, test⟩ := detect f (z := d/p) s units (fixed f d) (stable_fixed f d)
    (fun _ hy => (mem_fixed f).mp hy)
  refine ⟨x, (mem_fixed f).mp hx, ?_⟩
  intro q hq eq y hy
  have mem : d/q ∈ insert (d/p) s := by
    by_cases he : q = p
    · subst q
      exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨he, hq⟩))
  exact test _ mem eq y ((mem_fixed f).mpr hy)

theorem crt_detector {u v : ℕ} (co : Nat.Coprime u v) (h1 : HasDetector u n d)
    (h2 : HasDetector v n d) : HasDetector (u*v) n d := by
  have test (x : Word (u*v) n) (e : ℕ) : IsPeriodicPt step e x ↔
      IsPeriodicPt step e (wordCRT co n x).1 ∧ IsPeriodicPt step e (wordCRT co n x).2 := by
    change step^[e] x = x ↔ _
    rw [← (wordCRT co n).injective.eq_iff, wordCRT_iter]
    exact (Prod.mk.injEq _ _ _ _).to_iff
  obtain ⟨x, hx, tx⟩ := h1
  obtain ⟨y, hy, ty⟩ := h2
  obtain ⟨z, hz⟩ := (wordCRT co n).surjective (x, y)
  refine ⟨z, (test _ _).mpr (by rw [hz]; exact ⟨hx, hy⟩), ?_⟩
  intro q hq eq w hw
  rw [test, hz] at eq
  rw [test] at hw ⊢
  exact ⟨tx q hq eq.1 _ hw.1, ty q hq eq.2 _ hw.2⟩

theorem word_detector (m n d : ℕ) [NeZero m] : HasDetector m n d := by
  suffices parts : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      HasDetector (∏ p ∈ s, p^m.factorization p) n d by
    exact (Nat.prod_primeFactors_pow_factorization (NeZero.ne m)).symm ▸
      parts m.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty]
    exact ⟨0, Subsingleton.elim (α := Word 1 n) _ _,
      fun _ _ _ _ _ => Subsingleton.elim (α := Word 1 n) _ _⟩
  | @insert p s fresh ih =>
    intro primes
    have hp := primes p (mem_insert_self _ _)
    have prime (q) (hq : q ∈ s) := primes q (mem_insert_of_mem hq)
    have cp : Nat.Coprime p (∏ q ∈ s, q^m.factorization q) := by
      apply prod_induction _ (Nat.Coprime p) (fun _ _ he hf => he.mul_right hf)
        (Nat.coprime_one_right _)
      intro q hq
      exact ((Nat.coprime_primes hp (prime q hq)).mpr (by
        intro e; exact fresh (e.symm ▸ hq))).pow_right _
    rw [prod_insert fresh]
    exact crt_detector (cp.pow_left _) (prime_detector hp _ _ _) (ih prime)

theorem proper_divisor_test {k : ℕ} (hk : k ∣ d) (ne : k ≠ d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ k ∣ d/q := by
  obtain ⟨b, rfl⟩ := hk
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (n := b) (by
    intro h
    exact ne (by rw [h, mul_one]))
  refine ⟨q, hq, dvd_mul_of_dvd_right hd k, Nat.dvd_div_of_mul_dvd ?_⟩
  rw [Nat.mul_comm q]
  exact Nat.mul_dvd_mul_left _ hd

theorem fixed_growth_iff [NeZero m] [NeZero n] {e : ℕ} (he : e ∣ d) :
    fixedCount m n e < fixedCount m n d ↔
      ∃ x : Word m n, IsPeriodicPt step d x ∧ ¬ IsPeriodicPt step e x := by
  have incl {x : Word m n} (hx : IsPeriodicPt step e x) :
      IsPeriodicPt step d x :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans hx.minimalPeriod_dvd he)
  rw [← tsub_pos_iff_lt]
  unfold fixedCount
  rw [← diff_card _ _ incl, Nat.card_pos_iff]
  exact ⟨fun h => ⟨h.1.some, h.1.some.property⟩, fun ⟨x, hx⟩ => ⟨⟨⟨x, hx⟩⟩, inferInstance⟩⟩


/-- The prime test of Corollary 8.3 on labelled Ducci words. -/
theorem period_prime_test [NeZero m] [NeZero n] (hd : 0 < d) :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by
  constructor
  · rintro ⟨x, hx⟩ q hq dvd
    refine (fixed_growth_iff (Nat.div_dvd_of_dvd dvd)).mpr ⟨x, hx.returns, ?_⟩
    intro small
    have h := small.minimalPeriod_dvd
    rw [hx.2] at h
    exact (Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hd dvd) hq.pos)
      (Nat.div_lt_self hd hq.one_lt)) h
  · intro test
    obtain ⟨x, hx, detect⟩ := word_detector m n d
    refine ⟨x, hd, ?_⟩
    by_contra ne
    obtain ⟨q, hq, dvd, small⟩ := proper_divisor_test hx.minimalPeriod_dvd ne
    obtain ⟨y, hy, ny⟩ := (fixed_growth_iff (Nat.div_dvd_of_dvd dvd)).mp (test q hq dvd)
    exact ny (detect q (Nat.mem_primeFactors.mpr ⟨hq, dvd, hd.ne'⟩)
      (isPeriodicPt_iff_minimalPeriod_dvd.mpr small) y hy)

theorem exact_support [NeZero m] [NeZero n] (d : ℕ) :
    0 < exactCount m n d ↔ 0 < d ∧
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by
  unfold exactCount
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨x, hx⟩⟩, _⟩
    exact ⟨hx.1, (period_prime_test hx.1).mp ⟨x, hx⟩⟩
  · rintro ⟨hd, test⟩
    obtain ⟨x, hx⟩ := (period_prime_test hd).mpr test
    exact ⟨⟨⟨x, hx⟩⟩, inferInstance⟩


/-- The first stationary index for a prime power in Proposition 7.1. -/
noncomputable def primeHeight (p a n : ℕ) : ℕ :=
  if Even n then
    let s := n.factorization p
    if s = 0 then 1 else (1+a*(p-1))*p^(s-1)
  else if p = 2 then a else 0

noncomputable def fullHeight (m n : ℕ) : ℕ :=
  m.primeFactors.sup fun p => primeHeight p (m.factorization p) n

theorem kernel_prime_growth [NeZero n] (hp : p.Prime) (ha : 0 < a) (h : ℕ) :
    kernelCount (p^a) n h < kernelCount (p^a) n (h+1) ↔ h < primeHeight p a n := by
  unfold primeHeight
  by_cases ev : Even n
  · rw [ite_eq_left ev]
    exact kernel_even_growth ev hp
      ((Nat.ordProj_mul_ordCompl_eq_self n p).symm.trans (Nat.mul_comm _ _))
      (Nat.not_dvd_ordCompl hp (NeZero.ne n)) ha
  rw [ite_eq_right ev]
  exact kernel_odd_growth (Nat.not_even_iff_odd.mp ev) hp _ _

theorem kernel_positive (m n h : ℕ) [NeZero m] [NeZero n] : 0 < kernelCount m n h :=
  Nat.card_pos_iff.mpr ⟨⟨⟨0, (show IsFixedPt step (0 : Word m n) from
    (fixed_iff_zero _).mpr rfl).isPeriodicPt h⟩⟩, inferInstance⟩

theorem kernel_mono (m n h : ℕ) [NeZero m] [NeZero n] :
    kernelCount m n h ≤ kernelCount m n (h+1) := by
  let f : {x : Word m n // step^[h] x = 0} → {x : Word m n // step^[h+1] x = 0} :=
    fun x => ⟨x.1, zero_later x.2 (Nat.le_succ h)⟩
  exact Nat.card_le_card_of_injective f (fun _ _ eq => Subtype.ext (congrArg (fun z : {x : Word m n // step^[h+1] x = 0} => z.val) eq))

theorem strict_product_iff {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (pos : ∀ i ∈ s, 0 < f i) (le : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) < (∏ i ∈ s, g i) ↔ ∃ i ∈ s, f i < g i := by
  classical
  constructor
  · intro lt
    by_contra h
    push Not at h
    exact (not_le.mpr lt) (prod_le_prod h)
  · rintro ⟨i, hi, lt⟩
    rw [← prod_erase_mul _ f hi, ← prod_erase_mul _ g hi]
    have p : 0 < ∏ j ∈ s.erase i, f j :=
      Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun j hj => (pos j (mem_of_mem_erase hj)).ne')
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt p)
      (Nat.mul_le_mul_right _ (prod_le_prod fun j hj => le j (mem_of_mem_erase hj)))

theorem kernel_growth [NeZero m] [NeZero n] (h : ℕ) :
    kernelCount m n h < kernelCount m n (h+1) ↔ h < fullHeight m n := by
  have nz (p : ℕ) (hp : p ∈ m.primeFactors) : NeZero (p^m.factorization p) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  rw [kernel_prime_factors, kernel_prime_factors, strict_product_iff, fullHeight, Finset.lt_sup_iff]
  · refine exists_congr fun p => and_congr_right fun hp => ?_
    exact kernel_prime_growth (Nat.prime_of_mem_primeFactors hp)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)) h
  · intro p hp
    have := nz p hp
    exact kernel_positive _ _ _
  · intro p hp
    have := nz p hp
    exact kernel_mono _ _ _

theorem height_support [NeZero m] [NeZero n] (h : ℕ) :
    0 < kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1)) ↔
      h ≤ fullHeight m n := by
  cases h with
  | zero =>
    rw [ite_eq_left rfl, Nat.sub_zero, kernel_start]
    exact iff_of_true (by decide) (Nat.zero_le _)
  | succ h =>
    rw [ite_eq_right (Nat.succ_ne_zero h), Nat.succ_sub_one, tsub_pos_iff_lt,
      kernel_growth, Nat.succ_le_iff]

/-- The numerical description of every nonempty cell, including m = 1.
No local decomposition or Smith-form hypothesis is required. -/
theorem joint_prime_support (m n h d : ℕ) [NeZero m] [NeZero n] :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧ 0 < d ∧
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d := by
  rw [count_diff_all, ← exact_support, ← height_support]
  simp only [Nat.pos_iff_ne_zero, mul_ne_zero_iff]


/-! The arithmetic passage from the individual Smith rows in Section 5
to the orbit description of Corollary 8.3. The local input below is a
formula for fixed counts, never a hypothesis about occurrence of periods. -/

/-- Parameters for one orbit of retained residue roots over one prime.
The base is the order of 1+λ. Infinite depth is encoded by none. -/
structure SupportOrbit where
  p : ℕ
  prime : p.Prime
  a : ℕ
  precision : 0 < a
  s : ℕ
  size : ℕ
  nonempty : 0 < size
  base : ℕ
  primeTo : Nat.Coprime base p
  depth : Option ℕ
  positive : ∀ v, depth = some v → 0 < v
  binaryDepth : p = 2 → depth = some 1
  cubic : Bool
  cubicPrime : cubic = true → p = 2
  rational : Bool
  rationalOdd : rational = true → p ≠ 2

namespace SupportOrbit

variable (o : SupportOrbit)

/-- Number of short layers beyond the prime-to-p period. -/
def cutoff : ℕ :=
  if o.s = 0 then
    if o.p = 2 then if o.cubic then min 1 (o.a-1) else o.a-1
    else o.a - o.depth.getD o.a
  else o.s+o.a-1

def allowed (k : ℕ) : Prop :=
  k = 1 ∨ ∃ j ≤ o.cutoff, k = o.base * o.p^j

def delta : ℕ := if o.rational then 1 else 0

/-- The terminal row. At two, cubic roots give infinity at positive r.
At three, the rational root replaces the terminal and the first upper
entry by two infinities whenever both indices are positive. -/
def terminal (r : ℕ) : ℕ :=
  if (o.cubic = true ∧ 0 < r) ∨
      (o.p = 3 ∧ o.rational = true ∧ 0 < o.s ∧ 0 < r) then o.a
  else min o.a (o.s + r + o.depth.getD o.a)

def lower (r i : ℕ) : ℕ := min o.a (o.s+r-(2*i+1))

def upper (r i : ℕ) : ℕ :=
  if o.p = 3 ∧ o.rational = true ∧ i = 0 then o.a
  else min o.a (o.s+r-2*i)

/-- Row with index j = i+1, truncated at precision a. -/
def row (r i : ℕ) : ℕ :=
  o.p^i * ((o.p-1-o.delta) * o.lower r i + o.delta * o.upper r i)

def mass (r : ℕ) : ℕ :=
  o.terminal r + ∑ i ∈ range (min o.s r), o.row r i

noncomputable def weight (t : ℕ) : ℕ :=
  if o.base ∣ t then o.p ^ (o.size * o.mass (t.factorization o.p)) else 1

theorem depth_pos : 0 < o.depth.getD o.a := by
  cases h : o.depth with
  | none => exact o.precision
  | some v => exact o.positive v h

theorem coeff_pos : 0 < o.p-1-o.delta := by
  have hp := o.prime.two_le
  unfold delta
  split
  · next h => have := o.rationalOdd h; omega
  · omega

theorem terminal_mono : Monotone o.terminal := by
  intro r t h
  unfold terminal
  split
  · next ht =>
      rw [ite_eq_left (ht.imp (fun h1 => ⟨h1.1, lt_of_lt_of_le h1.2 h⟩)
        (fun h1 => ⟨h1.1, h1.2.1, h1.2.2.1, lt_of_lt_of_le h1.2.2.2 h⟩))]
  · split <;> omega

theorem terminal_pos (r : ℕ) : 0 < o.terminal r := by
  have := o.precision
  have := o.depth_pos
  unfold terminal
  split <;> omega

theorem mass_pos (r : ℕ) : 0 < o.mass r :=
  Nat.add_pos_left (o.terminal_pos r) _

theorem row_mono {r t : ℕ} (h : r ≤ t) (i : ℕ) : o.row r i ≤ o.row t i := by
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add <;> apply Nat.mul_le_mul_left
  · unfold lower
    omega
  · unfold upper
    split <;> omega

theorem mass_mono : Monotone o.mass := by
  intro r t h
  apply Nat.add_le_add (o.terminal_mono h)
  exact le_trans (sum_le_sum (fun i _ => o.row_mono h i))
    (sum_le_sum_of_subset (range_mono (min_le_min_left _ h)))

theorem first_growth {r : ℕ} (h : r < o.s) : o.mass r < o.mass (r+1) := by
  have pos : 0 < o.lower (r+1) r := by
    have := o.precision
    unfold lower
    omega
  have pos' : 0 < o.row (r+1) r :=
    Nat.mul_pos (pow_pos o.prime.pos _) (Nat.add_pos_left (Nat.mul_pos o.coeff_pos pos) _)
  apply Nat.add_lt_add_of_le_of_lt (o.terminal_mono (Nat.le_succ r))
  rw [min_eq_right h.le, min_eq_right h, sum_range_succ]
  exact lt_of_le_of_lt (sum_le_sum fun i _ => o.row_mono (Nat.le_succ r) i)
    (Nat.lt_add_of_pos_right pos')

theorem regular_growth {r : ℕ} (hs : 0 < o.s) (h : o.s ≤ r)
    (small : r < o.s+o.a-1) : o.mass r < o.mass (r+1) := by
  apply Nat.add_lt_add_of_le_of_lt (o.terminal_mono (Nat.le_succ r))
  rw [min_eq_left h, min_eq_left (le_trans h (Nat.le_succ r))]
  refine sum_lt_sum (fun i _ => o.row_mono (Nat.le_succ r) i)
    ⟨o.s-1, mem_range.mpr (by omega), ?_⟩
  apply Nat.mul_lt_mul_of_pos_left _ (pow_pos o.prime.pos _)
  apply Nat.add_lt_add_of_lt_of_le
  · apply Nat.mul_lt_mul_of_pos_left _ o.coeff_pos
    unfold lower
    omega
  · apply Nat.mul_le_mul_left
    unfold upper
    split <;> omega

theorem saturated {r : ℕ} (hs : 0 < o.s) (large : o.s+o.a-1 ≤ r) :
    o.mass r = o.mass (r+1) := by
  have := o.precision
  unfold mass
  rw [min_eq_left (by omega : o.s ≤ r), min_eq_left (by omega : o.s ≤ r+1)]
  congr 1
  · unfold terminal
    split_ifs <;> omega
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have lo : o.lower r i = o.lower (r+1) i := by unfold lower; omega
    have up : o.upper r i = o.upper (r+1) i := by unfold upper; split <;> omega
    rw [row, row, lo, up]

theorem boundary_growth (hs : o.s = 0) (r : ℕ) :
    o.mass r < o.mass (r+1) ↔ r < o.cutoff := by
  have := o.precision
  by_cases hp : o.p = 2
  · cases hc : o.cubic <;> simp [mass, hs, terminal, cutoff, hp, o.binaryDepth hp, hc]
    all_goals first | omega | split_ifs <;> omega
  · have nc : o.cubic ≠ true := fun h => hp (o.cubicPrime h)
    simp [mass, hs, terminal, cutoff, hp, nc]
    omega

/-- Exact last index of strict growth for all the local rows. -/
theorem growth (r : ℕ) : o.mass r < o.mass (r+1) ↔ r < o.cutoff := by
  by_cases hs : o.s = 0
  · exact o.boundary_growth hs r
  have := o.precision
  rw [cutoff, ite_eq_right hs]
  by_cases hr : r < o.s+o.a-1
  · exact iff_of_true (if h : r < o.s then o.first_growth h
      else o.regular_growth (by omega) (le_of_not_gt h) hr) hr
  rw [o.saturated (by omega) (le_of_not_gt hr), lt_self_iff_false]
  exact iff_of_false id hr


theorem mass_eq_cap (r : ℕ) : o.mass r = o.mass (min o.cutoff r) := by
  induction r with
  | zero => rw [Nat.min_zero]
  | succ r ih =>
    by_cases small : r < o.cutoff
    · rw [min_eq_right small]
    have h := o.mass_mono (Nat.le_succ r)
    have := mt (o.growth r).mp small
    rw [← le_antisymm h (le_of_not_gt this), ih, min_eq_left (le_of_not_gt small),
      min_eq_left (by omega : o.cutoff ≤ r+1)]

theorem mass_le_iff (r t : ℕ) : o.mass r ≤ o.mass t ↔ min o.cutoff r ≤ t := by
  constructor
  · intro le
    by_contra! gt
    have lt := (o.growth t).mpr (lt_min_iff.mp gt).1
    exact (not_lt.mpr le) (lt_of_lt_of_le lt (o.mass_mono (lt_min_iff.mp gt).2))
  · intro le
    rw [o.mass_eq_cap r]
    exact o.mass_mono le

/-- Greatest available period dividing d. -/
noncomputable def level (d : ℕ) : ℕ :=
  if o.base ∣ d then o.base * o.p ^ min o.cutoff (d.factorization o.p) else 1

theorem level_allowed (d : ℕ) : o.allowed (o.level d) := by
  unfold level
  split
  · exact Or.inr ⟨_, min_le_left _ _, rfl⟩
  · exact Or.inl rfl

theorem level_dvd (hd : 0 < d) : o.level d ∣ d := by
  unfold level
  split
  · next h =>
      exact (o.primeTo.pow_right _).mul_dvd_of_dvd_of_dvd h
        ((o.prime.pow_dvd_iff_le_factorization hd.ne').mpr (min_le_right _ _))
  · exact one_dvd _

theorem greatest (hd : 0 < d) {k : ℕ} (hk : o.allowed k) (dv : k ∣ d) : k ∣ o.level d := by
  rcases hk with rfl | ⟨j, hj, rfl⟩
  · exact one_dvd _
  have hb : o.base ∣ d := dvd_trans (dvd_mul_right _ _) dv
  have hp : o.p^j ∣ d := dvd_trans (dvd_mul_left _ _) dv
  rw [level, ite_eq_left hb]
  exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (le_min hj
    ((o.prime.pow_dvd_iff_le_factorization hd.ne').mp hp)))

theorem weight_pos (d : ℕ) : 0 < o.weight d := by
  unfold weight
  split
  · exact pow_pos o.prime.pos _
  · decide

theorem weight_le_iff {t : ℕ} (ht : 0 < t) : o.weight d ≤ o.weight t ↔ o.level d ∣ t := by
  unfold weight level
  by_cases hd : o.base ∣ d
  · rw [ite_eq_left hd, ite_eq_left hd]
    by_cases hb : o.base ∣ t
    · rw [ite_eq_left hb, Nat.pow_le_pow_iff_right o.prime.one_lt,
        Nat.mul_le_mul_left_iff o.nonempty, mass_le_iff, ← o.prime.pow_dvd_iff_le_factorization ht.ne']
      exact ⟨(o.primeTo.pow_right _).mul_dvd_of_dvd_of_dvd hb,
        fun dv => dvd_trans (dvd_mul_left _ _) dv⟩
    · rw [ite_eq_right hb]
      have big := Nat.one_lt_pow (Nat.mul_pos o.nonempty (o.mass_pos (d.factorization o.p))).ne'
        o.prime.one_lt
      exact iff_of_false (not_le.mpr big) (fun dv => hb (dvd_trans (dvd_mul_right _ _) dv))
  rw [ite_eq_right hd, ite_eq_right hd]
  exact iff_of_true (o.weight_pos t) (one_dvd _)

end SupportOrbit

/-- A local formula on divisors of d suffices. This formulation accepts an
arbitrary finite enumeration of all retained orbits at all primes. -/
def OrbitCounts {ι : Type*} (s : Finset ι) (O : ι → SupportOrbit) (m n d : ℕ) : Prop :=
  ∀ t : ℕ, t ∣ d → fixedCount m n t = ∏ i ∈ s, (O i).weight t

theorem orbit_fixed_le {ι : Type*} {s : Finset ι} {O : ι → SupportOrbit}
    (counts : OrbitCounts s O m n d) (hd : 0 < d) {t : ℕ} (dv : t ∣ d) :
    fixedCount m n d ≤ fixedCount m n t ↔ s.lcm (fun i => (O i).level d) ∣ t := by
  have ht := Nat.pos_of_dvd_of_pos dv hd
  rw [counts d dvd_rfl, counts t dv]
  constructor
  · intro le
    apply Finset.lcm_dvd
    intro i hi
    apply ((O i).weight_le_iff ht).mp
    by_contra! lt
    have mono (j : ι) (_ : j ∈ s) : (O j).weight t ≤ (O j).weight d :=
      ((O j).weight_le_iff hd).mpr (dvd_trans ((O j).level_dvd ht) dv)
    have ne := (strict_product_iff (fun i _ => (O i).weight_pos t) mono).mpr ⟨i, hi, lt⟩
    exact (not_lt.mpr le) ne
  · intro h
    exact prod_le_prod (fun i hi => ((O i).weight_le_iff ht).mpr
      (dvd_trans (dvd_lcm (f := fun i => (O i).level d) hi) h))


/-- The orbit part of Corollary 8.3 from the per-orbit fixed-count
formula. Includes the empty product, hence the empty least common multiple. -/
theorem period_orbit_support {ι : Type*} {s : Finset ι} {O : ι → SupportOrbit}
    [NeZero m] [NeZero n] (hd : 0 < d) (counts : OrbitCounts s O m n d) :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∃ f : ι → ℕ, (∀ i ∈ s, (O i).allowed (f i)) ∧ s.lcm f = d := by
  rw [period_prime_test hd]
  let L := fun i => (O i).level d
  constructor
  · intro test
    refine ⟨L, fun i _ => (O i).level_allowed d, ?_⟩
    have dv : s.lcm L ∣ d := Finset.lcm_dvd fun i _ => (O i).level_dvd hd
    by_contra ne
    obtain ⟨q, hq, qd, small⟩ := proper_divisor_test dv ne
    exact (not_le.mpr (test q hq qd))
      ((orbit_fixed_le counts hd (Nat.div_dvd_of_dvd qd)).mpr small)
  · rintro ⟨f, ok, eq⟩ q hq qd
    by_contra! le
    have dv := (orbit_fixed_le counts hd (Nat.div_dvd_of_dvd qd)).mp le
    have div : s.lcm f ∣ s.lcm L := by
      apply Finset.lcm_dvd
      intro i hi
      have fd : f i ∣ d := eq ▸ Finset.dvd_lcm hi
      exact dvd_trans ((O i).greatest hd (ok i hi) fd) (Finset.dvd_lcm (f := L) hi)
    rw [eq] at div
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hd qd) hq.pos)
      (Nat.div_lt_self hd hq.one_lt) (dvd_trans div dv)

theorem joint_orbit_support {ι : Type*} {s : Finset ι} {O : ι → SupportOrbit}
    [NeZero m] [NeZero n] (h : ℕ) (hd : 0 < d) (counts : OrbitCounts s O m n d) :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧
      ∃ f : ι → ℕ, (∀ i ∈ s, (O i).allowed (f i)) ∧ s.lcm f = d := by
  rw [joint_prime_support, ← period_orbit_support hd counts, period_prime_test hd,
    and_iff_right hd]

end Ducci
