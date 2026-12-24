module

public import Ducci

@[expose] public section

namespace Ducci

open Function Finset

/-! Divisor inversion in the integers. The divisor sums characterize the
arithmetic Möbius function uniquely when extended by zero at zero. -/

private theorem erased_lt {d e : ℕ} (he : e ∈ d.divisors.erase d) : e < d := by
  obtain ⟨hne, h⟩ := mem_erase.mp he
  obtain ⟨hdiv, hd⟩ := Nat.mem_divisors.mp h
  exact lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdiv) hne

noncomputable def divisorMoebius (d : ℕ) : ℤ :=
  if d = 0 then 0 else
    (if d = 1 then 1 else 0) - ∑ e : ↥(d.divisors.erase d), divisorMoebius e.val
termination_by d
decreasing_by exact erased_lt e.property

theorem divisorMoebius_zero : divisorMoebius 0 = 0 := by
  rw [divisorMoebius, ite_eq_left rfl]

theorem divisorMoebius_sum (d : ℕ) (hd : 0 < d) :
    ∑ e ∈ d.divisors, divisorMoebius e = if d = 1 then 1 else 0 := by
  have h := Nat.mem_divisors.mpr ⟨dvd_refl d, hd.ne'⟩
  rw [← add_sum_erase _ divisorMoebius h, divisorMoebius, ite_eq_right hd.ne',
    sum_subtype (d.divisors.erase d) (fun _ => Iff.rfl) divisorMoebius, sub_add_cancel]

theorem divisorMoebius_one : divisorMoebius 1 = 1 := by
  simpa using divisorMoebius_sum 1 (Nat.succ_pos _)

theorem divisorMoebius_unique (μ : ℕ → ℤ) (hz : μ 0 = 0)
    (hs : ∀ d : ℕ, 0 < d → ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0) :
    μ = divisorMoebius := by
  funext d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases zero : d = 0
    · rw [zero, hz, divisorMoebius_zero]
    have mem := Nat.mem_divisors.mpr ⟨dvd_refl d, zero⟩
    have hd := Nat.pos_of_ne_zero zero
    have heq := (hs d hd).trans (divisorMoebius_sum d hd).symm
    rw [← add_sum_erase _ μ mem, ← add_sum_erase _ divisorMoebius mem,
      sum_congr (s₁ := d.divisors.erase d) rfl (fun e he => ih e (erased_lt he))] at heq
    exact add_right_cancel heq

/-- The complementary divisors of the interval from `f` to `d` range over
all divisors of `d / f`. -/
private theorem complementary_sum {d f : ℕ} (hf : f ∈ d.divisors) :
    (∑ e ∈ d.divisors with f ∣ e, divisorMoebius (d/e)) = if f = d then 1 else 0 := by
  have fp := Nat.pos_of_mem_divisors hf
  obtain ⟨fd, hd⟩ := Nat.mem_divisors.mp hf
  have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) fd) fp
  have one : d / f = 1 ↔ f = d := by
    constructor
    · intro h
      simpa only [h, one_mul] using Nat.div_mul_cancel fd
    · rintro rfl
      exact Nat.div_self fp
  simp only [← one]
  rw [← divisorMoebius_sum _ pos]
  refine sum_bij' (fun e _ => d / e) (fun u _ => d / u) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    obtain ⟨a, b⟩ := mem_filter.mp he
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div_left (Nat.mem_divisors.mp a).1 b, pos.ne'⟩
  · intro u hu
    have a := (Nat.mem_divisors.mp hu).1
    have b := a.trans (Nat.div_dvd_of_dvd fd)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd b, hd⟩, ?_⟩
    have h := Nat.div_dvd_div_left (Nat.div_dvd_of_dvd fd) a
    rwa [Nat.div_div_self fd hd] at h
  · intro e he
    exact Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp he).1).1 hd
  · intro u hu
    exact Nat.div_div_self ((Nat.mem_divisors.mp hu).1.trans (Nat.div_dvd_of_dvd fd)) hd

/-- Möbius inversion for the actual return counts, with no hypothesis on the factorization. -/
theorem exact_from_moebius (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (exactCount m n d : ℤ) =
      ∑ e ∈ d.divisors, divisorMoebius (d/e) * (fixedCount m n e : ℤ) := by
  have expand (e : ℕ) (he : e ∈ d.divisors) :
      (fixedCount m n e : ℤ) =
      ∑ f ∈ d.divisors, if f ∣ e then (exactCount m n f : ℤ) else 0 := by
    have pos := Nat.pos_of_mem_divisors he
    have filter_eq : {f ∈ d.divisors | f ∣ e} = e.divisors := by
      ext f
      rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨fun a => ⟨a.2, pos.ne'⟩, fun a =>
        ⟨⟨a.1.trans (Nat.mem_divisors.mp he).1, hd.ne'⟩, a.1⟩⟩
    rw [fixed_divisor_sum m n e pos, Nat.cast_sum, ← sum_filter, filter_eq]
  symm
  calc
    _ = ∑ e ∈ d.divisors, ∑ f ∈ d.divisors,
        (if f ∣ e then divisorMoebius (d/e) else 0) * (exactCount m n f : ℤ) := by
          refine sum_congr rfl fun e he => ?_
          rw [expand e he, mul_sum]
          exact sum_congr rfl fun f _ => by by_cases h : f ∣ e <;> simp [h]
    _ = ∑ f ∈ d.divisors, if f = d then (exactCount m n f : ℤ) else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun f hf => ?_
          rw [← sum_mul, ← sum_filter, complementary_sum hf]
          split <;> simp
    _ = _ := by simp [Nat.mem_divisors.mpr ⟨dvd_refl d, hd.ne'⟩]

/-! The row sum is the eventual kernel size. -/

/-- The factor at time zero uses the convention `K(-1) = 0`. -/
noncomputable def entryCount (m n h : ℕ) : ℕ :=
  kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1))

/-- Maximum of the local stabilization times, with empty maximum zero. -/
noncomputable def saturationTime (m n : ℕ) : ℕ :=
  m.primeFactors.sup fun p =>
    let a := m.factorization p
    let s := n.factorization p
    if Even n then (if s = 0 then 1 else (1+a*(p-1))*p^(s-1))
    else if p = 2 then a else 0

/-- The prime product `B_*` of Proposition 8.1. -/
noncomputable def tailMass (m n : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors with Even n ∨ p = 2, p ^ (m.factorization p * p ^ n.factorization p)

theorem tailMass_pos (m n : ℕ) : 0 < tailMass m n :=
  Finset.prod_induction _ (fun a => 0 < a) (fun _ _ => Nat.mul_pos) (Nat.succ_pos _)
    fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem entry_partial_sum (m n h : ℕ) [NeZero m] [NeZero n] :
    ∑ i ∈ range (h+1), entryCount m n i = kernelCount m n h := by
  induction h with
  | zero => simp [entryCount]
  | succ h ih =>
    have mono : kernelCount m n h ≤ kernelCount m n (h+1) := by
      let f : {x : Word m n // step^[h] x = 0} → {x : Word m n // step^[h+1] x = 0} :=
        fun x => ⟨x.val, zero_later x.property (Nat.le_succ h)⟩
      exact Nat.card_le_card_of_injective f fun _ _ eq => by
        have same := congrArg Subtype.val eq
        exact Subtype.ext same
    rw [sum_range_succ, ih, entryCount, ite_eq_right (Nat.succ_ne_zero h),
      Nat.add_sub_cancel, Nat.add_sub_of_le mono]

theorem kernel_saturated_all (m n h : ℕ) [NeZero m] [NeZero n] (hh : saturationTime m n ≤ h) :
    kernelCount m n h = tailMass m n := by
  rw [kernel_prime_factors, tailMass, prod_filter]
  refine prod_congr rfl fun p hp => ?_
  have prime := Nat.prime_of_mem_primeFactors hp
  unfold saturationTime at hh
  have bound := (le_sup hp).trans hh
  dsimp only at bound
  by_cases ev : Even n
  · rw [ite_eq_left ev] at bound
    rw [ite_eq_left (Or.inl ev)]
    exact kernel_even_saturated ev prime
      ((Nat.ordProj_mul_ordCompl_eq_self n p).symm.trans (Nat.mul_comm _ _))
      (Nat.not_dvd_ordCompl prime (NeZero.ne n)) _ bound
  · rw [ite_eq_right ev] at bound
    rw [kernel_odd_saturated (Nat.not_even_iff_odd.mp ev) prime _ bound]
    by_cases two : p = 2
    · have no : ¬ 2 ∣ n := fun hdiv => ev (even_iff_two_dvd.mpr hdiv)
      simp [two, Nat.factorization_eq_zero_of_not_dvd no]
    · simp [ev, two]

theorem entry_total_all (m n : ℕ) [NeZero m] [NeZero n] :
    ∑ h ∈ range (saturationTime m n + 1), entryCount m n h = tailMass m n := by
  rw [entry_partial_sum, kernel_saturated_all m n _ le_rfl]

theorem entry_above_saturation (m n h : ℕ) [NeZero m] [NeZero n]
    (hh : saturationTime m n < h) : entryCount m n h = 0 := by
  rw [entryCount, ite_eq_right (by omega : h ≠ 0),
    kernel_saturated_all m n h hh.le, kernel_saturated_all m n (h-1) (by omega), Nat.sub_self]

/-! Partition all periodic words, then count all starts by addition. -/

theorem word_card (m n : ℕ) [NeZero n] : Nat.card (Word m n) = m^n := by
  rw [Word, Nat.card_fun, Nat.card_zmod, Nat.card_zmod]

theorem leastPeriod_le (m n : ℕ) [NeZero m] [NeZero n] (x : Word m n) :
    minimalPeriod step x ≤ m^n := by
  rw [← word_card, Nat.card_eq_fintype_card]
  exact minimalPeriod_le_card

theorem exact_outside (m n d : ℕ) [NeZero m] [NeZero n] (hd : d ∉ Icc 1 (m^n)) :
    exactCount m n d = 0 := by
  apply Nat.card_eq_zero.mpr
  refine Or.inl ⟨fun x => hd (mem_Icc.mpr ⟨x.property.1, ?_⟩)⟩
  rw [← x.property.2]
  exact leastPeriod_le m n _

noncomputable def periodicPartition (m n : ℕ) [NeZero m] [NeZero n] :
    ↥(periodicPts (@step m n)) ≃
    ((i : ↥(Icc 1 (m^n))) × {x : Word m n // ExactPeriod x i.val}) where
  toFun x := ⟨⟨minimalPeriod step x.val, mem_Icc.mpr
    ⟨minimalPeriod_pos_of_mem_periodicPts x.property, leastPeriod_le m n _⟩⟩,
    ⟨x.val, minimalPeriod_pos_of_mem_periodicPts x.property, rfl⟩⟩
  invFun y := ⟨y.2.val, mk_mem_periodicPts y.2.property.1 y.2.property.returns⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨x, hx, he⟩⟩
    change minimalPeriod step x = i at he
    subst i
    rfl

theorem periodic_card (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (periodicPts (@step m n)) = ∑ d ∈ Icc 1 (m^n), exactCount m n d := by
  rw [Nat.card_congr (periodicPartition m n), Nat.card_sigma]
  exact (sum_subtype (Icc 1 (m^n)) (fun _ => Iff.rfl) (exactCount m n)).symm

/-- Some power of the finite endomap has periodic image, uniformly on all words. -/
private theorem eventual_periodic (m n : ℕ) [NeZero m] [NeZero n] :
    ∃ h, saturationTime m n ≤ h ∧ ∀ x : Word m n, step^[h] x ∈ periodicPts step := by
  obtain ⟨i, j, ne, eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (@step m n)^[i])
  have aux {a b : ℕ} (lt : a < b) (e : (@step m n)^[a] = step^[b]) :
      ∃ h, saturationTime m n ≤ h ∧ ∀ x : Word m n, step^[h] x ∈ periodicPts step := by
    refine ⟨saturationTime m n + a, Nat.le_add_right _ _, fun x => ?_⟩
    have per : IsPeriodicPt step (b-a) (step^[a] x) := by
      change step^[b-a] (step^[a] x) = step^[a] x
      rw [← iterate_add_apply, Nat.sub_add_cancel lt.le]
      exact congrFun e.symm x
    rw [iterate_add_apply]
    exact mk_mem_periodicPts (Nat.sub_pos_of_lt lt) (per.apply_iterate _)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact aux lt eq
  · exact aux gt eq.symm

/-- Once every image is periodic, addition identifies the power kernel times
the periodic words with the full space of starts. -/
noncomputable def allStartsEquiv (m n h : ℕ)
    (stable : ∀ x : Word m n, step^[h] x ∈ periodicPts step) :
    ({u : Word m n // step^[h] u = 0} × ↥(periodicPts (@step m n))) ≃ Word m n := by
  let add : {u : Word m n // step^[h] u = 0} × ↥(periodicPts (@step m n)) → Word m n :=
    fun p => p.1.val + p.2.val
  refine Equiv.ofBijective add ⟨?_, ?_⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨w, hw⟩, ⟨z, hz⟩⟩ eq
    change u + v = w + z at eq
    have ev := congrArg (step^[h]) eq
    rw [iter_add, iter_add, hu, hw, zero_add, zero_add] at ev
    have same := cancel_later hv hz ev
    subst z
    exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl
  · intro x
    obtain ⟨d, hd, per⟩ := mem_periodicPts.mp (stable x)
    let v := step^[h*d] x
    have hv : v ∈ periodicPts step := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right h hd)
      unfold v
      rw [hk, Nat.add_comm, iterate_add_apply]
      exact mk_mem_periodicPts hd (per.apply_iterate k)
    have eq : step^[h] v = step^[h] x := by
      unfold v
      rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply]
      exact per.const_mul h
    have hu : step^[h] (x-v) = 0 := by
      apply add_right_cancel (b := step^[h] v)
      rw [← iter_add, sub_add_cancel, eq, zero_add]
    exact ⟨(⟨x-v, hu⟩, ⟨v, hv⟩), sub_add_cancel x v⟩

theorem tailMass_mul_periodic (m n : ℕ) [NeZero m] [NeZero n] :
    tailMass m n * Nat.card (periodicPts (@step m n)) = m^n := by
  obtain ⟨h, hh, stable⟩ := eventual_periodic m n
  rw [← kernel_saturated_all m n h hh, kernelCount, ← Nat.card_prod, ← word_card]
  exact Nat.card_congr (allStartsEquiv m n h stable)

theorem exact_total_all (m n : ℕ) [NeZero m] [NeZero n] :
    ∑ d ∈ Icc 1 (m^n), exactCount m n d = m^n / tailMass m n := by
  rw [← periodic_card]
  exact Nat.eq_div_of_mul_eq_right (tailMass_pos m n).ne' (tailMass_mul_periodic m n)

theorem joint_total_all (m n : ℕ) [NeZero m] [NeZero n] :
    (∑ h ∈ range (saturationTime m n + 1), ∑ d ∈ Icc 1 (m^n), jointCount m n h d) = m^n := by
  simp_rw [count_diff_all, ← mul_sum]
  change (∑ h ∈ range (saturationTime m n + 1),
    entryCount m n h * ∑ d ∈ Icc 1 (m^n), exactCount m n d) = m^n
  rw [← sum_mul, entry_total_all, ← periodic_card, tailMass_mul_periodic]

theorem hasPair_existsUnique (m n : ℕ) [NeZero m] [NeZero n] (x : Word m n) :
    ∃! pair : ℕ × ℕ, HasPair x pair.1 pair.2 := by
  classical
  obtain ⟨h, _, stable⟩ := eventual_periodic m n
  have hit : ∃ i, step^[i] x ∈ periodicPts step := ⟨h, stable x⟩
  let i := Nat.find hit
  let d := minimalPeriod step (step^[i] x)
  have pos : 0 < d := minimalPeriod_pos_of_mem_periodicPts (Nat.find_spec hit)
  have ret : IsPeriodicPt step d (step^[i] x) := isPeriodicPt_minimalPeriod _ _
  refine ⟨(i,d), ⟨pos, ret, ?_, ?_⟩, ?_⟩
  · exact fun _ lt _ pe hp => Nat.find_min hit lt (mk_mem_periodicPts pe hp)
  · exact fun _ pe lt hp => lt.not_ge (hp.minimalPeriod_le pe)
  · rintro ⟨j,e⟩ ⟨pe, hp, first, least⟩
    have ji : j = i := le_antisymm
      (le_of_not_gt fun lt => first i lt d pos ret)
      (Nat.find_min' hit (mk_mem_periodicPts pe hp))
    subst j
    exact Prod.ext rfl (le_antisymm
      (le_of_not_gt fun lt => least d pos lt ret) (hp.minimalPeriod_le pe))

theorem hasPair_bounds {m n h d : ℕ} [NeZero m] [NeZero n] {x : Word m n}
    (hx : HasPair x h d) : h ≤ saturationTime m n ∧ d ∈ Icc 1 (m^n) := by
  have positive : 0 < jointCount m n h d :=
    Nat.card_pos_iff.mpr ⟨⟨⟨x,hx⟩⟩, inferInstance⟩
  rw [count_diff_all] at positive
  change 0 < entryCount m n h * exactCount m n d at positive
  constructor
  · apply le_of_not_gt
    intro lt
    rw [entry_above_saturation m n h lt, zero_mul] at positive
    exact lt_irrefl _ positive
  · by_contra out
    rw [exact_outside m n d out, mul_zero] at positive
    exact lt_irrefl _ positive

/-- A single formula for a joint cell in terms of the prime-power fixed counts
and the explicit local power-kernel exponents. -/
theorem joint_from_prime_power_returns (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (jointCount m n h d : ℤ) =
      (↑((∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n h) -
        (if h = 0 then 0 else
          ∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n (h-1))) : ℤ) *
      ∑ e ∈ d.divisors, divisorMoebius (d/e) *
        (↑(∏ p ∈ m.primeFactors, fixedCount (p ^ m.factorization p) n e) : ℤ) := by
  rw [count_diff_all, Nat.cast_mul, exact_from_moebius m n d hd, kernel_full, kernel_full]
  exact congrArg (_ * ·) (sum_congr rfl fun e _ => by rw [fixed_prime_factors m n e])


/-- The joint and marginal probabilities for the uniform distribution on labelled starts. -/
noncomputable def uniformJoint (m n h d : ℕ) : ℚ :=
  (jointCount m n h d : ℚ) / ↑(m^n)

theorem uniform_entry (m n h : ℕ) [NeZero m] [NeZero n] :
    ∑ d ∈ Icc 1 (m^n), uniformJoint m n h d = (entryCount m n h : ℚ) / ↑(tailMass m n) := by
  have counts : (∑ d ∈ Icc 1 (m^n), jointCount m n h d) =
      entryCount m n h * Nat.card (periodicPts (@step m n)) := by
    simp_rw [count_diff_all, ← mul_sum, ← periodic_card]
    rfl
  have pos : (↑(m^n) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  have nz : (↑(tailMass m n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (tailMass_pos m n).ne'
  simp only [uniformJoint, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
  rw [counts, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff pos nz,
    ← tailMass_mul_periodic m n, Nat.cast_mul, Nat.cast_mul]
  ring

theorem uniform_period (m n d : ℕ) [NeZero m] [NeZero n] :
    ∑ h ∈ range (saturationTime m n + 1), uniformJoint m n h d =
      (exactCount m n d : ℚ) * ↑(tailMass m n) / ↑(m^n) := by
  have counts : (∑ h ∈ range (saturationTime m n + 1), jointCount m n h d) =
      exactCount m n d * tailMass m n := by
    rw [mul_comm, ← entry_total_all, sum_mul]
    exact sum_congr rfl fun h _ => count_diff_all m n h d
  simp only [uniformJoint, div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, counts, Nat.cast_mul]

theorem uniform_independent (m n h d : ℕ) [NeZero m] [NeZero n] :
    uniformJoint m n h d =
      (∑ e ∈ Icc 1 (m^n), uniformJoint m n h e) *
      (∑ i ∈ range (saturationTime m n + 1), uniformJoint m n i d) := by
  rw [uniform_entry, uniform_period, uniformJoint, count_diff_all, Nat.cast_mul]
  have nz : (↑(tailMass m n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (tailMass_pos m n).ne'
  rw [div_mul_div_comm, ← mul_assoc, mul_comm _ (↑(tailMass m n) : ℚ), mul_div_mul_left _ _ nz]
  rfl

/-! The mixed-modulus example following Proposition 8.1. -/

private theorem ternary_step_cube (x : Word 3 3) : step^[3] x = -x := by
  funext i
  change ((x i + x (i+1)) + (x (i+1) + x (i+1+1))) +
    ((x (i+1) + x (i+1+1)) + (x (i+1+1) + x (i+1+1+1))) = -x i
  rw [show i+1+1+1 = i from three_shift i]
  exact (show ∀ x y z : ZMod 3, ((x+y)+(y+z)) + ((y+z)+(z+x)) = -x by decide) _ _ _

theorem ternary_triple_returns :
    fixedCount 3 3 1 = 1 ∧ fixedCount 3 3 2 = 3 ∧ fixedCount 3 3 3 = 1 ∧
    fixedCount 3 3 6 = 27 := by
  have zero (d : ℕ) (kill : ∀ x : Word 3 3, IsPeriodicPt step d x → x = 0) :
      fixedCount 3 3 d = 1 := by
    rw [fixedCount, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => Subtype.ext ((kill _ x.property).trans (kill _ y.property).symm)⟩,
      ⟨⟨0, (show IsFixedPt (@step 3 3) 0 from (fixed_iff_zero _).mpr rfl).isPeriodicPt d⟩⟩⟩
  refine ⟨zero 1 (fun x hx => (fixed_iff_zero x).mp hx), ?_, zero 3 ?_, ?_⟩
  · have criterion (x : Word 3 3) : IsPeriodicPt step 2 x ↔ ∀ i, x (i+1) = x i := by
      have localEq : ∀ a b c : ZMod 3, (a+b)+(b+c) = a ↔ c = b := by decide
      constructor
      · intro fix i
        have h : x (i-1+1+1) = x (i-1+1) :=
          (localEq (x (i-1)) _ _).mp (congrFun (show step^[2] x = x from fix) (i-1))
        simpa using h
      · intro eq
        change step^[2] x = x
        exact funext fun i => (localEq (x i) (x (i+1)) (x (i+1+1))).mpr (eq _)
    let e : {x : Word 3 3 // IsPeriodicPt step 2 x} ≃ ZMod 3 :=
      { toFun := fun x => x.val 0
        invFun := fun z => ⟨fun _ => z, (criterion _).mpr (fun _ => rfl)⟩
        left_inv := fun x => Subtype.ext (funext fun i =>
          (constant_by_one x.val ((criterion _).mp x.property) i).symm)
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (Nat.card_zmod _)
  · intro x hx
    have eq : -x = x := (ternary_step_cube x).symm.trans hx
    exact funext fun i => (show ∀ z : ZMod 3, -z = z → z = 0 by decide) (x i) (congrFun eq i)
  · have all : ∀ x : Word 3 3, IsPeriodicPt step 6 x := by
      intro x
      change step^[3+3] x = x
      rw [iterate_add_apply, ternary_step_cube, ternary_step_cube, neg_neg]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv all)).trans (word_card 3 3)

theorem mod_four_triple_returns :
    fixedCount 4 3 1 = 1 ∧ fixedCount 4 3 2 = 1 ∧ fixedCount 4 3 3 = 4 ∧
    fixedCount 4 3 6 = 16 :=
  ⟨F_noncubic 2 0 (d := 1) (by decide) (by decide),
   F_noncubic 2 0 (d := 2) (by decide) (by decide), triple_return_three 2, triple_return_six 2⟩

theorem mod_twelve_triple_returns :
    fixedCount 12 3 1 = 1 ∧ fixedCount 12 3 2 = 3 ∧ fixedCount 12 3 3 = 4 ∧
    fixedCount 12 3 6 = 432 := by
  obtain ⟨a, b, c, d⟩ := ternary_triple_returns
  obtain ⟨e, f, g, h⟩ := mod_four_triple_returns
  have crt (i : ℕ) : fixedCount 12 3 i = fixedCount 3 3 i * fixedCount 4 3 i :=
    fixedCount_crt (by decide : Nat.Coprime 3 4) _ _
  simp only [crt, a, b, c, d, e, f, g, h]
  decide

private theorem exact_six_from_returns (m n : ℕ) [NeZero m] [NeZero n] :
    (exactCount m n 6 : ℤ) = (fixedCount m n 6 : ℤ) - fixedCount m n 3 -
      fixedCount m n 2 + fixedCount m n 1 := by
  have two : divisorMoebius 2 = -1 := by
    have eq := divisorMoebius_sum 2 (by decide)
    rw [show Nat.divisors 2 = {1,2} by decide] at eq
    simp [divisorMoebius_one] at eq
    omega
  have three : divisorMoebius 3 = -1 := by
    have eq := divisorMoebius_sum 3 (by decide)
    rw [show Nat.divisors 3 = {1,3} by decide] at eq
    simp [divisorMoebius_one] at eq
    omega
  have divs : Nat.divisors 6 = {1,2,3,6} := by decide
  have six : divisorMoebius 6 = 1 := by
    have eq := divisorMoebius_sum 6 (by decide)
    rw [divs] at eq
    simp [divisorMoebius_one, two, three] at eq
    omega
  rw [exact_from_moebius m n 6 (by decide), divs]
  simp [divisorMoebius_one, two, three, six]
  ring

theorem mod_twelve_exact_six :
    exactCount 12 3 6 = 426 ∧ exactCount 3 3 6 = 24 ∧ exactCount 4 3 6 = 12 ∧
    exactCount 3 3 6 * exactCount 4 3 6 = 288 := by
  have a := exact_six_from_returns 12 3
  have b := exact_six_from_returns 3 3
  have c := exact_six_from_returns 4 3
  obtain ⟨u,v,w,z⟩ := mod_twelve_triple_returns
  obtain ⟨i,j,k,l⟩ := ternary_triple_returns
  obtain ⟨p,q,r,s⟩ := mod_four_triple_returns
  have h3 : exactCount 3 3 6 = 24 := by omega
  have h4 : exactCount 4 3 6 = 12 := by omega
  exact ⟨by omega, h3, h4, by rw [h3,h4]⟩

theorem mod_twelve_joint_six :
    kernelCount 12 3 1 = 2 ∧ jointCount 12 3 1 6 = 426 := by
  have k3 : kernelCount 3 3 1 = 1 :=
    kernel_odd_prime (by decide : Odd 3) Nat.prime_three 1 1
  have k4 : kernelCount 4 3 1 = 2 :=
    kernel_odd_prime (by decide : Odd 3) Nat.prime_two 2 1
  have k12 : kernelCount 12 3 1 = 2 := by
    have crt : kernelCount 12 3 1 = kernelCount 3 3 1 * kernelCount 4 3 1 :=
      kernelCount_crt (by decide : Nat.Coprime 3 4) 3 1
    rw [crt, k3, k4]
  refine ⟨k12, ?_⟩
  rw [count_diff_all, k12, mod_twelve_exact_six.1, ite_eq_right (by decide : 1 ≠ (0:ℕ)),
    Nat.sub_self, kernel_start]

/-- The two component periods combine by least common multiple. -/
theorem exactPeriod_crt {m₁ m₂ n d e : ℕ} (hc : Nat.Coprime m₁ m₂)
    {x : Word (m₁*m₂) n} (hd : ExactPeriod (wordCRT hc n x).1 d)
    (he : ExactPeriod (wordCRT hc n x).2 e) : ExactPeriod x (Nat.lcm d e) := by
  have criterion (k : ℕ) : IsPeriodicPt step k x ↔ Nat.lcm d e ∣ k := by
    change step^[k] x = x ↔ _
    rw [← (wordCRT hc n).injective.eq_iff, wordCRT_iter, Prod.mk.injEq, Nat.lcm_dvd_iff]
    change IsPeriodicPt step k (wordCRT hc n x).1 ∧ IsPeriodicPt step k (wordCRT hc n x).2 ↔ _
    rw [isPeriodicPt_iff_minimalPeriod_dvd, isPeriodicPt_iff_minimalPeriod_dvd, hd.2, he.2]
  exact ⟨Nat.lcm_pos hd.1 he.1, Nat.dvd_antisymm
    ((criterion _).mpr (dvd_refl _)).minimalPeriod_dvd
    ((criterion _).mp (isPeriodicPt_minimalPeriod _ _))⟩

/-- Mixed periods 2 and 3 supply genuine words of least period 6. -/
theorem mod_twelve_mixed_pair :
    ∃ x : Word 12 3, ExactPeriod x 6 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).1 2 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).2 3 := by
  have two : exactCount 3 3 2 = 2 := by
    have h1 := exact_from_fixed 3 3 1 (by decide)
    have h2 := exact_from_fixed 3 3 2 (by decide)
    rw [show (Nat.divisors 2).erase 2 = {1} by decide] at h2
    simp [ternary_triple_returns.1] at h1
    simp [ternary_triple_returns.2.1, h1] at h2
    exact h2
  have three : exactCount 4 3 3 = 3 := by
    have h := C_three 2 0
    rw [triple_return_three] at h
    exact h
  obtain ⟨u, hu⟩ := (Nat.card_pos_iff.mp (show 0 < exactCount 3 3 2 from
    two.symm ▸ (by decide : 0 < (2:ℕ)))).1.some
  obtain ⟨v, hv⟩ := (Nat.card_pos_iff.mp (show 0 < exactCount 4 3 3 from
    three.symm ▸ (by decide : 0 < (3:ℕ)))).1.some
  have hc : Nat.Coprime 3 4 := by decide
  let x := (wordCRT hc 3).symm (u,v)
  have eq : wordCRT hc 3 x = (u,v) := (wordCRT hc 3).apply_symm_apply _
  have a : ExactPeriod (wordCRT hc 3 x).1 2 := by rw [eq]; exact hu
  have b : ExactPeriod (wordCRT hc 3 x).2 3 := by rw [eq]; exact hv
  exact ⟨x, exactPeriod_crt hc a b, a, b⟩

end Ducci
