module
public import Twist
public import CompleteTower

@[expose] public section
namespace Ducci.CyclotomicDepth
noncomputable section
open Ducci.Grid PowerSeries Function

/-! Write A = T.Limit. The cyclotomic ring is the actual quotient
    A[[X]] / (H), with evaluation the quotient map. We first show
    that compatible finite quotients detect equality. -/

variable {p : ℕ} (T : Tower p) (hp : p.Prime) (s : ℕ)

abbrev width {p : ℕ} (_hp : p.Prime) (s : ℕ) := (p-1)*p^s

theorem width_pos : 0 < width hp s :=
  Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos s)

abbrev relation := criticalFactor (R := T.Limit) hp s
abbrev RingAt := SeriesBlock (relation T hp s)
abbrev evaluate := blockMap (relation T hp s)
abbrev parameter := evaluate T hp s X
abbrev root := 1 + parameter T hp s

def assemble (z : ∀ i, PowerSeries (T.R i))
    (co : ∀ a, PowerSeries.map (T.π a) (z (a+1)) = z a) : PowerSeries T.Limit :=
  PowerSeries.mk fun j => ⟨fun i => coeff j (z i), by
    intro a
    change T.π a (coeff j (z (a+1))) = coeff j (z a)
    rw [← coeff_map,co]⟩

theorem assemble_proj (z : ∀ i, PowerSeries (T.R i))
    (co : ∀ a, PowerSeries.map (T.π a) (z (a+1)) = z a) (i : ℕ) :
    PowerSeries.map (T.proj i) (assemble T z co) = z i := by
  apply PowerSeries.ext
  intro j
  rw [coeff_map,assemble,coeff_mk]
  rfl

theorem map_compat (z : PowerSeries T.Limit) (a : ℕ) :
    PowerSeries.map (T.π a) (PowerSeries.map (T.proj (a+1)) z) =
      PowerSeries.map (T.proj a) z := by
  apply PowerSeries.ext
  intro i
  rw [coeff_map,coeff_map,coeff_map,T.proj_comp]

theorem series_ext {x y : PowerSeries T.Limit}
    (eq : ∀ a, PowerSeries.map (T.proj a) x = PowerSeries.map (T.proj a) y) : x = y := by
  apply PowerSeries.ext
  intro j
  apply T.limit_ext
  intro a
  rw [← coeff_map,← coeff_map,eq]

theorem relation_proj (i : ℕ) :
    PowerSeries.map (T.proj i) (relation T hp s) =
      criticalFactor hp s :=
  criticalFactor_project hp s (T.proj i) (T.co.drop hp.pos i).nil

theorem detects_zero (z : PowerSeries T.Limit) :
    evaluate T hp s z = 0 ↔
      ∀ a, criticalFactor hp s ∣ PowerSeries.map (T.proj a) z := by
  rw [evaluate,blockMap,Ideal.Quotient.eq_zero_iff_dvd]
  constructor
  · intro div a
    have dvd := map_dvd (PowerSeries.map (T.proj a)) div
    rw [relation_proj] at dvd
    exact dvd
  · intro all
    choose y hy using all
    have coh (a : ℕ) : PowerSeries.map (T.π a) (y (a+1)) = y a := by
      have nil := (T.co.drop hp.pos a).nil
      have order := (criticalFactor_ramified hp s).order nil
      apply (series_principal nil order).2.2
      have eq := congrArg (PowerSeries.map (T.π a)) (hy (a+1))
      rw [map_compat,hy a,map_mul,criticalFactor_project hp s (T.π a) nil] at eq
      exact eq.symm
    refine ⟨assemble T y coh,?_⟩
    apply series_ext
    intro a
    rw [map_mul,relation_proj,assemble_proj,hy a]

theorem evaluation_surjective : Surjective (evaluate T hp s) := Ideal.Quotient.mk_surjective

theorem regular_p (x : RingAt T hp s) (h : (p:RingAt T hp s)*x = 0) : x = 0 := by
  obtain ⟨z,rfl⟩ := evaluation_surjective T hp s x
  rw [← map_natCast (evaluate T hp s),← map_mul,detects_zero] at h
  rw [detects_zero]
  intro a
  have nil := (T.co.drop hp.pos a).2.2.1
  have ord := (criticalFactor_ramified hp s).order nil
  have dv := h (a+1)
  rw [map_mul,map_natCast] at dv
  have kill : blockMap (criticalFactor hp s)
      ((p:PowerSeries (T.R (a+1)))*PowerSeries.map (T.proj (a+1)) z) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dv
  rw [map_mul,map_natCast,blockReduction_ann (T.π a) (T.co.drop hp.pos a).2.1 nil
    (T.co.drop hp.pos a).nil ord,blockReduction_mk,map_compat,
    criticalFactor_project hp s (T.π a) (T.co.drop hp.pos a).nil] at kill
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mp kill

theorem parameter_separated (x : RingAt T hp s)
    (div : ∀ n : ℕ, parameter T hp s ^ n ∣ x) : x = 0 := by
  obtain ⟨z,rfl⟩ := evaluation_surjective T hp s x
  rw [detects_zero]
  intro a
  obtain ⟨y,hy⟩ := div (a*width hp s)
  obtain ⟨v,rfl⟩ := evaluation_surjective T hp s y
  rw [parameter,← map_pow,← map_mul] at hy
  have dv := (detects_zero T hp s (z-X^(a*width hp s)*v)).mp
    (by rw [map_sub,hy,sub_self]) a
  rw [map_sub,map_mul,map_pow,map_X] at dv
  have nil := (T.co.drop hp.pos a).nil
  have tail := ((criticalFactor_ramified hp s).order nil).tail_dvd nil
  exact (dvd_sub_left (dvd_mul_of_dvd_left tail _)).mp dv

theorem p_relation : ∃ u : RingAt T hp s, IsUnit u ∧
    (p:RingAt T hp s) = u * parameter T hp s ^ width hp s := by
  obtain ⟨u,dv⟩ := (criticalFactor_ramified (R := T.Limit) hp s).prime
  have eq := (cut_eq _ _ _).mpr dv
  rw [map_natCast,map_mul,map_pow] at eq
  exact ⟨_,u.isUnit.map (evaluate T hp s),eq⟩

theorem parameter_dvd_p : parameter T hp s ∣ (p:RingAt T hp s) := by
  obtain ⟨u,_,hu⟩ := p_relation T hp s
  rw [hu]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (width_pos hp s).ne') _

theorem regular_parameter (x : RingAt T hp s) (h : parameter T hp s*x = 0) : x = 0 := by
  obtain ⟨u,hu⟩ := parameter_dvd_p T hp s
  apply regular_p T hp s
  rw [hu,mul_right_comm,h,zero_mul]

theorem eval_unit_iff (z : PowerSeries T.Limit) :
    IsUnit (evaluate T hp s z) ↔ IsUnit z := by
  refine ⟨?_,fun u => u.map _⟩
  intro u
  obtain ⟨v,hv⟩ := u.exists_right_inv
  obtain ⟨t,rfl⟩ := evaluation_surjective T hp s v
  rw [← map_mul,← map_one (evaluate T hp s)] at hv
  obtain ⟨D,hD⟩ := (cut_eq _ _ _).mp hv
  have zero : T.red (constantCoeff (relation T hp s)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,← coeff_map,Tower.red,relation_proj]
    have ord := (criticalFactor_ramified hp s).order (T.co.drop hp.pos 1).nil
    have dv := ord.2 0 (width_pos hp s)
    rwa [T.residue_p_zero hp,zero_dvd_iff] at dv
  have eq := congrArg (fun x => T.red (constantCoeff x)) hD
  rw [map_sub,map_mul,map_one,map_mul,map_sub,map_mul,map_one,map_mul,zero,zero_mul,
    sub_eq_zero] at eq
  rw [isUnit_iff_constantCoeff,T.limit_unit_iff hp]
  let _ := T.field.nontrivial
  exact (IsUnit.of_mul_eq_one _ eq).ne_zero

theorem parameter_nonunit : ¬ IsUnit (parameter T hp s) := by
  rw [parameter,eval_unit_iff,isUnit_iff_constantCoeff,constantCoeff_X]
  let _ := T.domain hp
  exact not_isUnit_zero

theorem unit_or_parameter (x : RingAt T hp s) : IsUnit x ∨ parameter T hp s ∣ x := by
  obtain ⟨z,rfl⟩ := evaluation_surjective T hp s x
  by_cases unit : IsUnit z
  · exact Or.inl (unit.map _)
  right
  rw [isUnit_iff_constantCoeff,T.limit_unit_iff hp,not_not] at unit
  obtain ⟨v,hv⟩ := (T.red_kernel hp _).mp unit
  have div : X ∣ z-PowerSeries.C (constantCoeff z) := by simp [X_dvd_iff]
  have low := map_dvd (evaluate T hp s) div
  rw [map_sub,hv,map_mul,map_natCast,map_mul,map_natCast] at low
  exact (dvd_sub_left (dvd_mul_of_dvd_left (parameter_dvd_p T hp s) _)).mp low

theorem factor (x : RingAt T hp s) (nz : x ≠ 0) :
    ∃ n : ℕ, ∃ u : RingAt T hp s, IsUnit u ∧ x = u*parameter T hp s ^ n := by
  classical
  have ex : ∃ n : ℕ, ¬ parameter T hp s ^ (n+1) ∣ x := by
    by_contra h
    apply nz
    apply parameter_separated T hp s
    rintro (_|n)
    · rw [pow_zero]; exact one_dvd _
    · exact of_not_not (fun f => h ⟨n,f⟩)
  let n := Nat.find ex
  have dv : parameter T hp s ^ n ∣ x := by
    by_cases hn : n = 0
    · rw [hn,pow_zero]
      exact one_dvd _
    · have lt : n-1 < n := by omega
      have d := of_not_not (Nat.find_min ex lt)
      rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at d
  obtain ⟨v,hv⟩ := dv
  refine ⟨n,v,(unit_or_parameter T hp s v).resolve_right ?_,hv.trans (mul_comm _ _)⟩
  intro bad
  apply Nat.find_spec ex
  change parameter T hp s^(n+1) ∣ x
  rw [hv,pow_succ]
  exact mul_dvd_mul_left _ bad

theorem domain : IsDomain (RingAt T hp s) := by
  let _ : Nontrivial (RingAt T hp s) :=
    ⟨parameter T hp s,1,fun h => parameter_nonunit T hp s (by rw [h]; exact isUnit_one)⟩
  let _ : NoZeroDivisors (RingAt T hp s) := ⟨by
    intro x y eq
    by_cases h : x = 0
    · exact Or.inl h
    obtain ⟨n,u,unit,hx⟩ := factor T hp s x h
    rw [hx,mul_assoc,unit.mul_right_eq_zero] at eq
    right
    clear hx h
    induction n with
    | zero => simpa using eq
    | succ n ih =>
      rw [pow_succ',mul_assoc] at eq
      exact ih (regular_parameter T hp s _ eq)⟩
  exact NoZeroDivisors.to_isDomain _

theorem parameter_ne_zero : parameter T hp s ≠ 0 := by
  let _ := domain T hp s
  intro h
  exact one_ne_zero (regular_parameter T hp s 1 (by rw [h,zero_mul]))

abbrev includeCoeff := (evaluate T hp s).comp PowerSeries.C

theorem p_ne : (p:RingAt T hp s) ≠ 0 := by
  let _ := domain T hp s
  intro h
  exact one_ne_zero (regular_p T hp s 1 (by rw [h,zero_mul]))

theorem coeff_injective : Injective (includeCoeff T hp s) := by
  let _ := domain T hp s
  intro x y eq
  by_contra ne
  obtain ⟨a,u,h,hu⟩ := T.limit_factor hp (sub_ne_zero.mpr ne)
  have zero : includeCoeff T hp s (x-y) = 0 := by rw [map_sub,eq,sub_self]
  rw [hu,map_mul,map_pow,map_natCast] at zero
  exact (mul_ne_zero (pow_ne_zero a (p_ne T hp s)) (h.map _).ne_zero) zero

theorem char_zero : CharZero (RingAt T hp s) := by
  constructor
  intro m n eq
  let f := (includeCoeff T hp s).comp (T.incl hp)
  have inj : Injective f := (coeff_injective T hp s).comp (T.incl_injective hp)
  have e : (m:Integral p) = (n:Integral p) := inj (by rw [map_natCast,map_natCast]; exact eq)
  let a := max m n
  have h : a < p^a := Nat.lt_pow_self hp.one_lt
  have hm := (le_max_left m n).trans_lt h
  have hn := (le_max_right m n).trans_lt h
  have ee := congrArg (projection p a) e
  rw [map_natCast,map_natCast] at ee
  exact (ZMod.val_natCast_of_lt hm).symm.trans ((congrArg ZMod.val ee).trans
    (ZMod.val_natCast_of_lt hn))

theorem root_power : root T hp s ^ (p^(s+1)) = 1 := by
  have div : relation T hp s ∣ iterLift p X (s+1) := by
    rw [criticalFactor_product hp s]
    exact dvd_mul_right _ _
  have zero : evaluate T hp s (iterLift p X (s+1)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr div
  rw [iterLift,map_sub,map_pow,map_add,map_one,sub_eq_zero] at zero
  exact zero

/-- The defining polynomial is the prime-power cyclotomic sum at 1+X. -/
theorem relation_geometric :
    relation T hp s = ∑ j ∈ Finset.range p, ((1 + X)^(p^s) : PowerSeries T.Limit)^j := by
  have eq : relation T hp s * iterLift p X s =
      (∑ j ∈ Finset.range p, ((1 + X)^(p^s) : PowerSeries T.Limit)^j) * iterLift p X s := by
    rw [relation,← criticalFactor_product,iterLift,iterLift,geom_sum_mul,← pow_mul,pow_succ]
  apply series_ext
  intro a
  have nil := (T.co.drop hp.pos a).nil
  apply (series_principal nil (iter_order hp nil s)).2.2
  have e := congrArg (PowerSeries.map (T.proj a)) eq
  rw [map_mul,map_mul,project_lift,map_X] at e
  exact (mul_comm _ _).trans (e.trans (mul_comm _ _))

theorem root_order : orderOf (root T hp s) = p^(s+1) := by
  apply Nat.eq_prime_pow_of_dvd_least_prime_pow hp _ (orderOf_dvd_of_pow_eq_one (root_power T hp s))
  intro bad
  have e := orderOf_dvd_iff_pow_eq_one.mp bad
  have eq : evaluate T hp s (relation T hp s) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  change (1 + evaluate T hp s X)^(p^s) = 1 at e
  have eq := (congrArg (evaluate T hp s) (relation_geometric T hp s)).symm.trans eq
  exact p_ne T hp s (by simpa only [map_sum,map_pow,map_add,map_one,e,one_pow,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using eq)

/-- Exact primitivity, expressed by the set of exponents giving 1. -/
theorem root_primitive (n : ℕ) :
    root T hp s ^ n = 1 ↔ p^(s+1) ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one,root_order]

def HasOrder (x : RingAt T hp s) : Option ℕ → Prop
  | none => x = 0
  | some n => ∃ u, IsUnit u ∧ x = u*parameter T hp s^n

theorem hasOrder_exists (x : RingAt T hp s) : ∃ M, HasOrder T hp s x M := by
  by_cases h : x = 0
  · exact ⟨none,h⟩
  obtain ⟨n,u,hu,e⟩ := factor T hp s x h
  exact ⟨some n,u,hu,e⟩

theorem hasOrder_spec {x : RingAt T hp s} {M : Option ℕ} (h : HasOrder T hp s x M)
    (n : ℕ) : parameter T hp s^n ∣ x ↔ n ≤ M.getD n := by
  let _ := domain T hp s
  cases M with
  | none =>
    change x = 0 at h
    simp [h]
  | some k =>
    obtain ⟨u,unit,rfl⟩ := h
    rw [unit.dvd_mul_left,Option.getD_some]
    refine ⟨?_,fun le => pow_dvd_pow _ le⟩
    intro div
    by_contra lt
    have lt' : k+1 ≤ n := by omega
    obtain ⟨v,ev⟩ := dvd_trans (pow_dvd_pow _ lt') div
    have one : parameter T hp s*v = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero k (parameter_ne_zero T hp s))
      rw [← mul_assoc,← pow_succ,← ev,mul_one]
    exact parameter_nonunit T hp s (IsUnit.of_mul_eq_one _ one)

theorem parameter_order : HasOrder T hp s (parameter T hp s) (some 1) :=
  ⟨1,isUnit_one,by simp⟩

theorem order_prime : HasOrder T hp s (p:RingAt T hp s) (some (width hp s)) :=
  p_relation T hp s

theorem hasOrder_to_depth (z : PowerSeries T.Limit) {M : Option ℕ}
    (ord : HasOrder T hp s (evaluate T hp s z) M) :
    SeriesDepth (width hp s) (fun i => criticalFactor (R := T.R i) hp s)
      (fun i => PowerSeries.map (T.proj i) z) M := by
  intro i
  have nil := (T.co.drop hp.pos i).nil
  cases M with
  | none =>
    have vanish := (detects_zero T hp s z).mp ord i
    have tail := ((criticalFactor_ramified hp s).order nil).tail_dvd nil
    exact ⟨1,dvd_sub vanish (dvd_mul_of_dvd_right tail _)⟩
  | some n =>
    obtain ⟨u,hu,eq⟩ := ord
    obtain ⟨v,rfl⟩ := evaluation_surjective T hp s u
    have unit := (eval_unit_iff T hp s v).mp hu
    have zero : evaluate T hp s (z-v*X^n) = 0 := by
      rw [map_sub,map_mul,map_pow,sub_eq_zero]
      exact eq
    have dv := (detects_zero T hp s _).mp zero i
    rw [map_sub,map_mul,map_pow,map_X] at dv
    exact ⟨(unit.map (PowerSeries.map (T.proj i))).unit,dv⟩

theorem depth_iff (z : PowerSeries T.Limit) (M : Option ℕ) :
    SeriesDepth (width hp s) (fun i => criticalFactor (R := T.R i) hp s)
      (fun i => PowerSeries.map (T.proj i) z) M ↔
    HasOrder T hp s (evaluate T hp s z) M := by
  refine ⟨?_,hasOrder_to_depth T hp s z⟩
  intro dep
  obtain ⟨N,ord⟩ := hasOrder_exists T hp s (evaluate T hp s z)
  have eq := dep.unique (hasOrder_to_depth T hp s z ord) (T.co.drop hp.pos) hp T.hf
    (width_pos hp s) (fun _i => criticalFactor_ramified hp s)
  rw [eq]
  exact ord

theorem depth_evaluation (z : ∀ i, PowerSeries (T.R i))
    (co : ∀ a, PowerSeries.map (T.π a) (z (a+1)) = z a) (M : Option ℕ) :
    SeriesDepth (width hp s) (fun i => criticalFactor (R := T.R i) hp s) z M ↔
      HasOrder T hp s (evaluate T hp s (assemble T z co)) M := by
  rw [← depth_iff]
  simp only [assemble_proj]

theorem twist_order (U : ∀ i, PowerSeries (T.R i))
    (co : ∀ a, PowerSeries.map (T.π a) (U (a+1)) = U a) (k : ℕ) (M : Option ℕ) :
    SeriesDepth (width hp s) (fun i => criticalFactor (R := T.R i) hp s)
      (fun i => twistSeries (U i) k) M ↔
    HasOrder T hp s (evaluate T hp s (twistSeries (assemble T U co) k)) M := by
  rw [← depth_iff]
  simp only [twist_project,assemble_proj]

theorem twist_value (U : PowerSeries T.Limit) (k : ℕ) :
    root T hp s^k*(1+evaluate T hp s (twistSeries U k)) = evaluate T hp s U := by
  have eq := congrArg (evaluate T hp s) (twist_spec U k)
  rw [map_mul,map_pow,map_add,map_add,map_one] at eq
  exact eq

theorem twist_choice (U : PowerSeries T.Limit) {k l : ℕ} (co : k ≡ l [MOD p^(s+1)]) :
    evaluate T hp s (twistSeries U k) = evaluate T hp s (twistSeries U l) :=
  (cut_eq _ _ _).mpr (twist_critical_congr hp U co)

theorem balanced_from_evaluation (z : PowerSeries T.Limit) {M : Option ℕ}
    (ord : HasOrder T hp s (evaluate T hp s z) M) :
    KernelProfile p T.f (width hp s)
      (fun i => blockCount (criticalFactor hp s) (PowerSeries.map (T.proj i) z))
      (balancedEntries (width hp s) M) :=
  (hasOrder_to_depth T hp s z ord).profile (T.co.drop hp.pos) hp.pos (width_pos hp s)
    (fun _i => criticalFactor_ramified hp s)

/-! Finite freeness and evaluation. The first width coefficients
    give a basis after division by H. Every truncation of a series
    agrees with its value modulo the corresponding power of pi. -/

theorem short_map {w : ℕ} (v : Fin w → T.Limit) (a : ℕ) :
    PowerSeries.map (T.proj a) (shortSeries w v) =
      shortSeries w (fun j => T.proj a (v j)) := by
  rw [cycle_expand,cycle_expand,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_C,map_pow,map_X]

/-! These are the transition maps of the finite cyclotomic quotients.
    We lift compatible elements by lifting their unique short representatives. -/

abbrev Level (a : ℕ) := SeriesBlock (criticalFactor (R := T.R a) hp s)

def specialize {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {h : PowerSeries A} {g : PowerSeries B} (eq : PowerSeries.map f h = g) :
    SeriesBlock h →+* SeriesBlock g :=
  Ideal.Quotient.lift (Ideal.span {h}) ((blockMap g).comp (PowerSeries.map f))
    (by
      intro z hz
      obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hz
      apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      exact ⟨PowerSeries.map f v,by rw [hv,map_mul,eq]⟩)

def down (a : ℕ) : Level T hp s (a+1) →+* Level T hp s a :=
  specialize (T.π a) (criticalFactor_project hp s (T.π a) (T.co.drop hp.pos a).nil)

def project (a : ℕ) : RingAt T hp s →+* Level T hp s a :=
  specialize (T.proj a) (relation_proj T hp s a)

theorem project_eval (a : ℕ) (z : PowerSeries T.Limit) :
    project T hp s a (evaluate T hp s z) =
      blockMap (criticalFactor hp s) (PowerSeries.map (T.proj a) z) := rfl

theorem project_onto (a : ℕ) : Surjective (project T hp s a) := by
  intro x
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := PowerSeries.map_surjective _ (T.proj_onto hp a) z
  exact ⟨evaluate T hp s v,hz⟩

theorem project_comp (a : ℕ) (x : RingAt T hp s) :
    down T hp s a (project T hp s (a+1) x) = project T hp s a x := by
  obtain ⟨z,rfl⟩ := evaluation_surjective T hp s x
  exact congrArg (blockMap (criticalFactor hp s)) (map_compat T z a)

theorem project_ext {x y : RingAt T hp s}
    (eq : ∀ a, project T hp s a x = project T hp s a y) : x = y := by
  obtain ⟨u,rfl⟩ := evaluation_surjective T hp s x
  obtain ⟨v,rfl⟩ := evaluation_surjective T hp s y
  rw [← sub_eq_zero,← map_sub,detects_zero]
  intro a
  rw [map_sub,← cut_eq]
  exact eq a

theorem down_short (a : ℕ) (v : Fin (width hp s) → T.R (a+1)) :
    down T hp s a (shortMap (width hp s) (criticalFactor hp s) v) =
      shortMap (width hp s) (criticalFactor hp s) (fun j => T.π a (v j)) := by
  change blockMap (criticalFactor hp s) (PowerSeries.map (T.π a) (shortSeries _ v)) =
    blockMap (criticalFactor hp s) (shortSeries _ (fun j => T.π a (v j)))
  rw [cycle_expand,cycle_expand,map_sum]
  simp only [map_mul,map_C,map_pow,map_X]

theorem lift_short (x : ∀ a, Level T hp s a)
    (co : ∀ a, down T hp s a (x (a+1)) = x a) :
    ∃ v : Fin (width hp s) → T.Limit, ∀ a,
      project T hp s a (evaluate T hp s (shortSeries (width hp s) v)) = x a := by
  have bij (i : ℕ) := short_bijective (T.co.drop hp.pos i).nil
    ((criticalFactor_ramified hp s).order (T.co.drop hp.pos i).nil)
  choose v hv using fun i => (bij i).2 (x i)
  have eq (a : ℕ) (j : Fin (width hp s)) : T.π a (v (a+1) j) = v a j := by
    have e := congrArg (down T hp s a) (hv (a+1))
    rw [down_short,co,← hv a] at e
    exact congrFun ((bij a).1 e) j
  refine ⟨fun j => ⟨fun a => v a j,fun a => eq a j⟩,?_⟩
  intro a
  rw [project_eval,short_map]
  exact hv a

theorem inverse_limit (x : ∀ a, Level T hp s a)
    (co : ∀ a, down T hp s a (x (a+1)) = x a) :
    ∃! z : RingAt T hp s, ∀ a, project T hp s a z = x a := by
  obtain ⟨v,hv⟩ := lift_short T hp s x co
  exact ⟨_,hv,fun y hy => project_ext T hp s (fun a => (hy a).trans (hv a).symm)⟩

theorem integral_basis : Bijective (fun v : Fin (width hp s) → T.Limit =>
    evaluate T hp s (shortSeries (width hp s) v)) := by
  have ord (i : ℕ) := (criticalFactor_ramified hp s).order (T.co.drop hp.pos i).nil
  constructor
  · intro x y eq
    have zero : evaluate T hp s (shortSeries (width hp s) x-shortSeries (width hp s) y) = 0 :=
      by rw [map_sub,sub_eq_zero]; exact eq
    funext j
    apply T.limit_ext
    intro a
    have dv := (detects_zero T hp s _).mp zero a
    rw [map_sub,short_map,short_map] at dv
    have e := (cut_eq _ _ _).mpr dv
    have h : (fun i => T.proj a (x i)) = fun i => T.proj a (y i) :=
      (short_bijective (T.co.drop hp.pos a).nil (ord a)).1 e
    exact congrFun h j
  · intro x
    obtain ⟨v,hv⟩ := lift_short T hp s (fun a => project T hp s a x)
      (fun a => project_comp T hp s a x)
    exact ⟨v,project_ext T hp s hv⟩

theorem power_basis : Bijective (fun v : Fin (width hp s) → T.Limit =>
    ∑ j, includeCoeff T hp s (v j) * parameter T hp s ^ j.val) := by
  have b := integral_basis T hp s
  simp only [cycle_expand,map_sum,map_mul,map_pow] at b
  exact b

theorem eval_prefix (z : PowerSeries T.Limit) (n : ℕ) :
    parameter T hp s ^ n ∣ evaluate T hp s z -
      ∑ j : Fin n, includeCoeff T hp s (coeff j.val z) * parameter T hp s ^ j.val := by
  have dv : X^n ∣ z-shortSeries n (fun j => coeff j.val z) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,sub_eq_zero]
    exact (low_short (fun j : Fin n => coeff j.val z) ⟨i,hi⟩).symm
  have e := map_dvd (evaluate T hp s) dv
  simp only [cycle_expand,map_sub,map_sum,map_mul,map_pow] at e
  exact e

theorem project_kernel (a : ℕ) (x : RingAt T hp s) :
    project T hp s a x = 0 ↔ (p:RingAt T hp s)^a ∣ x := by
  constructor
  · obtain ⟨v,rfl⟩ := (integral_basis T hp s).2 x
    intro e
    change project T hp s a (evaluate T hp s (shortSeries (width hp s) v)) = 0 at e
    rw [project_eval,short_map] at e
    have bij := short_bijective (T.co.drop hp.pos a).nil
      ((criticalFactor_ramified hp s).order (T.co.drop hp.pos a).nil)
    have zero : (fun j => T.proj a (v j)) = 0 := bij.1 (e.trans (map_zero _).symm)
    choose w hw using fun j => (T.proj_kernel hp a (v j)).mp (congrFun zero j)
    have eq : v = p^a • w := by
      funext j
      rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,← hw]
    refine ⟨evaluate T hp s (shortSeries _ w),?_⟩
    change evaluate T hp s (shortSeries _ v) = _
    rw [eq,map_nsmul,nsmul_eq_mul,Nat.cast_pow,map_mul,map_pow,map_natCast]
  · rintro ⟨v,rfl⟩
    have ep : (p:Level T hp s a)^a = 0 := by
      have eq := congrArg ((blockMap (criticalFactor hp s)).comp PowerSeries.C)
        (T.co.drop hp.pos a).nil
      rwa [map_pow,map_natCast,map_zero] at eq
    rw [map_mul,map_pow,map_natCast,ep,zero_mul]

theorem project_parameter (a : ℕ) (x : RingAt T hp s) :
    project T hp s a x = 0 ↔ parameter T hp s ^ (a * width hp s) ∣ x := by
  obtain ⟨u,hu,eu⟩ := p_relation T hp s
  rw [project_kernel,eu,mul_pow,(hu.pow a).mul_left_dvd,← pow_mul,Nat.mul_comm a]

theorem complete_digits : LiftRealization.CompleteDigits p (RingAt T hp s) := by
  intro u step
  choose v hv using step
  have co (a : ℕ) : down T hp s a (project T hp s (a+1) (u (a+1))) =
      project T hp s a (u a) := by
    rw [project_comp,← sub_eq_zero,← map_sub,project_kernel,hv,add_sub_cancel_left,
      nsmul_eq_mul,Nat.cast_pow]
    exact dvd_mul_right _ _
  obtain ⟨z,hz,_⟩ := inverse_limit T hp s (fun a => project T hp s a (u a)) co
  refine ⟨z,?_⟩
  intro n
  have eq : project T hp s n (z-u n) = 0 := by rw [map_sub,sub_eq_zero,hz]
  obtain ⟨t,ht⟩ := (project_kernel T hp s n _).mp eq
  exact ⟨t,by rw [nsmul_eq_mul,Nat.cast_pow,← ht,add_sub_cancel]⟩

theorem eval_unique (z : PowerSeries T.Limit) (x : RingAt T hp s)
    (h : ∀ n : ℕ, parameter T hp s ^ n ∣ x -
      ∑ j : Fin n, includeCoeff T hp s (coeff j.val z) * parameter T hp s ^ j.val) :
    x = evaluate T hp s z := by
  apply sub_eq_zero.mp
  apply parameter_separated T hp s
  intro n
  simpa only [sub_sub_sub_cancel_right] using dvd_sub (h n) (eval_prefix T hp s z n)

theorem order_unique {x : RingAt T hp s} {M N : Option ℕ}
    (h : HasOrder T hp s x M) (k : HasOrder T hp s x N) : M = N := by
  obtain ⟨z,rfl⟩ := evaluation_surjective T hp s x
  exact (hasOrder_to_depth T hp s z h).unique (hasOrder_to_depth T hp s z k)
    (T.co.drop hp.pos) hp T.hf (width_pos hp s) (fun _i => criticalFactor_ramified hp s)

/-- The integer valuation normalized at xi-1. None represents infinity. -/
def valuation (x : RingAt T hp s) : Option ℕ := (hasOrder_exists T hp s x).choose

theorem valuation_iff (x : RingAt T hp s) (M : Option ℕ) :
    valuation T hp s x = M ↔ HasOrder T hp s x M := by
  have h : HasOrder T hp s x (valuation T hp s x) := (hasOrder_exists T hp s x).choose_spec
  exact ⟨fun eq => eq ▸ h,fun k => order_unique T hp s h k⟩

theorem valuation_infinite (x : RingAt T hp s) :
    valuation T hp s x = none ↔ x = 0 :=
  valuation_iff T hp s x none

theorem valuation_parameter : valuation T hp s (parameter T hp s) = some 1 :=
  (valuation_iff T hp s _ _).mpr (parameter_order T hp s)

theorem valuation_prime : valuation T hp s (p:RingAt T hp s) = some (width hp s) :=
  (valuation_iff T hp s _ _).mpr (order_prime T hp s)

theorem valuation_mul (x y : RingAt T hp s) :
    valuation T hp s (x*y) =
      (valuation T hp s x).bind (fun m => (valuation T hp s y).map (m+·)) := by
  rw [valuation_iff]
  cases hx : valuation T hp s x with
  | none =>
    rw [(valuation_infinite T hp s x).mp hx,zero_mul]
    rfl
  | some m =>
    cases hy : valuation T hp s y with
    | none =>
      rw [(valuation_infinite T hp s y).mp hy,mul_zero]
      rfl
    | some n =>
      obtain ⟨u,hu,eu⟩ := (valuation_iff T hp s x _).mp hx
      obtain ⟨v,hv,ev⟩ := (valuation_iff T hp s y _).mp hy
      change HasOrder T hp s (x*y) (some (m+n))
      exact ⟨u*v,hu.mul hv,by rw [eu,ev,pow_add]; ring⟩

theorem valuation_test (x : RingAt T hp s) (n : ℕ) :
    n ≤ (valuation T hp s x).getD n ↔ parameter T hp s^n ∣ x :=
  (hasOrder_spec T hp s ((valuation_iff T hp s x _).mp rfl) n).symm

theorem valuation_add (x y : RingAt T hp s) (n : ℕ)
    (hx : n ≤ (valuation T hp s x).getD n) (hy : n ≤ (valuation T hp s y).getD n) :
    n ≤ (valuation T hp s (x+y)).getD n :=
  (valuation_test T hp s _ n).mpr (dvd_add ((valuation_test T hp s _ n).mp hx)
    ((valuation_test T hp s _ n).mp hy))

/-- Critical input for Theorem 3.2 interpreted in characteristic zero.
    Here s is the manuscript's rho. -/
theorem seed_valuation {U : ∀ i, PowerSeries (T.R i)}
    (co : ∀ i, PowerSeries.map (T.π i) (U (i+1)) = U i)
    {k e : ℕ} {xs ys : List (Option ℕ)} {M : Option ℕ}
    (seed : TwistSeed hp T.f k e s U xs ys M) (high : (p-1)*p^s ≤ e) :
    valuation T hp s (evaluate T hp s (twistSeries (assemble T U co) k)) = M :=
  (valuation_iff T hp s _ _).mpr ((twist_order T hp s U co k M).mp (seed.2.2.2 high).2.1)

/-! At the origin c is the ordinary p-adic valuation in the coefficient
    ring. In particular c=1 is precisely the check at precision two. -/

def originOrder (U : PowerSeries T.Limit) : Option ℕ :=
  scalarDepth (fun i => T.proj i (constantCoeff U-1))

include hp in
theorem origin_test (U : PowerSeries T.Limit) (n : ℕ) :
    (p:T.Limit)^n ∣ constantCoeff U-1 ↔ n ≤ (originOrder T U).getD n :=
  T.limit_depth hp _ _

include hp in
theorem origin_one (U : PowerSeries T.Limit) (near : (p:T.Limit) ∣ constantCoeff U-1) :
    originOrder T U = some 1 ↔ constantCoeff (PowerSeries.map (T.proj 2) U) ≠ 1 := by
  have one := (origin_test T hp U 1).mp (by rwa [pow_one])
  have two := (T.proj_kernel hp 2 _).trans (origin_test T hp U 2)
  rw [map_sub,sub_eq_zero,map_one,← coeff_zero_eq_constantCoeff_apply,← coeff_map,
    coeff_zero_eq_constantCoeff_apply] at two
  rw [ne_eq,two]
  cases h : originOrder T U with
  | none => simp
  | some n =>
    rw [h,Option.getD_some] at one
    rw [Option.getD_some,Option.some.injEq]
    omega

theorem origin_assemble (U : ∀ i, PowerSeries (T.R i))
    (co : ∀ a, PowerSeries.map (T.π a) (U (a+1)) = U a) :
    originOrder T (assemble T U co) = scalarDepth (fun i => constantCoeff (U i)-1) := by
  unfold originOrder
  congr 1
  funext i
  rw [map_sub,map_one,← coeff_zero_eq_constantCoeff_apply,← coeff_map,assemble_proj,
    coeff_zero_eq_constantCoeff_apply]

section
variable {I : Type*} [Fintype I] [DecidableEq I]

def finiteMatrix (A : Matrix I I (Polynomial (PowerSeries T.Limit))) (a : ℕ) :
    Matrix I I (Polynomial (PowerSeries (T.R a))) :=
  (Polynomial.mapRingHom (PowerSeries.map (T.proj a))).mapMatrix A

theorem finite_det (A : Matrix I I (Polynomial (PowerSeries T.Limit))) (a : ℕ) :
    (finiteMatrix T A a).det = A.det.map (PowerSeries.map (T.proj a)) := by
  rw [finiteMatrix,← RingHom.map_det]
  rfl

theorem finite_comp (A : Matrix I I (Polynomial (PowerSeries T.Limit))) (a : ℕ) :
    (finiteMatrix T A (a+1)).det.map (PowerSeries.map (T.π a)) =
      (finiteMatrix T A a).det := by
  rw [finite_det,finite_det]
  ext j
  rw [Polynomial.coeff_map,Polynomial.coeff_map,Polynomial.coeff_map,map_compat]

theorem assembled_root (A : Matrix I I (Polynomial (PowerSeries T.Limit)))
    (U : ∀ i, PowerSeries (T.R i))
    (co : ∀ a, PowerSeries.map (T.π a) (U (a+1)) = U a)
    (zero : ∀ i, (finiteMatrix T A i).det.IsRoot (U i)) :
    A.det.IsRoot (assemble T U co) := by
  apply series_ext T
  intro a
  have h := zero a
  rw [finite_det] at h
  rw [← Polynomial.eval_map_apply,assemble_proj,map_zero]
  exact h

/-- Local normalized matrix form of Theorem 3.2, now over the actual
    characteristic-zero coefficient ring. The evaluation in the critical
    branch uses the primitive root of order p^(rho+1) from root_order. -/
theorem tangent_matrix (odd : p ≠ 2)
    (A : Matrix I I (Polynomial (PowerSeries T.Limit)))
    (zero : constantCoeff ((finiteMatrix T A 1).det.eval 1) = 0)
    (simple : constantCoeff ((finiteMatrix T A 1).det.derivative.eval 1) ≠ 0)
    (rational : ∃ z : T.R 1, z = z^p ∧
      coeff 1 ((finiteMatrix T A 1).det.eval 1) +
        z*constantCoeff ((finiteMatrix T A 1).det.derivative.eval 1) = 0) :
    ∃ U : PowerSeries T.Limit, (p:T.Limit) ∣ constantCoeff U-1 ∧ A.det.IsRoot U ∧
      ∀ b : ℕ, 0 < b → ∃ (k e ρ : ℕ) (xs ys : List (Option ℕ)),
        BestTwist p b (PowerSeries.map T.red U) k e ∧ 2 ≤ e ∧ p^ρ ≤ e ∧ e < p^(ρ+1) ∧
        DeterminantContact p (finiteMatrix T A 1).det (min p e) ∧
        (ρ = 0 → xs.Perm [originOrder T U]) ∧
        (originOrder T U = some 1 → xs.Perm (List.replicate (p^ρ) (some 1))) ∧
        (∀ l f, BestTwist p b (PowerSeries.map T.red U) l f →
          f = e ∧ k ≡ l [MOD p^ρ] ∧ (p^ρ < e → k ≡ l [MOD p^(ρ+1)]) ∧
          TwistSeed hp T.f l e ρ (fun i => PowerSeries.map (T.proj i) U) xs ys
            (valuation T hp ρ (evaluate T hp ρ (twistSeries U k)))) ∧
        (width hp ρ ≤ e → originOrder T U = some 1 →
          let m := valuation T hp ρ (evaluate T hp ρ (twistSeries U k))
          ys = balancedEntries e (m.map (·+p^ρ)) ∧
            (width hp ρ < e → m = some (width hp ρ))) ∧
        ∀ j ≥ b, ∀ a, shiftBlockCount (p^b) (p^j) (finiteMatrix T A (a+1)) =
          p^(T.f*truncMass (a+1) (twistEntries p b j e ρ xs ys)) := by
  obtain ⟨U,co,near,roots,all⟩ := rational_tangent_matrix (T.co.drop hp.pos) hp T.hf
    T.unit odd (finiteMatrix T A) (finite_comp T A) zero simple rational
  have dv : (p:T.Limit) ∣ constantCoeff (assemble T U co)-1 := by
    apply (T.red_kernel hp _).mp
    have one := near 1
    rw [T.residue_p_zero hp,zero_dvd_iff] at one
    rw [map_sub,map_one,← coeff_zero_eq_constantCoeff_apply,Tower.red,← coeff_map,
      assemble_proj,coeff_zero_eq_constantCoeff_apply]
    exact one
  have first := origin_one T hp _ dv
  rw [assemble_proj] at first
  refine ⟨assemble T U co,dv,assembled_root T A U co roots,?_⟩
  intro b hb
  obtain ⟨k,e,ρ,xs,ys,M,best,two,le,lt,contact,choices,terminal⟩ := all b hb
  have seed := (choices k e best).2.2.2.2
  refine ⟨k,e,ρ,xs,ys,?_,two,le,lt,contact,?_,fun e1 => seed.2.2.1 (first.mp e1),
    ?_,?_,terminal⟩
  · rwa [Tower.red,assemble_proj]
  · rw [origin_assemble]
    exact seed.2.1
  · intro l f hl
    rw [Tower.red,assemble_proj] at hl
    obtain ⟨ef,kl,strong,_,base⟩ := choices l f hl
    refine ⟨ef,kl,strong,?_⟩
    simp only [assemble_proj]
    exact ⟨base.1,base.2.1,base.2.2.1,fun high => by
      rw [seed_valuation T hp ρ co seed high]
      exact base.2.2.2 high⟩
  · intro high e1
    rw [seed_valuation T hp ρ co seed high]
    exact (seed.2.2.2 high).2.2.1 (first.mp e1)
end

/-! The choice of primitive root. By first working with polynomials and
    using the integral power basis we can transport the evaluation to
    any domain containing a primitive root, without assuming an analytic
    power-series evaluation map. -/

section
open Polynomial
local notation "Y" => Polynomial.X

def phi : Polynomial T.Limit :=
  ∑ i ∈ Finset.range p, ((1+Y)^(p^s))^i

include hp in
theorem shifted_order (n : ℕ) :
    let P := ((1+Y)^(p^n) - 1 : Polynomial T.Limit)
    P.Monic ∧ P.natDegree = p^n := by
  let _ := T.domain hp
  have m := monic_X_pow_sub_C (1:T.Limit) (pow_pos hp.pos n).ne'
  have eq : ((Y^(p^n) - Polynomial.C (1:T.Limit)).comp (Y + Polynomial.C 1)) =
      (1+Y)^(p^n) - 1 := by
    rw [sub_comp,pow_comp,X_comp,C_comp,map_one,add_comm]
  dsimp only
  rw [← eq]
  exact ⟨m.comp_X_add_C 1, by rw [natDegree_comp,natDegree_X_pow_sub_C,
    natDegree_X_add_C,mul_one]⟩

theorem phi_monic : (phi T s).Monic ∧ (phi T s).degree = ↑(width hp s) := by
  let _ := T.domain hp
  have eq : phi T s * ((1+Y)^(p^s)-1) = (1+Y)^(p^(s+1))-1 := by
    rw [phi,geom_sum_mul,← pow_mul,pow_succ]
  obtain ⟨m,d⟩ := shifted_order T hp s
  obtain ⟨m',d'⟩ := shifted_order T hp (s+1)
  have mon := m.of_mul_monic_right (eq.symm ▸ m')
  have hw : width hp s + p^s = p^(s+1) := by
    rw [width,← Nat.succ_mul,show (p-1).succ = p by have := hp.pos; omega,pow_succ']
  refine ⟨mon,?_⟩
  have e := congrArg Polynomial.natDegree eq
  rw [mon.natDegree_mul m,d,d',← hw] at e
  rw [degree_eq_natDegree mon.ne_zero,Nat.add_right_cancel e]

def polyEval : Polynomial T.Limit →+* RingAt T hp s :=
  Polynomial.eval₂RingHom (includeCoeff T hp s) (parameter T hp s)

theorem poly_short (v : Fin (width hp s) → T.Limit) :
    polyEval T hp s (MonicExtension.low v) =
      ∑ j, includeCoeff T hp s (v j) * parameter T hp s ^ j.val := by
  simp only [MonicExtension.low,polyEval,map_sum,map_mul,map_pow,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C,Polynomial.eval₂_X]

theorem poly_onto : Surjective (polyEval T hp s) := by
  intro x
  obtain ⟨v,hv⟩ := (power_basis T hp s).2 x
  exact ⟨MonicExtension.low v,(poly_short T hp s v).trans hv⟩

include hp in
theorem phi_zero {B : Type*} [CommRing B] [IsDomain B] (f : T.Limit →+* B) (ξ : B)
    (h : orderOf ξ = p^(s+1)) :
    Polynomial.eval₂RingHom f (ξ-1) (phi T s) = 0 := by
  have ne : ξ^(p^s) ≠ 1 := by
    rw [ne_eq,← orderOf_dvd_iff_pow_eq_one,h,Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    exact Nat.not_succ_le_self s
  have eq : ξ^(p^(s+1)) = 1 := by rw [← h,pow_orderOf_eq_one]
  unfold phi
  rw [map_sum]
  simp only [map_pow,map_add,map_one,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,add_sub_cancel]
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  rw [geom_sum_mul,← pow_mul,← pow_succ,eq,sub_self,zero_mul]

theorem poly_kernel (P : Polynomial T.Limit) (h : polyEval T hp s P = 0) :
    phi T s ∣ P := by
  let _ := domain T hp s
  let _ := T.domain hp
  obtain ⟨mon,deg⟩ := phi_monic T hp s
  have he := phi_zero T hp s (includeCoeff T hp s) _ (root_order T hp s)
  rw [root,add_sub_cancel_left] at he
  change polyEval T hp s (phi T s) = 0 at he
  let Q := P %ₘ phi T s
  have short : Q.degree < ↑(width hp s) := deg ▸ degree_modByMonic_lt P mon
  have ev : polyEval T hp s Q = 0 := by
    rw [show Q = _ from modByMonic_eq_sub_mul_div P (phi T s),map_sub,map_mul,he,h,zero_mul,sub_zero]
  let v := fun i : Fin (width hp s) => Q.coeff i.val
  have low : MonicExtension.low v = Q := MonicExtension.low_recover _ short
  have vz : v = 0 := by
    apply (power_basis T hp s).1
    change (∑ j, includeCoeff T hp s (v j) * parameter T hp s ^ j.val) = _
    rw [← poly_short,low,ev]
    simp
  apply (modByMonic_eq_zero_iff_dvd mon).mp
  change Q = 0
  rw [← low,vz]
  simp [MonicExtension.low]

theorem primitive_extension {B : Type*} [CommRing B] [IsDomain B]
    (f : T.Limit →+* B) (ξ : B) (h : orderOf ξ = p^(s+1)) :
    ∃ g : RingAt T hp s →+* B, g (parameter T hp s) = ξ-1 ∧
      ∀ a, g (includeCoeff T hp s a) = f a := by
  let F := polyEval T hp s
  let G := Polynomial.eval₂RingHom f (ξ-1)
  have sub : RingHom.ker F ≤ RingHom.ker G := by
    intro P e
    obtain ⟨Q,hQ⟩ := poly_kernel T hp s P e
    change G P = 0
    have kill : G (phi T s) = 0 := phi_zero T hp s f ξ h
    rw [hQ,map_mul,kill,zero_mul]
  have sur : Surjective F := poly_onto T hp s
  let g := F.liftOfSurjective sur ⟨G,sub⟩
  have comp (P : Polynomial T.Limit) : g (F P) = G P :=
    F.liftOfRightInverse_comp_apply _ (rightInverse_surjInv sur) ⟨G,sub⟩ P
  refine ⟨g,?_,?_⟩
  · simpa only [F,polyEval,G,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X] using comp Y
  · intro a
    simpa only [F,polyEval,G,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] using comp (Polynomial.C a)
end

/-- In any domain containing a primitive root, the series converges
    in the explicit sense of congruences of all partial sums. Its value
    has the same unit-times-power factorization. -/
theorem primitive_evaluation {B : Type*} [CommRing B] [IsDomain B]
    (f : T.Limit →+* B) (ξ : B) (h : orderOf ξ = p^(s+1)) (z : PowerSeries T.Limit) :
    ∃ x : B,
      (∀ n : ℕ, (ξ-1)^n ∣ x - ∑ j : Fin n, f (coeff j.val z) * (ξ-1)^j.val) ∧
      (match valuation T hp s (evaluate T hp s z) with
       | none => x = 0
       | some m => ∃ u, IsUnit u ∧ x = u*(ξ-1)^m) := by
  obtain ⟨g,eg,cg⟩ := primitive_extension T hp s f ξ h
  refine ⟨g (evaluate T hp s z),?_,?_⟩
  · intro n
    have dv := map_dvd g (eval_prefix T hp s z n)
    simpa only [map_pow,map_sub,map_sum,map_mul,cg,eg] using dv
  · cases he : valuation T hp s (evaluate T hp s z) with
    | none =>
      rw [(valuation_infinite T hp s _).mp he,map_zero]
    | some m =>
      obtain ⟨u,hu,eu⟩ := (valuation_iff T hp s _ _).mp he
      exact ⟨g u,hu.map _,by rw [eu,map_mul,map_pow,eg]⟩

/-- In a separated target the partial sums determine a unique value.
    The order read from that value agrees with our internal valuation. -/
theorem primitive_order {B : Type*} [CommRing B] [IsDomain B]
    (f : T.Limit →+* B) (ξ : B) (h : orderOf ξ = p^(s+1))
    (sep : ∀ y : B, (∀ n : ℕ, (ξ-1)^n ∣ y) → y = 0)
    (z : PowerSeries T.Limit) (x : B)
    (limit : ∀ n : ℕ, (ξ-1)^n ∣ x - ∑ j : Fin n, f (coeff j.val z) * (ξ-1)^j.val)
    (n : ℕ) :
    (ξ-1)^n ∣ x ↔ n ≤ (valuation T hp s (evaluate T hp s z)).getD n := by
  obtain ⟨y,ey,hy⟩ := primitive_evaluation T hp s f ξ h z
  have eq : x = y := by
    apply sub_eq_zero.mp
    apply sep
    intro i
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (limit i) (ey i)
  rw [eq]
  have ne : ξ-1 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e,orderOf_one] at h
    exact (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero s)).ne h
  cases hv : valuation T hp s (evaluate T hp s z) with
  | none =>
    rw [hv] at hy
    change y = 0 at hy
    simp [hy]
  | some k =>
    rw [hv] at hy
    obtain ⟨u,hu,eu⟩ := hy
    rw [eu,hu.dvd_mul_left,Option.getD_some]
    refine ⟨?_,fun le => pow_dvd_pow _ le⟩
    intro dv
    by_contra lt
    obtain ⟨v,ev⟩ := dvd_trans (pow_dvd_pow (ξ-1) (show k+1 ≤ n by omega)) dv
    have one : (ξ-1)*v = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero k ne)
      rw [← mul_assoc,← pow_succ,← ev,mul_one]
    exact one_ne_zero (sep 1 (fun j => ⟨v^j,by rw [← mul_pow,one,one_pow]⟩))

/-! Two initial values from the examples after Theorem 3.2. -/

include hp in
theorem best_untwisted {b e : ℕ} (U : PowerSeries (T.R 1)) (hb : s < b)
    (lo : p^s < e) (hi : e < p^(s+1)) (d : X^e ∣ U-1)
    (ne : coeff e (U-1) ≠ 0) : BestTwist p b U 0 e := by
  let _ := T.field.nontrivial
  have le := hi.le.trans (Nat.pow_le_pow_right hp.pos hb)
  refine ⟨pow_pos hp.pos _,le,by rwa [pow_zero],?_⟩
  intro l _ n _ dv
  by_contra lt
  have en : e < n := by omega
  have diff := dvd_sub d (dvd_trans (pow_dvd_pow _ en.le) dv)
  rw [sub_sub_sub_cancel_left] at diff
  have cong : l ≡ 0 [MOD p^(s+1)] := by
    apply charp_power_congr hp (T.residue_p_zero hp) (e := e) (R := T.R 1)
    · rwa [pow_zero]
    · intro t ht
      exact Nat.lt_of_not_ge fun le' => lo.not_ge (ht.trans (Nat.pow_le_pow_right hp.pos le'))
  have div := power_congr (R := T.R 1) cong
  rw [charp_X hp (T.residue_p_zero hp),pow_zero] at div
  have next := dvd_add (dvd_trans (pow_dvd_pow _ en) dv) (dvd_trans (pow_dvd_pow _ hi) div)
  rw [sub_add_sub_cancel] at next
  exact ne (X_pow_dvd_iff.mp next _ (Nat.lt_succ_self _))

include hp in
theorem origin_p (U : PowerSeries T.Limit) (h : constantCoeff U-1 = p) :
    originOrder T U = some 1 := by
  let _ := T.domain hp
  let _ := T.field.nontrivial
  apply (origin_one T hp U (by rw [h])).mpr
  intro eq
  have bad : (p:T.Limit)^2 ∣ (p:T.Limit) := by
    rw [← T.proj_kernel hp,← h,map_sub,map_one,sub_eq_zero,
      ← coeff_zero_eq_constantCoeff_apply,← coeff_map,coeff_zero_eq_constantCoeff_apply,eq]
  obtain ⟨v,hv⟩ := bad
  have one : 1 = (p:T.Limit)*v := by
    apply mul_left_cancel₀ (T.p_ne hp)
    rw [mul_one,← mul_assoc,← sq]
    exact hv
  have res := congrArg T.red one
  rw [map_one,map_mul,map_natCast,T.residue_p_zero hp,zero_mul] at res
  exact one_ne_zero res

def perturb : Option ℕ → PowerSeries T.Limit
  | none => 0
  | some m => X^m

abbrev boundary (M : Option ℕ) := 1+relation T hp s+perturb T M

theorem boundary_example (odd : p ≠ 2) (M : Option ℕ)
    (hm : width hp s ≤ M.getD (width hp s)) {b : ℕ} (hb : s < b) :
    let V := boundary T hp s M
    BestTwist p b (PowerSeries.map T.red V) 0 (width hp s) ∧
      originOrder T V = some 1 ∧ valuation T hp s (evaluate T hp s (V-1)) = M := by
  let _ := T.field.nontrivial
  let _ : CharP (T.R 1) p := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  have lo := (high_contact_bounds hp odd s (e := width hp s) le_rfl).1
  have hi : width hp s < p^(s+1) := by
    rw [width,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp.pos Nat.one_pos) (pow_pos hp.pos _)
  have co : constantCoeff (perturb T M) = 0 := by
    cases M with
    | none => exact map_zero _
    | some m =>
      have h : 0 < m := (width_pos hp s).trans_le hm
      rw [perturb,map_pow,constantCoeff_X,zero_pow h.ne']
  have eq : PowerSeries.map T.red (relation T hp s) = X^(width hp s) := by
    have hz : (p:PowerSeries (T.R 1)) = 0 := by
      simpa only [map_natCast,map_zero] using congrArg PowerSeries.C (T.residue_p_zero hp)
    rw [Tower.red,relation_proj]
    simp only [criticalFactor,hz,zero_mul,add_zero,width]
  dsimp only [boundary]
  refine ⟨?_,?_,?_⟩
  · rw [map_add,map_add,map_one,eq]
    apply best_untwisted T hp s _ hb lo hi
    · rw [add_assoc,add_sub_cancel_left]
      apply dvd_add dvd_rfl
      cases M with
      | none => rw [perturb,map_zero]; exact dvd_zero _
      | some m => rw [perturb,map_pow,map_X]; exact pow_dvd_pow _ hm
    · rw [add_assoc,add_sub_cancel_left,map_add,coeff_X_pow,ite_eq_left rfl]
      cases M with
      | none => simp [perturb]
      | some m =>
        rw [perturb,map_pow,map_X,coeff_X_pow]
        split
        · rw [one_add_one_eq_two,show (2:T.R 1) = (↑(2:ℕ)) by simp,
            Ne,CharP.cast_eq_zero_iff (T.R 1) p]
          exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)
        · simp
  · apply origin_p T hp
    rw [map_add,map_add,co,add_zero,map_one,add_sub_cancel_left,relation_geometric]
    simp
  · have zero : evaluate T hp s (relation T hp s) = 0 :=
      (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
    rw [add_assoc,add_sub_cancel_left,map_add,zero,zero_add,valuation_iff]
    cases M with
    | none => exact map_zero _
    | some m => exact ⟨1,isUnit_one,by rw [perturb,map_pow,one_mul]⟩

/-- All critical exponents, obtained directly from the valuation when
    c=1, including the case of an infinite evaluation order. -/
theorem critical_profile (odd : p ≠ 2) (U : PowerSeries T.Limit) {k e b : ℕ}
    (best : BestTwist p b (PowerSeries.map T.red U) k e)
    (high : width hp s ≤ e) (lt : e < p^(s+1))
    (c : originOrder T U = some 1) (j : ℕ) (bj : b ≤ j) :
    let m := valuation T hp s (evaluate T hp s (twistSeries U k))
    (width hp s < e → m = some (width hp s)) ∧
      KernelProfile p T.f (p^b)
        (fun i => blockCount (iterLift p X b) ((PowerSeries.map (T.proj i) U)^(p^j)-1))
        (twistEntries p b j e s (List.replicate (p^s) (some 1))
          (balancedEntries e (m.map (·+p^s)))) := by
  let W := fun i => PowerSeries.map (T.proj i) U
  have co : ∀ a, PowerSeries.map (T.π a) (W (a+1)) = W a := map_compat T U
  have le := (high_contact_bounds hp odd s high).1.le
  obtain ⟨xs,ys,M,base⟩ := twist_seed_exists (T.co.drop hp.pos) hp T.hf T.unit odd co best le lt
  have eq : assemble T W co = U := by
    apply series_ext T
    intro i
    rw [assemble_proj]
  have val := seed_valuation T hp s co base high
  rw [eq] at val
  have dv : (p:T.Limit) ∣ constantCoeff U-1 := by
    rw [← pow_one (p:T.Limit),origin_test T hp U 1,c]
    rfl
  have low := (origin_one T hp U dv).mp c
  obtain ⟨seed,above⟩ := (base.2.2.2 high).2.2.1 low
  have ker := base.endpoint (T.co.drop hp.pos) hp T.hf T.unit odd co best le lt bj
  dsimp only
  rw [val,← seed]
  refine ⟨above,?_⟩
  unfold twistEntries at ker ⊢
  rw [ite_eq_left high] at ker ⊢
  exact ker

theorem ternary_example (S : Tower 3) :
    let V : PowerSeries S.Limit := 4+X^7
    BestTwist 3 2 (PowerSeries.map S.red V) 0 7 ∧
    originOrder S V = some 1 ∧
    valuation S Nat.prime_three 1 (evaluate S Nat.prime_three 1 (V-1)) = some 6 ∧
    KernelProfile 3 S.f 9
      (fun i => blockCount (iterLift 3 X 2) ((PowerSeries.map (S.proj i) V)^9-1))
      [some 2,some 2,some 3,some 3,some 3,some 3,some 3,some 4,some 4] := by
  let _ := S.field.nontrivial
  let V : PowerSeries S.Limit := 4+X^7
  have c : originOrder S V = some 1 := by
    apply origin_p S Nat.prime_three
    rw [show V = 4+X^7 from rfl,map_add,map_pow,map_ofNat,constantCoeff_X]
    ring
  have e : PowerSeries.map S.red V - 1 = X^7 := by
    have z : (3:PowerSeries (S.R 1)) = 0 := by
      simpa only [map_natCast,map_zero,Nat.cast_ofNat,map_ofNat] using
        congrArg PowerSeries.C (S.residue_p_zero Nat.prime_three)
    simp only [V,map_add,map_pow,map_X,map_ofNat]
    calc
      _ = X^7 + (3:PowerSeries (S.R 1)) := by ring
      _ = _ := by rw [z,add_zero]
  have b : BestTwist 3 2 (PowerSeries.map S.red V) 0 7 := by
    apply best_untwisted S Nat.prime_three 1 _ (by decide) (by decide) (by decide)
    · rw [e]
    · simp [e,coeff_X_pow]
  obtain ⟨h,k⟩ := critical_profile S Nat.prime_three 1 (by decide) V b (by decide)
    (by decide) c 2 le_rfl
  have tw : twistSeries V 0 = V-1 := by simpa using (twist_sub V 0).symm
  have m := h (by decide)
  rw [m] at k
  rw [tw] at m
  exact ⟨b,c,m,k⟩

theorem ternary_ordinary :
    let ys := shiftEntries 1 (contactStep 3 7 9 (List.replicate 3 (some 1)))
    ys = [some 2,some 2,some 3,some 3,some 3,some 3,some 4,some 4,some 4] ∧
      truncMass 4 ys = 28 ∧
      truncMass 4 [some 2,some 2,some 3,some 3,some 3,some 3,some 3,some 4,some 4] = 27 :=
  by decide

/-- The polynomial symbol P(X)=V(X-1) gives precisely this branch
    in the chart X=1+x, Y=T. -/
theorem boundary_symbol (M : Option ℕ) :
    let P : Polynomial T.Limit :=
      1 + (∑ i ∈ Finset.range p, (Polynomial.X^(p^s))^i) +
        M.elim 0 (fun m => (Polynomial.X-1)^m)
    theta 1 P = boundary T hp s M := by
  dsimp only [boundary]
  rw [relation_geometric]
  cases M <;> simp [map_sum,theta_X,perturb]

theorem ternary_symbol (S : Tower 3) :
    theta (1:S.Limit) (4+(Polynomial.X-1)^7) = 4+X^7 := by
  rw [map_add,map_pow,map_sub,theta_X,map_one,map_one,map_ofNat,one_mul,add_sub_cancel_left]

theorem symbol_root {R : Type} [CommRing R] (P : Polynomial R) :
    normalize (1:R) 1 (Polynomial.X - Polynomial.C P) =
      Polynomial.X - Polynomial.C (theta 1 P) := by
  rw [normalize_comp,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.sub_comp,
    Polynomial.X_comp,Polynomial.C_comp,map_one,map_one,one_mul]

end
end Ducci.CyclotomicDepth
