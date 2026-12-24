module
public import DiagonalStep

@[expose] public section
namespace Ducci.FiniteStart
noncomputable section

open Grid PowerSeries Function
variable {p : ℕ} (T : Tower p) (hp : Nat.Prime p)

/-! The two inputs are unrestricted integral power series. A width is
    required only for the first one. Counts use the residue degree of T. -/

abbrev atLevel (h : PowerSeries T.Limit) (a : ℕ) := PowerSeries.map (T.proj a) h

abbrev Profile (w : ℕ) (h z : PowerSeries T.Limit) (xs : List (Option ℕ)) :=
  DiagonalStep.profile T w (atLevel T h) (atLevel T z) xs

variable {a w m n : ℕ} {h z : PowerSeries T.Limit} {xs ys : List (Option ℕ)}

include hp in
theorem width_iff (h : PowerSeries T.Limit) (w : ℕ) :
    InitialOrder (p:T.Limit) w h ↔ (PowerSeries.map T.red h).order = w := by
  rw [DiagonalStep.order_iff T hp,order_eq_nat]

include hp in
theorem initial_width (hn : (PowerSeries.map T.red h).order < ⊤) :
    ∃! w : ℕ, InitialOrder (p:T.Limit) w h := by
  simp only [width_iff T hp]
  exact ⟨_,(ENat.natCast_toNat hn.ne).symm,fun _ e => by rw [e]; simp⟩

include hp in
theorem profile_exists (oh : InitialOrder (p:T.Limit) w h) (z : PowerSeries T.Limit) :
    ∃ xs, Profile T w h z xs :=
  block_profile_exists (h := atLevel T h) (z := atLevel T z)
    (T.co.drop hp.pos) hp T.hf T.unit (fun a => oh.project (T.proj a) h)
    (CyclotomicDepth.map_compat T h) (CyclotomicDepth.map_compat T z)

include hp in
theorem mass_of_count (pr : Profile T w h z xs)
    (e : blockCount (atLevel T h a) (atLevel T z a) = p^(T.f*m)) :
    m = truncMass a xs :=
  Nat.eq_of_mul_eq_mul_left T.hf (Nat.pow_right_injective hp.two_le (e.symm.trans (pr.2 a)))

include hp in
/-- The nonzero residue of a short series has strictly smaller order.
    If the residue vanishes, division by p still gives a short series. -/
theorem remainder_test (r : Fin w → T.Limit) :
    ((PowerSeries.map T.red (shortSeries w r) = 0) ∧
      ∃ u : Fin w → T.Limit, shortSeries w r = (p:PowerSeries T.Limit)*shortSeries w u) ∨
    ((PowerSeries.map T.red (shortSeries w r) ≠ 0) ∧
      ∃ v < w, InitialOrder (p:T.Limit) v (shortSeries w r)) := by
  by_cases hz : PowerSeries.map T.red (shortSeries w r) = 0
  · left
    have dv (j : Fin w) : (p:T.Limit) ∣ r j := by
      rw [← T.red_kernel hp,← low_short r j,← coeff_map,hz,map_zero]
    choose u hu using dv
    have he : r = (p:T.Limit) • u := by funext i; exact hu i
    refine ⟨hz,u,?_⟩
    rw [he,map_smul,Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
  · right
    have e := (ENat.natCast_toNat (order_finite_iff_ne_zero.mpr hz).ne).symm
    refine ⟨hz,_,?_,(width_iff T hp _ _).mpr e⟩
    by_contra hn
    apply coeff_order hz
    rw [coeff_map]
    have hb (i : ℕ) (hi : ¬ i < w) : coeff i (shortSeries w r) = 0 := by simp [shortSeries,hi]
    rw [hb _ hn,map_zero]

/-- Every step records the exact quotient and the unique degree < w
    remainder before passing to the smaller pair of indices. -/
inductive Run (T : Tower p) :
    ℕ → ℕ → PowerSeries T.Limit → PowerSeries T.Limit → ℕ → ℕ → Prop
  | done {w : ℕ} {h z : PowerSeries T.Limit} : Run T 0 w h z 0 0
  | drop {a w m n : ℕ} {h z q : PowerSeries T.Limit} {r u : Fin w → T.Limit}
      (eq : z = h*q + shortSeries w r)
      (zero : PowerSeries.map T.red (shortSeries w r) = 0)
      (divide : shortSeries w r = (p:PowerSeries T.Limit)*shortSeries w u)
      (tail : Run T a w h (shortSeries w u) m n) :
      Run T (a+1) w h z (w+m) (n+1)
  | swap {a w v m n : ℕ} {h z q : PowerSeries T.Limit} {r : Fin w → T.Limit}
      (eq : z = h*q + shortSeries w r)
      (nonzero : PowerSeries.map T.red (shortSeries w r) ≠ 0)
      (lt : v < w) (ord : InitialOrder (p:T.Limit) v (shortSeries w r))
      (tail : Run T (a+1) v (shortSeries w r) h m n) :
      Run T (a+1) w h z m (n+1)

include hp in
theorem run_exists (oh : InitialOrder (p:T.Limit) w h) (z : PowerSeries T.Limit) (a : ℕ) :
    ∃ m n, Run T a w h z m n := by
  suffices aux : ∀ k a w, a+w ≤ k → ∀ h z : PowerSeries T.Limit,
      InitialOrder (p:T.Limit) w h → ∃ m n, Run T a w h z m n from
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
    obtain ⟨⟨q,r⟩,eq,_⟩ := DiagonalStep.integral_remainder T hp hf g
    change g = f*q + shortSeries v r at eq
    rcases remainder_test T hp r with ⟨zero,u,div⟩|⟨nz,l,lt,ord⟩
    · obtain ⟨m,n,tr⟩ := ih i v (by omega) f (shortSeries v u) hf
      exact ⟨_,_,.drop eq zero div tr⟩
    · obtain ⟨m,n,tr⟩ := ih (i+1) l (by omega) _ f ord
      exact ⟨_,_,.swap eq nz lt ord tr⟩

theorem Run.project (tr : Run T a w h z m n) :
    KernelTrace p T.π a w (atLevel T h a) (atLevel T z a) m n := by
  induction tr with
  | done => exact .done
  | @drop i k b j f g q r u eq zero div tail ih =>
    refine .drop (D := atLevel T (shortSeries k u) (i+1)) ?_ ?_
    · exact ⟨atLevel T q (i+1),by rw [eq,div]; simp only [atLevel,map_add,map_mul,
        map_natCast,add_sub_cancel_right]⟩
    · unfold atLevel
      rw [CyclotomicDepth.map_compat,CyclotomicDepth.map_compat]
      exact ih
  | @swap i k v b j f g q r eq nz lt ord tail ih =>
    refine .swap lt ?_ (ord.project (T.proj (i+1)) _) ih
    exact ⟨atLevel T q (i+1),by rw [eq]; simp only [atLevel,map_add,map_mul,
      add_sub_cancel_right]⟩

include hp in
theorem Run.sound (tr : Run T a w h z m n) (oh : InitialOrder (p:T.Limit) w h)
    (pr : Profile T w h z xs) : m = truncMass a xs ∧ n ≤ a+w ∧ m ≤ a*w := by
  obtain ⟨e,steps,bnd⟩ := (Run.project T tr).sound (T.co.drop hp.pos) hp.pos
    (oh.project (T.proj a) h)
  exact ⟨mass_of_count T hp pr e,steps,bnd⟩

/-! The two exact recurrences, including the effect of multiplication
    by p on the untruncated list and the precision of the quotient. -/

variable {u t : PowerSeries T.Limit} {v : ℕ}

include hp in
theorem drop_profile (oh : InitialOrder (p:T.Limit) w h)
    (div : h ∣ z - (p:PowerSeries T.Limit)*u) (py : Profile T w h u ys) :
    Profile T w h z (raiseEntries ys) := by
  refine KernelProfile.bump py (blockCount_zero_precision (T.co.drop hp.pos 0) _ _) ?_
  intro i
  have e := block_project_associate (T.proj (i+1)) (h := h) (l := z)
    (z := (p:PowerSeries T.Limit)*u) 1 isUnit_one (by simpa using div)
  unfold atLevel
  rw [e,map_mul,map_natCast,(T.co.drop hp.pos i).lift hp.pos (oh.project _ _),
    CyclotomicDepth.map_compat,CyclotomicDepth.map_compat]

include hp in
theorem content_step (oh : InitialOrder (p:T.Limit) w h)
    (div : h ∣ z - (p:PowerSeries T.Limit)*u)
    (px : Profile T w h z xs) (py : Profile T w h u ys) :
    xs.Perm (raiseEntries ys) ∧ ∀ i, truncMass (i+1) xs = w + truncMass i ys := by
  have e := KernelProfile.unique hp.two_le T.hf px (drop_profile T hp oh div py)
  refine ⟨e,fun i => ?_⟩
  rw [← py.1,← raise_mass]
  exact (e.map _).sum_eq

include hp in
theorem exchange_step (oh : InitialOrder (p:T.Limit) w h)
    (dv : h ∣ z - t) (ord : InitialOrder (p:T.Limit) v t)
    (px : Profile T w h z xs) (py : Profile T v t h ys) :
    ∀ i, truncMass i xs = truncMass i ys := by
  intro i
  have e := block_project_associate (T.proj i) (h := h) (l := z) (z := t)
    1 isUnit_one (by simpa using dv)
  have f := block_exchange (T.co.drop hp.pos i).nil (oh.project (T.proj i) _)
    (ord.project (T.proj i) _)
  exact (mass_of_count T hp px ((e.trans f).trans (py.2 i))).symm

include hp in
theorem quotient_precision (a : ℕ) (u t : PowerSeries T.Limit) :
    atLevel T ((p:PowerSeries T.Limit)*u) (a+1) =
      atLevel T ((p:PowerSeries T.Limit)*t) (a+1) ↔ atLevel T u a = atLevel T t a := by
  conv_rhs => rw [← sub_eq_zero]
  rw [← sub_eq_zero,atLevel,atLevel,atLevel,atLevel,
    ← map_sub,← map_sub,← mul_sub,map_mul,map_natCast]
  rw [← CyclotomicDepth.map_compat T (u-t) a]
  constructor
  · intro eq
    apply PowerSeries.ext
    intro i
    rw [coeff_map,map_zero,← (T.co.drop hp.pos a).2.1,← coeff_C_mul,
      map_natCast,eq,map_zero]
  · intro eq
    apply PowerSeries.ext
    intro i
    rw [← map_natCast (PowerSeries.C (R := T.R (a+1))),coeff_C_mul,map_zero,
      (T.co.drop hp.pos a).2.1,← coeff_map,eq,map_zero]

/-! At precision one this gives the nullity for the first residue
    matrix, including z = 0 and the width-zero quotient. -/

include hp in
theorem residue_mass (oh : InitialOrder (p:T.Limit) w h)
    (px : Profile T w h z xs) :
    (truncMass 1 xs : ℕ∞) = min (w : ℕ∞) (PowerSeries.map T.red z).order := by
  have nil := (T.co.drop hp.pos 1).nil
  have card : Nat.card (T.R 1) = p^T.f := by
    simpa using (T.co.drop hp.pos 1).2.2.2.2
  have o := oh.project T.red h
  rcases le_or_gt (w : ℕ∞) (PowerSeries.map T.red z).order with le|lt
  · have dv : PowerSeries.map T.red h ∣ PowerSeries.map T.red z := by
      refine dvd_trans (o.tail_dvd nil) ?_
      rw [one_mul,X_pow_dvd_iff]
      exact fun _ hi => coeff_of_lt_order _ ((ENat.natCast_lt_natCast.mpr hi).trans_le le)
    have count := block_vanish nil _ _ o dv
    rw [card,← pow_mul] at count
    rw [min_eq_left le,← mass_of_count T hp px (a := 1) count]
  · have fin := lt.trans (ENat.natCast_lt_top w)
    obtain ⟨k,ord⟩ := (initial_width T hp fin).exists
    have e := (width_iff T hp z k).mp ord
    have kw := ENat.natCast_lt_natCast.mp (e.symm.trans_lt lt)
    have oz := ord.project T.red z
    have dv : PowerSeries.map T.red z ∣ PowerSeries.map T.red h := by
      refine dvd_trans (oz.tail_dvd nil) ?_
      rw [one_mul,X_pow_dvd_iff]
      exact fun i hi => ((DiagonalStep.order_iff T hp h w).mp oh).2 i (hi.trans kw)
    have count := (block_exchange nil o oz).trans (block_vanish nil _ _ oz dv)
    rw [card,← pow_mul] at count
    rw [min_eq_right lt.le,e,← mass_of_count T hp px (a := 1) count]

/-! The cardinal of the common quotient gives its length normalized
    by the residue cardinal p^f. This uses the actual integral ideal. -/

theorem principal_quotient_card {R : Type*} [CommRing R] (pos : 0 < Nat.card R) (z : R) :
    Nat.card (R ⧸ Ideal.span {z}) = Nat.card {x : R // z*x = 0} := by
  let π := Ideal.Quotient.mk (Ideal.span {z})
  have im : {x : R // π x = 0} ≃ Set.range (fun x : R => x*z) := by
    refine Equiv.subtypeEquivRight (fun x => ?_)
    rw [Ideal.Quotient.eq_zero_iff_dvd]
    exact ⟨fun ⟨y,e⟩ => ⟨y,(mul_comm y z).trans e.symm⟩,
      fun ⟨y,e⟩ => ⟨y,e.symm.trans (mul_comm y z)⟩⟩
  have ann : {x : R // z*x = 0} ≃ {x : R // x*z = 0} :=
    Equiv.subtypeEquivRight (fun x => by rw [mul_comm])
  have eq := fibre_size (π := π) Ideal.Quotient.mk_surjective
  rw [Nat.card_congr im,mul_comm] at eq
  have po : 0 < Nat.card (Set.range (fun x : R => x*z)) :=
    Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at eq; omega)
  rw [Nat.card_congr ann]
  exact Nat.mul_right_cancel po (eq.symm.trans (span_ann_card z).symm)

include hp in
theorem series_kernel (a : ℕ) (f : PowerSeries T.Limit) :
    atLevel T f a = 0 ↔ (p:PowerSeries T.Limit)^a ∣ f := by
  constructor
  · intro e
    have d (j : ℕ) : (p:T.Limit)^a ∣ coeff j f := by
      rw [← T.proj_kernel hp,← coeff_map,show PowerSeries.map (T.proj a) f = 0 from e,map_zero]
    choose c hc using d
    refine ⟨PowerSeries.mk c,?_⟩
    apply PowerSeries.ext
    intro i
    rw [← map_natCast (PowerSeries.C (R := T.Limit)),← map_pow,coeff_C_mul,coeff_mk,hc]
  · rintro ⟨g,rfl⟩
    have e : (p:PowerSeries (T.R a))^a = 0 := by
      rw [← map_natCast (PowerSeries.C (R := T.R a)),← map_pow,(T.co.drop hp.pos a).nil,map_zero]
    rw [atLevel,map_mul,map_pow,map_natCast,e,zero_mul]

include hp in
theorem common_quotient_card (oh : InitialOrder (p:T.Limit) w h) (pr : Profile T w h z xs)
    (a : ℕ) :
    Nat.card (PowerSeries T.Limit ⧸ Ideal.span {(p:PowerSeries T.Limit)^a,h,z}) =
      p^(T.f*truncMass a xs) := by
  let π := PowerSeries.map (T.proj a)
  let ρ := blockMap (π h)
  let f := (Ideal.Quotient.mk (Ideal.span {ρ (π z)})).comp (ρ.comp π)
  have onto : Surjective π := PowerSeries.map_surjective _ (T.proj_onto hp a)
  have hf : Surjective f := Ideal.Quotient.mk_surjective.comp
    ((show Surjective ρ from Ideal.Quotient.mk_surjective).comp onto)
  have zero (x : PowerSeries T.Limit) : f x = 0 ↔ ρ (π z) ∣ ρ (π x) :=
    Ideal.Quotient.eq_zero_iff_dvd _ _
  have cut (x : PowerSeries T.Limit) : ρ (π x) = 0 ↔ π h ∣ π x :=
    Ideal.Quotient.eq_zero_iff_dvd _ _
  have ker : f.ker = Ideal.span {(p:PowerSeries T.Limit)^a,h,z} := by
    ext x
    rw [RingHom.mem_ker,zero,Ideal.mem_span_insert]
    simp only [Ideal.mem_span_pair]
    constructor
    · rintro ⟨d,hd⟩
      obtain ⟨v,rfl⟩ := (show Surjective ρ from Ideal.Quotient.mk_surjective) d
      obtain ⟨u,rfl⟩ := onto v
      obtain ⟨b,eb⟩ := (cut (x-u*z)).mp (by rw [map_sub,map_mul,map_sub,map_mul,hd,
        mul_comm,sub_self])
      obtain ⟨c,rfl⟩ := onto b
      obtain ⟨k,hk⟩ := (series_kernel T hp a (x-(c*h+u*z))).mp (by
        change π _ = 0
        rw [show x-(c*h+u*z) = (x-u*z)-c*h by ring,map_sub,eb,map_mul,mul_comm,sub_self])
      exact ⟨k,_,⟨c,u,rfl⟩,(sub_eq_iff_eq_add.mp hk).trans (by rw [mul_comm _ k])⟩
    · rintro ⟨k,_,⟨c,u,rfl⟩,rfl⟩
      have A : π ((p:PowerSeries T.Limit)^a) = 0 :=
        (series_kernel T hp a _).mpr dvd_rfl
      have B := (cut h).mpr dvd_rfl
      exact ⟨ρ (π u),by simp only [map_add,map_mul,A,B,zero_mul,zero_add,mul_comm]⟩
  have pos : 0 < Nat.card (SeriesBlock (π h)) := by
    rw [block_card (T.co.drop hp.pos a).nil (oh.project (T.proj a) _),
      (T.co.drop hp.pos a).2.2.2.2]
    exact pow_pos (pow_pos (pow_pos hp.pos _) _) _
  rw [← ker,Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf).toEquiv,
    principal_quotient_card pos]
  exact pr.2 a

/-! The finite inputs are made before each run. For precision zero
    there is no division, even if the prefix of h is constant. -/

abbrev InputTrace (a w : ℕ) (h z : PowerSeries T.Limit) (m n : ℕ) :=
  KernelTrace p T.π a w (seriesPrefix (a*w+1) (atLevel T h a))
    (seriesPrefix (a*w) (atLevel T z a)) m n

theorem projection_prefix (a n : ℕ) (h : PowerSeries T.Limit) :
    atLevel T (seriesPrefix n h) a = seriesPrefix n (atLevel T h a) := by
  apply PowerSeries.ext
  intro i
  by_cases hi : i < n <;> simp [atLevel,seriesPrefix,coeff_map,hi]

include hp in
theorem truncate_relations (oh : InitialOrder (p:T.Limit) w h) (z : PowerSeries T.Limit)
    (ha : 0 < a) :
    InitialOrder (p:T.Limit) w (seriesPrefix (a*w+1) h) ∧
    (atLevel T h a ∣ X^(a*w)) ∧
    Ideal.span {atLevel T h a} = Ideal.span {seriesPrefix (a*w+1) (atLevel T h a)} ∧
    blockCount (atLevel T h a) (atLevel T z a) =
      blockCount (seriesPrefix (a*w+1) (atLevel T h a))
        (seriesPrefix (a*w) (atLevel T z a)) := by
  have nil := (T.co.drop hp.pos a).nil
  have ord := oh.project (T.proj a) h
  exact ⟨oh.prefix (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left w ha)),ord.tail_dvd nil,
    ord.span_prefix nil ha,blockCount_prefix ord nil ha _⟩

include hp in
theorem finite_trace_sound (oh : InitialOrder (p:T.Limit) w h) (pr : Profile T w h z xs)
    (tr : InputTrace T a w h z m n) :
    m = truncMass a xs ∧ n ≤ a+w ∧ m ≤ a*w := by
  cases a with
  | zero =>
    unfold InputTrace at tr
    cases tr
    simp [truncMass]
  | succ i =>
    have ord := (oh.project (T.proj (i+1)) h).prefix
      (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left w (Nat.succ_pos i)))
    obtain ⟨cnt,steps,bnd⟩ := tr.sound (T.co.drop hp.pos) hp.pos ord
    have e := (truncate_relations T hp oh z (Nat.succ_pos i)).2.2.2
    exact ⟨mass_of_count T hp pr (e.trans cnt),steps,bnd⟩

include hp in
theorem finite_trace (oh : InitialOrder (p:T.Limit) w h) (pr : Profile T w h z xs) (a : ℕ) :
    ∃ n, Run T a w (seriesPrefix (a*w+1) h) (seriesPrefix (a*w) z) (truncMass a xs) n ∧
      InputTrace T a w h z (truncMass a xs) n ∧ n ≤ a+w ∧ truncMass a xs ≤ a*w := by
  have ex : ∃ m n, Run T a w (seriesPrefix (a*w+1) h) (seriesPrefix (a*w) z) m n := by
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · exact ⟨_,_,.done⟩
    · exact run_exists T hp (truncate_relations T hp oh z ha).1 _ a
  obtain ⟨m,n,run⟩ := ex
  have tr := Run.project T run
  rw [projection_prefix,projection_prefix] at tr
  obtain ⟨rfl,steps,bnd⟩ := finite_trace_sound T hp oh pr tr
  exact ⟨n,run,tr,steps,bnd⟩

/-! Rank recovers unit entries omitted by all positive-level counts.
    The zero cutoff still returns a list of the prescribed width. -/

theorem x_in_p (oh : InitialOrder (p:T.Limit) w h) :
    (p:SeriesBlock h) ∣ blockMap h (X^w) := by
  obtain ⟨u,v,hu,eq⟩ := oh.decompose
  have e : blockMap h (X^w*u + (p:PowerSeries T.Limit)*v) = 0 := by
    rw [← eq]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  rw [map_add,map_mul,map_mul,map_natCast,add_eq_zero_iff_eq_neg] at e
  apply ((hu.map (blockMap h)).dvd_mul_right).mp
  exact ⟨-blockMap h v,e.trans (mul_neg (p:SeriesBlock h) (blockMap h v)).symm⟩

theorem rank_split (xs : List (Option ℕ)) :
    truncMass 1 xs + xs.count (some 0) = xs.length := by
  induction xs with
  | nil => simp [truncMass]
  | cons e xs ih =>
    unfold truncMass at *
    cases e with
    | none => simp at *; omega
    | some j => cases j <;> simp at * <;> omega

include hp in
theorem residue_rank (oh : InitialOrder (p:T.Limit) w h) (px : Profile T w h z xs) :
    xs.count (some 0) =
      w - (min (w : ℕ∞) (PowerSeries.map T.red z).order).toNat ∧
    Nat.card (Set.range fun x : SeriesBlock (atLevel T h 1) =>
      x * blockMap (atLevel T h 1) (atLevel T z 1)) = p^(T.f*xs.count (some 0)) := by
  have rank := (rank_split xs).trans px.1
  constructor
  · rw [← residue_mass T hp oh px,ENat.toNat_natCast]
    omega
  · let y := blockMap (atLevel T h 1) (atLevel T z 1)
    have e := span_ann_card y
    have ann : {x // x*y = 0} ≃ {x // y*x = 0} :=
      Equiv.subtypeEquivRight (fun x => by rw [mul_comm])
    have hc : Nat.card {x // y*x = 0} = p^(T.f*truncMass 1 xs) := px.2 1
    have size := block_card (T.co.drop hp.pos 1).nil (oh.project (T.proj 1) _)
    rw [(T.co.drop hp.pos 1).2.2.2.2,pow_one,← pow_mul,← rank,Nat.mul_add,pow_add] at size
    rw [Nat.card_congr ann,hc] at e
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (e.trans size)

theorem first_difference (j : ℕ) (xs : List (Option ℕ)) :
    truncMass (j+1) xs - truncMass j xs = aboveLevel j xs := by
  rw [mass_succ,Nat.add_sub_cancel_left]

theorem recover_differences (len : xs.length = ys.length)
    (diff : ∀ j < a, aboveLevel j xs = aboveLevel j ys) :
    (capEntries a xs).Perm (capEntries a ys) := by
  apply recover_capped_entries len
  intro j hj
  induction j with
  | zero => simp [truncMass]
  | succ j ih =>
    rw [mass_succ,mass_succ,ih (by omega),diff _ hj]

include hp in
theorem recover_runs (oh : InitialOrder (p:T.Limit) w h) (pr : Profile T w h z xs)
    (mass : ℕ → ℕ) (runs : ∀ j ≤ a, ∃ n, InputTrace T j w h z (mass j) n) :
    mass 0 = 0 ∧
    (∀ j < a, mass (j+1) - mass j = aboveLevel j xs) ∧
    (∀ ys : List (Option ℕ), ys.length = w →
      (∀ j < a, mass (j+1) - mass j = aboveLevel j ys) →
      (capEntries a xs).Perm (capEntries a ys)) := by
  have cnt (j : ℕ) (hj : j ≤ a) : mass j = truncMass j xs := by
    obtain ⟨n,tr⟩ := runs j hj
    exact (finite_trace_sound T hp oh pr tr).1
  have diff (j : ℕ) (hj : j < a) : mass (j+1) - mass j = aboveLevel j xs := by
    rw [cnt _ hj,cnt j hj.le,first_difference]
  refine ⟨by simp [cnt 0 (Nat.zero_le _),truncMass],diff,?_⟩
  intro ys len dy
  exact recover_differences (pr.1.trans len.symm) (fun j hj => (diff j hj).symm.trans (dy j hj))

include hp in
/-- A raw pair determines its width, all the integral and finite
    calculations and the list. No assumption on z or positivity of
    a or w is needed. The step bound applies to every trace. -/
theorem from_series (hn : (PowerSeries.map T.red h).order < ⊤) (z : PowerSeries T.Limit) :
    ∃ (w : ℕ) (xs : List (Option ℕ)),
      (PowerSeries.map T.red h).order = w ∧ InitialOrder (p:T.Limit) w h ∧
      Bijective (shortMap w h) ∧ Profile T w h z xs ∧
      (∀ ys, Profile T w h z ys → xs.Perm ys) ∧
      (∀ a, ∃ n, Run T a w h z (truncMass a xs) n ∧
        KernelTrace p T.π a w (atLevel T h a) (atLevel T z a) (truncMass a xs) n ∧ n ≤ a+w) ∧
      (∀ a, ∃ n, InputTrace T a w h z (truncMass a xs) n) ∧
      (∀ a m n, InputTrace T a w h z m n →
        m = truncMass a xs ∧ n ≤ a+w ∧ m ≤ a*w) := by
  obtain ⟨w,oh⟩ := (initial_width T hp hn).exists
  obtain ⟨xs,pr⟩ := profile_exists T hp oh z
  refine ⟨w,xs,(width_iff T hp h w).mp oh,oh,DiagonalStep.short_basis T hp oh,pr,
    fun _ py => KernelProfile.unique hp.two_le T.hf pr py,?_,?_,
    fun _ _ _ tr => finite_trace_sound T hp oh pr tr⟩
  · intro a
    obtain ⟨m,n,r⟩ := run_exists T hp oh z a
    obtain ⟨rfl,steps,_⟩ := Run.sound T hp r oh pr
    exact ⟨n,r,Run.project T r,steps⟩
  · intro a
    obtain ⟨n,_,tr,_⟩ := finite_trace T hp oh pr a
    exact ⟨n,tr⟩

/-! One pair of finite inputs at the *largest* requested precision
    suffices for every smaller precision and hence for the capped list. -/

include hp in
theorem prefix_monotone {a j k l : ℕ} (hj : j ≤ a) (hk : k ≤ l)
    (eq : seriesPrefix l (atLevel T h a) = seriesPrefix l (atLevel T t a)) :
    seriesPrefix k (atLevel T h j) = seriesPrefix k (atLevel T t j) := by
  apply PowerSeries.ext
  intro i
  by_cases hi : i < k
  · have e := congrArg (coeff i) eq
    simp only [seriesPrefix,coeff_mk,ite_eq_left (hi.trans_le hk),atLevel,coeff_map] at e
    simp only [seriesPrefix,coeff_mk,ite_eq_left hi,atLevel,coeff_map]
    rw [← sub_eq_zero,← map_sub,T.proj_kernel hp]
    exact dvd_trans (pow_dvd_pow _ hj) ((T.proj_kernel hp a _).mp (by rw [map_sub,e,sub_self]))
  · simp [seriesPrefix,hi]

include hp in
theorem finite_input_determines (oh : InitialOrder (p:T.Limit) w h)
    (ot : InitialOrder (p:T.Limit) w t) (px : Profile T w h z xs) (py : Profile T w t u ys)
    (eh : seriesPrefix (a*w+1) (atLevel T h a) = seriesPrefix (a*w+1) (atLevel T t a))
    (ez : seriesPrefix (a*w) (atLevel T z a) = seriesPrefix (a*w) (atLevel T u a)) :
    (capEntries a xs).Perm (capEntries a ys) := by
  apply recover_capped_entries (px.1.trans py.1.symm)
  intro j hj
  obtain ⟨n,_,tr,_⟩ := finite_trace T hp oh px j
  have le := Nat.mul_le_mul_right w hj
  unfold InputTrace at tr
  rw [prefix_monotone T hp hj (Nat.add_le_add_right le 1) eh,prefix_monotone T hp hj le ez] at tr
  exact (finite_trace_sound T hp ot py tr).1

include hp in
theorem width_zero (oh : InitialOrder (p:T.Limit) 0 h) (z : PowerSeries T.Limit) :
    Profile T 0 h z [] ∧ ∀ a, ∃ n ≤ a, InputTrace T a 0 h z 0 n := by
  obtain ⟨xs,px⟩ := profile_exists T hp oh z
  have e : xs = [] := List.eq_nil_of_length_eq_zero px.1
  subst xs
  refine ⟨px,fun a => ?_⟩
  obtain ⟨n,_,tr,steps,_⟩ := finite_trace T hp oh px a
  exact ⟨n,steps,by simpa [truncMass] using tr⟩

end
end Ducci.FiniteStart
