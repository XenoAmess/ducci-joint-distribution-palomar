module
public import Ducci
@[expose] public section
namespace Ducci

open PowerSeries

/-! Finite input for the two-relation algorithm of Section 3.
    At precision a, retain h through degree a*w. For the other
    relation z the first a*w coefficients suffice. -/

section
variable {R : Type*} [CommRing R] {p a w : ℕ} {h : PowerSeries R}

theorem InitialOrder.tail_dvd (oh : InitialOrder (p:R) w h) (nil : (p:R)^a = 0) :
    h ∣ X^(a*w) := by
  obtain ⟨u,v,hu,eq⟩ := oh.decompose
  -- Apply the quotient to the expansion without changing its modulus.
  have q : blockMap h (X^w*u + (p:PowerSeries R)*v) = 0 := by
    rw [← eq]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  rw [map_add,add_eq_zero_iff_eq_neg] at q
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
  change blockMap h (X^(a*w)) = 0
  apply ((hu.map (blockMap h)).pow a).mul_left_eq_zero.mp
  rw [Nat.mul_comm a w,pow_mul,map_pow,← mul_pow,← map_mul,q,← map_neg,← map_pow,neg_pow,
    mul_pow,← map_natCast (PowerSeries.C (R := R)),← map_pow,nil,map_zero,
    zero_mul,mul_zero,map_zero]

noncomputable def seriesPrefix (n : ℕ) (z : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun i => if i < n then coeff i z else 0

theorem seriesPrefix_tail (z : PowerSeries R) (n : ℕ) :
    X^n ∣ z - seriesPrefix n z := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  simp [seriesPrefix,hi]

theorem InitialOrder.prefix (oh : InitialOrder (p:R) w h) {n : ℕ} (hn : w < n) :
    InitialOrder (p:R) w (seriesPrefix n h) := by
  constructor
  · simpa only [seriesPrefix,coeff_mk,ite_eq_left hn] using oh.1
  · intro j hj
    simpa only [seriesPrefix,coeff_mk,ite_eq_left (hj.trans hn)] using oh.2 j hj

theorem InitialOrder.span_prefix (oh : InitialOrder (p:R) w h)
    (nil : (p:R)^a = 0) (ha : 0 < a) :
    Ideal.span {h} = Ideal.span {seriesPrefix (a*w+1) h} := by
  have ho := oh.prefix (show w < a*w+1 from Nat.lt_succ_of_le (Nat.le_mul_of_pos_left w ha))
  have dv := dvd_trans (pow_dvd_pow X (Nat.le_succ (a*w))) (seriesPrefix_tail h (a*w+1))
  apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
  · exact (dvd_sub_left dvd_rfl).mp (dvd_trans (ho.tail_dvd nil) dv)
  · exact (dvd_sub_right dvd_rfl).mp (dvd_trans (oh.tail_dvd nil) dv)

theorem blockCount_span {g : PowerSeries R} (e : Ideal.span {h} = Ideal.span {g})
    (z : PowerSeries R) : blockCount h z = blockCount g z := by
  let C (I : Ideal (PowerSeries R)) :=
    Nat.card {x : PowerSeries R ⧸ I // Ideal.Quotient.mk I z*x = 0}
  exact congrArg C e

theorem blockCount_prefix (oh : InitialOrder (p:R) w h)
    (nil : (p:R)^a = 0) (ha : 0 < a) (z : PowerSeries R) :
    blockCount h z = blockCount (seriesPrefix (a*w+1) h) (seriesPrefix (a*w) z) := by
  rw [← blockCount_span (oh.span_prefix nil ha)]
  exact block_associate 1 (by simpa using dvd_trans (oh.tail_dvd nil) (seriesPrefix_tail z (a*w)))
end

theorem kernel_algorithm_prefix {R : ℕ → Type*} [∀ a, CommRing (R a)]
    {p a d w : ℕ} {π : ∀ i, R (i+1) →+* R i}
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (ha : 0 < a)
    {h : PowerSeries (R a)} (oh : InitialOrder (p:R a) w h) (z : PowerSeries (R a)) :
    ∃ m n, KernelTrace p π a w (seriesPrefix (a*w+1) h) (seriesPrefix (a*w) z) m n ∧
      blockCount h z = p^(d*m) ∧ n ≤ a+w ∧ m ≤ a*w := by
  rw [blockCount_prefix oh (r a).nil ha]
  exact kernel_algorithm r hp field
    (oh.prefix (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left w ha))) _

def capEntries (a : ℕ) (xs : List (Option ℕ)) :=
  xs.map fun x => some (min a (x.getD a))

theorem truncMass_capEntries (a b : ℕ) (xs : List (Option ℕ)) :
    truncMass b (capEntries a xs) = truncMass (min a b) xs := by
  induction xs with
  | nil => simp [capEntries,truncMass]
  | cons x xs ih =>
    unfold truncMass capEntries at *
    cases x <;> simp only [List.map_cons,List.sum_cons,Option.getD_some,Option.getD_none,ih] <;> omega

theorem recover_capped_entries {a : ℕ} {xs ys : List (Option ℕ)}
    (len : xs.length = ys.length) (eq : ∀ j ≤ a, truncMass j xs = truncMass j ys) :
    (capEntries a xs).Perm (capEntries a ys) := by
  apply recover_with_rank (by simp [capEntries,len])
  intro b
  rw [truncMass_capEntries,truncMass_capEntries,eq _ (min_le_left _ _)]

/-! The reversed first step. The modulus can have any order q with
    q ≤ (p-1)e if its constant coefficient lies in (p²). -/
section
variable {R : Type*} [CommRing R] {p a e q : ℕ} {h z : PowerSeries R}

theorem InitialOrder.power (oz : InitialOrder (p:R) e z) (nil : (p:R)^a = 0)
    (n : ℕ) : InitialOrder (p:R) (n*e) (z^n) := by
  obtain ⟨u,v,hu,eq⟩ := oz.decompose
  have dv : (p:PowerSeries R) ∣ z^n-(X^e*u)^n := by
    rw [← geom_sum₂_mul]
    exact dvd_mul_of_dvd_right ⟨v,by rw [eq]; ring⟩ _
  obtain ⟨D,hD⟩ := dv
  rw [sub_eq_iff_eq_add.mp hD,mul_pow,← pow_mul,Nat.mul_comm e n,add_comm]
  exact order_from_split nil _ _ _ (hu.pow _)

theorem InitialOrder.compare (oh : InitialOrder (p:R) q h)
    (oz : InitialOrder (p:R) e z) (le : q ≤ e) :
    ∃ B D : PowerSeries R, z = h*B+(p:PowerSeries R)*D ∧
      (q < e → constantCoeff B = 0) := by
  obtain ⟨u,v,hu,eq⟩ := oh.decompose
  obtain ⟨b,c,_,eq'⟩ := oz.decompose
  let B := X^(e-q)*b*(↑hu.unit⁻¹ : PowerSeries R)
  have ex : X^q*u*B = X^e*b := by
    unfold B
    calc
      _ = X^(q+(e-q))*b*(u*(↑hu.unit⁻¹ : PowerSeries R)) := by rw [pow_add]; ring
      _ = _ := by
        rw [Nat.add_sub_of_le le,show u*(↑hu.unit⁻¹ : PowerSeries R) = 1 from hu.unit.mul_inv,mul_one]
  refine ⟨B,c-v*B,?_,?_⟩
  · rw [eq,eq',add_mul,ex]
    ring
  · intro lt
    simp [B,zero_pow (Nat.sub_pos_of_lt lt).ne']

theorem contact_power_relation (hp : p.Prime) (odd : p ≠ 2) (nil : (p:R)^a = 0)
    (oh : InitialOrder (p:R) q h) (oz : InitialOrder (p:R) e z)
    (he : 0 < e) (le : q ≤ (p-1)*e)
    (origin : (p:R)^2 ∣ constantCoeff h ∨ q < (p-1)*e) :
    ∃ D : PowerSeries R, h ∣ z^(p-1)-(p:PowerSeries R)*D ∧ atOrigin p D = 0 := by
  obtain ⟨B,L,rel,small⟩ := oh.compare (oz.power nil (p-1)) le
  have c1 : (p:R)^2 ∣ constantCoeff (z^(p-1)) := by
    rw [map_pow]
    refine dvd_trans (pow_dvd_pow_of_dvd ?_ 2) (pow_dvd_pow _ (by have := hp.two_le; omega))
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact oz.2 0 he
  have c2 : (p:R)^2 ∣ constantCoeff (h*B) := by
    rw [map_mul]
    rcases origin with hv | lt
    · exact dvd_mul_of_dvd_left hv _
    · rw [small lt,mul_zero]
      exact dvd_zero _
  rw [rel,map_add,map_mul constantCoeff (p:PowerSeries R),map_natCast] at c1
  obtain ⟨k,hk⟩ := (dvd_add_right c2).mp c1
  let D := L - PowerSeries.C (constantCoeff L) + (p:PowerSeries R)*PowerSeries.C k
  have ex : (p:PowerSeries R)*D = (p:PowerSeries R)*L := by
    have zero : (p:PowerSeries R)*PowerSeries.C (constantCoeff L) =
        (p:PowerSeries R)^2*PowerSeries.C k := by
      rw [← map_natCast (PowerSeries.C (R := R)),← map_mul,hk,map_mul,map_pow]
    unfold D
    rw [mul_add,mul_sub,zero]
    ring
  refine ⟨D,⟨B,by rw [ex,rel,add_sub_cancel_right]⟩,?_⟩
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
  exact ⟨k,by simp [D]⟩

theorem contact_raise_relation (hp : p.Prime) (odd : p ≠ 2) (nil : (p:R)^a = 0)
    (oh : InitialOrder (p:R) q h) (oz : InitialOrder (p:R) e z)
    (he : 0 < e) (le : q ≤ (p-1)*e)
    (origin : (p:R)^2 ∣ constantCoeff h ∨ q < (p-1)*e) :
    blockCount h ((1+z)^p-1) = blockCount h ((p:PowerSeries R)*z) := by
  obtain ⟨D,⟨B,hB⟩,hD⟩ := contact_power_relation hp odd nil oh oz he le origin
  have hu : IsUnit (1+z*binTail p z+D) := by
    apply origin_lift_unit nil
    rw [map_add,map_add,map_one,map_mul,hD,oz.at_zero he,zero_mul,add_zero,add_zero]
    exact isUnit_one
  apply block_associate hu.unit
  refine ⟨B*z,?_⟩
  rw [hu.unit_spec,bin_expansion hp,← mul_assoc h B,← hB,
    show z^p = z^(p-1)*z by rw [← pow_succ,Nat.sub_add_cancel hp.pos]]
  ring
end

/-! A finite-precision version of the ramified local calculation.
    PowerAt h z n records that the class of z is x^n times a unit in
    the actual series quotient. A zero class can have many witnesses. -/

def RamifiedRelation {R : Type*} [CommRing R] (p e : ℕ) (h : PowerSeries R) :=
  ∃ u v : PowerSeries R, IsUnit u ∧ IsUnit v ∧ h = X^e*u+(p:PowerSeries R)*v

def PowerAt {R : Type*} [CommRing R] (h z : PowerSeries R) (n : ℕ) :=
  ∃ u : (PowerSeries R)ˣ, h ∣ z-(u:PowerSeries R)*X^n

section
variable {R S : Type*} [CommRing R] [CommRing S] {p a e q n m : ℕ}
variable {h z g : PowerSeries R}

theorem InitialOrder.ramified (oh : InitialOrder (p:R) e h) (he : 0 < e)
    {b : R} (hb : IsUnit b) (eq : constantCoeff h = (p:R)*b) :
    RamifiedRelation p e h := by
  obtain ⟨u,v,hu,rel⟩ := oh.decompose
  have c : (p:R)*constantCoeff v = (p:R)*b := by
    simpa [rel,zero_pow he.ne'] using eq
  let V := v - PowerSeries.C (constantCoeff v) + PowerSeries.C b
  refine ⟨u,V,hu,isUnit_iff_constantCoeff.mpr (by simpa [V] using hb),?_⟩
  have ex : (p:PowerSeries R)*PowerSeries.C (constantCoeff v) =
      (p:PowerSeries R)*PowerSeries.C b := by
    rw [← map_natCast (PowerSeries.C (R := R)),← map_mul,c,map_mul]
  unfold V
  rw [mul_add,mul_sub,ex,sub_add_cancel,rel]

theorem RamifiedRelation.order (rh : RamifiedRelation p e h) (nil : (p:R)^a = 0) :
    InitialOrder (p:R) e h := by
  obtain ⟨u,v,hu,_,rfl⟩ := rh
  exact order_from_split nil _ _ _ hu

theorem RamifiedRelation.project (rh : RamifiedRelation p e h) (π : R →+* S) :
    RamifiedRelation p e (PowerSeries.map π h) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := rh
  exact ⟨_,_,hu.map (PowerSeries.map π),hv.map (PowerSeries.map π),
    by rw [map_add,map_mul,map_mul,map_natCast,map_pow,map_X]⟩

theorem RamifiedRelation.prime (rh : RamifiedRelation p e h) :
    PowerAt h (p:PowerSeries R) e := by
  obtain ⟨u,v,hu,hv,rfl⟩ := rh
  let V := (↑hv.unit⁻¹ : PowerSeries R)
  have ex : v*V = 1 := hv.unit.mul_inv
  refine ⟨-(hu.unit*hv.unit⁻¹),V,?_⟩
  rw [Units.val_neg,Units.val_mul,hu.unit_spec,add_mul,mul_assoc (p:PowerSeries R),ex]
  unfold V
  ring

theorem PowerAt.project (hz : PowerAt h z n) (π : R →+* S) :
    PowerAt (PowerSeries.map π h) (PowerSeries.map π z) n := by
  obtain ⟨u,hu⟩ := hz
  have dv := map_dvd (PowerSeries.map π) hu
  rw [map_sub,map_mul,map_pow,map_X] at dv
  exact ⟨(u.isUnit.map (PowerSeries.map π)).unit,dv⟩

theorem PowerAt.mul (hz : PowerAt h z n) (hg : PowerAt h g m) :
    PowerAt h (z*g) (n+m) := by
  obtain ⟨u,b,hb⟩ := hz
  obtain ⟨v,c,hc⟩ := hg
  refine ⟨u*v,b*g+(u:PowerSeries R)*X^n*c,?_⟩
  rw [Units.val_mul,pow_add,sub_eq_iff_eq_add.mp hb,sub_eq_iff_eq_add.mp hc]
  ring

theorem RamifiedRelation.below (rh : RamifiedRelation p e h)
    (oz : InitialOrder (p:R) q z) (lt : q < e) : PowerAt h z q := by
  obtain ⟨u,v,hu,eq⟩ := oz.decompose
  obtain ⟨U,B,hB⟩ := rh.prime
  let t := u + (U:PowerSeries R)*X^(e-q)*v
  have ht : IsUnit t := by
    apply isUnit_iff_constantCoeff.mpr
    simpa [t,zero_pow (Nat.sub_pos_of_lt lt).ne'] using hu.map constantCoeff
  refine ⟨ht.unit,B*v,?_⟩
  rw [ht.unit_spec,eq,← mul_assoc h B,← hB]
  unfold t
  rw [show (X:PowerSeries R)^e = X^(e-q)*X^q by rw [← pow_add,Nat.sub_add_cancel lt.le]]
  ring

theorem RamifiedRelation.peel (rh : RamifiedRelation p e h) (he : 0 < e)
    (loc : ∀ x : R, IsUnit x ∨ (p:R) ∣ x) (g : PowerSeries R) :
    IsUnit g ∨ ∃ y : PowerSeries R, h ∣ g-X*y := by
  rcases loc (constantCoeff g) with u|⟨b,hb⟩
  · exact Or.inl (isUnit_iff_constantCoeff.mpr u)
  obtain ⟨U,B,hB⟩ := rh.prime
  have dv : X ∣ g-(p:PowerSeries R)*PowerSeries.C b := by
    apply PowerSeries.X_dvd_iff.mpr
    simp [hb]
  obtain ⟨c,hc⟩ := dv
  refine Or.inr ⟨c+(U:PowerSeries R)*X^(e-1)*PowerSeries.C b,B*PowerSeries.C b,?_⟩
  rw [← mul_assoc h B,← hB,sub_eq_iff_eq_add.mp hc,
    show (X:PowerSeries R)^e = X^(e-1)*X by rw [← pow_succ,Nat.sub_add_cancel he]]
  ring

theorem RamifiedRelation.factor (rh : RamifiedRelation p e h) (he : 0 < e)
    (nil : (p:R)^a = 0) (loc : ∀ x : R, IsUnit x ∨ (p:R) ∣ x) (z : PowerSeries R) :
    ∃ n ≤ a*e, PowerAt h z n := by
  suffices aux : ∀ k j, k+j = a*e → ∀ g : PowerSeries R, h ∣ z-X^j*g →
      ∃ n ≤ a*e, PowerAt h z n from
    aux (a*e) 0 (by omega) z (by simp)
  intro k
  induction k with
  | zero =>
    intro j eq g dv
    have hj : j = a*e := by omega
    subst j
    have tail := (rh.order nil).tail_dvd nil
    have van := (dvd_sub_left (dvd_mul_of_dvd_left tail g)).mp dv
    exact ⟨_,le_rfl,1,dvd_sub van (dvd_mul_of_dvd_right tail _)⟩
  | succ k ih =>
    intro j eq g dv
    rcases rh.peel he loc g with u | ⟨y,d⟩
    · exact ⟨j,by omega,u.unit,by rw [u.unit_spec,mul_comm g]; exact dv⟩
    · apply ih (j+1) (by omega) y
      obtain ⟨c,hc⟩ := dv
      obtain ⟨b,hb⟩ := d
      refine ⟨c+X^j*b,?_⟩
      rw [pow_succ,sub_eq_iff_eq_add.mp hc,sub_eq_iff_eq_add.mp hb]
      ring
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p a d e n : ℕ} {h z : PowerSeries (R a)}

theorem blockCount_zero_precision (r : DigitDrop p 0 d (π 0))
    (h z : PowerSeries (R 0)) : blockCount h z = 1 := by
  have zero : (1:PowerSeries (R 0)) = 0 := by
    rw [← map_one (PowerSeries.C (R := R 0)),precision_zero_eq r (1:R 0),map_zero]
  exact block_unit_count h z (by
    rw [show z = 1 by rw [← one_mul z,zero,zero_mul]]
    exact isUnit_one)

theorem RamifiedRelation.monomial_count (rh : RamifiedRelation p e h)
    (r : ∀ i, DigitDrop p i d (π i)) (hp : 0 < p) (j : ℕ) :
    blockCount h (X^j) = p^(d*min (a*e) j) := by
  induction a generalizing j with
  | zero => simp [blockCount_zero_precision (r 0)]
  | succ a ih =>
    have nil := (r a).2.2.1
    have oh := rh.order nil
    rcases le_total e j with le|le
    · obtain ⟨U,B,hB⟩ := rh.prime
      have ex : blockCount h (X^j) = blockCount h ((p:PowerSeries (R (a+1)))*X^(j-e)) := by
        apply block_associate U⁻¹
        refine ⟨-(↑U⁻¹ : PowerSeries (R (a+1)))*B*X^(j-e),?_⟩
        have eq : X^j = (↑U⁻¹ : PowerSeries (R (a+1)))*((U:PowerSeries (R (a+1)))*X^e)*X^(j-e) := by
          rw [← mul_assoc,Units.inv_mul,one_mul,← pow_add,Nat.add_sub_of_le le]
        rw [eq,show (U:PowerSeries (R (a+1)))*X^e = (p:PowerSeries (R (a+1)))-h*B by
          rw [← hB,sub_sub_cancel]]
        ring
      rw [ex,(r a).lift hp oh,map_pow,map_X,ih (rh.project (π a)),← pow_add,← Nat.mul_add,
        Nat.succ_mul,show e+min (a*e) (j-e) = min (a*e+e) j by omega]
    · have ox : InitialOrder (p:R (a+1)) j (X^j) := monomial_order _ _
      rw [block_exchange nil oh ox,min_eq_right (le.trans (Nat.le_mul_of_pos_left e a.succ_pos))]
      obtain ⟨u,v,_,hv,eq⟩ := rh
      have ex : blockCount (X^j) h = blockCount (X^j) ((p:PowerSeries (R (a+1)))*v) := by
        apply block_associate 1
        rw [Units.val_one,one_mul,eq,add_sub_cancel_right]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ le) _
      rw [ex,(r a).lift hp ox,block_unit_count _ _ (hv.map _),mul_one]

theorem PowerAt.count (hz : PowerAt h z n) (rh : RamifiedRelation p e h)
    (r : ∀ i, DigitDrop p i d (π i)) (hp : 0 < p) :
    blockCount h z = p^(d*min (a*e) n) := by
  obtain ⟨U,dv⟩ := hz
  rw [block_associate U dv,rh.monomial_count r hp]
end

/-! The depth is shared by every reduction. For finite depth M the
    class has the factor x^M times a unit at every precision, and
    infinite depth means zero at every precision. -/

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d e : ℕ} {h z : ∀ i, PowerSeries (R i)}

theorem PowerAt.reduce {i j m : ℕ} (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (coz : ∀ a, PowerSeries.map (π a) (z (a+1)) = z a)
    (le : i ≤ j) (hz : PowerAt (h j) (z j) m) : PowerAt (h i) (z i) m := by
  induction j,le using Nat.le_induction with
  | base => exact hz
  | succ j _ ih =>
    apply ih
    simpa only [coh j,coz j] using hz.project (π j)

def SeriesDepth (e : ℕ) (h z : ∀ i, PowerSeries (R i)) (M : Option ℕ) :=
  ∀ a, PowerAt (h a) (z a) (M.getD (a*e))

theorem seriesDepth_exists (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (he : 0 < e)
    (rh : ∀ a, RamifiedRelation p e (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (coz : ∀ a, PowerSeries.map (π a) (z (a+1)) = z a) :
    ∃ M, SeriesDepth e h z M := by
  have fac (a : ℕ) : ∃ n ≤ a*e, PowerAt (h a) (z a) n := by
    apply (rh a).factor he (r a).nil
    cases a with
    | zero =>
      intro x
      exact Or.inr ⟨0,by rw [precision_zero_eq (r 0) x,mul_zero]⟩
    | succ i => exact tower_locality r hp.pos field i
  choose n le hz using fac
  by_cases ex : ∃ i, n i < i*e
  · obtain ⟨i,lt⟩ := ex
    refine ⟨some (n i),?_⟩
    intro a
    have same := (hz (max i a)).reduce coh coz (le_max_left i a)
    have eq := Nat.eq_of_mul_eq_mul_left hd (Nat.pow_right_injective hp.two_le
      (((hz i).count (rh i) r hp.pos).symm.trans (same.count (rh i) r hp.pos)))
    have ne : n (max i a) = n i := by omega
    rw [Option.getD_some,← ne]
    exact (hz _).reduce coh coz (le_max_right i a)
  · refine ⟨none,?_⟩
    intro a
    have bound := le a
    have et : n a = a*e := by
      have nl : ¬ n a < a*e := fun f => ex ⟨_,f⟩
      omega
    rw [Option.getD_none,← et]
    exact hz a

theorem SeriesDepth.unique {M N : Option ℕ} (x : SeriesDepth e h z M) (y : SeriesDepth e h z N)
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime) (hd : 0 < d) (he : 0 < e)
    (rh : ∀ a, RamifiedRelation p e (h a)) : M = N := by
  let i := M.getD 0 + N.getD 0 + 1
  have le : i ≤ i*e := Nat.le_mul_of_pos_right i he
  have eq := Nat.eq_of_mul_eq_mul_left hd (Nat.pow_right_injective hp.two_le
    (((x i).count (rh i) r hp.pos).symm.trans ((y i).count (rh i) r hp.pos)))
  cases M <;> cases N <;> simp only [i,Option.getD_none,Option.getD_some,Option.some.injEq] at * <;> omega
end

noncomputable def criticalFactor {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (s : ℕ) :
    PowerSeries R :=
  X^((p-1)*p^s) + (p:PowerSeries R)*(cyclotomic_cut (R := R) hp s).choose

section
variable {R S : Type*} [CommRing R] [CommRing S] {p a : ℕ}

theorem criticalFactor_ramified (hp : p.Prime) (s : ℕ) :
    RamifiedRelation p ((p-1)*p^s) (criticalFactor (R := R) hp s) := by
  obtain ⟨_,hu,_,_⟩ := (cyclotomic_cut (R := R) hp s).choose_spec
  refine ⟨1,_,isUnit_one,isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one),?_⟩
  rw [mul_one]
  rfl

theorem criticalFactor_product (hp : p.Prime) (s : ℕ) :
    iterLift p (X (R := R)) (s+1) = criticalFactor hp s*iterLift p X s := by
  obtain ⟨_,_,_,fac⟩ := (cyclotomic_cut (R := R) hp s).choose_spec
  exact fac

theorem criticalFactor_project (hp : p.Prime) (s : ℕ) (π : R →+* S) (nil : (p:S)^a = 0) :
    PowerSeries.map π (criticalFactor hp s) = criticalFactor hp s := by
  apply (series_principal nil (iter_order hp nil s)).2.2
  have eq := congrArg (PowerSeries.map π) (criticalFactor_product hp s)
  rw [map_mul,project_lift,project_lift,map_X] at eq
  dsimp only
  rw [mul_comm,mul_comm _ (criticalFactor hp s),← eq,← criticalFactor_product]
end

def balancedEntries (e : ℕ) : Option ℕ → List (Option ℕ)
  | none => List.replicate e none
  | some m => List.replicate (e-m%e) (some (m/e)) ++
      List.replicate (m%e) (some (m/e+1))

theorem balanced_length {e : ℕ} (he : 0 < e) (M : Option ℕ) :
    (balancedEntries e M).length = e := by
  cases M with
  | none => simp [balancedEntries]
  | some n => simp [balancedEntries,Nat.sub_add_cancel (Nat.mod_lt n he).le]

theorem balanced_mass {e : ℕ} (he : 0 < e) (a : ℕ) (M : Option ℕ) :
    truncMass a (balancedEntries e M) = min (a*e) (M.getD (a*e)) := by
  cases M with
  | none => simp [truncMass,balancedEntries,List.sum_replicate,Nat.mul_comm]
  | some n =>
    have rem := Nat.mod_lt n he
    have div := Nat.div_add_mod n e
    simp only [truncMass,balancedEntries,List.map_append,List.map_replicate,
      List.sum_append,List.sum_replicate,smul_eq_mul,Option.getD_some]
    rcases le_or_gt a (n/e) with le|gt
    · have h := Nat.mul_le_mul_left e le
      rw [min_eq_left le,min_eq_left (le.trans (Nat.le_succ _)),← Nat.add_mul,
        Nat.sub_add_cancel rem.le,Nat.mul_comm e a]
      rw [Nat.mul_comm e a] at h
      omega
    · have h := Nat.mul_le_mul_left e gt
      rw [Nat.mul_succ,Nat.mul_comm e a] at h
      rw [min_eq_right gt.le,min_eq_right gt,min_eq_right (show n ≤ a*e by omega),
        Nat.mul_succ,← Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel rem.le,div]

section
variable {R : Type*} [CommRing R] {p w e : ℕ} {h z : PowerSeries R}

theorem RamifiedRelation.above (rh : RamifiedRelation p w h)
    (rz : RamifiedRelation p e z) (lt : w < e) : PowerAt h z w := by
  obtain ⟨U,B,hB⟩ := rh.prime
  obtain ⟨u,v,_,hv,rel⟩ := rz
  let t := X^(e-w)*u+(U:PowerSeries R)*v
  have ht : IsUnit t := by
    apply isUnit_iff_constantCoeff.mpr
    simpa [t,zero_pow (Nat.sub_pos_of_lt lt).ne'] using (U.isUnit.mul hv).map constantCoeff
  refine ⟨ht.unit,B*v,?_⟩
  rw [ht.unit_spec,rel,← mul_assoc h B,← hB]
  unfold t
  rw [show (X:PowerSeries R)^e = X^(e-w)*X^w by rw [← pow_add,Nat.sub_add_cancel lt.le]]
  ring
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d e w : ℕ} {h z : ∀ i, PowerSeries (R i)}

theorem SeriesDepth.profile {M : Option ℕ} (x : SeriesDepth e h z M)
    (r : ∀ i, DigitDrop p i d (π i)) (hp : 0 < p) (he : 0 < e)
    (rh : ∀ a, RamifiedRelation p e (h a)) :
    KernelProfile p d e (fun i => blockCount (h i) (z i)) (balancedEntries e M) := by
  refine ⟨balanced_length he M,?_⟩
  intro i
  rw [balanced_mass he]
  exact (x i).count (rh i) r hp

theorem equal_depth_of_equal_mass {M N : Option ℕ} (he : 0 < e)
    (eq : ∀ i, min (i*e) (M.getD (i*e)) = min (i*e) (N.getD (i*e))) : M = N := by
  let i := M.getD 0 + N.getD 0 + 1
  have le : i ≤ i*e := Nat.le_mul_of_pos_right i he
  specialize eq i
  cases M <;> cases N <;> simp only [i,Option.getD_none,Option.getD_some,Option.some.injEq] at * <;> omega

theorem ramified_exchange_depth (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (hw : 0 < w) (le : w ≤ e)
    (rh : ∀ a, RamifiedRelation p e (h a)) (rz : ∀ a, RamifiedRelation p w (z a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (coz : ∀ a, PowerSeries.map (π a) (z (a+1)) = z a) :
    ∃ M, SeriesDepth w z h M ∧ SeriesDepth e h z M ∧ (w < e → M = some w) := by
  rcases le.eq_or_lt with eq | lt
  · subst w
    obtain ⟨M,x⟩ := seriesDepth_exists r hp hd field hw rz coz coh
    obtain ⟨N,y⟩ := seriesDepth_exists r hp hd field hw rh coh coz
    have same : M = N := by
      apply equal_depth_of_equal_mass hw
      intro i
      have ex := block_exchange (r i).nil ((rz i).order (r i).nil) ((rh i).order (r i).nil)
      rw [(x i).count (rz i) r hp.pos,(y i).count (rh i) r hp.pos] at ex
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.pow_right_injective hp.two_le ex)
    exact ⟨M,x,same.symm ▸ y,by omega⟩
  · refine ⟨some w,fun i => (rz i).above (rh i) lt,?_,fun _ => rfl⟩
    exact fun i => (rh i).below ((rz i).order (r i).nil) lt

theorem SeriesDepth.mul_lower {u : ℕ} {g : ∀ i, PowerSeries (R i)} {M : Option ℕ}
    (x : SeriesDepth e h z M) (rh : ∀ a, RamifiedRelation p e (h a))
    (og : ∀ a, InitialOrder (p:R a) u (g a)) (lt : u < e)
    (nil : ∀ a, (p:R a)^a = 0) : SeriesDepth e h (fun i => z i*g i) (M.map (·+u)) := by
  intro a
  have f := (rh a).below (og a) lt
  cases M with
  | some m => exact (x a).mul f
  | none =>
    obtain ⟨U,hU⟩ := x a
    have dv := ((rh a).order (nil a)).tail_dvd (nil a)
    have vanish := (dvd_sub_left (dvd_mul_of_dvd_right dv (U:PowerSeries (R a)))).mp hU
    exact ⟨1,dvd_sub (dvd_mul_of_dvd_left vanish _) (dvd_mul_of_dvd_right dv _)⟩
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d e q : ℕ} {h z : ∀ i, PowerSeries (R i)}

theorem reversed_contact_profile (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (odd : p ≠ 2) (he : 0 < e) (low : e ≤ q) (high : q ≤ (p-1)*e)
    (oh : ∀ a, InitialOrder (p:R a) q (h a)) (oz : ∀ a, InitialOrder (p:R a) e (z a))
    (origin : ∀ a, (p:R a)^2 ∣ constantCoeff (h a) ∨ q < (p-1)*e)
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (coz : ∀ a, PowerSeries.map (π a) (z (a+1)) = z a)
    {xs : List (Option ℕ)} (x : KernelProfile p d e (fun i => blockCount (z i) (h i)) xs) :
    KernelProfile p d q (fun i => blockCount (h i) ((1+z i)^p-1)) (exchangeTail q e xs) := by
  have eq : exchangeTail q e xs = raiseEntries (List.replicate (q-e) (some 0) ++ xs) := by
    simp [exchangeTail,raiseEntries]
  rw [eq]
  apply (x.pad low).bump (blockCount_zero_precision (r 0) _ _)
  intro i
  rw [contact_raise_relation hp odd (r i).2.2.1 (oh _) (oz _) he high (origin _),
    (r i).lift hp.pos (oh _),coh,coz,block_exchange (r i).nil (oh _) (oz _)]

theorem high_contact_bounds (hp : p.Prime) (odd : p ≠ 2) (s : ℕ)
    (high : (p-1)*p^s ≤ e) : p^s < e ∧ p^(s+1) < (p-1)*e := by
  have p2 : 2 ≤ p-1 := by have := hp.two_le; omega
  have pos := pow_pos hp.pos s
  have x := Nat.mul_le_mul_right (p^s) p2
  have y := Nat.mul_le_mul_right e p2
  have eq : p^(s+1) = (p-1)*p^s + p^s := by
    rw [pow_succ',← Nat.succ_mul,show (p-1).succ = p by have := hp.pos; omega]
  omega

theorem high_contact_start (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (odd : p ≠ 2) (s : ℕ) (high : (p-1)*p^s ≤ e) (low : e ≤ p^(s+1))
    (oh : ∀ a, InitialOrder (p:R a) e (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    {xs : List (Option ℕ)}
    (x : KernelProfile p d e (fun i => blockCount (h i) (iterLift p X (s+1))) xs) :
    KernelProfile p d (p^(s+1))
      (fun i => blockCount (iterLift p X (s+1)) (iterLift p (h i) 1))
      (exchangeTail (p^(s+1)) e xs) := by
  obtain ⟨lt,bnd⟩ := high_contact_bounds hp odd s high
  simp only [iterLift_step p (h _) 0,iterLift_zero]
  exact reversed_contact_profile r hp odd ((pow_pos hp.pos s).trans lt) low bnd.le
    (fun a => iter_order hp (r a).nil (s+1)) oh (fun _ => Or.inr bnd)
    (fun _ => by rw [project_lift,map_X]) coh x

/-- The critical formula with c=1. The series h is V-1 and s is rho.
    M is measured in the shifted cyclotomic quotient, before the swap. -/
theorem critical_seed (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (odd : p ≠ 2) (s : ℕ) (high : (p-1)*p^s ≤ e)
    (rh : ∀ a, RamifiedRelation p e (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a) :
    ∃ M, SeriesDepth ((p-1)*p^s) (fun a => criticalFactor (R := R a) hp s) h M ∧
      ((p-1)*p^s < e → M = some ((p-1)*p^s)) ∧
      KernelProfile p d e (fun i => blockCount (h i) (iterLift p X (s+1)))
        (balancedEntries e (M.map (·+p^s))) := by
  have hw := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos s)
  obtain ⟨M,depth,moved,above⟩ := ramified_exchange_depth r hp hd field hw high rh
    (fun i => criticalFactor_ramified (R := R i) hp s) coh
    (fun i => criticalFactor_project hp s (π i) (r i).nil)
  refine ⟨M,depth,above,?_⟩
  have lower := (high_contact_bounds hp odd s high).1
  have ext := moved.mul_lower rh (fun a => iter_order hp (r a).nil s) lower (fun i => (r i).nil)
  simp only [criticalFactor_product hp s]
  exact ext.profile r hp.pos (hw.trans_le high) rh

/-- The critical formula with c=1. The series h is V-1 and s is rho.
    M is measured in the shifted cyclotomic quotient, before the swap. -/
theorem critical_initial_profile (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (odd : p ≠ 2) (s : ℕ) (high : (p-1)*p^s ≤ e) (low : e ≤ p^(s+1))
    (rh : ∀ a, RamifiedRelation p e (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a) :
    ∃ M, SeriesDepth ((p-1)*p^s) (fun a => criticalFactor (R := R a) hp s) h M ∧
      ((p-1)*p^s < e → M = some ((p-1)*p^s)) ∧
      KernelProfile p d (p^(s+1))
        (fun i => blockCount (iterLift p X (s+1)) (iterLift p (h i) 1))
        (exchangeTail (p^(s+1)) e (balancedEntries e (M.map (·+p^s)))) := by
  obtain ⟨M,x,y,z⟩ := critical_seed r hp hd field odd s high rh coh
  exact ⟨M,x,y,high_contact_start r hp odd s high low (fun a => (rh a).order (r a).nil) coh z⟩

/-- At exact equality and c > 1 the ordinary recurrence still holds. -/
theorem critical_deep_profile (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (odd : p ≠ 2) (s : ℕ) (eq : e = (p-1)*p^s)
    (oh : ∀ a, InitialOrder (p:R a) e (h a))
    (origin : ∀ a, (p:R a)^2 ∣ constantCoeff (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    {xs : List (Option ℕ)}
    (x : KernelProfile p d (p^s) (fun i => blockCount (iterLift p X s) (h i)) xs) :
    KernelProfile p d (p^(s+1))
      (fun i => blockCount (iterLift p X (s+1)) (iterLift p (h i) 1))
      (contactStep (p^s) e (p^(s+1)) xs) := by
  have le := (high_contact_bounds hp odd s eq.ge).1.le
  have low : e ≤ p^(s+1) := by rw [eq,pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  have S := reversed_contact_profile r hp odd (pow_pos hp.pos s) le eq.le oh
    (fun i => iter_order hp (r i).nil s) (fun i => Or.inl (origin i)) coh
    (fun i => by rw [project_lift,map_X]) x
  have eq' : contactStep (p^s) e (p^(s+1)) xs =
      exchangeTail (p^(s+1)) e (exchangeTail e (p^s) xs) := by
    simp [contactStep,exchangeTail,raiseEntries,List.append_assoc]
  rw [eq']
  apply high_contact_start r hp odd s eq.ge low oh coh
  simp only [iterLift_step]
  exact S
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d e : ℕ} {h : ∀ i, PowerSeries (R i)}

theorem contact_constant_compat (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (a : ℕ) : π a (constantCoeff (h (a+1))) = constantCoeff (h a) := by
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_map,coh,coeff_zero_eq_constantCoeff_apply]

theorem contact_constant_cases (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (dv : ∀ a, (p:R a) ∣ constantCoeff (h a)) :
    (constantCoeff (h 2) ≠ 0 → ∀ a, ∃ b : R a, IsUnit b ∧ constantCoeff (h a) = (p:R a)*b) ∧
    (constantCoeff (h 2) = 0 → ∀ a, (p:R a)^2 ∣ constantCoeff (h a)) := by
  obtain ⟨b,hb,eb⟩ := (divided_coordinate r (fun a => constantCoeff (h a))
    (contact_constant_compat coh) dv).exists
  have zero : constantCoeff (h 2) = 0 ↔ b 1 = 0 := by
    rw [eb 2,(r 1).2.1,hb]
  constructor
  · intro ne a
    refine ⟨b a,?_,eb a⟩
    cases a with
    | zero =>
      rw [show b 0 = 1 by rw [precision_zero_eq (r 0) (b 0),precision_zero_eq (r 0) 1]]
      exact isUnit_one
    | succ a => exact tower_unit_at_one r hp.pos field b hb (mt zero.mpr ne) a
  · intro eq a
    cases a with
    | zero =>
      rw [precision_zero_eq (r 0) (constantCoeff (h 0))]
      exact dvd_zero _
    | succ a =>
      rw [eb,sq]
      exact mul_dvd_mul_left _ (tower_dvd_at_one r hp hd field b hb (zero.mp eq) a)

/-- The test for c=1 needs only the constant coefficient at precision two. -/
theorem critical_first_digit (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (odd : p ≠ 2) (s : ℕ) (high : (p-1)*p^s ≤ e) (low : e ≤ p^(s+1))
    (oh : ∀ a, InitialOrder (p:R a) e (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (first : constantCoeff (h 2) ≠ 0) :
    ∃ M, SeriesDepth ((p-1)*p^s) (fun a => criticalFactor (R := R a) hp s) h M ∧
      ((p-1)*p^s < e → M = some ((p-1)*p^s)) ∧
      KernelProfile p d (p^(s+1))
        (fun i => blockCount (iterLift p X (s+1)) (iterLift p (h i) 1))
        (exchangeTail (p^(s+1)) e (balancedEntries e (M.map (·+p^s)))) := by
  have he := (pow_pos hp.pos s).trans (high_contact_bounds hp odd s high).1
  have dv (a : ℕ) : (p:R a) ∣ constantCoeff (h a) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (oh a).2 0 he
  apply critical_initial_profile r hp hd field odd s high low _ coh
  intro a
  obtain ⟨_,u,eq⟩ := (contact_constant_cases r hp hd field coh dv).1 first a
  exact (oh a).ramified he u eq

theorem contact_rank_one (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a) :
    KernelProfile p d (p^0) (fun i => blockCount (iterLift p X 0) (h i))
      [scalarDepth (fun i => constantCoeff (h i))] := by
  rw [pow_zero]
  refine ⟨rfl,?_⟩
  intro a
  have oh := iter_order hp (r a).nil 0
  rw [pow_zero] at oh
  have eq : blockMap (iterLift p X 0) (h a) =
      constantIn (iterLift p X 0) (constantCoeff (h a)) := by
    rw [iterLift_zero]
    apply (cut_eq X _ _).mpr
    simp [X_dvd_iff]
  dsimp only
  rw [rank_one_kernel (r a).nil oh _ _ eq]
  simp only [truncMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact scalar_tower r (tower_locality r hp.pos field)
    (fun a => constantCoeff (h a)) (contact_constant_compat coh) a
end

/-! The capped case also allows the order to be larger than the
    cutoff, including a zero series in the residue field. -/
def OrderAtLeast {R : Type*} [CommRing R] (p q : ℕ) (z : PowerSeries R) :=
  ∀ i < q, (p:R) ∣ coeff i z

section
variable {R : Type*} [CommRing R] {p q : ℕ} {h z : PowerSeries R}

theorem OrderAtLeast.compare (oz : OrderAtLeast p q z) (oh : InitialOrder (p:R) q h) :
    ∃ B D : PowerSeries R, z = h*B+(p:PowerSeries R)*D := by
  let t := highPart q z
  have low (i : ℕ) : (p:R) ∣ coeff i (z-X^q*t) := by
    rw [map_sub,coeff_X_pow_mul']
    split
    · next hi => rw [show t = highPart q z from rfl,highPart,coeff_mk,Nat.sub_add_cancel hi,sub_self]
                 exact dvd_zero _
    · next hi => rw [sub_zero]; exact oz i (by omega)
  choose v hv using low
  have ex : z = X^q*t+(p:PowerSeries R)*PowerSeries.mk v := by
    rw [add_comm,← sub_eq_iff_eq_add,← map_natCast (PowerSeries.C (R := R))]
    apply PowerSeries.ext
    intro i
    rw [hv,coeff_C_mul,coeff_mk]
  obtain ⟨u,l,hu,eq⟩ := oh.decompose
  let B := (↑hu.unit⁻¹ : PowerSeries R)*t
  have e : u*B = t := by
    unfold B
    rw [← mul_assoc,show u*(↑hu.unit⁻¹ : PowerSeries R) = 1 from hu.unit.mul_inv,one_mul]
  refine ⟨B,PowerSeries.mk v-l*B,?_⟩
  rw [ex,eq,add_mul,mul_assoc (X^q),e]
  ring

theorem OrderAtLeast.unit_factor (oz : OrderAtLeast p q z) (oh : InitialOrder (p:R) q h)
    (origin : constantCoeff h = 0) {b : R} (hb : IsUnit b) (eq : constantCoeff z = (p:R)*b) :
    ∃ U : (PowerSeries R)ˣ, h ∣ z-(U:PowerSeries R)*(p:PowerSeries R) := by
  obtain ⟨B,D,rel⟩ := oz.compare oh
  have c : (p:R)*constantCoeff D = (p:R)*b := by
    rw [rel,map_add,map_mul,map_mul,origin,zero_mul,zero_add,map_natCast] at eq
    exact eq
  let V := D-PowerSeries.C (constantCoeff D)+PowerSeries.C b
  have unit : IsUnit V := isUnit_iff_constantCoeff.mpr (by simpa [V] using hb)
  have ex : (p:PowerSeries R)*PowerSeries.C (constantCoeff D) =
      (p:PowerSeries R)*PowerSeries.C b := by
    rw [← map_natCast (PowerSeries.C (R := R)),← map_mul,c,map_mul]
  refine ⟨unit.unit,B,?_⟩
  rw [unit.unit_spec,mul_comm V]
  unfold V
  rw [mul_add,mul_sub,ex,sub_add_cancel,rel,add_sub_cancel_right]
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d : ℕ} {h : ∀ i, PowerSeries (R i)}

theorem contact_start_shallow (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (s : ℕ)
    (oh : ∀ a, OrderAtLeast p (p^s) (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (first : constantCoeff (h 2) ≠ 0) :
    KernelProfile p d (p^s) (fun i => blockCount (iterLift p X s) (h i))
      (List.replicate (p^s) (some 1)) := by
  have dv (a : ℕ) : (p:R a) ∣ constantCoeff (h a) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact oh a 0 (pow_pos hp.pos s)
  refine ⟨List.length_replicate,?_⟩
  rintro (_|a)
  · simp [blockCount_zero_precision (r 0),truncMass]
  · have ord := iter_order hp (r a).2.2.1 s
    obtain ⟨b,hb,eq⟩ := (contact_constant_cases r hp hd field coh dv).1 first (a+1)
    obtain ⟨U,dv'⟩ := (oh (a+1)).unit_factor ord (lift_origin p s) hb eq
    dsimp only
    rw [block_associate U dv',← mul_one (p:PowerSeries (R (a+1))),(r a).lift hp.pos ord,
      map_one,block_unit_count _ _ isUnit_one,mul_one]
    simp [truncMass,List.sum_replicate]
end

section
variable {R : Type*} [CommRing R] {p s j k : ℕ}

theorem twist_block (hp : p.Prime) (le : s ≤ j) (h : PowerSeries R) (k : ℕ) :
    blockCount (iterLift p X s) ((((1+X)^k)*(1+h))^(p^j)-1) =
      blockCount (iterLift p X s) (iterLift p h j) := by
  let f := iterLift p (X (R := R)) s
  have eq : blockMap f (iterLift p X j) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (iter_dvd hp X le)
  rw [iterLift,map_sub,map_one,sub_eq_zero] at eq
  apply block_associate 1
  rw [Units.val_one,one_mul]
  apply (cut_eq f _ _).mp
  rw [mul_pow,← pow_mul,Nat.mul_comm k,pow_mul,iterLift,map_sub,map_mul,
    map_pow (blockMap f) ((1+X)^(p^j)),eq,one_pow,one_mul,map_sub]

theorem OrderAtLeast.lift_divisible {ρ : ℕ} (hp : p.Prime) {a : ℕ} (nil : (p:R)^a = 0)
    {h : PowerSeries R} (oh : OrderAtLeast p (p^ρ) h) (le : s ≤ j+ρ) :
    ∃ D : PowerSeries R, iterLift p X s ∣ iterLift p h j-(p:PowerSeries R)*D := by
  obtain ⟨B,D,eq⟩ := oh.compare (iter_order hp nil ρ)
  rw [mul_comm _ B] at eq
  have rel := lift_relation hp _ _ _ _ eq j
  have ei : iterLift p (iterLift p (X (R := R)) ρ) j = iterLift p X (j+ρ) := by
    unfold iterLift
    rw [show 1+((1+X)^(p^ρ)-1:PowerSeries R) = (1+X)^(p^ρ) by ring,
      ← pow_mul,← pow_add,Nat.add_comm ρ j]
  rw [ei] at rel
  refine ⟨dividedAt p (iterLift p X ρ) h B D j,?_⟩
  rw [rel,add_sub_cancel_right]
  exact dvd_mul_of_dvd_right (iter_dvd hp X le) _
end

/-- The last shift r-s+rho also works at the cutoff e=p^s. -/
theorem contact_endpoint {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
    {p d s j ρ : ℕ} {h : ∀ i, PowerSeries (R i)}
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime) (odd : p ≠ 2)
    (rs : ρ ≤ s) (sj : s ≤ j) (k : ℕ) (oh : ∀ a, OrderAtLeast p (p^ρ) (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    {xs : List (Option ℕ)} (x : KernelProfile p d (p^s)
      (fun i => blockCount (iterLift p X s) (iterLift p (h i) (s-ρ))) xs) :
    KernelProfile p d (p^s)
      (fun i => blockCount (iterLift p X s) (((1+X)^k*(1+h i))^(p^j)-1))
      (shiftEntries (j-s+ρ) xs) := by
  have aux (n : ℕ) : KernelProfile p d (p^s)
      (fun i => blockCount (iterLift p X s) (iterLift p (h i) (s-ρ+n))) (shiftEntries n xs) := by
    induction n with
    | zero => rw [shiftEntries_zero]; exact x
    | succ n ih =>
      rw [shiftEntries_step]
      apply ih.bump (blockCount_zero_precision (r 0) _ _)
      intro a
      obtain ⟨D,dv⟩ := (oh (a+1)).lift_divisible (s := s) (j := s-ρ+n) hp
        (r a).2.2.1 (by omega)
      have eq := raised_count hp (r a) (iter_order hp (r a).2.2.1 s)
        (pow_pos hp.pos s) D dv (fun f => (odd f).elim)
      rw [project_lift,project_lift,map_X,coh] at eq
      rw [← Nat.add_assoc,iterLift_step p (h (a+1))]
      exact eq
  have last := aux (j-s+ρ)
  rw [show s-ρ+(j-s+ρ) = j by omega] at last
  simp only [twist_block hp sj]
  exact last

/-! The unequal-order step used in both directions. No recurrence for
    the kernel sizes is assumed. -/
section
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {p a d A B : ℕ} {π : R →+* S} {σ : S →+* T}
variable {f g : PowerSeries R}

theorem contact_divided_order (hp : p.Prime) (odd : p ≠ 2) (nil : (p:R)^a = 0)
    (ha : 0 < A) (lt : A < B) (of' : InitialOrder (p:R) A f) (og : InitialOrder (p:R) B g) :
    ∃ k D : PowerSeries R, g = k*f+p*D ∧ InitialOrder (p:R) B (dividedH p f g k D) ∧
      IsUnit (dividedA p g D) := by
  obtain ⟨k,D,eg,small⟩ := of'.compare og lt.le
  rw [mul_comm f k] at eg
  have hf := of'.at_zero ha
  have hg := og.at_zero (ha.trans lt)
  have hk : atOrigin p k = 0 := by simp [atOrigin,small lt]
  have hA := (divided_residue (atOrigin p) hp.two_le (scalar_zero p) f g k D eg hf).2.2
    (fun h => (odd h).elim)
  have hJ : atOrigin p (dividedJ p g (k*f)) = 0 := by
    unfold dividedJ
    rw [map_add,map_mul,map_mul,map_pow,hk,hg,zero_mul,zero_mul,
      zero_pow (show p-2 ≠ 0 by have := hp.two_le; omega),zero_add]
  let l := dividedA p g D - k^(p-1)*(1+f*binTail p f)+D*dividedJ p g (k*f)
  have hl : IsUnit l := by
    apply origin_lift_unit nil
    unfold l
    rw [map_add,map_sub,map_mul,map_mul,map_pow,hA,hJ,hk,
      zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne',zero_mul,mul_zero,sub_zero,add_zero]
    exact isUnit_one
  have eU : dividedU p f g k D = k*l := by
    unfold dividedU l
    rw [mul_add k,mul_sub k,← mul_assoc k (k^(p-1)),← pow_succ',Nat.sub_add_cancel hp.pos]
    ring
  refine ⟨k,D,eg,?_,origin_lift_unit nil _ (by rw [hA]; exact isUnit_one)⟩
  obtain ⟨u,v,hu,rel⟩ := og.decompose
  have ex : dividedH p f g k D =
      X^B*(u*l)+(p:PowerSeries R)*(v*l+D*(dividedA p g D-l)) := by
    unfold dividedH
    rw [eU,← mul_assoc f k,mul_comm f k,
      show k*f = g-(p:PowerSeries R)*D from (eq_sub_of_add_eq eg.symm),rel]
    ring
  rw [ex]
  exact order_from_split nil _ _ _ (hu.mul hl)

theorem contact_unequal_count (r : DigitDrop p (a+1) d π) (t : DigitDrop p a d σ)
    (hp : p.Prime) (odd : p ≠ 2) (ha : 0 < A) (lt : A < B) (high : B < (p-1)*A)
    (of' : InitialOrder (p:R) A f) (og : InitialOrder (p:R) B g) :
    blockCount ((1+f)^p-1) ((1+g)^p-1) = p^(d*(p*A+B)) *
      blockCount (PowerSeries.map σ (PowerSeries.map π f)) (PowerSeries.map σ (PowerSeries.map π g)) := by
  have nil := r.2.2.1
  obtain ⟨k,D,eg,oH,unit⟩ := contact_divided_order hp odd nil ha lt of' og
  let H := dividedH p f g k D
  have hH : blockCount ((1+f)^p-1) ((1+g)^p-1) =
      blockCount ((1+f)^p-1) ((p:PowerSeries R)*H) := by
    apply block_associate 1
    refine ⟨k^p,?_⟩
    rw [Units.val_one,one_mul,divided_identity hp f g k D eg,add_sub_cancel_right,mul_comm]
  have h : f ∣ H-dividedA p g D*g := by
    refine ⟨dividedU p f g k D - dividedA p g D*k,?_⟩
    unfold H dividedH
    rw [eg]
    ring
  have e := map_dvd (PowerSeries.map π) h
  rw [map_sub,map_mul] at e
  have F := of'.next hp nil
  have hF := F.project π _
  have ho := oH.project π _
  have fo := of'.project π _
  change InitialOrder (p:S) B (PowerSeries.map π H) at ho
  rw [hH,r.lift hp.pos F,block_exchange r.nil hF ho]
  rw [map_sub,map_pow,map_add,map_one]
  rw [contact_raise_relation hp odd r.nil ho fo ha high.le (Or.inr high),
    t.lift hp.pos ho,block_exchange t.nil (ho.project σ _) (fo.project σ _),
    block_project_associate σ _ (unit.map (PowerSeries.map π)) e,← mul_assoc,← pow_add,
    ← Nat.mul_add]
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d A B : ℕ} {f g : ∀ i, PowerSeries (R i)}

theorem ordinary_contact_profile (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (odd : p ≠ 2) (ha : 0 < A) (le : A ≤ B) (high : B < (p-1)*A)
    (of' : ∀ a, InitialOrder (p:R a) A (f a)) (og : ∀ a, InitialOrder (p:R a) B (g a))
    (cof : ∀ a, PowerSeries.map (π a) (f (a+1)) = f a)
    (cog : ∀ a, PowerSeries.map (π a) (g (a+1)) = g a)
    (eq : A = B → ∀ a, ∃ k D : PowerSeries (R a), g a = k*f a+p*D ∧
      IsUnit (atOrigin p k - (atOrigin p k)^p))
    {xs : List (Option ℕ)} (x : KernelProfile p d A (fun i => blockCount (f i) (g i)) xs) :
    KernelProfile p d (p*A)
      (fun i => blockCount ((1+f i)^p-1) ((1+g i)^p-1)) (contactStep A B (p*A) xs) := by
  have bq := high.le.trans (Nat.mul_le_mul_right A (show p-1 ≤ p by omega))
  apply KernelProfile.contact le bq x (blockCount_zero_precision (r 0) _ _)
  · have nil := (r 0).2.2.1
    have pz : (p:PowerSeries (R 1)) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := R 1)),show (p:R 1) = 0 by
        simpa using nil,map_zero]
    obtain ⟨k,D,eg,_⟩ := (of' 1).compare (og 1) le
    rw [mul_comm _ k] at eg
    have dv : (1+f 1)^p-1 ∣ (1+g 1)^p-1 := by
      rw [divided_identity hp _ _ _ _ eg,pz,zero_mul,add_zero]
      exact dvd_mul_left _ _
    rw [block_vanish nil _ _ ((of' 1).next hp nil) dv,(r 0).2.2.2.1,pow_one,← pow_mul]
  · intro i
    rcases le.eq_or_lt with same|lt
    · subst B
      obtain ⟨k,D,eg,hk⟩ := eq rfl (i+2)
      have count := lifted_kernel hp (r (i+1)) (r i) ha _ _ _ _ eg (of' _) hk
        (fun h => (odd h).elim)
      rw [cof,cog,cof,cog] at count
      exact count
    · have count := contact_unequal_count (r (i+1)) (r i) hp odd ha lt high (of' _) (og _)
      rw [cof,cog,cof,cog] at count
      exact count
end

def contactIterations (p A B j : ℕ) (xs : List (Option ℕ)) : ℕ → List (Option ℕ)
  | 0 => xs
  | n+1 => contactStep (A*p^(j+n)) (B*p^(j+n)) (A*p^(j+n+1))
      (contactIterations p A B j xs n)

theorem contactIterations_reverse (p u e : ℕ) (xs : List (Option ℕ)) (n : ℕ) :
    exchangeTail (p*u*p^n) (e*p^n) (contactIterations p e (p*u) 0 xs n) =
      contactIterations p u e 1 (exchangeTail (p*u) e xs) n := by
  induction n with
  | zero => simp [contactIterations]
  | succ n ih =>
    rw [contactIterations,contactIterations,← ih,zero_add,Nat.add_comm 1 n,
      show u*p^(n+1) = p*u*p^n by rw [pow_succ']; ring,
      show u*p^(n+1+1) = p*u*p^(n+1) by rw [pow_succ']; ring]
    exact contact_reverse _ _ _ _ _

theorem InitialOrder.iter {R : Type*} [CommRing R] {p a A : ℕ} {f : PowerSeries R}
    (of' : InitialOrder (p:R) A f) (hp : p.Prime) (nil : (p:R)^a = 0) (i : ℕ) :
    InitialOrder (p:R) (A*p^i) (iterLift p f i) := by
  induction i with
  | zero => simpa [iterLift_zero] using of'
  | succ i ih =>
    rw [iterLift_step,show A*p^(i+1) = p*(A*p^i) by rw [pow_succ']; ring]
    exact ih.next hp nil

theorem contact_lift_add {R : Type*} [CommRing R] (p : ℕ) (z : PowerSeries R) (s n : ℕ) :
    iterLift p (iterLift p z s) n = iterLift p z (s+n) := by
  unfold iterLift
  rw [show 1+((1+z)^(p^s)-1) = (1+z)^(p^s) by ring,← pow_mul,← pow_add]

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d A B : ℕ} {f g : ∀ i, PowerSeries (R i)}

theorem ordinary_contact_iterations (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (odd : p ≠ 2) (ha : 0 < A) (le : A ≤ B) (high : B < (p-1)*A)
    (of' : ∀ a, InitialOrder (p:R a) A (f a)) (og : ∀ a, InitialOrder (p:R a) B (g a))
    (cof : ∀ a, PowerSeries.map (π a) (f (a+1)) = f a)
    (cog : ∀ a, PowerSeries.map (π a) (g (a+1)) = g a)
    (eq : A = B → ∀ a, ∃ k D : PowerSeries (R a), g a = k*f a+p*D ∧
      IsUnit (atOrigin p k - (atOrigin p k)^p))
    {xs : List (Option ℕ)} (x : KernelProfile p d A (fun i => blockCount (f i) (g i)) xs)
    (n : ℕ) : KernelProfile p d (A*p^n)
      (fun i => blockCount (iterLift p (f i) n) (iterLift p (g i) n))
      (contactIterations p A B 0 xs n) := by
  induction n with
  | zero => simpa only [pow_zero,mul_one,iterLift_zero,contactIterations] using x
  | succ n ih =>
    have pos := pow_pos hp.pos n
    have bound : B*p^n < (p-1)*(A*p^n) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right high pos
    rw [contactIterations,zero_add,show A*p^(n+1) = p*(A*p^n) by rw [pow_succ']; ring]
    simp only [iterLift_step]
    apply ordinary_contact_profile r hp odd (Nat.mul_pos ha pos)
      (Nat.mul_le_mul_right _ le) bound (fun a => (of' a).iter hp (r a).nil n)
      (fun a => (og a).iter hp (r a).nil n)
      (fun a => by rw [project_lift,cof]) (fun a => by rw [project_lift,cog]) _ ih
    intro same a
    obtain ⟨k,D,eg,hk⟩ := eq (Nat.eq_of_mul_eq_mul_right pos same) a
    exact ⟨_,_,lift_relation hp _ _ _ _ eg n,slope_power hp k hk n⟩
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d e ρ : ℕ} {h : ∀ i, PowerSeries (R i)}

/-- All levels below the critical order. At equal orders the quotient
    of the two leading coefficients must have nontrivial Frobenius. -/
theorem low_contact_tower (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (odd : p ≠ 2) (le : p^ρ ≤ e) (low : e < (p-1)*p^ρ)
    (oh : ∀ a, InitialOrder (p:R a) e (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (eq : p^ρ = e → ∀ a, ∃ k D : PowerSeries (R a), h a = k*iterLift p X ρ+(p:PowerSeries (R a))*D ∧
      IsUnit (atOrigin p k - (atOrigin p k)^p))
    {xs : List (Option ℕ)}
    (x : KernelProfile p d (p^ρ) (fun i => blockCount (iterLift p X ρ) (h i)) xs)
    (n : ℕ) : KernelProfile p d (p^(ρ+n))
      (fun i => blockCount (iterLift p X (ρ+n)) (iterLift p (h i) n))
      (contactIterations p (p^ρ) e 0 xs n) := by
  have res := ordinary_contact_iterations r hp odd (pow_pos hp.pos ρ) le low
    (fun i => iter_order hp (r i).nil ρ) oh
    (fun i => by rw [project_lift,map_X]) coh eq x n
  simpa only [← pow_add,contact_lift_add] using res

/-- Reversing the two series at every level gives the original
    recurrence after the exceptional first step. -/
theorem high_contact_tower (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (odd : p ≠ 2) (high : (p-1)*p^ρ ≤ e) (low : e < p^(ρ+1))
    (oh : ∀ a, InitialOrder (p:R a) e (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    {xs : List (Option ℕ)}
    (x : KernelProfile p d e (fun i => blockCount (h i) (iterLift p X (ρ+1))) xs)
    (n : ℕ) : KernelProfile p d (p^(ρ+1+n))
      (fun i => blockCount (iterLift p X (ρ+1+n)) (iterLift p (h i) (n+1)))
      (contactIterations p (p^ρ) e 1 (exchangeTail (p*p^ρ) e xs) n) := by
  obtain ⟨lt,bnd⟩ := high_contact_bounds hp odd ρ high
  have he := (pow_pos hp.pos ρ).trans lt
  have pos := pow_pos hp.pos n
  have S := ordinary_contact_iterations r hp odd he low.le bnd oh
    (fun i => iter_order hp (r i).nil (ρ+1)) coh
    (fun i => by rw [project_lift,map_X]) (fun eq => (low.ne eq).elim) x n
  have strict : p^(ρ+1)*p^n < (p-1)*(e*p^n) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right bnd pos
  have res := reversed_contact_profile r hp odd (Nat.mul_pos he pos)
    (Nat.mul_le_mul_right _ low.le) strict.le
    (fun a => (iter_order hp (r a).nil (ρ+1)).iter hp (r a).nil n)
    (fun a => (oh a).iter hp (r a).nil n) (fun _ => Or.inr strict)
    (fun _ => by rw [project_lift,project_lift,map_X])
    (fun _ => by rw [project_lift,coh]) S
  rw [← contactIterations_reverse,← pow_succ']
  simpa only [← pow_add,contact_lift_add,iterLift_step p (h _) n] using res
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d e ρ : ℕ} {h : ∀ i, PowerSeries (R i)}

theorem equal_contact_ratio (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (oh : ∀ a, InitialOrder (p:R a) (p^ρ) (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (ne : coeff (p^ρ) (h 1) ≠ coeff (p^ρ) (h 1)^p)
    (a : ℕ) : ∃ k D : PowerSeries (R a), h a = k*iterLift p X ρ+(p:PowerSeries (R a))*D ∧
      IsUnit (atOrigin p k - (atOrigin p k)^p) := by
  let t := fun i => coeff (p^ρ) (h i) - coeff (p^ρ) (h i)^p
  have co (i : ℕ) : π i (t (i+1)) = t i := by
    unfold t
    rw [map_sub,map_pow,← coeff_map,coh]
  have unit : IsUnit (t a) := by
    cases a with
    | zero =>
      rw [show t 0 = 1 by rw [precision_zero_eq (r 0) (t 0),precision_zero_eq (r 0) 1]]
      exact isUnit_one
    | succ i => exact tower_unit_at_one r hp.pos field t co (sub_ne_zero.mpr ne) i
  obtain ⟨u,v,_,rel⟩ := (oh a).decompose
  obtain ⟨D,hD⟩ := iter_monomial (R := R a) hp ρ
  refine ⟨u,v-u*D,by rw [rel,hD]; ring,?_⟩
  let Q := Ideal.Quotient.mk (Ideal.span {(p:R a)})
  have eq : Q (coeff (p^ρ) (h a)) = atOrigin p u := by
    rw [rel,← map_natCast (PowerSeries.C (R := R a)),map_add,coeff_C_mul,coeff_X_pow_mul',
      ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_add,map_mul,
      map_natCast,show (p:ModScalar (R a) p) = 0 from scalar_zero p,zero_mul,add_zero]
    rfl
  have hu := unit.map Q
  unfold t at hu
  rw [map_sub,map_pow,eq] at hu
  exact hu
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d e ρ j : ℕ} {h : ∀ i, PowerSeries (R i)}

theorem contact_residue_order (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (top : coeff e (h 1) ≠ 0) (low : ∀ i < e, coeff i (h 1) = 0)
    (a : ℕ) : InitialOrder (p:R a) e (h a) := by
  have co (j i : ℕ) : π i (coeff j (h (i+1))) = coeff j (h i) := by rw [← coeff_map,coh]
  cases a with
  | zero =>
    refine ⟨?_,fun i _ => ?_⟩
    · rw [show coeff e (h 0) = 1 by
        rw [precision_zero_eq (r 0) (coeff e (h 0)),precision_zero_eq (r 0) 1]]
      exact isUnit_one
    · rw [precision_zero_eq (r 0) (coeff i (h 0))]
      exact dvd_zero _
  | succ i =>
    exact ⟨tower_unit_at_one r hp.pos field (fun a => coeff e (h a)) (co e) top i,
      fun j lt => tower_dvd_at_one r hp hd field (fun a => coeff j (h a)) (co j) (low j lt) i⟩

/-- From residue contact and c=1 to all kernel sizes for the actual
    twisted series, including the balanced exceptional list. The
    manuscript indices are s=rho+1+n and r=j. -/
theorem critical_endpoint (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (high : (p-1)*p^ρ ≤ e) (low : e < p^(ρ+1))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (top : coeff e (h 1) ≠ 0) (small : ∀ i < e, coeff i (h 1) = 0)
    (first : constantCoeff (h 2) ≠ 0) :
    ∃ M, SeriesDepth ((p-1)*p^ρ) (fun a => criticalFactor (R := R a) hp ρ) h M ∧
      ((p-1)*p^ρ < e → M = some ((p-1)*p^ρ)) ∧
      ∀ n j k : ℕ, ρ+1+n ≤ j → KernelProfile p d (p^(ρ+1+n))
        (fun i => blockCount (iterLift p X (ρ+1+n)) (((1+X)^k*(1+h i))^(p^j)-1))
        (shiftEntries (j-(ρ+1+n)+ρ) (contactIterations p (p^ρ) e 1
          (exchangeTail (p*p^ρ) e (balancedEntries e (M.map (·+p^ρ)))) n)) := by
  have oh := contact_residue_order r hp hd field coh top small
  have lt := (high_contact_bounds hp odd ρ high).1
  have he := (pow_pos hp.pos ρ).trans lt
  have dv (a : ℕ) : (p:R a) ∣ constantCoeff (h a) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (oh a).2 0 he
  have rh (a : ℕ) : RamifiedRelation p e (h a) := by
    obtain ⟨_,u,eq⟩ := (contact_constant_cases r hp hd field coh dv).1 first a
    exact (oh a).ramified he u eq
  obtain ⟨M,depth,above,seed⟩ := critical_seed r hp hd field odd ρ high rh coh
  refine ⟨M,depth,above,?_⟩
  intro n j k bound
  apply contact_endpoint (ρ := ρ) r hp odd (by omega) bound k
    (fun a i hi => (oh a).2 i (hi.trans lt)) coh
  rw [show ρ+1+n-ρ = n+1 by omega]
  exact high_contact_tower r hp odd high low oh coh seed n

theorem ordinary_endpoint (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (le : p^ρ ≤ e) (low : e < (p-1)*p^ρ)
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (top : coeff e (h 1) ≠ 0) (small : ∀ i < e, coeff i (h 1) = 0)
    (eq : p^ρ = e → coeff e (h 1) ≠ coeff e (h 1)^p)
    {xs : List (Option ℕ)}
    (x : KernelProfile p d (p^ρ) (fun i => blockCount (iterLift p X ρ) (h i)) xs)
    (n k : ℕ) (bound : ρ+n ≤ j) :
    KernelProfile p d (p^(ρ+n))
      (fun i => blockCount (iterLift p X (ρ+n)) (((1+X)^k*(1+h i))^(p^j)-1))
      (shiftEntries (j-(ρ+n)+ρ) (contactIterations p (p^ρ) e 0 xs n)) := by
  have oh := contact_residue_order r hp hd field coh top small
  apply contact_endpoint (ρ := ρ) r hp odd (by omega) bound k
    (fun a i hi => (oh a).2 i (hi.trans_le le)) coh
  rw [show ρ+n-ρ = n by omega]
  apply low_contact_tower r hp odd le low oh coh _ x
  intro same
  subst e
  exact equal_contact_ratio r hp field oh coh (eq rfl)
end

end Ducci
