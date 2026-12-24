module
public import Twist
public import Splitting
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section
namespace Ducci.SlopeTest

open PowerSeries

/-! The first two nontrivial layers at a smooth zero. Both primes two
and odd primes are included. All counts use the actual cyclic block. -/

section
variable {R : Type*} [CommRing R] {p : ℕ}

/-- In precision two the p-th power ignores the last digit. -/
theorem last_digit_power (nil : (p : R)^2 = 0) (x t : R) :
    (x + p*t)^p = x^p := by
  obtain ⟨w,h⟩ := linear_difference ((Polynomial.X : Polynomial R)^p) (x+p*t) x
  rw [Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_X,
    Polynomial.derivative_X_pow,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,add_sub_cancel_left] at h
  rw [← sub_eq_zero,h,show (p:R)*t*(p*x^(p-1)+p*t*w) =
      (p:R)^2 * (t*x^(p-1)+t^2*w) by ring,nil,zero_mul]

theorem residue_iter (hp : p.Prime) (hz : (p:R) = 0) (x : PowerSeries R) (i : ℕ) :
    iterLift p x i = x^(p^i) := by
  induction i with
  | zero => simp [iterLift_zero]
  | succ i ih =>
    rw [iterLift_step,ih,bin_expansion hp,← map_natCast (PowerSeries.C (R := R)),
      hz,map_zero,zero_mul,zero_mul,add_zero,← pow_mul,pow_succ]

theorem residue_count {e q : ℕ} {z : PowerSeries R}
    (nil : (p:R)^1 = 0) (hz : InitialOrder (p:R) e z) (le : e ≤ q) :
    blockCount (X^q) z = Nat.card R ^ e := by
  have h := hz.tail_dvd nil
  rw [one_mul] at h
  rw [block_exchange nil (monomial_order _ q) hz]
  exact block_vanish nil _ _ hz (h.trans (pow_dvd_pow _ le))

end

section
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {p d : ℕ}
    {π : R →+* S} {σ : S →+* T}

/-- At contact at least two the pure p-th power has order at least
twice the block length. The surviving term is p times a unit times the
previous iterate, including the dyadic case. -/
theorem second_step (hp : p.Prime) (r : DigitDrop p 1 d π) (s : DigitDrop p 0 d σ)
    (j : ℕ) (z : PowerSeries R) (two : X^2 ∣ PowerSeries.map π z) :
    blockCount (iterLift p X (j+1)) (iterLift p z (j+1)) =
      p^(d*p^(j+1))*blockCount (X^(p^(j+1))) ((PowerSeries.map π z)^(p^j)) := by
  let g := iterLift p z j
  let f := iterLift p (X (R := R)) (j+1)
  have nil := r.2.2.1
  have zero : (p:S) = 0 := by simpa using r.nil
  have red : PowerSeries.map π g = (PowerSeries.map π z)^(p^j) := by
    rw [show g = _ from rfl,project_lift,residue_iter hp zero]
  have low : OrderAtLeast p (2*p^j) g := by
    intro i hi
    apply r.divides s hp.pos
    rw [← coeff_map,red]
    apply X_pow_dvd_iff.mp _ _ hi
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd two _
  obtain ⟨B,D,hg⟩ := low.compare (monomial_order _ _)
  have psq : (p : PowerSeries R)^2 = 0 := by
    rw [← map_natCast (PowerSeries.C (R := R)),← map_pow,nil,map_zero]
  have of' := iter_order hp nil (j+1)
  have gone : f ∣ g^p := by
    rw [hg,last_digit_power psq,mul_pow,← pow_mul,Nat.mul_assoc,← pow_succ]
    exact dvd_mul_of_dvd_left (of'.tail_dvd nil) _
  have small : atOrigin p g = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact low 0 (Nat.mul_pos (by decide) (pow_pos hp.pos _))
  have unit : IsUnit (1 + g*binTail p g) := by
    apply origin_lift_unit nil
    rw [map_add,map_one,map_mul,small,zero_mul,add_zero]
    exact isUnit_one
  have e : blockCount f ((1+g)^p-1) = blockCount f ((p:PowerSeries R)*g) := by
    apply block_associate unit.unit
    rw [unit.unit_spec,bin_expansion hp,mul_comm (1+g*binTail p g),add_sub_cancel_right]
    exact gone
  rw [iterLift_step p z,e,r.lift hp.pos of',red]
  rw [project_lift,map_X,residue_iter hp zero]

theorem contact_second (hp : p.Prime) (r : DigitDrop p 1 d π) (s : DigitDrop p 0 d σ)
    (field : ∀ x : S, x ≠ 0 → IsUnit x)
    (j : ℕ) (z : PowerSeries R) {e : ℕ} (he : 2 ≤ e) (le : e ≤ p)
    (ord : X^e ∣ PowerSeries.map π z)
    (exact' : e < p → coeff e (PowerSeries.map π z) ≠ 0) :
    blockCount (iterLift p X (j+1)) (iterLift p z (j+1)) = p^(d*(p^(j+1) + e*p^j)) := by
  have size : Nat.card S = p^d := by simpa using r.2.2.2.2
  rw [second_step hp r s j z ((pow_dvd_pow _ he).trans ord),Nat.mul_add,pow_add p (d*p^(j+1))]
  congr 1
  rcases le.eq_or_lt with h|h
  · subst e
    rw [← pow_succ']
    have dv : X^(p^(j+1)) ∣ (PowerSeries.map π z)^(p^j) := by
      rw [pow_succ',pow_mul]
      exact pow_dvd_pow_of_dvd ord _
    rw [block_vanish r.nil _ _ (monomial_order _ _) dv,size,← pow_mul]
  · have o : InitialOrder (p:S) e (PowerSeries.map π z) := by
      refine ⟨field _ (exact' h),fun i hi => ?_⟩
      rw [X_pow_dvd_iff.mp ord _ hi]
      exact dvd_zero _
    have o' := o.power r.nil (p^j)
    rw [Nat.mul_comm (p^j)] at o'
    rw [residue_count r.nil o' (by rw [pow_succ']; exact Nat.mul_le_mul_right _ le),size,← pow_mul]

end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

/-- The unequal-order shift needs no restriction on the slope for
positive smaller order. -/
theorem raise_right (r : ∀ a, DigitDrop p a d (π a)) (hp : p.Prime)
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (hb : ∀ a, π a (b (a+1)) = b a) (j h a : ℕ) :
    mixedCounts p (j+1) (j+1+h) c b (a+h) =
      p^(d*(h*p^(j+1))) * tangentCount p (j+1) (c a) (b a) := by
  induction h with
  | zero => simp [mixedCounts,tangentCount]
  | succ h ih =>
    let u := c (a+h+1)
    let v := b (a+h+1)
    have nil := (r (a+h)).2.2.1
    have eq : iterLift p X (j+1) ∣ iterLift p (tangentSeed p u v) (j+1+h) -
        (p:PowerSeries (R (a+h+1)))*middleAt p u v (j+1+h) := by
      rw [seed_relation hp u v _,add_sub_cancel_right]
      exact dvd_mul_of_dvd_right (iter_dvd hp _ (Nat.le_add_right _ _)) _
    have step := raised_count hp (r (a+h)) (iter_order hp nil (j+1))
      (pow_pos hp.pos _) _ eq (fun _ => middle_residue hp nil u v (by omega))
    unfold u v at step
    rw [project_lift,project_lift,project_seed,map_X,hc,hb] at step
    unfold mixedCounts at *
    rw [← Nat.add_assoc (j+1),← Nat.add_assoc a,iterLift_step p (tangentSeed _ _ _),
      step,ih,← mul_assoc,← pow_add,Nat.succ_mul,add_comm (h * p^(j+1)),Nat.mul_add]

theorem transverse_second (r : ∀ a, DigitDrop p a d (π a)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (sl : constantCoeff (c 1) ≠ constantCoeff (c 1)^p)
    (j : ℕ) (b : R 2) :
    tangentCount p (j+1) (c 2) b = p^(d*(p^(j+1)+p^j)) := by
  let x := fun a => constantCoeff (c a) - (constantCoeff (c a))^p
  have comp (i : ℕ) : π i (x (i+1)) = x i := by
    have e := congrArg (coeff 0) (hc i)
    rw [coeff_map,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply] at e
    unfold x
    rw [map_sub,map_pow,e]
  have hu := tower_unit_at_one r hp.pos field x comp (sub_ne_zero.mpr sl) 1
  have v := hu.map (Ideal.Quotient.mk (Ideal.span {(p:R 2)}))
  unfold x at v
  rw [map_sub,map_pow] at v
  have nil := (r 1).2.2.1
  have main := middle_order hp nil (c 2) b v j
  let f := iterLift p (X (R := R 2)) (j+1)
  let D := middleAt p (c 2) b (j+1)
  have e : tangentCount p (j+1) (c 2) b = blockCount f ((p:PowerSeries (R 2))*D) := by
    apply block_associate 1
    rw [Units.val_one,one_mul,seed_relation hp,add_sub_cancel_right]
    exact dvd_mul_left _ _
  have o : InitialOrder (p:R 1) (p^j) (PowerSeries.map (π 1) D) := main.project _ _
  have hz : (p:R 1) = 0 := by simpa using (r 1).nil
  have size : Nat.card (R 1) = p^d := by simpa using (r 1).2.2.2.2
  rw [e,(r 1).lift hp.pos (iter_order hp nil (j+1)),project_lift,map_X,residue_iter hp hz,
    residue_count (r 1).nil o (Nat.pow_le_pow_right hp.pos (Nat.le_succ _)),size,
    ← pow_mul,← pow_add,Nat.mul_add]

theorem contact_one_iff [Nontrivial (R 1)] (r : ∀ a, DigitDrop p a d (π a)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) {U : PowerSeries (R 1)}
    {k e : ℕ} (best : BestTwist p 1 U k e) (origin : constantCoeff U = 1) :
    1 ≤ e ∧ e ≤ p ∧ (e = 1 ↔ coeff 1 U ≠ coeff 1 U ^ p) := by
  have hz : (p:R 1) = 0 := by simpa using (r 1).nil
  have one := best.max hp hz 0 1 (by rw [pow_one]; exact hp.pos) (by simp [X_dvd_iff,origin])
  refine ⟨one,by simpa using best.2.1,?_,?_⟩
  · intro eq fixed
    have two := best.at_least_two hp hz field (by decide) origin fixed.symm
    omega
  · intro ne
    by_contra h
    have dv := (pow_dvd_pow _ (by omega : 2 ≤ e)).trans best.2.2.1
    have cf := X_pow_dvd_iff.mp dv 1 (by decide)
    have lead := (charp_power_lead hp hz 0 k).2
    simp at lead
    rw [map_sub,sub_eq_zero,lead] at cf
    exact ne (by rw [cf,prime_cast_fixed hp hz])

end

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def transverse (p : ℕ) {K : Type*} [CommRing K] (G : Polynomial (PowerSeries K)) :=
  ∀ z : K, z = z^p → coeff 1 (G.eval 1) + z*constantCoeff (G.derivative.eval 1) ≠ 0

/-- The exact kernel sizes at precisions one, h+1 and h+2. The order e
is defined on the determinant by the same capped maximum as in (3.1).
Only smoothness in the chosen orientation is required. -/
theorem matrix_layers (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) :
    ∃ e, DeterminantContact p (A 1).det e ∧ 1 ≤ e ∧ e ≤ p ∧
      (e = 1 ↔ transverse p (A 1).det) ∧
      ∀ j h, let q := p^(j+1)
             let count := fun a => shiftBlockCount q (p^(j+1+h)) (A a)
             count 1 = p^(d*q) ∧ count (h+1) = p^(d*((h+1)*q)) ∧
             count (h+2) = p^(d*((h+1)*q+e*p^j)) := by
  let G := fun a => (A a).det
  have c0 := origin_compat G (π := π) comp
  have cd := origin_compat (fun a => (G a).derivative) (π := π)
    (fun a => by rw [← Polynomial.derivative_map,show (G (a+1)).map _ = _ from comp a])
  have dv := tower_dvd_at_one r hp hd field (fun a => constantCoeff ((G a).eval 1)) c0 zero
  have unit := tower_unit_at_one r hp.pos field
    (fun a => constantCoeff ((G a).derivative.eval 1)) cd simple
  obtain ⟨U,co,near,root⟩ := implicit_family r hp hd field G comp dv unit
  obtain ⟨c,b,hc,hb,es,slope⟩ := decompose_root r U co near
  have hz : (p:R 1) = 0 := by simpa using (r 0).2.2.1
  have origin : constantCoeff (U 1) = 1 := by simpa [hz,sub_eq_zero] using near 1
  have size : Nat.card (R 1) = p^d := by simpa using (r 1).2.2.2.2
  let _ := (tower_level r hp hd field 0).2
  obtain ⟨k,e,best⟩ := bestTwist_exists hp 1 (U 1)
  obtain ⟨one,le,iff⟩ := contact_one_iff r hp field best origin
  have eq := first_order_root _ _ (root 1) origin
  have cap := best.determinant_contact hp hz (by decide) _ (root 1) origin (unit 0)
  rw [min_eq_right le] at cap
  refine ⟨e,cap,one,le,?_,?_⟩
  · rw [iff]
    constructor
    · intro ne z fix cancel
      have equal : coeff 1 (U 1) = z := (unit 0).mul_left_inj.mp
        (add_left_cancel (eq.trans cancel.symm))
      exact ne (by rw [equal,← fix])
    · exact fun test fixed => test _ fixed eq
  · intro j h q count
    have reduce (a : ℕ) : count (a+1) = mixedCounts p (j+1) (j+1+h) c b (a+1) := by
      obtain ⟨fin,loc⟩ := tower_level r hp hd field a
      have nil := (r a).2.2.1
      have small : ¬IsUnit (1-constantCoeff (U (a+1))) := by
        obtain ⟨v,hv⟩ := near (a+1)
        have hn : IsNilpotent (constantCoeff (U (a+1))-1) :=
          ⟨a+1,by rw [hv,mul_pow,nil,zero_mul]⟩
        simpa only [neg_sub] using hn.neg.not_isUnit
      unfold count q
      rw [shift_block_count hp nil _ _ _ _ (root _) small (unit a),es]
      rfl
    have second : tangentCount p (j+1) (c 2) (b 2) = p^(d*(q + e*p^j)) := by
      rcases one.eq_or_lt with same|two
      · have sl := iff.mp same.symm
        rw [slope] at sl
        rw [← same,one_mul]
        exact transverse_second r hp field hc sl j _
      · have first : X^e ∣ PowerSeries.map (π 1) (twistSeries (U 2) k) := by
          rw [twist_project,co]
          exact best.div
        have exact' (lt : e < p) : coeff e (PowerSeries.map (π 1) (twistSeries (U 2) k)) ≠ 0 := by
          rw [twist_project,co]
          exact best.exact (by simpa using lt)
        have next := contact_second hp (r 1) (r 0) field j _ two le first exact'
        rw [← twist_block hp le_rfl _ k,twist_spec,es] at next
        exact next
    have lift (a : ℕ) : count (h+(a+1)) =
        p^(d*(h*q))*tangentCount p (j+1) (c (a+1)) (b (a+1)) := by
      rw [← Nat.add_assoc,reduce,Nat.add_comm h a,Nat.add_right_comm a h 1]
      exact raise_right r hp hc hb j h (a+1)
    refine ⟨?_,?_,?_⟩
    · rw [reduce 0]
      have nil := (r 0).2.2.1
      have dz : (p:PowerSeries (R 1)) = 0 := by rw [← map_natCast (PowerSeries.C (R := R 1)),hz,map_zero]
      have div : iterLift p X (j+1) ∣ iterLift p (tangentSeed p (c 1) (b 1)) (j+1+h) := by
        rw [seed_relation hp,dz,zero_mul,add_zero]
        exact dvd_mul_of_dvd_right (iter_dvd hp X (Nat.le_add_right _ _)) _
      rw [mixedCounts,block_vanish nil _ _ (iter_order hp nil _) div,size,← pow_mul]
    · rw [lift 0,tangent_mod_prime hp hz size,← pow_add,← Nat.mul_add,Nat.succ_mul]
    · rw [lift 1,second,← pow_add,← Nat.mul_add,Nat.succ_mul,add_assoc]

end

/-! Reading the two layers in any Smith list with the stated kernel sizes. -/
theorem mass_start (xs : List (Option ℕ)) : truncMass 1 xs = aboveLevel 0 xs := by
  rw [mass_succ 0]
  simp [truncMass]

theorem layer_le (xs : List (Option ℕ)) (a : ℕ) :
    aboveLevel a xs ≤ aboveLevel 0 xs := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rw [above_succ a] at ih
    omega

theorem mass_upper (xs : List (Option ℕ)) (a : ℕ) :
    truncMass a xs ≤ a * aboveLevel 0 xs := by
  induction a with
  | zero => simp [truncMass]
  | succ a ih =>
    rw [mass_succ,Nat.succ_mul]
    exact Nat.add_le_add ih (layer_le _ _)

theorem layer_deficit {h q w e : ℕ} (xs : List (Option ℕ))
    (start : truncMass 1 xs = q)
    (low : truncMass (h+1) xs = (h+1)*q)
    (high : truncMass (h+2) xs = (h+1)*q+e*w) :
    aboveLevel 0 xs = q ∧ (∀ j ≤ h, aboveLevel j xs = q) ∧
    xs.count (some (h+1)) + e*w = q := by
  rw [mass_start] at start
  have above := layer_le xs h
  have mass := mass_upper xs h
  rw [start] at above mass
  have eq := mass_succ h xs
  rw [low,Nat.succ_mul] at eq
  have last : aboveLevel h xs = q := by omega
  have all (j : ℕ) (le : j ≤ h) : aboveLevel j xs = q := by
    have comp (n : ℕ) : aboveLevel (j+n) xs ≤ aboveLevel j xs := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [above_succ (j+n)] at ih
        exact (Nat.le_add_right _ _).trans ih
    have h' := comp (h-j)
    rw [Nat.add_sub_of_le le,last] at h'
    exact le_antisymm ((layer_le xs j).trans start.le) h'
  rw [mass_succ (h+1),low] at high
  rw [above_succ h] at last
  exact ⟨start,all,by omega⟩

section
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

theorem local_deficit (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (j h : ℕ) (xs : List (Option ℕ))
    (profile : ∀ a, 0 < a → shiftBlockCount (p^(j+1)) (p^(j+1+h)) (A a) =
      p^(d*truncMass a xs)) :
    ∃ e, DeterminantContact p (A 1).det e ∧ 1 ≤ e ∧ e ≤ p ∧
      (∀ a ≤ h, aboveLevel a xs = p^(j+1)) ∧
      xs.count (some (h+1)) + (e-1)*p^j = p^(j+1)-p^j ∧
      (xs.count (some (h+1)) = p^(j+1)-p^j ↔ transverse p (A 1).det) := by
  obtain ⟨e,cap,one,le,iff,counts⟩ := matrix_layers r hp hd field A comp zero simple
  obtain ⟨c1,c2,c3⟩ := counts j h
  have eq (a n : ℕ) (ha : 0 < a)
      (u : shiftBlockCount (p^(j+1)) (p^(j+1+h)) (A a) = p^(d*n)) :
      truncMass a xs = n :=
    Nat.eq_of_mul_eq_mul_left hd (Nat.pow_right_injective hp.two_le ((profile a ha).symm.trans u))
  obtain ⟨_,all,deficit⟩ := layer_deficit (h := h) (e := e) (w := p^j) xs
    (eq 1 _ (by decide) c1) (eq (h+1) _ (by omega) c2) (eq (h+2) _ (by omega) c3)
  have ex : e*p^j = (e-1)*p^j + p^j := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel one]
  have d' : xs.count (some (h+1)) + (e-1)*p^j = p^(j+1)-p^j := by omega
  refine ⟨e,cap,one,le,all,d',?_⟩
  rw [← iff,← d',eq_comm,add_eq_left,mul_eq_zero]
  have pos := pow_pos hp.pos j
  omega

end

/-! A quotient of a stable subgroup cannot have more kernel elements
than the whole group. Equality forces all elements killed by the
quotient projection to belong to the image. -/
section
variable {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Finite U] [Finite V]

omit [Finite U] [Finite V] in
theorem rank_nullity (T : U →+ V) :
    Nat.card U = Nat.card T.ker * Nat.card T.range := by
  obtain ⟨e,_⟩ := split_digit T.rangeRestrict T.rangeRestrict_surjective
  have eq : T.rangeRestrict.ker = T.ker := by
    ext x
    change (⟨T x,_⟩ : T.range) = 0 ↔ T x = 0
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [Nat.card_congr e,Nat.card_prod,eq]

theorem kernel_quotient (F : U →+ U) (G : V →+ V) (π : U →+ V)
    (sur : Function.Surjective π) (eq : ∀ x, π (F x) = G (π x)) :
    Nat.card G.ker ≤ Nat.card F.ker ∧
      (Nat.card F.ker = Nat.card G.ker → ∀ u, π u = 0 → ∃ x, F x = u) := by
  obtain ⟨e,he⟩ := split_digit π sur
  have mem (x : F.range) : π x.val ∈ G.range := by
    obtain ⟨y,hy⟩ := AddMonoidHom.mem_range.mp x.property
    exact AddMonoidHom.mem_range.mpr ⟨π y,by rw [← eq,hy]⟩
  let i : F.range → π.ker × G.range := fun x => ((e x.val).1,⟨π x.val,mem x⟩)
  have inj : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    refine Prod.ext (congrArg (@Prod.fst π.ker G.range) h) ?_
    rw [he,he]
    exact congrArg (fun z => z.2.val) h
  have card : Nat.card F.ker * Nat.card F.range =
      Nat.card G.ker * Nat.card (π.ker × G.range) := by
    rw [← rank_nullity,Nat.card_congr e,Nat.card_prod,rank_nullity G,Nat.card_prod]
    ring
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := F.range))
    rw [card]
    exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective i inj)
  · intro h u hu
    rw [h] at card
    have bij := (Nat.bijective_iff_injective_and_card i).mpr
      ⟨inj,Nat.eq_of_mul_eq_mul_left Nat.card_pos card⟩
    obtain ⟨x,hx⟩ := bij.2 ((e u).1,0)
    have hxu : x.val = u := by
      apply e.injective
      refine Prod.ext (congrArg (@Prod.fst π.ker G.range) hx) ?_
      rw [he,he,hu]
      exact congrArg (fun z => z.2.val) hx
    rw [← hxu]
    exact AddMonoidHom.mem_range.mp x.property
end

section ResidueMatrix
open Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K] [Finite K] [Nontrivial K]

theorem invertible_det (A : Matrix I I K) (inj : Function.Injective A.mulVec) : A.det ≠ 0 := by
  have sur := ((Nat.bijective_iff_injective_and_card A.mulVec).mpr ⟨inj,rfl⟩).2
  choose v hv using fun i => sur ((1 : Matrix I I K).col i)
  let B := Matrix.of fun i j => v j i
  have e : A*B = 1 := by
    ext i j
    exact congrFun (hv j) i
  have h := congrArg Matrix.det e
  rw [det_mul,det_one] at h
  exact fun z => zero_ne_one (by rwa [z,zero_mul] at h)

theorem residue_kernel (field : ∀ x : K, x ≠ 0 → IsUnit x) (A : Matrix I I K)
    (zero : A.det = 0) :
    Nat.card K ≤ Nat.card {x // A *ᵥ x = 0} ∧
    (Nat.card {x // A *ᵥ x = 0} = Nat.card K → ∃ i j, A.adjugate i j ≠ 0) := by
  classical
  have ns : ¬Function.Surjective A.mulVec := by
    intro h
    exact invertible_det A ((Nat.bijective_iff_surjective_and_card A.mulVec).mpr ⟨h,rfl⟩).1 zero
  have nz : ∃ v, A *ᵥ v = 0 ∧ v ≠ 0 := by
    by_contra! h
    apply invertible_det A _ zero
    intro x y e
    exact sub_eq_zero.mp (h _ (by rw [mulVec_sub,e,sub_self]))
  obtain ⟨v,hv,ne⟩ := nz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have unit := field (v i) hi
  let f : K → {x // A *ᵥ x = 0} := fun a => ⟨a • v,by rw [mulVec_smul,hv,smul_zero]⟩
  have inj : Function.Injective f :=
    fun a b e => unit.mul_left_inj.mp (congrArg (fun z => z.val i) e)
  refine ⟨Nat.card_le_card_of_injective f inj,fun card => ?_⟩
  have bij := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj,card.symm⟩
  have off (x : I → K) (hx : A *ᵥ x = 0) (xi : x i = 0) : x = 0 := by
    obtain ⟨a,ha⟩ := bij.2 ⟨x,hx⟩
    have av : a • v = x := congrArg Subtype.val ha
    have az : a = 0 := unit.mul_left_inj.mp (by
      rw [zero_mul]
      exact (congrFun av i).trans xi)
    rw [← av,az,zero_smul]
  obtain ⟨w,hw⟩ := not_forall.mp ns
  let B := A.updateCol i w
  have null (x : I → K) (hx : B *ᵥ x = 0) : x = 0 := by
    have e : B *ᵥ x = A *ᵥ (Function.update x i 0) + x i • w := by
      funext j
      simp only [Matrix.mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (fun k => A j k * Function.update x i 0 k) (Finset.mem_univ i)]
      simp only [Function.update_self,mul_zero,add_zero,B,Matrix.updateCol_self,mul_comm (x i)]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have ne := (Finset.mem_erase.mp hk).1
      rw [Matrix.updateCol_ne ne,Function.update_of_ne ne]
    rw [e] at hx
    by_cases xi : x i = 0
    · rw [xi,zero_smul,add_zero,← xi,Function.update_eq_self] at hx
      exact off x hx xi
    · obtain ⟨u,hu⟩ := field _ xi
      apply (hw ?_).elim
      refine ⟨-(↑u⁻¹ : K) • Function.update x i 0,?_⟩
      rw [mulVec_smul,eq_neg_of_add_eq_zero_left hx,smul_neg,smul_smul,← hu,neg_mul,
        Units.inv_mul,neg_smul,neg_neg,one_smul]
  have det := invertible_det B (fun x y h => sub_eq_zero.mp (null _ (by rw [mulVec_sub,h,sub_self])))
  by_contra! vanish
  have eq : A.adjugate = 0 := Matrix.ext vanish
  apply det
  unfold B
  rw [← cramer_apply,cramer_eq_adjugate_mulVec,eq,zero_mulVec]
  rfl
end ResidueMatrix

/-! Each test monomial cuts out one independent coefficient on the
chosen boundary of the truncated rectangle. Pairing with its dual reaches
the common one-dimensional socle. -/

structure Frame (K R : Type*) [CommRing K] [CommRing R] (q : ℕ) where
  ρ : R →+* K
  top : K →+ R
  inj : Function.Injective top
  act : ∀ a z, a * top z = top (ρ a * z)
  lane : Fin q → R
  dual : Fin q → K → R
  pair : ∀ i j z, lane i * dual j z = if i = j then top z else 0

namespace Frame
open Matrix
variable {K R I : Type*} [CommRing K] [CommRing R] [Fintype I] [DecidableEq I]
    {q : ℕ} (u : Frame K R q)

noncomputable section

def band : AddSubgroup ((I → R) × (Fin q → I → K)) where
  carrier := {x | ∀ i j, u.lane i * x.1 j = u.top (x.2 i j)}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro x y hx hy i j
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,hx i j,hy i j,map_add]
  neg_mem' := by
    intro x hx i j
    simp only [Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,mul_neg,hx i j,map_neg]

def project : u.band (I := I) →+ (Fin q → I → K) where
  toFun x := x.val.2
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype I] [DecidableEq I] in
theorem project_onto : Function.Surjective (u.project (I := I)) := by
  intro v
  let z : I → R := fun j => ∑ i, u.dual i (v i j)
  refine ⟨⟨(z,v),?_⟩,rfl⟩
  intro i j
  simp [z,Finset.mul_sum,u.pair]

def leading (A : Matrix I I K) : (Fin q → I → K) →+ (Fin q → I → K) where
  toFun x i := A *ᵥ x i
  map_zero' := funext fun _ => mulVec_zero _
  map_add' _ _ := funext fun _ => mulVec_add _ _ _

def stable (A : Matrix I I R) : u.band (I := I) →+ u.band (I := I) where
  toFun x := ⟨(A *ᵥ x.val.1,leading (u.ρ.mapMatrix A) x.val.2), by
    intro i j
    change u.lane i * (A *ᵥ x.val.1) j = u.top ((u.ρ.mapMatrix A *ᵥ x.val.2 i) j)
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : u.lane i * x.val.1 k = u.top (x.val.2 i k) := x.property i k
    rw [mul_left_comm,e,u.act]
    rfl⟩
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact mulVec_zero _
    · exact map_zero (leading _)
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact mulVec_add _ _ _
    · exact map_add (leading _) _ _

omit [DecidableEq I] in
theorem leading_card (A : Matrix I I K) :
    Nat.card (leading (q := q) A).ker = Nat.card {x // A *ᵥ x = 0} ^ q := by
  let e : (leading (q := q) A).ker ≃ (Fin q → {x // A *ᵥ x = 0}) :=
    { toFun x i := ⟨x.val i,congrFun (show leading A x.val = 0 from x.property) i⟩
      invFun v := ⟨fun i => (v i).val,show leading A _ = 0 from funext fun i => (v i).property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e,Nat.card_fun,Nat.card_fin]

variable [Finite R] [Finite K] [Nontrivial K]

theorem lower (field : ∀ x : K, x ≠ 0 → IsUnit x) (A : Matrix I I R)
    (det : u.ρ A.det = 0) (hq : 0 < q) :
    Nat.card K ^ q ≤ Nat.card {x // A *ᵥ x = 0} ∧
    (Nat.card {x // A *ᵥ x = 0} = Nat.card K ^ q →
      (∃ i j, u.ρ (A.adjugate i j) ≠ 0) ∧
      ∀ v : I → R, (∀ i j, u.lane i * v j = 0) →
        ∃ x, A *ᵥ x = v ∧ ∀ i j, ∃ c, u.lane i * x j = u.top c) := by
  let M := u.ρ.mapMatrix A
  have res := residue_kernel field M (by rw [show M = _ from rfl,← RingHom.map_det,det])
  have base : Nat.card K ^ q ≤ Nat.card (leading (q := q) M).ker := by
    rw [leading_card]
    exact Nat.pow_le_pow_left res.1 q
  obtain ⟨ineq,hit⟩ := kernel_quotient (u.stable A) (leading M) u.project
    u.project_onto (fun _ => rfl)
  let embed : (u.stable A).ker → {x // A *ᵥ x = 0} := fun x =>
    ⟨x.val.val.1,congrArg (fun y : u.band (I := I) => y.val.1)
      (show u.stable A x.val = 0 from x.property)⟩
  have inj : Function.Injective embed := by
    intro x y e
    have fst : x.val.val.1 = y.val.val.1 := congrArg Subtype.val e
    refine Subtype.ext (Subtype.ext (Prod.ext fst ?_))
    funext i j
    apply u.inj
    rw [← x.val.property i j,← y.val.property i j,fst]
  have count := Nat.card_le_card_of_injective embed inj
  refine ⟨base.trans (ineq.trans count),fun eq => ?_⟩
  have c := le_antisymm (ineq.trans (count.trans eq.le)) base
  have d := le_antisymm (count.trans (eq.le.trans base)) ineq
  rw [leading_card] at c
  obtain ⟨i,j,h⟩ := res.2 (Nat.pow_left_injective hq.ne' c)
  constructor
  · refine ⟨i,j,?_⟩
    change u.ρ.mapMatrix A.adjugate i j ≠ 0
    rw [RingHom.map_adjugate]
    exact h
  · intro v hv
    let y : u.band := ⟨(v,0),by intro i j; simpa using hv i j⟩
    obtain ⟨x,hx⟩ := hit d y rfl
    exact ⟨x.val.1,congrArg (fun a : u.band (I := I) => a.val.1) hx,
      fun i j => ⟨x.val.2 i j,x.property i j⟩⟩

theorem strict (field : ∀ x : K, x ≠ 0 → IsUnit x) (A : Matrix I I R)
    (det : u.ρ A.det = 0) (hq : 0 < q) (m t : R)
    (off : ∀ i, u.lane i * m = 0) (dual : t*m = u.top 1)
    (kill : ∀ z, (∀ i, ∃ c, u.lane i * z = u.top c) → t*A.det*z = 0) :
    Nat.card K ^ q < Nat.card {x // A *ᵥ x = 0} := by
  obtain ⟨le,eq⟩ := u.lower field A det hq
  refine lt_of_le_of_ne le (fun h => ?_)
  obtain ⟨⟨i,j,nz⟩,hit⟩ := eq h.symm
  obtain ⟨x,hx,band⟩ := hit (Pi.single j m) (fun k a => by
    by_cases e : a = j <;> simp [e,off])
  have e := congrArg (fun v => (A.adjugate *ᵥ v) i) hx
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at e
  have z : t * (A.adjugate *ᵥ Pi.single j m) i = 0 := by
    rw [← e,← mul_assoc]
    exact kill _ (fun k => band k i)
  have col : (A.adjugate *ᵥ Pi.single j m) i = A.adjugate i j * m := by
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [col,mul_left_comm,dual,u.act,mul_one] at z
  exact nz (u.inj (z.trans (map_zero _).symm))

end
end Frame

/-- A two-variable truncated block with augmentation. -/
structure Rectangle (K R : Type*) [CommRing K] [CommRing R] (q l : ℕ) where
  ρ : R →+* K
  ι : K →+* R
  x : R
  y : R
  xp : x^q = 0
  yp : y^l = 0
  top : K →+ R
  repr : ∀ z, top z = x^(q-1)*y^(l-1)*ι z
  inj : Function.Injective top
  act : ∀ a z, a * top z = top (ρ a * z)

namespace Rectangle
open Matrix
variable {K R I : Type*} [CommRing K] [CommRing R]
    {q l n : ℕ} (u : Rectangle K R q l)

def lane (n : ℕ) (i : Fin q) := u.x^i.val * u.y^(n-i.val)

def dual (n : ℕ) (i : Fin q) (z : K) :=
  u.x^(q-1-i.val)*u.y^(l-1-(n-i.val))*u.ι z

theorem pair (lo : q-1 ≤ n) (hi : n < l) (i j : Fin q) (z : K) :
    u.lane n i * u.dual n j z = if i = j then u.top z else 0 := by
  have e : u.lane n i * u.dual n j z =
      u.x^(i.val+(q-1-j.val)) * u.y^((n-i.val)+(l-1-(n-j.val))) * u.ι z := by
    unfold lane dual
    rw [pow_add,pow_add]
    ring
  rw [e]
  split
  · next eq =>
    subst j
    rw [u.repr, Nat.add_sub_of_le (by omega : i.val ≤ q-1),
      Nat.add_sub_of_le (by omega : n-i.val ≤ l-1)]
  · next ne =>
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with lt|lt
    · have h := pow_dvd_pow u.y (by omega : l ≤ n-i.val+(l-1-(n-j.val)))
      rw [u.yp,zero_dvd_iff] at h
      rw [h,mul_zero,zero_mul]
    · have h := pow_dvd_pow u.x (by omega : q ≤ i.val+(q-1-j.val))
      rw [u.xp,zero_dvd_iff] at h
      rw [h,zero_mul,zero_mul]

def frame (lo : q-1 ≤ n) (hi : n < l) : Frame K R q :=
  ⟨u.ρ,u.top,u.inj,u.act,u.lane n,u.dual n,u.pair lo hi⟩

variable [Fintype I] [DecidableEq I] [Finite R] [Finite K] [Nontrivial K]

theorem lower (field : ∀ x : K, x ≠ 0 → IsUnit x) (A : Matrix I I R)
    (det : u.ρ A.det = 0) (hq : 0 < q) (le : q ≤ l) :
    Nat.card K ^ q ≤ Nat.card {x // A *ᵥ x = 0} :=
  ((u.frame (le_refl (q-1)) (by omega)).lower field A det hq).1

theorem strict (field : ∀ x : K, x ≠ 0 → IsUnit x) (A : Matrix I I R)
    (det : u.ρ A.det = 0) (hq : 2 ≤ q) (le : q ≤ l)
    (a b : R) (ex : A.det = u.x*a + u.y*b)
    (dy : u.ρ b = 0) (dx : q = l → u.ρ a = 0) :
    Nat.card K ^ q < Nat.card {x // A *ᵥ x = 0} := by
  let n := if q = l then q-1 else q
  have lo : q-1 ≤ n := by unfold n; split <;> omega
  have hi : n < l := by unfold n; split <;> omega
  have hn : n ≤ q := by unfold n; split <;> omega
  let t := u.x^(n-1)
  let m := u.x^(q-n)*u.y^(l-1)
  refine (u.frame lo hi).strict field A det (by omega) m t ?_ ?_ ?_
  · intro i
    change u.lane n i * m = 0
    unfold lane m
    rw [show (u.x^i.val*u.y^(n-i.val))*(u.x^(q-n)*u.y^(l-1)) =
      u.x^(i.val+(q-n))*u.y^((n-i.val)+(l-1)) by rw [pow_add,pow_add]; ring]
    by_cases h : i.val < n
    · have z := pow_dvd_pow u.y (by omega : l ≤ n-i.val+(l-1))
      rw [u.yp,zero_dvd_iff] at z
      rw [z,mul_zero]
    · have z := pow_dvd_pow u.x (by omega : q ≤ i.val+(q-n))
      rw [u.xp,zero_dvd_iff] at z
      rw [z,zero_mul]
  · change t*m = u.top 1
    unfold m t
    rw [← mul_assoc,← pow_add,show n-1+(q-n) = q-1 by omega,u.repr,map_one,mul_one]
  · intro z hz
    have low (i : Fin q) : ∃ c, u.lane n i * z = u.top c := hz i
    have killY : u.y*t*z*b = 0 := by
      obtain ⟨c,hc⟩ := low ⟨n-1,by omega⟩
      change u.x^(n-1) * u.y^(n-(n-1)) * z = u.top c at hc
      rw [show n-(n-1) = 1 by omega,pow_one] at hc
      unfold t
      rw [mul_comm u.y,hc,mul_comm,u.act,dy,zero_mul,map_zero]
    have killX : u.x*t*z*a = 0 := by
      rw [show u.x*t = u.x^n by unfold t; rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
      by_cases h : n = q
      · rw [h,u.xp,zero_mul,zero_mul]
      · obtain ⟨c,hc⟩ := low ⟨n,by omega⟩
        change u.x^n * u.y^(n-n) * z = u.top c at hc
        rw [Nat.sub_self,pow_zero,mul_one] at hc
        have eq : q = l := by unfold n at h; split at h <;> omega
        rw [hc,mul_comm,u.act,dx eq,zero_mul,map_zero]
    rw [ex,show t*(u.x*a + u.y*b)*z = u.x*t*z*a + u.y*t*z*b by ring,killX,killY,zero_add]
end Rectangle

noncomputable section

section Cyclic
variable {K : Type*} [CommRing K] {q l : ℕ}

def axis (K : Type*) [CommRing K] (q : ℕ) := blockMap (cycleRel K q) X

def edge (K : Type*) [CommRing K] (q : ℕ) : K →+ CyclicBlock K q where
  toFun z := axis K q^(q-1) * constantIn (cycleRel K q) z
  map_zero' := by rw [map_zero,mul_zero]
  map_add' x y := by rw [map_add,mul_add]

theorem axis_nil (rel : cycleRel K q = X^q) : axis K q ^ q = 0 := by
  rw [axis,← map_pow]
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
  rw [rel]

theorem edge_inj (rel : cycleRel K q = X^q) (pos : 0 < q) :
    Function.Injective (edge K q) := by
  intro u v e
  have eq := sub_eq_zero.mpr e
  rw [← map_sub] at eq
  change blockMap (cycleRel K q) X ^ (q-1) * blockMap (cycleRel K q) (PowerSeries.C (u-v)) = 0 at eq
  rw [← map_pow,← map_mul] at eq
  have dvd := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp eq
  rw [rel] at dvd
  have low := X_pow_dvd_iff.mp dvd (q-1) (by omega)
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
    constantCoeff_C] at low
  exact sub_eq_zero.mp low

theorem edge_action (rel : cycleRel K q = X^q) (pos : 0 < q) (a : CyclicBlock K q) (z : K) :
    a * edge K q z = edge K q (cycleAug K q a * z) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  change blockMap (cycleRel K q) f * (axis K q^(q-1)*constantIn (cycleRel K q) z) =
    axis K q^(q-1)*constantIn (cycleRel K q) (constantCoeff f*z)
  have dvd : X ∣ f - PowerSeries.C (constantCoeff f) := by simp [X_dvd_iff]
  obtain ⟨g,hg⟩ := dvd
  have e : blockMap (cycleRel K q) f =
      axis K q * blockMap (cycleRel K q) g + constantIn (cycleRel K q) (constantCoeff f) := by
    conv => lhs; rw [sub_eq_iff_eq_add.mp hg,map_add,map_mul]
    rfl
  have nil : axis K q*axis K q^(q-1) = 0 := by
    rw [← pow_succ',Nat.sub_add_cancel pos,axis_nil rel]
  rw [e,map_mul]
  generalize axis K q ^ (q-1) = u at *
  rw [add_mul,mul_mul_mul_comm (axis K q) _ u,nil,zero_mul,zero_add]
  ring

abbrev DoubleBlock (K : Type*) [CommRing K] (q l : ℕ) := CyclicBlock (CyclicBlock K q) l

def embedX (K : Type*) [CommRing K] (q l : ℕ) :
    CyclicBlock K q →+* DoubleBlock K q l :=
  constantIn (cycleRel (CyclicBlock K q) l)

def aug (K : Type*) [CommRing K] (q l : ℕ) : DoubleBlock K q l →+* K :=
  (cycleAug K q).comp (cycleAug (CyclicBlock K q) l)

def rectangle (hx : cycleRel K q = X^q) (hy : cycleRel (CyclicBlock K q) l = X^l)
    (pq : 0 < q) (pl : 0 < l) : Rectangle K (DoubleBlock K q l) q l where
  ρ := aug K q l
  ι := (embedX K q l).comp (constantIn (cycleRel K q))
  x := embedX K q l (axis K q)
  y := axis (CyclicBlock K q) l
  xp := by rw [← map_pow,axis_nil hx,map_zero]
  yp := axis_nil hy
  top := (edge (CyclicBlock K q) l).comp (edge K q)
  repr z := by
    change axis (CyclicBlock K q) l ^ (l-1) *
      embedX K q l (axis K q^(q-1) * constantIn (cycleRel K q) z) = _
    rw [map_mul,map_pow,RingHom.comp_apply]
    ring
  inj := (edge_inj hy pl).comp (edge_inj hx pq)
  act a z := by
    rw [AddMonoidHom.comp_apply,edge_action hy pl,edge_action hx pq]
    rfl

def symbol (K : Type*) [CommRing K] (q l : ℕ) :
    Polynomial (PowerSeries K) →+* DoubleBlock K q l :=
  (timeEval (CyclicBlock K q) l).comp (spatialEval K q)

theorem symbol_origin (G : Polynomial (PowerSeries K)) :
    aug K q l (symbol K q l G) = constantCoeff (G.eval 1) := by
  rw [aug,symbol,RingHom.comp_apply,RingHom.comp_apply,timeEval_aug]
  change cycleAug K q ((G.map (blockMap (cycleRel K q))).eval 1) = _
  have e := Polynomial.eval_map_apply (p := G) (blockMap (cycleRel K q)) 1
  rw [map_one] at e
  rw [e,cycleAug_block]

theorem symbol_constant (z : PowerSeries K) :
    symbol K q l (Polynomial.C z) = embedX K q l (blockMap (cycleRel K q) z) := by
  change timeEval _ _ ((Polynomial.C z).map (blockMap (cycleRel K q))) = _
  rw [Polynomial.map_C,timeEval_C]
  rfl

theorem symbol_linear :
    symbol K q l (Polynomial.X - 1) = axis (CyclicBlock K q) l := by
  rw [map_sub,map_one,symbol,RingHom.comp_apply]
  change timeEval _ _ (Polynomial.X.map (blockMap (cycleRel K q))) - 1 = _
  rw [Polynomial.map_X,timeEval_X,cycleRoot,map_add,map_one,add_sub_cancel_left]
  rfl

theorem symbol_expand (G : Polynomial (PowerSeries K)) (zero : constantCoeff (G.eval 1) = 0) :
    ∃ a b : DoubleBlock K q l, symbol K q l G = embedX K q l (axis K q) * a +
        axis (CyclicBlock K q) l * b ∧
      aug K q l a = coeff 1 (G.eval 1) ∧ aug K q l b = constantCoeff (G.derivative.eval 1) := by
  obtain ⟨u,hu⟩ := X_dvd_iff.mpr zero
  have rr : (G - Polynomial.C (G.eval 1)).IsRoot 1 := by simp [Polynomial.IsRoot]
  obtain ⟨H,hH⟩ := Polynomial.dvd_iff_isRoot.mpr rr
  have der : G.derivative.eval 1 = H.eval 1 := by
    have e := congrArg (fun Q : Polynomial (PowerSeries K) => Q.derivative.eval 1) hH
    simpa [Polynomial.derivative_mul] using e
  refine ⟨symbol K q l (Polynomial.C u),symbol K q l H,?_,?_,?_⟩
  · have eq := sub_eq_iff_eq_add.mp hH
    rw [eq,hu,map_add,map_mul,map_one,symbol_linear,add_comm,symbol_constant,symbol_constant,
      map_mul,map_mul]
    rfl
  · rw [symbol_origin,Polynomial.eval_C,hu,show X * u = X^1 * u by rw [pow_one],coeff_X_pow_mul',ite_eq_left le_rfl,
      Nat.sub_self,coeff_zero_eq_constantCoeff_apply]
  · rw [symbol_origin,der]
end Cyclic

/-- The nonunit bound on a residue block, including nonsmooth and
arbitrary-corank zeros. Equality forces a simple direction. When one
order is larger, its own partial derivative must be nonzero. -/
theorem local_lower {p s r : ℕ} (hp : p.Prime) (hs : 0 < s) (sr : s ≤ r)
    {K I : Type*} [CommRing K] [Finite K] [Nontrivial K] [Fintype I] [DecidableEq I]
    (hz : (p:K) = 0) (field : ∀ x : K, x ≠ 0 → IsUnit x)
    (A : Matrix I I (Polynomial (PowerSeries K)))
    (zero : constantCoeff (A.det.eval 1) = 0) :
    Nat.card K ^ (p^s) ≤ shiftBlockCount (p^s) (p^r) A ∧
    (shiftBlockCount (p^s) (p^r) A = Nat.card K ^ (p^s) →
      constantCoeff (A.det.derivative.eval 1) ≠ 0 ∨
      s = r ∧ coeff 1 (A.det.eval 1) ≠ 0) := by
  let q := p^s
  let l := p^r
  have pq : 0 < q := pow_pos hp.pos _
  have pl : 0 < l := pow_pos hp.pos _
  have le : q ≤ l := Nat.pow_le_pow_right hp.pos sr
  have nil : (p:K)^1 = 0 := by rw [pow_one,hz]
  have nil' : (p:CyclicBlock K q)^1 = 0 := cycle_nil nil
  have hz' : (p:CyclicBlock K q) = 0 := by simpa using nil'
  let _ := cycle_finite hp nil s
  let _ := cycle_finite hp nil' r
  let F := rectangle (charp_X hp hz s) (charp_X hp hz' r) pq pl
  let M := (symbol K q l).mapMatrix A
  have om : M.det = symbol K q l A.det := by
    unfold M
    rw [← RingHom.map_det]
  have det : F.ρ M.det = 0 := by
    change aug K q l M.det = _
    rw [om,symbol_origin,zero]
  refine ⟨F.lower field M det pq le,fun eq => ?_⟩
  by_contra! h
  obtain ⟨a,b,dec,dx,dy⟩ := symbol_expand (q := q) (l := l) A.det zero
  have two : 2 ≤ q := hp.two_le.trans (Nat.le_self_pow hs.ne' _)
  have strict := F.strict field M det two le a b (om.trans dec) (dy.trans h.1)
    (fun eql => dx.trans (h.2 (Nat.pow_right_injective hp.two_le eql)))
  exact (ne_of_lt strict) eq.symm

open Grid

/-! Interchanging the two cycles. This permits a different coordinate
choice at each zero when the two powers of p coincide. -/

section Exchange
variable {K S : Type*} [CommRing K] [CommRing S]

open Polynomial in
def exchange (K : Type*) [CommRing K] : Symbol2 K →+* Symbol2 K :=
  eval₂RingHom (eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

theorem exchange_c (z : K) :
    exchange K (Polynomial.C (Polynomial.C z)) = Polynomial.C (Polynomial.C z) := by
  simp [exchange]

theorem exchange_x :
    exchange K (Polynomial.C Polynomial.X) = Polynomial.X := by
  simp [exchange]

theorem exchange_y :
    exchange K Polynomial.X = Polynomial.C Polynomial.X := by
  simp [exchange]

theorem symbols_ext (φ ψ : Symbol2 K →+* S)
    (c : ∀ z, φ (Polynomial.C (Polynomial.C z)) = ψ (Polynomial.C (Polynomial.C z)))
    (x : φ (Polynomial.C Polynomial.X) = ψ (Polynomial.C Polynomial.X))
    (y : φ Polynomial.X = ψ Polynomial.X) : φ = ψ := by
  refine Polynomial.ringHom_ext ?_ y
  have eq : φ.comp Polynomial.C = ψ.comp Polynomial.C := Polynomial.ringHom_ext c x
  exact DFunLike.congr_fun eq

theorem exchange_exchange (P : Symbol2 K) : exchange K (exchange K P) = P := by
  have eq : (exchange K).comp (exchange K) = RingHom.id _ := by
    apply symbols_ext <;> simp [exchange_c,exchange_x,exchange_y]
  exact DFunLike.congr_fun eq P

theorem exchange_map (f : K →+* S) (P : Symbol2 K) :
    mapSymbol f (exchange K P) = exchange S (mapSymbol f P) := by
  have eq : (mapSymbol f).comp (exchange K) = (exchange S).comp (mapSymbol f) := by
    apply symbols_ext <;> simp [exchange_c,exchange_x,exchange_y,mapSymbol]
  exact DFunLike.congr_fun eq P

theorem exchange_eval (P : Symbol2 K) (z : K) :
    (exchange K P).eval (Polynomial.C z) = P.map (Polynomial.evalRingHom z) := by
  have eq : (Polynomial.evalRingHom (Polynomial.C z)).comp (exchange K) =
      Polynomial.mapRingHom (Polynomial.evalRingHom z) := by
    apply symbols_ext <;> simp [exchange_c,exchange_x,exchange_y]
  exact DFunLike.congr_fun eq P

theorem value_map (P : Symbol2 K) (z w : K) :
    (P.map (Polynomial.evalRingHom z)).eval w = value P z w := by
  have eq : (Polynomial.evalRingHom w).comp
      (Polynomial.mapRingHom (Polynomial.evalRingHom z)) =
      (Polynomial.evalRingHom z).comp (Polynomial.evalRingHom (Polynomial.C w)) := by
    apply symbols_ext <;> simp
  exact DFunLike.congr_fun eq P

theorem exchange_value (P : Symbol2 K) (z w : K) :
    value (exchange K P) w z = value P z w := by
  rw [value,exchange_eval,value_map]

theorem exchange_dx (P : Symbol2 K) (z w : K) :
    ((exchange K P).eval (Polynomial.C z)).derivative.eval w = value P.derivative z w := by
  rw [exchange_eval,Polynomial.derivative_map,value_map]

theorem exchange_dy (P : Symbol2 K) (z w : K) :
    value (exchange K P).derivative w z = (P.eval (Polynomial.C w)).derivative.eval z := by
  rw [← exchange_dx,exchange_exchange]

variable {q l : ℕ} [NeZero q] [NeZero l]

def sites (K : Type*) [CommRing K] (q l : ℕ) [NeZero q] [NeZero l] :
    Array2 K q l →+ Block K q l where
  toFun x := siteMap (CyclicBlock K q) l (fun i => siteMap K q (x i))
  map_zero' := by
    simp
    exact map_zero (siteMap (CyclicBlock K q) l)
  map_add' x y := by
    simp only [Pi.add_apply,map_add]
    exact map_add (siteMap (CyclicBlock K q) l)
      (fun i => siteMap K q (x i)) (fun i => siteMap K q (y i))

theorem sites_bijective [Finite K] {p a : ℕ} (hp : p.Prime) (nil : (p:K)^a = 0)
    (s r : ℕ) [NeZero (p^s)] [NeZero (p^r)] : Function.Bijective (sites K (p^s) (p^r)) := by
  have _ := cycle_finite hp nil s
  let e := Equiv.ofBijective _ (site_bijective nil (iter_order hp nil s))
  let f := Equiv.ofBijective _ (site_bijective (cycle_nil (q := p^s) nil) (iter_order hp (cycle_nil nil) r))
  exact ((Equiv.arrowCongr (Equiv.refl (ZMod (p^r))) e).trans f).bijective

theorem sites_scale (z : K) (x : Array2 K q l) :
    sites K q l (fun i j => z*x i j) = localC K q l z * sites K q l x := by
  simp only [sites,AddMonoidHom.coe_mk,ZeroHom.coe_mk,site_scale]
  rfl

theorem sites_x (z : K) (x : Array2 K q l) :
    sites K q l (fun i j => z*x i (j+1)) = localX q l z * sites K q l x := by
  change siteMap (CyclicBlock K q) l (fun i => siteMap K q (fun j => z*x i (j+1))) = _
  simp only [site_scale,site_shift,← mul_assoc]
  rfl

theorem sites_y (z : K) (x : Array2 K q l) :
    sites K q l (fun i j => z*x (i+1) j) = localY q l z * sites K q l x := by
  rw [sites_scale z (fun i => x (i+1)),localY,mul_assoc (intoY K q l (intoX K q z))]
  exact congrArg (fun t => localC K q l z * t) (site_shift (fun i => siteMap K q (x i)))

def turn (h : Function.Bijective (sites K q l)) (k : Function.Bijective (sites K l q)) :
    Block K q l ≃+ Block K l q :=
  ((AddEquiv.ofBijective _ h).symm.trans
    (show Array2 K q l ≃+ Array2 K l q from
      ⟨Equiv.piComm (fun _ _ => K), by intros; rfl⟩)).trans (AddEquiv.ofBijective _ k)

variable (h : Function.Bijective (sites K q l)) (k : Function.Bijective (sites K l q))

theorem turn_sites (x : Array2 K q l) :
    turn h k (sites K q l x) = sites K l q (fun i j => x j i) := by
  change sites K l q (fun i j => (AddEquiv.ofBijective _ h).symm
    ((AddEquiv.ofBijective _ h) x) j i) = _
  rw [AddEquiv.symm_apply_apply]

theorem turn_commute (z w : K) (P : Symbol2 K) (x : Block K q l) :
    turn h k (evalBlock q l z w P * x) =
      evalBlock l q w z (exchange K P) * turn h k x := by
  let E := evalBlock q l z w
  let F := (evalBlock l q w z).comp (exchange K)
  let good := fun P => ∀ x, turn h k (E P * x) = F P * turn h k x
  have add {P Q} (a : good P) (b : good Q) : good (P+Q) := by
    intro x
    rw [map_add,map_add,add_mul,add_mul,map_add,a,b]
  have mul {P Q} (a : good P) (b : good Q) : good (P*Q) := by
    intro x
    rw [map_mul E,map_mul F,mul_assoc (E P),mul_assoc (F P),a,b]
  have c (u : K) : good (Polynomial.C (Polynomial.C u)) := by
    intro x
    obtain ⟨v,rfl⟩ := h.2 x
    simp only [E,F,RingHom.comp_apply,exchange_c,evalBlock_explicit,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    rw [← sites_scale,turn_sites,turn_sites,← sites_scale]
  have dx : good (Polynomial.C Polynomial.X) := by
    intro x
    obtain ⟨v,rfl⟩ := h.2 x
    simp only [E,F,RingHom.comp_apply,exchange_x,evalBlock_explicit,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
    rw [← sites_x,turn_sites,turn_sites,← sites_y]
  have dy : good Polynomial.X := by
    intro x
    obtain ⟨v,rfl⟩ := h.2 x
    simp only [E,F,RingHom.comp_apply,exchange_y,evalBlock_explicit,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
    rw [← sites_y,turn_sites,turn_sites,← sites_x]
  suffices good P from this x
  induction P using Polynomial.induction_on with
  | C f =>
    induction f using Polynomial.induction_on with
    | C u => exact c u
    | add a b i j => rw [map_add]; exact add i j
    | monomial n u i => rw [pow_succ,← mul_assoc,map_mul]; exact mul i dx
  | add a b i j => exact add i j
  | monomial n f i => rw [pow_succ,← mul_assoc]; exact mul i dy

theorem exchange_count [Finite K] {p a : ℕ} (hp : p.Prime) (nil : (p:K)^a = 0)
    (s r : ℕ) (z w : K) {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Symbol2 K)) :
    shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) =
      shiftBlockCount (p^r) (p^s) ((normalize w z).mapMatrix ((exchange K).mapMatrix A)) := by
  have _ : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have _ : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let h := sites_bijective hp nil s r
  let k := sites_bijective hp nil r s
  let e := Equiv.arrowCongr (Equiv.refl I) (turn h k).toEquiv
  let M := (evalBlock (p^s) (p^r) z w).mapMatrix A
  let N := (evalBlock (p^r) (p^s) w z).mapMatrix ((exchange K).mapMatrix A)
  change Nat.card {x // M.mulVec x = 0} = Nat.card {y // N.mulVec y = 0}
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  rw [← e.injective.eq_iff]
  have eq : e (M.mulVec x) = N.mulVec (e x) := by
    funext i
    change turn h k (∑ j, evalBlock (p^s) (p^r) z w (A i j) * x j) =
      ∑ j, evalBlock (p^r) (p^s) w z (exchange K (A i j)) * turn h k (x j)
    simp only [map_sum,turn_commute]
  have ez : e 0 = 0 := funext fun i => map_zero (turn h k)
  rw [eq,ez]

end Exchange

section LocalTest
variable {K : Type*} [CommRing K] {p f j h s r : ℕ}

def simpleY (G : Polynomial (PowerSeries K)) := constantCoeff (G.derivative.eval 1) ≠ 0

def oriented (p s r : ℕ) (G H : Polynomial (PowerSeries K)) (e : ℕ) :=
  (s ≤ r ∧ simpleY G ∧ DeterminantContact p G e) ∨
  (r ≤ s ∧ simpleY H ∧ DeterminantContact p H e)

theorem symmetric_fixed (field : ∀ x : K, x ≠ 0 → IsUnit x) (hp : p.Prime)
    {x y : K} (ne : y ≠ 0) (tr : ∀ c : K, c = c^p → x + c*y ≠ 0) :
    x ≠ 0 ∧ ∀ c : K, c = c^p → y + c*x ≠ 0 := by
  constructor
  · simpa using tr 0 (by rw [zero_pow hp.ne_zero])
  intro c fixed eq
  by_cases hc : c = 0
  · exact ne (by simpa [hc] using eq)
  obtain ⟨u,rfl⟩ := field c hc
  have power : u = u^p := Units.ext (by simpa using fixed)
  have inv : (↑(u⁻¹) : K) = (↑(u⁻¹) : K)^p := by
    have iu : u⁻¹ = (u⁻¹)^p := by rw [inv_pow,← power]
    simpa using congrArg Units.val iu
  apply tr _ inv
  simpa only [mul_add,← mul_assoc,Units.inv_mul,one_mul,mul_zero,add_comm] using
    congrArg (fun t => (↑(u⁻¹) : K) * t) eq

theorem symmetric_test (field : ∀ x : K, x ≠ 0 → IsUnit x) (hp : p.Prime)
    {G H : Polynomial (PowerSeries K)}
    (dx : coeff 1 (G.eval 1) = constantCoeff (H.derivative.eval 1))
    (dy : coeff 1 (H.eval 1) = constantCoeff (G.derivative.eval 1)) :
    (simpleY G ∧ transverse p G) ↔ (simpleY H ∧ transverse p H) := by
  unfold simpleY transverse
  rw [dx,dy]
  exact ⟨fun t => symmetric_fixed field hp t.1 t.2,
    fun t => symmetric_fixed field hp t.1 t.2⟩

structure Test (p f j h : ℕ) (independent : Prop) (contact : ℕ → Prop) (count : ℕ → ℕ) : Prop where
  lower : p^(f*p^(j+1)) ≤ count 1
  attain : independent → count 1 = p^(f*p^(j+1))
  deficit : count 1 = p^(f*p^(j+1)) →
    ∃ e, contact e ∧ 1 ≤ e ∧ e ≤ p ∧ (e = 1 ↔ independent) ∧
      count (h+1) = p^(f*((h+1)*p^(j+1))) ∧
      count (h+2) = p^(f*((h+1)*p^(j+1)+e*p^j))

variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {I : Type*} [Fintype I] [DecidableEq I]
    (drop : ∀ i, DigitDrop p i f (π i)) (hp : p.Prime) (hf : 0 < f)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A B : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (ca : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (cb : ∀ a, (B (a+1)).det.map (PowerSeries.map (π a)) = (B a).det)
    (za : constantCoeff ((A 1).det.eval 1) = 0)
    (zb : constantCoeff ((B 1).det.eval 1) = 0)
    (dx : coeff 1 ((A 1).det.eval 1) = constantCoeff ((B 1).det.derivative.eval 1))
    (dy : coeff 1 ((B 1).det.eval 1) = constantCoeff ((A 1).det.derivative.eval 1))
    (turning : ∀ a, shiftBlockCount (p^s) (p^r) (A a) = shiftBlockCount (p^r) (p^s) (B a))

include drop hp hf field ca cb za zb dx dy turning in
theorem local_test (order : (s = j+1 ∧ r = j+1+h) ∨ (r = j+1 ∧ s = j+1+h)) :
    Test p f j h (simpleY (A 1).det ∧ transverse p (A 1).det)
      (oriented p s r (A 1).det (B 1).det) (fun a => shiftBlockCount (p^s) (p^r) (A a)) := by
  obtain ⟨fin,loc⟩ := tower_level drop hp hf field 0
  have hz : (p:R 1) = 0 := by simpa using (drop 1).nil
  have size : Nat.card (R 1) = p^f := by simpa using (drop 1).2.2.2.2
  have sym := symmetric_test field hp dx dy
  have base : p^(f*p^(j+1)) ≤ shiftBlockCount (p^s) (p^r) (A 1) ∧
      (shiftBlockCount (p^s) (p^r) (A 1) = p^(f*p^(j+1)) →
        s ≤ r ∧ simpleY (A 1).det ∨ r ≤ s ∧ simpleY (B 1).det) := by
    rcases order with ⟨sh,rh⟩|⟨rh,sh⟩
    · have u := local_lower (s := s) (r := r) hp (by omega) (by omega) hz field _ za
      rw [size,← pow_mul,dx] at u
      rw [← sh]
      exact ⟨u.1,fun eq => (u.2 eq).imp (fun t => ⟨by omega,t⟩) (fun t => ⟨t.1.ge,t.2⟩)⟩
    · have u := local_lower (s := r) (r := s) hp (by omega) (by omega) hz field _ zb
      rw [size,← pow_mul,dy,← turning] at u
      rw [← rh]
      exact ⟨u.1,fun eq => (u.2 eq).symm.imp (fun t => ⟨t.1.ge,t.2⟩) (fun t => ⟨by omega,t⟩)⟩
  refine ⟨base.1,?_,?_⟩
  · intro ind
    rcases order with ⟨sh,rh⟩|⟨rh,sh⟩
    · obtain ⟨_,_,_,_,_,counts⟩ := matrix_layers drop hp hf field A ca za ind.1
      rw [sh,rh]
      exact (counts j h).1
    · obtain ⟨_,_,_,_,_,counts⟩ := matrix_layers drop hp hf field B cb zb (sym.mp ind).1
      rw [turning,sh,rh]
      exact (counts j h).1
  · intro eq
    rcases base.2 eq with ⟨sr,good⟩ | ⟨rs,good⟩
    · obtain ⟨e,cap,one,le,iff,counts⟩ := matrix_layers drop hp hf field A ca za good
      refine ⟨e,.inl ⟨sr,good,cap⟩,one,le,iff.trans ⟨fun h => ⟨good,h⟩,And.right⟩,?_⟩
      rw [show s = j+1 by omega,show r = j+1+h by omega]
      exact (counts j h).2
    · obtain ⟨e,cap,one,le,iff,counts⟩ := matrix_layers drop hp hf field B cb zb good
      refine ⟨e,.inr ⟨rs,good,cap⟩,one,le,?_,?_⟩
      · rw [sym,iff,and_iff_right good]
      · rw [turning,turning,show r = j+1 by omega,show s = j+1+h by omega]
        exact (counts j h).2

end LocalTest

section Assembly
variable {U : Type*} {p f j h : ℕ}

def Verdict (Z : Finset U) (independent : U → Prop) (contact : U → ℕ → Prop)
    (p j h : ℕ) (xs : List (Option ℕ)) :=
  let q := p^(j+1)
  let w := p^j
  let N := aboveLevel 0 xs
  let J := xs.count (some (h+1))
  Z.card*q ≤ N ∧
  ((∀ u ∈ Z, independent u) ↔ N = Z.card*q ∧ J = Z.card*(q-w)) ∧
  (N = Z.card*q →
    J ≤ Z.card*(q-w) ∧ (∀ i ≤ h, aboveLevel i xs = N) ∧
    ∃ e : U → ℕ, (∀ u ∈ Z, contact u (e u) ∧ 1 ≤ e u ∧ e u ≤ p ∧
      (e u = 1 ↔ independent u)) ∧
      J + w * ∑ u ∈ Z, (e u-1) = Z.card*(q-w))

theorem assemble (hp : p.Prime) (hf : 0 < f) (Z : Finset U)
    (independent : U → Prop) (contact : U → ℕ → Prop) (count : U → ℕ → ℕ)
    (xs : List (Option ℕ))
    (test : ∀ u ∈ Z, Test p f j h (independent u) (contact u) (count u))
    (split : ∀ a, a = 1 ∨ a = h+1 ∨ a = h+2 → p^(f*truncMass a xs) = ∏ u ∈ Z, count u a) :
    Verdict Z independent contact p j h xs := by
  classical
  let q := p^(j+1)
  let w := p^j
  let N := aboveLevel 0 xs
  let J := xs.count (some (h+1))
  have lb (u : U) (hu : u ∈ Z) : p^(f*q) ≤ count u 1 := (test u hu).lower
  have first : p^(f*N) = ∏ u ∈ Z, count u 1 := by
    rw [← split 1 (Or.inl rfl),mass_start]
  have base : p^(f*(Z.card*q)) = ∏ _u ∈ Z, p^(f*q) := by
    rw [Finset.prod_const,← pow_mul]
    ring_nf
  have lower : Z.card*q ≤ N := by
    have le : p^(f*(Z.card*q)) ≤ p^(f*N) := by
      rw [first,base]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) lb
    exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right hp.one_lt).mp le) hf
  have attained (ind : ∀ u ∈ Z, independent u) : N = Z.card*q := by
    apply Nat.eq_of_mul_eq_mul_left hf
    apply Nat.pow_right_injective hp.two_le
    dsimp only
    rw [first,base]
    exact Finset.prod_congr rfl (fun u hu => (test u hu).attain (ind u hu))
  have exact_at (eq : N = Z.card*q) (u : U) (hu : u ∈ Z) :
      count u 1 = p^(f*q) := by
    by_contra ne
    have lt : p^(f*(Z.card*q)) < p^(f*N) := by
      rw [first,base]
      exact Finset.prod_lt_prod₀ (fun _ _ => pow_pos hp.pos _) lb
        ⟨u,hu,lt_of_le_of_ne (lb u hu) (Ne.symm ne)⟩
    rw [eq] at lt
    exact lt_irrefl _ lt
  have mass {a : ℕ} (ha : a = 1 ∨ a = h+1 ∨ a = h+2) (n : U → ℕ) (c : ∀ u ∈ Z, count u a = p^(f*n u)) :
      truncMass a xs = ∑ u ∈ Z, n u := by
    apply Nat.eq_of_mul_eq_mul_left hf
    apply Nat.pow_right_injective hp.two_le
    dsimp only
    rw [split _ ha,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl c
  have after (eq : N = Z.card*q) :
      (J = Z.card*(q-w) ↔ ∀ u ∈ Z, independent u) ∧
      J ≤ Z.card*(q-w) ∧ (∀ i ≤ h, aboveLevel i xs = N) ∧
      ∃ e : U → ℕ, (∀ u ∈ Z, contact u (e u) ∧ 1 ≤ e u ∧ e u ≤ p ∧
        (e u = 1 ↔ independent u)) ∧ J + w * ∑ u ∈ Z, (e u-1) = Z.card*(q-w) := by
    choose! e he using fun u (hu : u ∈ Z) => (test u hu).deficit (exact_at eq u hu)
    have lo : truncMass (h+1) xs = (h+1)*(Z.card*q) := by
      rw [mass (Or.inr (Or.inl rfl)) (fun _ => (h+1)*q) (fun u hu => (he u hu).2.2.2.2.1),
        Finset.sum_const,smul_eq_mul]
      ring
    have hi : truncMass (h+2) xs = (h+1)*(Z.card*q)+(∑ u ∈ Z, e u)*w := by
      rw [mass (Or.inr (Or.inr rfl)) (fun u => (h+1)*q+e u*w) (fun u hu => (he u hu).2.2.2.2.2),
        Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.sum_mul]
      ring
    have first' : truncMass 1 xs = Z.card*q := (mass_start xs).trans eq
    obtain ⟨_,all,diff⟩ := layer_deficit xs first' lo hi
    have sum : (∑ u ∈ Z, e u) = (∑ u ∈ Z, (e u-1)) + Z.card := by
      calc
        _ = ∑ u ∈ Z, (e u-1+1) := Finset.sum_congr rfl
          (fun u hu => (Nat.sub_add_cancel (he u hu).2.1).symm)
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [sum,add_mul,mul_comm _ w,← add_assoc] at diff
    have exact_diff : J + w * ∑ u ∈ Z, (e u-1) = Z.card*(q-w) := by
      rw [Nat.mul_sub,← diff, Nat.add_sub_cancel]
    refine ⟨?_,(Nat.le_add_right _ _).trans exact_diff.le,
      fun i hi => (all i hi).trans eq.symm,e,fun u hu => ?_,exact_diff⟩
    · rw [← exact_diff,eq_comm,add_eq_left,mul_eq_zero,
        or_iff_right (pow_ne_zero _ hp.ne_zero),Finset.sum_eq_zero_iff]
      exact forall_congr' fun u => forall_congr' fun hu => by
        have le : 1 ≤ e u := (he u hu).2.1
        rw [← (he u hu).2.2.2.1]
        omega
    · exact ⟨(he u hu).1,(he u hu).2.1,(he u hu).2.2.1,(he u hu).2.2.2.1⟩
  exact ⟨lower,⟨fun ind => ⟨attained ind,(after (attained ind)).1.mpr ind⟩,
    fun eq => (after eq.1).1.mp eq.2⟩,fun eq => (after eq).2⟩

end Assembly

section Global
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p f j h s r b t : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hp : p.Prime) (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)

def pointContact {K : Type*} [CommRing K] (p s r : ℕ) (P : Symbol2 K) (z w : K) :=
  oriented p s r (normalize z w P) (normalize w z (exchange K P))

include hp hf field in
theorem symbol_test (drop : ∀ i, DigitDrop p i f (π i))
    (M : ∀ a, Matrix I I (Symbol2 (R a))) (z w : ∀ a, R a)
    (comp : ∀ a, mapSymbol (π a) (M (a+1)).det = (M a).det)
    (hz : ∀ a, π a (z (a+1)) = z a) (hw : ∀ a, π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)
    (order : (s = j+1 ∧ r = j+1+h) ∨ (r = j+1 ∧ s = j+1+h)) :
    Test p f j h (independentAt p (M 1).det (z 1) (w 1))
      (pointContact p s r (M 1).det (z 1) (w 1))
      (fun a => shiftBlockCount (p^s) (p^r) ((normalize (z a) (w a)).mapMatrix (M a))) := by
  let A := fun a => (normalize (z a) (w a)).mapMatrix (M a)
  let B := fun a => (normalize (w a) (z a)).mapMatrix ((exchange (R a)).mapMatrix (M a))
  have ad (a : ℕ) : (A a).det = normalize (z a) (w a) (M a).det := by
    rw [← RingHom.map_det]
  have bd (a : ℕ) : (B a).det = normalize (w a) (z a) (exchange _ (M a).det) := by
    rw [← RingHom.map_det,← RingHom.map_det]
  have ca (a : ℕ) : (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det := by
    rw [ad,ad,normalize_map,comp,hz,hw]
  have cb (a : ℕ) : (B (a+1)).det.map (PowerSeries.map (π a)) = (B a).det := by
    rw [bd,bd,normalize_map,exchange_map,comp,hz,hw]
  have za : constantCoeff ((A 1).det.eval 1) = 0 := by
    rw [ad,normalize_origin,zero]
  have zb : constantCoeff ((B 1).det.eval 1) = 0 := by
    rw [bd,normalize_origin,exchange_value,zero]
  have dx : coeff 1 ((A 1).det.eval 1) = constantCoeff ((B 1).det.derivative.eval 1) := by
    rw [ad,bd,normalize_dx,normalize_dy,exchange_dy]
  have dy : coeff 1 ((B 1).det.eval 1) = constantCoeff ((A 1).det.derivative.eval 1) := by
    rw [ad,bd,normalize_dx,normalize_dy,exchange_dx]
  have turning (a : ℕ) : shiftBlockCount (p^s) (p^r) (A a) =
      shiftBlockCount (p^r) (p^s) (B a) := by
    have _ : Finite (R a) := Nat.finite_of_card_ne_zero (by
      rw [(drop a).2.2.2.2]
      exact pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))
    exact exchange_count hp (drop a).nil _ _ _ _ _
  have test := local_test drop hp hf field A B ca cb za zb dx dy turning order
  have eq : independentAt p (M 1).det (z 1) (w 1) ↔
      (simpleY (A 1).det ∧ transverse p (A 1).det) := by
    rw [← regular_normalize,← ad,regularAt,iff_true_intro za,true_implies]
    rfl
  rw [eq,pointContact,← ad,← bd]
  exact test

variable {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))} [NeZero b] [NeZero t]

include hf field in
/-- The lower bound, equivalence of the slope and two-entry tests, and
exact deficit for the full grid matrix. Its exponents are specified solely
by the kernel counts over the base alphabet at three precisions. -/
theorem grid_test (co : DigitCoordinates p f π e)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (hs : 0 < s) (hr : 0 < r)
    (xs : List (Option ℕ))
    (profile : ∀ a, a = 1 ∨ a = max s r-min s r+1 ∨ a = max s r-min s r+2 →
      globalCount (b*p^s) (t*p^r) (A a) = p^truncMass a xs) :
    let P := detAt co hp A 1
    Verdict (zeroGrid P z w)
      (fun u => independentAt p P (z.val u.1) (w.val u.2))
      (fun u => pointContact p s r P (z.val u.1) (w.val u.2))
      p (min s r-1) (max s r-min s r) xs := by
  classical
  obtain ⟨Z,hZ,cZ⟩ := lift_roots (co.drop hp.pos) hp hf field hb z
  obtain ⟨W,hW,cW⟩ := lift_roots (co.drop hp.pos) hp hf field ht w
  let M := fun a => (mapSymbol (scalarIn (co.drop hp.pos a).nil)).mapMatrix (A a)
  have md (a : ℕ) : (M a).det = detAt co hp A a := by
    unfold M detAt
    rw [← RingHom.map_det]
  have cm (a : ℕ) : mapSymbol (π a) (M (a+1)).det = (M a).det := by
    rw [md,md]
    unfold detAt
    rw [mapSymbol_comp,scalarIn_comp hp.pos _ (co.drop hp.pos a).nil,← mapSymbol_comp,comp]
  let count := fun u a => shiftBlockCount (p^s) (p^r) (charts co hp Z W A a u)
  have order : (s = min s r-1+1 ∧ r = min s r-1+1+(max s r-min s r)) ∨
      (r = min s r-1+1 ∧ s = min s r-1+1+(max s r-min s r)) := by omega
  apply assemble hp hf _ _ _ count
  · intro u hu
    have zero : value (M 1).det ((Z 1).val u.1) ((W 1).val u.2) = 0 := by
      rw [md,hZ,hW]
      exact (mem_zeroGrid _ _ _ _).mp hu
    have T := symbol_test hp hf field (co.drop hp.pos) M
      (fun a => (Z a).val u.1) (fun a => (W a).val u.2) cm
      (fun a => cZ a u.1) (fun a => cW a u.2) zero order
    rw [md,hZ,hW] at T
    exact T
  · rintro (_ | a) ha
    · omega
    have _ := (tower_level (co.drop hp.pos) hp hf field a).1
    have _ : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let nil := (co.drop hp.pos (a+1)).nil
    rw [Nat.mul_comm f, pow_mul,← profile _ ha,← global_count_descent (scalarIn nil) (e (a+1)),
      global_count_split (Z (a+1)) (W (a+1)) hp nil s r hb ht]
    symm
    unfold zeroGrid
    apply Finset.prod_filter_of_ne
    intro u _ hne
    by_contra ne
    have nonzero : constantCoeff ((charts co hp Z W A 1 u).det.eval 1) ≠ 0 := by
      rw [charts_det,hZ,hW,normalize_origin]
      exact ne
    have unit := tower_unit_at_one (co.drop hp.pos) hp.pos field
      (fun i => constantCoeff ((charts co hp Z W A i u).det.eval 1))
      (origin_compat (π := π) (fun i => (charts co hp Z W A i u).det)
        (charts_compat co hp Z W A cZ cW comp u)) nonzero a
    exact hne (shift_block_unit _ _ _ unit)

end Global

section Table
variable {p s r b t : ℕ}

theorem high_counts (h : ℕ) (xs : List (Option ℕ))
    (high : ∀ z ∈ xs, h+1 < z.getD (h+2)) :
    aboveLevel 0 xs = xs.length ∧ xs.count (some (h+1)) = 0 := by
  constructor
  · induction xs with
    | nil => rfl
    | cons z xs ih =>
      have eq := ih fun v hv => high v (List.mem_cons_of_mem _ hv)
      have hz : 0 < z.getD 1 := by
        have z' := high z List.mem_cons_self
        cases z <;> simp at *
        omega
      unfold aboveLevel at *
      simp [hz,eq,add_comm]
  · apply List.count_eq_zero_of_not_mem
    intro mem
    exact (lt_irrefl (h+1)) (high _ mem)

/-- Reading N and J in the proposed grid table requires no constraints
on its final depth row, even if a depth is zero or infinite. -/
theorem table_counts (hp : p.Prime) (hs : 0 < s) (hr : 0 < r) (m : ℕ)
    (Z : Finset (Charts b t)) (depth : Charts b t → Option ℕ) :
    aboveLevel 0 (entries p s r m Z depth) = Z.card*p^min s r ∧
    (entries p s r m Z depth).count (some (max s r-min s r+1)) =
      Z.card*(p^min s r - p^(min s r-1)) := by
  let h := max s r-min s r
  let j := min s r-1
  let c := Z.card
  let tail := Z.toList.map (fun u => (depth u).map (fun n => n+(s+r)))
  have split : min s r = j+1 := by unfold j; omega
  have start : s+r+1-2*(j+1) = h+1 := by unfold h j; omega
  have front := high_counts h (middleRow p s r c j) (by
    intro z hz
    simp only [middleRow,List.mem_flatMap,List.mem_range,List.mem_replicate] at hz
    obtain ⟨i,hi,_,rfl⟩ := hz
    simp only [Option.getD_some]
    omega)
  have back := high_counts h tail (by
    intro z hz
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    cases depth u <;> simp [h]
    omega)
  have mt : middleRow p s r c (min s r) = middleRow p s r c j ++
      List.replicate (c*((p-1)*p^j)) (some (h+1)) := by
    rw [split]
    simp [middleRow,List.range_succ,start]
  have len : tail.length = c := by simp [tail,c]
  have l := middle_length hp.pos s r c (min s r)
  rw [mt,List.length_append,List.length_replicate] at l
  have app (xs ys : List (Option ℕ)) :
      aboveLevel 0 (xs ++ ys) = aboveLevel 0 xs + aboveLevel 0 ys := by
    simp [aboveLevel]
  change aboveLevel 0 (_ ++ middleRow p s r c (min s r) ++ tail) = c*p^min s r ∧
    (_ ++ middleRow p s r c (min s r) ++ tail).count (some (h+1)) = c*(p^min s r-p^j)
  rw [mt,app,app,app,front.1,back.1,len,List.count_append,List.count_append,
    List.count_append,front.2,back.2]
  have diff : p^min s r-p^j = (p-1)*p^j := by rw [split,pow_succ',Nat.sub_mul,one_mul]
  simp [aboveLevel,List.sum_replicate,List.count_replicate,diff] at l ⊢
  omega

end Table

section Equivalence
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p f s r b t : ℕ} {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))} [NeZero b] [NeZero t]
    (co : DigitCoordinates p f π e) (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)

def SignedTable (s r : ℕ) (xs : List (Option ℕ)) :=
  ∃ (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t) (depth : Charts b t → Option ℕ),
    Z 1 = z ∧ W 1 = w ∧
    (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
    (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
    (∀ u ∈ zeroGrid (detAt co hp A 1) z w, ∀ a : ℕ,
      signedValueZero p s r (detAt co hp A (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
        ↔ a+1 ≤ (depth u).getD (a+1)) ∧
    xs.Perm (entries p s r (Fintype.card I) (zeroGrid (detAt co hp A 1) z w) depth)

omit [NeZero b] [NeZero t] in
theorem all_points (P : Symbol2 (R 1)) :
    (∀ u ∈ zeroGrid P z w, independentAt p P (z.val u.1) (w.val u.2)) ↔
    ∀ i j, independentAt p P (z.val i) (w.val j) := by
  constructor
  · intro h i j zero
    exact h (i,j) ((mem_zeroGrid _ _ _ _).mpr zero) zero
  · exact fun h u _ => h u.1 u.2

include hf field hb ht comp in
/-- The three statements of Theorem 3.1 for an arbitrary Smith profile.
The table includes the signed evaluations and the multiplicities of units. -/
theorem grid_equivalence (hs : 0 < s) (hr : 0 < r) {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (A a)) xs) :
    let P := detAt co hp A 1
    let M := (zeroGrid P z w).card
    let k := min s r
    let h := max s r-k
    let reg := ∀ i j, independentAt p P (z.val i) (w.val j)
    let table := SignedTable co hp A z w s r xs
    let two := aboveLevel 0 xs = M*p^k ∧ xs.count (some (h+1)) = M*(p^k-p^(k-1))
    (reg ↔ table) ∧ (table ↔ two) := by
  have forward (reg : ∀ i j, independentAt p (detAt co hp A 1) (z.val i) (w.val j)) :
      SignedTable co hp A z w s r xs := by
    obtain ⟨Z,W,hZ,hW,cZ,cW,H⟩ := global_kernel_profile co hp A hf field hb ht z w comp reg
    obtain ⟨d,hd,prof⟩ := H s r
    exact ⟨Z,W,d,hZ,hW,cZ,cW,hd,profile.unique hp.two_le Nat.one_pos prof⟩
  have read (table : SignedTable co hp A z w s r xs) :
      aboveLevel 0 xs = (zeroGrid (detAt co hp A 1) z w).card*p^min s r ∧
      xs.count (some (max s r-min s r+1)) =
        (zeroGrid (detAt co hp A 1) z w).card*(p^min s r-p^(min s r-1)) := by
    obtain ⟨_,_,d,_,_,_,_,_,perm⟩ := table
    have eq := table_counts hp hs hr (Fintype.card I) (zeroGrid (detAt co hp A 1) z w) d
    exact ⟨((perm.map _).sum_eq).trans eq.1,(perm.count_eq _).trans eq.2⟩
  have test := (grid_test hp hf field co A hb ht z w comp hs hr xs
    (fun a _ => by simpa only [one_mul] using profile.2 a)).2.1
  rw [all_points,show min s r-1+1 = min s r by omega] at test
  exact ⟨⟨forward,fun h => test.mpr (read h)⟩,⟨read,fun h => forward (test.mpr h)⟩⟩

include hf field hb ht comp in
/-- No Smith profile is needed to run the test. The two residue kernel
sizes on the single grid with s = r = 1 characterize the slope condition. -/
theorem precision_two :
    let P := detAt co hp A 1
    let M := (zeroGrid P z w).card
    (∀ i j, independentAt p P (z.val i) (w.val j)) ↔
    globalCount (b*p) (t*p) (A 1) = p^(M*p) ∧
    globalCount (b*p) (t*p) (A 2) = p^(M*(p+1)) := by
  let P := detAt co hp A 1
  let M := (zeroGrid P z w).card
  have masses (d : Charts b t → Option ℕ) :
      let xs := entries p 1 1 (Fintype.card I) (zeroGrid P z w) d
      truncMass 1 xs = M*p ∧ truncMass 2 xs = M*(p+1) := by
    let xs := entries p 1 1 (Fintype.card I) (zeroGrid P z w) d
    have counts : aboveLevel 0 xs = M*p ∧ xs.count (some 1) = M*(p-1) := by
      simpa [xs,M] using table_counts hp Nat.one_pos Nat.one_pos (Fintype.card I)
        (zeroGrid P z w) d
    have mass : truncMass 1 xs = M*p := (mass_start xs).trans counts.1
    have step := above_succ 0 xs
    rw [counts.1,counts.2,Nat.mul_sub,mul_one] at step
    refine ⟨mass,?_⟩
    change truncMass (1+1) xs = _
    rw [mass_succ,mass,Nat.mul_add,mul_one]
    have ge : M ≤ M*p := Nat.le_mul_of_pos_right M hp.pos
    apply congrArg (M*p + ·)
    apply Nat.add_right_cancel (m := M*p-M)
    exact step.symm.trans (Nat.add_sub_of_le ge).symm
  constructor
  · intro reg
    obtain ⟨_,_,_,_,_,_,H⟩ := global_kernel_profile co hp A hf field hb ht z w comp reg
    obtain ⟨d,_,prof⟩ := H 1 1
    have one := prof.2 1
    have two := prof.2 2
    simp only [pow_one,one_mul] at one two
    exact ⟨one.trans (congrArg (p^·) (masses d).1),two.trans (congrArg (p^·) (masses d).2)⟩
  · intro counts
    let d : Charts b t → Option ℕ := fun _ => none
    let xs := entries p 1 1 (Fintype.card I) (zeroGrid P z w) d
    have test := (grid_test hp hf field co A hb ht z w comp Nat.one_pos Nat.one_pos xs
      (by
        intro a ha
        rw [pow_one]
        rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl
        · rw [(masses d).1]
          exact counts.1
        · rw [(masses d).2]
          exact counts.2)).2.1
    rw [all_points] at test
    apply test.mpr
    simpa [xs,P] using table_counts hp Nat.one_pos Nat.one_pos (Fintype.card I)
      (zeroGrid P z w) d

end Equivalence
end
end Ducci.SlopeTest