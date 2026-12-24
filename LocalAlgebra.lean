module
public import DiagonalStep

@[expose] public section
namespace Ducci.LocalAlgebra
noncomputable section
open PowerSeries Function Grid

variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]

/-! The coordinates of the two formal series quotients are the shifts minus one. -/
def coord (A : Type) [CommRing A] (q : ℕ) : CyclicBlock A q := blockMap (cycleRel A q) X
def x (A : Type) [CommRing A] (q l : ℕ) := intoY A q l (coord A q)
def y (A : Type) [CommRing A] (q l : ℕ) := coord (CyclicBlock A q) l
def aug (A : Type) [CommRing A] (q l : ℕ) : Block A q l →+* A :=
  (cycleAug A q).comp (cycleAug (CyclicBlock A q) l)

theorem shift_parameters (q l : ℕ) (z w : A) :
    localX q l z = localC A q l z * (1+x A q l) ∧
    localY q l w = localC A q l w * (1+y A q l) := by
  simp [localX,localY,localC,cycleRoot,x,y,coord]

theorem aug_C (q l : ℕ) (c : A) : aug A q l (localC A q l c) = c := by
  change constantCoeff (PowerSeries.C (constantCoeff (PowerSeries.C c))) = c
  simp

theorem aug_x (q l : ℕ) : aug A q l (x A q l) = 0 := by
  change cycleAug A q (constantCoeff (PowerSeries.C (coord A q))) = 0
  rw [constantCoeff_C,coord,cycleAug_block,constantCoeff_X]

theorem aug_y (q l : ℕ) : aug A q l (y A q l) = 0 := by
  change cycleAug A q (constantCoeff X) = 0
  rw [constantCoeff_X,map_zero]

theorem aug_unit (q l : ℕ) (z : Block A q l) : IsUnit z ↔ IsUnit (aug A q l z) :=
  (cycleAug_unit _ _).trans (cycleAug_unit _ _)

theorem aug_decomposition (q : ℕ) (z : CyclicBlock A q) :
    ∃ v, z = intoX A q (cycleAug A q z) + coord A q * v := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨v,hv⟩ := X_dvd_iff.mpr
    (show constantCoeff (f-PowerSeries.C (constantCoeff f)) = 0 by simp)
  refine ⟨blockMap (cycleRel A q) v,?_⟩
  have e := congrArg (blockMap (cycleRel A q)) hv
  rw [map_sub,map_mul] at e
  exact sub_eq_iff_eq_add'.mp e

theorem decomposition (q l : ℕ) (z : Block A q l) :
    ∃ u v, z = localC A q l (aug A q l z) + (u*x A q l + v*y A q l) := by
  obtain ⟨v,hv⟩ := aug_decomposition l z
  obtain ⟨u,hu⟩ := aug_decomposition q (cycleAug (CyclicBlock A q) l z)
  refine ⟨intoY A q l u,v,?_⟩
  change z = intoY A q l (intoX A q (cycleAug A q (cycleAug (CyclicBlock A q) l z))) +
    (intoY A q l u * intoY A q l (coord A q) + v*y A q l)
  rw [← map_mul,mul_comm u,← add_assoc,← map_add,← hu,mul_comm v]
  exact hv

section
variable (T : Tower p) (hp : p.Prime)

def residue (q l : ℕ) : Block T.Limit q l →+* T.R 1 :=
  T.red.comp (aug T.Limit q l)

include hp in
theorem residue_surj (q l : ℕ) : Surjective (residue T q l) := by
  intro b
  obtain ⟨c,rfl⟩ := T.red_onto hp b
  exact ⟨localC T.Limit q l c,congrArg T.red (aug_C q l c)⟩

include hp in
theorem unit_iff (q l : ℕ) (z : Block T.Limit q l) :
    IsUnit z ↔ residue T q l z ≠ 0 :=
  (aug_unit q l z).trans (T.limit_unit_iff hp _)

include hp in
theorem block_local (q l : ℕ) : IsLocalRing (Block T.Limit q l) := by
  have _ := T.field.nontrivial
  have _ := (residue T q l).domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro z
  rw [unit_iff T hp,unit_iff T hp,map_sub,map_one]
  by_cases h : residue T q l z = 0
  · exact Or.inr (by rw [h,sub_zero]; exact one_ne_zero)
  exact Or.inl h

include hp in
theorem residue_kernel (q l : ℕ) :
    (residue T q l).ker =
      Ideal.span {(p:Block T.Limit q l),x T.Limit q l,y T.Limit q l} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨b,hb⟩ := (T.red_kernel hp (aug T.Limit q l z)).mp (RingHom.mem_ker.mp hz)
    obtain ⟨u,v,e⟩ := decomposition q l z
    rw [hb,map_mul,map_natCast,mul_comm (p:Block T.Limit q l)] at e
    exact Ideal.mem_span_insert.mpr ⟨_,_,Ideal.mem_span_pair.mpr ⟨u,v,rfl⟩,e⟩
  · apply Ideal.span_le.mpr
    rintro z (rfl|rfl|h)
    · exact RingHom.mem_ker.mpr ((map_natCast (residue T q l) p).trans (T.residue_p_zero hp))
    · rw [SetLike.mem_coe,RingHom.mem_ker,residue,RingHom.comp_apply,aug_x,map_zero]
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [SetLike.mem_coe,RingHom.mem_ker,residue,RingHom.comp_apply,aug_y,map_zero]

include hp in
theorem maximal_ideal (q l : ℕ) :
    letI := block_local T hp q l
    IsLocalRing.maximalIdeal (Block T.Limit q l) =
      Ideal.span {(p:Block T.Limit q l),x T.Limit q l,y T.Limit q l} := by
  let _ := block_local T hp q l
  rw [← residue_kernel T hp]
  ext z
  change ¬IsUnit z ↔ residue T q l z = 0
  rw [unit_iff T hp,not_ne_iff]
end

/-! Quantitative p-adic nilpotence and evaluation by finite prefixes. -/
theorem coord_power (hp : p.Prime) (s : ℕ) :
    (p:CyclicBlock A (p^s)) ∣ coord A (p^s) ^ (p^s) := by
  obtain ⟨v,hv⟩ := iter_monomial (R := A) hp s
  let F := cycleRel A (p^s)
  have e : blockMap F F = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (dvd_refl _)
  have hv' : F = X^(p^s) + (p:PowerSeries A)*v := hv
  have h := congrArg (blockMap F) hv'
  rw [e,map_add,map_pow,map_mul,map_natCast] at h
  have e' := eq_neg_of_add_eq_zero_left h.symm
  exact ⟨-blockMap F v,e'.trans (mul_neg (p:SeriesBlock F) (blockMap F v)).symm⟩

theorem pow_bound {b c : A} {i : ℕ} (h : b ∣ c^i) (a n : ℕ) (hn : i*a ≤ n) :
    b^a ∣ c^n := by
  refine dvd_trans ?_ (pow_dvd_pow _ hn)
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd h a

theorem topological_nilpotence (hp : p.Prime) (s r a : ℕ) :
    (∀ n, p^s*a ≤ n → (p:Block A (p^s) (p^r))^a ∣ x A (p^s) (p^r)^n) ∧
    (∀ n, p^r*a ≤ n → (p:Block A (p^s) (p^r))^a ∣ y A (p^s) (p^r)^n) := by
  have u := map_dvd (intoY A (p^s) (p^r)) (coord_power hp s)
  rw [map_natCast,map_pow] at u
  exact ⟨pow_bound (A := Block A (p^s) (p^r)) u a,
    pow_bound (A := Block A (p^s) (p^r)) (coord_power hp r) a⟩

theorem evaluate_prefix (hp : p.Prime) (s a : ℕ) (f : PowerSeries A) :
    (p:CyclicBlock A (p^s))^a ∣ blockMap (cycleRel A (p^s)) f -
      ∑ j : Fin (p^s*a), intoX A (p^s) (coeff j.val f) * coord A (p^s)^j.val := by
  have dv : X^(p^s*a) ∣ f - shortSeries (p^s*a) (fun j => coeff j.val f) := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,sub_eq_zero]
    exact (low_short (fun j : Fin (p^s*a) => coeff j.val f) ⟨i,hi⟩).symm
  have e := map_dvd (blockMap (cycleRel A (p^s))) dv
  simp only [cycle_expand,map_sub,map_sum,map_mul,map_pow,pow_mul] at e
  exact dvd_trans (pow_dvd_pow_of_dvd (coord_power hp s) a) e

/-! Taking a cyclic block commutes with the inverse limit of all reductions.
This permits division a second time over the first cyclic block. -/
structure Levels (p : ℕ) (A : Type) [CommRing A] where
  R : ℕ → Type
  [ring : ∀ a, CommRing (R a)]
  down : ∀ a, R (a+1) →+* R a
  proj : ∀ a, A →+* R a
  nil : ∀ a, (p:R a)^a = 0
  comp : ∀ a z, down a (proj (a+1) z) = proj a z
  sep : ∀ z w, (∀ a, proj a z = proj a w) → z = w
  complete : ∀ z : ∀ a, R a, (∀ a, down a (z (a+1)) = z a) → ∃ w, ∀ a, proj a w = z a
  onto : ∀ a, Surjective (proj a)
  ker : ∀ a z, proj a z = 0 ↔ (p:A)^a ∣ z

attribute [instance] Levels.ring

def levels (T : Tower p) (hp : p.Prime) : Levels p T.Limit where
  R := T.R
  down := T.π
  proj := T.proj
  nil a := (T.co.drop hp.pos a).nil
  comp := T.proj_comp
  sep _ _ := T.limit_ext
  complete z hz := ⟨⟨z,hz⟩,fun _ => rfl⟩
  onto := T.proj_onto hp
  ker := T.proj_kernel hp

def mapCycle (f : A →+* B) (q : ℕ) : CyclicBlock A q →+* CyclicBlock B q :=
  CyclotomicDepth.specialize f (by simp [cycleRel])

theorem mapCycle_mk (f : A →+* B) (q : ℕ) (z : PowerSeries A) :
    mapCycle f q (blockMap (cycleRel A q) z) =
      blockMap (cycleRel B q) (PowerSeries.map f z) := rfl

theorem mapCycle_short (f : A →+* B) (q : ℕ) (v : Fin q → A) :
    mapCycle f q (shortMap q (cycleRel A q) v) =
      shortMap q (cycleRel B q) (fun j => f (v j)) := by
  change blockMap (cycleRel B q) (PowerSeries.map f (shortSeries _ v)) =
    blockMap (cycleRel B q) (shortSeries _ (fun j => f (v j)))
  rw [cycle_expand,cycle_expand,map_sum]
  simp only [map_mul,map_C,map_pow,map_X]

theorem mapCycle_onto {f : A →+* B} (h : Surjective f) (q : ℕ) :
    Surjective (mapCycle f q) := by
  intro y
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨v,rfl⟩ := PowerSeries.map_surjective _ h z
  exact ⟨blockMap (cycleRel A q) v,hz⟩

namespace Levels
variable (L : Levels p A) (hp : p.Prime) (s : ℕ)

theorem series_ext (u v : PowerSeries A)
    (h : ∀ a, PowerSeries.map (L.proj a) u = PowerSeries.map (L.proj a) v) : u = v := by
  apply PowerSeries.ext
  intro j
  exact L.sep _ _ (fun a => by rw [← coeff_map,← coeff_map,h a])

theorem series_comp (z : PowerSeries A) (a : ℕ) :
    PowerSeries.map (L.down a) (PowerSeries.map (L.proj (a+1)) z) =
      PowerSeries.map (L.proj a) z := by
  apply PowerSeries.ext
  intro j
  rw [coeff_map,coeff_map,coeff_map,L.comp]

theorem series_complete (z : ∀ a, PowerSeries (L.R a))
    (co : ∀ a, PowerSeries.map (L.down a) (z (a+1)) = z a) :
    ∃ w, ∀ a, PowerSeries.map (L.proj a) w = z a := by
  choose v hv using fun j => L.complete (fun a => coeff j (z a))
    (fun a => by rw [← coeff_map,co])
  exact ⟨PowerSeries.mk v,fun a => PowerSeries.ext fun j => by rw [coeff_map,coeff_mk,hv]⟩

include hp in
theorem finite_basis (a : ℕ) :
    Bijective (shortMap (p^s) (cycleRel (L.R a) (p^s))) :=
  short_bijective (L.nil a) (iter_order hp (L.nil a) s)

include L hp in
theorem division (z : PowerSeries A) :
    ∃ v, highPart (p^s) (cycleRel A (p^s)*v) = highPart (p^s) z := by
  have bij (a : ℕ) := finite_division (L.nil a) (iter_order hp (L.nil a) s)
  choose q hq using fun a => (bij a).2 (PowerSeries.map (L.proj a) (highPart (p^s) z))
  have co (a : ℕ) : PowerSeries.map (L.down a) (q (a+1)) = q a := by
    apply (bij a).1
    have e := congrArg (PowerSeries.map (L.down a)) (hq (a+1))
    simp only [DiagonalStep.high_map,map_mul,L.series_comp,iterLift,map_sub,map_pow,
      map_add,map_one,map_X] at e
    exact e.trans (hq a).symm
  obtain ⟨v,hv⟩ := L.series_complete q co
  refine ⟨v,L.series_ext _ _ (fun a => ?_)⟩
  rw [DiagonalStep.high_map,map_mul,hv]
  simp only [cycleRel,map_sub,map_pow,map_add,map_one,map_X]
  exact hq a

include L hp in
theorem basis : Bijective (shortMap (p^s) (cycleRel A (p^s))) := by
  constructor
  · intro v w eq
    funext j
    apply L.sep
    intro a
    have e := congrArg (mapCycle (L.proj a) (p^s)) eq
    rw [mapCycle_short,mapCycle_short] at e
    exact congrFun ((L.finite_basis hp s a).1 e) j
  · intro z
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨v,hv⟩ := L.division hp s u
    let h := cycleRel A (p^s)
    have low : highPart (p^s) (u-h*v) = 0 := by
      apply add_right_cancel (b := highPart (p^s) (h*v))
      rw [← high_add,sub_add_cancel,zero_add]
      exact hv.symm
    refine ⟨fun i => coeff i.val (u-h*v),Eq.symm ((cut_eq h _ _).mpr ⟨v,?_⟩)⟩
    rw [short_recovery low,sub_sub_cancel]

def cycle (hp : p.Prime) (s : ℕ) : Levels p (CyclicBlock A (p^s)) where
  R a := CyclicBlock (L.R a) (p^s)
  down a := mapCycle (L.down a) (p^s)
  proj a := mapCycle (L.proj a) (p^s)
  nil a := cycle_nil (L.nil a)
  comp a z := by
    obtain ⟨v,rfl⟩ := (L.basis hp s).2 z
    rw [mapCycle_short,mapCycle_short,mapCycle_short]
    simp only [L.comp]
  sep z w eq := by
    obtain ⟨v,rfl⟩ := (L.basis hp s).2 z
    obtain ⟨u,rfl⟩ := (L.basis hp s).2 w
    congr 1
    funext j
    apply L.sep
    intro a
    have e := eq a
    rw [mapCycle_short,mapCycle_short] at e
    exact congrFun ((L.finite_basis hp s a).1 e) j
  complete z co := by
    choose v hv using fun a => (L.finite_basis hp s a).2 (z a)
    have ev (a : ℕ) (j : Fin (p^s)) : L.down a (v (a+1) j) = v a j := by
      have e := congrArg (mapCycle (L.down a) (p^s)) (hv (a+1))
      rw [mapCycle_short,co,← hv a] at e
      exact congrFun ((L.finite_basis hp s a).1 e) j
    choose w hw using fun j => L.complete (fun a => v a j) (fun a => ev a j)
    refine ⟨shortMap (p^s) (cycleRel A (p^s)) w,fun a => ?_⟩
    rw [mapCycle_short]
    simp only [hw]
    exact hv a
  onto a := mapCycle_onto (L.onto a) _
  ker a z := by
    constructor
    · obtain ⟨v,rfl⟩ := (L.basis hp s).2 z
      intro eq
      rw [mapCycle_short] at eq
      have zero : (fun j => L.proj a (v j)) = 0 :=
        (L.finite_basis hp s a).1 (eq.trans (map_zero _).symm)
      choose w hw using fun j => (L.ker a (v j)).mp (congrFun zero j)
      have e : v = p^a • w := by
        funext j
        rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,← hw]
      refine ⟨shortMap (p^s) (cycleRel A (p^s)) w,?_⟩
      rw [e,map_nsmul,nsmul_eq_mul,Nat.cast_pow]
    · rintro ⟨u,rfl⟩
      rw [map_mul,map_pow,map_natCast,cycle_nil (L.nil a),zero_mul]
end Levels

/-! Simultaneous polynomial and formal series presentations, including the
reduction of the two-variable block modulo p. -/
def quotient {I : Ideal A} (f : A →+* B) (sur : Surjective f)
    (ker : ∀ z, f z = 0 ↔ z ∈ I) : A ⧸ I ≃+* B :=
  (Ideal.quotEquivOfEq (show I = f.ker by ext z; exact (ker z).symm)).trans
    (RingHom.quotientKerEquivOfSurjective sur)

theorem pair_ker {D : Type} [CommRing D] (f : A →+* B) (g : B →+* D)
    (u v : A) (sur : Surjective f) (hf : ∀ z, f z = 0 ↔ u ∣ z)
    (hg : ∀ z, g z = 0 ↔ f v ∣ z) (z : A) :
    g (f z) = 0 ↔ z ∈ Ideal.span {u,v} := by
  rw [hg,Ideal.mem_span_pair]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨w,rfl⟩ := sur b
    obtain ⟨a,ha⟩ := (hf (z-v*w)).mp (by rw [map_sub,map_mul,hb,sub_self])
    exact ⟨a,w,by rw [mul_comm a,mul_comm w,← ha,sub_add_cancel]⟩
  · rintro ⟨a,b,rfl⟩
    rw [map_add,map_mul,map_mul,(hf u).mpr dvd_rfl,mul_zero,zero_add]
    exact dvd_mul_left _ _

section
open Polynomial
local notation "Z" => Polynomial.X

def shifted (A : Type) [CommRing A] (q : ℕ) : Polynomial A := (1+Z)^q-1

theorem shifted_monic [Nontrivial A] {q : ℕ} (hq : q ≠ 0) :
    (shifted A q).Monic ∧ (shifted A q).degree = q := by
  have m := monic_X_pow_sub_C (1:A) hq
  have eq : ((Z^q - Polynomial.C (1:A)).comp (Z + Polynomial.C 1)) = shifted A q := by
    rw [sub_comp,pow_comp,X_comp,C_comp,map_one,add_comm,shifted]
  rw [← eq]
  have n := m.comp_X_add_C 1
  exact ⟨n,by rw [degree_eq_natDegree n.ne_zero,
    sub_comp,pow_comp,X_comp,C_comp,natDegree_sub_C,natDegree_pow_X_add_C]⟩

def poly (A : Type) [CommRing A] (q : ℕ) : Polynomial A →+* CyclicBlock A q :=
  Polynomial.eval₂RingHom (intoX A q) (coord A q)

theorem poly_low {q : ℕ} (v : Fin q → A) :
    poly A q (MonicExtension.low v) = shortMap q (cycleRel A q) v := by
  change _ = blockMap _ (shortSeries q v)
  simp only [MonicExtension.low,cycle_expand,poly,map_sum,map_mul,map_pow,
    Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
  rfl

theorem poly_onto {q : ℕ} (basis : Bijective (shortMap q (cycleRel A q))) :
    Surjective (poly A q) := by
  intro z
  obtain ⟨v,rfl⟩ := basis.2 z
  exact ⟨_,poly_low v⟩

theorem poly_ker [Nontrivial A] {q : ℕ} (hq : q ≠ 0)
    (basis : Bijective (shortMap q (cycleRel A q))) (P : Polynomial A) :
    poly A q P = 0 ↔ shifted A q ∣ P := by
  have h : poly A q (shifted A q) = 0 := by
    rw [shifted,map_sub,map_pow,map_add,map_one]
    have e : 1+poly A q Z = cycleRoot A q := by
      rw [cycleRoot,map_add,map_one]
      exact congrArg (1+·) (Polynomial.eval₂_X _ _)
    rw [e,cycleRoot_pow,sub_self]
  refine ⟨fun hp => ?_,?_⟩
  · obtain ⟨mon,deg⟩ := shifted_monic (A := A) hq
    let Q := P %ₘ shifted A q
    have short : Q.degree < ↑q := deg ▸ degree_modByMonic_lt P mon
    have ev : poly A q Q = 0 := by
      rw [show Q = _ from modByMonic_eq_sub_mul_div P (shifted A q),
        map_sub,map_mul,h,hp,zero_mul,sub_zero]
    let v := fun i : Fin q => Q.coeff i.val
    have low : MonicExtension.low v = Q := MonicExtension.low_recover _ short
    have vz : v = 0 := basis.1 (by rw [← poly_low,low,ev,map_zero])
    apply (modByMonic_eq_zero_iff_dvd mon).mp
    change Q = 0
    rw [← low,vz]
    simp [MonicExtension.low]
  · rintro ⟨b,rfl⟩
    rw [map_mul,h,zero_mul]

def twoPoly (A : Type) [CommRing A] (q l : ℕ) : Symbol2 A →+* Block A q l :=
  (poly (CyclicBlock A q) l).comp (Polynomial.mapRingHom (poly A q))

theorem twoPoly_kernel [Nontrivial A] {q l : ℕ} (hq : q ≠ 0) (hl : l ≠ 0)
    (b : Bijective (shortMap q (cycleRel A q)))
    (c : Bijective (shortMap l (cycleRel (CyclicBlock A q) l))) :
    Surjective (twoPoly A q l) ∧ ∀ P, twoPoly A q l P = 0 ↔
      P ∈ Ideal.span {Polynomial.C (shifted A q),shifted (Polynomial A) l} := by
  have _ := (cycleAug A q).domain_nontrivial
  let f := Polynomial.mapRingHom (poly A q)
  have sur : Surjective f := Polynomial.map_surjective _ (poly_onto b)
  refine ⟨(poly_onto c).comp sur,?_⟩
  refine pair_ker (A := Symbol2 A) (B := Polynomial (CyclicBlock A q)) (D := Block A q l)
    f (poly (CyclicBlock A q) l) (Polynomial.C (shifted A q))
    (shifted (Polynomial A) l) sur ?_ ?_
  · intro z
    rw [C_dvd_iff_dvd_coeff]
    change z.map (poly A q) = 0 ↔ _
    constructor
    · intro h i
      have e := congrArg (fun w : Polynomial (CyclicBlock A q) => w.coeff i) h
      simpa only [Polynomial.coeff_map,Polynomial.coeff_zero,poly_ker hq b] using e
    · intro h
      ext i
      rw [Polynomial.coeff_map,Polynomial.coeff_zero,poly_ker hq b]
      exact h i
  · intro z
    rw [poly_ker hl c]
    have e : f (shifted (Polynomial A) l) = shifted (CyclicBlock A q) l := by
      simp [f,shifted]
    rw [e]

def presentation [Nontrivial A] {q l : ℕ} (hq : q ≠ 0) (hl : l ≠ 0)
    (b : Bijective (shortMap q (cycleRel A q)))
    (c : Bijective (shortMap l (cycleRel (CyclicBlock A q) l))) :
    (Symbol2 A ⧸ Ideal.span {Polynomial.C (shifted A q),shifted (Polynomial A) l}) ≃+*
      Block A q l :=
  quotient (A := Symbol2 A) (B := Block A q l) (twoPoly A q l) (twoPoly_kernel hq hl b c).1 (twoPoly_kernel hq hl b c).2

theorem shifted_char (hp : p.Prime) (hz : (p:A) = 0) (s : ℕ) :
    shifted A (p^s) = Z^(p^s) := by
  have e : (p:Polynomial A) = 0 := by rw [← map_natCast (Polynomial.C (R := A)),hz,map_zero]
  have g := prime_difference_power hp e (1+Z) 1 s
  rwa [add_sub_cancel_left,one_pow,eq_comm] at g

def truncated (hp : p.Prime) [Nontrivial A] (hz : (p:A) = 0) (s r : ℕ) :
    (Symbol2 A ⧸ Ideal.span {Polynomial.C ((Z : Polynomial A)^(p^s)),Z^(p^r)}) ≃+* Block A (p^s) (p^r) := by
  have e : (p:Polynomial A) = 0 := by rw [← map_natCast (Polynomial.C (R := A)),hz,map_zero]
  have nil : (p:A)^1 = 0 := by rwa [pow_one]
  have ny : (p:CyclicBlock A (p^s))^1 = 0 := cycle_nil nil
  have P := presentation (pow_ne_zero s hp.ne_zero) (pow_ne_zero r hp.ne_zero)
    (short_bijective nil (iter_order hp nil s)) (short_bijective ny (iter_order hp ny r))
  rw [shifted_char hp hz,shifted_char hp e] at P
  exact P
end

section
variable (T : Tower p) (hp : p.Prime) (s r : ℕ)

def integral_presentation :
    (Symbol2 T.Limit ⧸ Ideal.span {Polynomial.C (shifted T.Limit (p^s)),
      shifted (Polynomial T.Limit) (p^r)}) ≃+* Block T.Limit (p^s) (p^r) := by
  let _ := T.domain hp
  exact presentation (pow_ne_zero s hp.ne_zero) (pow_ne_zero r hp.ne_zero)
    ((levels T hp).basis hp s) (((levels T hp).cycle hp s).basis hp r)

def fullLevels : Levels p (Block T.Limit (p^s) (p^r)) :=
  ((levels T hp).cycle hp s).cycle hp r

abbrev ModBy (A : Type) [CommRing A] (c : A) := A ⧸ Ideal.span {c}

def reduction (hp : p.Prime) (s r a : ℕ) :
    ModBy (Block T.Limit (p^s) (p^r)) ((p:Block T.Limit (p^s) (p^r))^a) ≃+*
      Block (T.R a) (p^s) (p^r) :=
  quotient ((fullLevels T hp s r).proj a) ((fullLevels T hp s r).onto a) (fun z =>
    ((fullLevels T hp s r).ker a z).trans (Ideal.mem_span_singleton (α := Block T.Limit (p^s) (p^r))).symm)

def reduction_mod_prime :
    ModBy (Block T.Limit (p^s) (p^r)) p ≃+*
      (Symbol2 (T.R 1) ⧸ Ideal.span {Polynomial.C ((Polynomial.X : Polynomial (T.R 1))^(p^s)),Polynomial.X^(p^r)}) := by
  have _ := T.field.nontrivial
  have e := reduction T hp s r 1
  rw [pow_one] at e
  exact e.trans (truncated hp (T.residue_p_zero hp) s r).symm

end

/-! A unit Cramer pivot produces two explicit changes of basis.
This works without separating out the size-one case. -/
section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem matrix_unit (M : Matrix I I A) (h : IsUnit M.det) : IsUnit M := by
  obtain ⟨u,hu⟩ := h
  refine ⟨⟨M,(↑u⁻¹ : A) • M.adjugate,?_,?_⟩,rfl⟩
  · rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,← hu,Units.inv_mul,one_smul]
  · rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,← hu,Units.inv_mul,one_smul]

def diag (i : I) (z : A) : Matrix I I A :=
  Matrix.diagonal (fun j => if j = i then z else 1)

theorem cramer_elimination (M : Matrix I I A) (i : I) (v : I → A)
    (h : IsUnit (M.cramer v i)) :
    ∃ L R : (Matrix I I A)ˣ, (L : Matrix I I A) * M * R = diag i M.det := by
  let P := M.updateCol i v
  let Q := (1 : Matrix I I A).updateCol i (M.cramer v)
  have hp : IsUnit P := matrix_unit P (by rw [cramer_apply] at h; exact h)
  have hq : IsUnit Q := matrix_unit Q (by
    unfold Q
    rw [← cramer_apply,cramer_one]
    exact h)
  have e : M * Q = P * diag i M.det := by
    unfold Q
    rw [Matrix.mul_updateCol,mul_one,mulVec_cramer]
    ext j k
    rw [diag,Matrix.mul_diagonal]
    by_cases hki : k = i
    · subst k
      simp [P,mul_comm]
    · rw [updateCol_ne hki,ite_eq_right hki,mul_one]
      exact (updateCol_ne hki).symm
  obtain ⟨l,hl⟩ := hp
  obtain ⟨r,hr⟩ := hq
  refine ⟨l⁻¹,r,?_⟩
  rw [hr,mul_assoc,e,← mul_assoc,← hl,Units.inv_mul,one_mul]

theorem simple_elimination [IsLocalRing A] (φ : Polynomial B →+* A)
    (M : Matrix I I (Polynomial B)) (h : IsUnit (φ M.det.derivative)) :
    ∃ i j : I, IsUnit ((φ.mapMatrix M).adjugate i j) ∧
      ∃ L R : (Matrix I I A)ˣ, (L : Matrix I I A) * φ.mapMatrix M * R = diag i (φ M.det) := by
  have e := determinant_derivation Polynomial.derivative.toAddMonoidHom
    (fun _ _ => Polynomial.derivative_mul) M
  change M.det.derivative = _ at e
  rw [e,map_sum] at h
  obtain ⟨i,_,hi⟩ := IsLocalRing.exists_of_isUnit_sum h
  let v (j : I) := φ ((M j i).derivative)
  have piv : IsUnit ((φ.mapMatrix M).cramer v i) := by
    rw [cramer_apply]
    rw [RingHom.map_det] at hi
    have eq : φ.mapMatrix (M.updateCol i (fun j => (M j i).derivative)) =
        (φ.mapMatrix M).updateCol i v := by
      ext j k
      by_cases hki : k = i
      · subst k
        simp [v]
      · simp [hki]
    rw [← eq]
    exact hi
  have pivot := piv
  rw [cramer_eq_adjugate_mulVec,Matrix.mulVec,dotProduct] at pivot
  obtain ⟨j,_,hj⟩ := IsLocalRing.exists_of_isUnit_sum pivot
  rw [RingHom.map_det]
  exact ⟨i,j,(IsUnit.mul_iff.mp hj).1,cramer_elimination _ i v piv⟩

end

/-! Elimination of the time variable. The scalar factor is considered in
the full block before any reduction of the coefficient ring. -/
section
open Polynomial
local notation "Z" => Polynomial.X

theorem linear_factor [Nontrivial A] {l : ℕ} (hl : l ≠ 0)
    (basis : Bijective (shortMap l (cycleRel A l)))
    (u : A) {C : Type} [CommRing C] (g : CyclicBlock A l →+* C)
    (onto : Surjective g)
    (ker : ∀ z, g z = 0 ↔ cycleRoot A l - intoX A l u ∣ z) :
    Surjective (g.comp (intoX A l)) ∧
      ∀ a, g (intoX A l a) = 0 ↔ u^l-1 ∣ a := by
  let v := Z - Polynomial.C (u-1)
  have hv : poly A l v = cycleRoot A l - intoX A l u := by
    have e : poly A l Z = coord A l := Polynomial.eval₂_X _ _
    have h : poly A l (Polynomial.C (u-1)) = intoX A l (u-1) := Polynomial.eval₂_C _ _
    rw [show v = Z-Polynomial.C (u-1) from rfl,map_sub,e,h,map_sub,map_one,
      cycleRoot,map_add,map_one,coord]
    ring
  have test := pair_ker (A := Polynomial A) (B := CyclicBlock A l) (D := C)
    (poly A l) g (shifted A l) v (poly_onto basis) (poly_ker hl basis)
    (fun z => by rw [ker,hv])
  have eval (P : Polynomial A) : g (poly A l P) = g (intoX A l (P.eval (u-1))) := by
    have e : poly A l (Polynomial.C (P.eval (u-1))) = intoX A l (P.eval (u-1)) :=
      Polynomial.eval₂_C _ _
    rw [← e,← sub_eq_zero,← map_sub,← map_sub,test,Ideal.mem_span_pair]
    have dv : v ∣ P - Polynomial.C (P.eval (u-1)) :=
      Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
    obtain ⟨b,hb⟩ := dv
    exact ⟨0,b,by rw [zero_mul,zero_add,mul_comm,← hb]⟩
  have hs : (shifted A l).eval (u-1) = u^l-1 := by simp [shifted]
  constructor
  · intro t
    obtain ⟨z,rfl⟩ := onto t
    obtain ⟨P,rfl⟩ := poly_onto basis z
    exact ⟨P.eval (u-1),(eval P).symm⟩
  · intro a
    have ea : poly A l (Polynomial.C a) = intoX A l a := Polynomial.eval₂_C _ _
    constructor
    · intro h
      rw [← ea,test,Ideal.mem_span_pair] at h
      obtain ⟨b,c,e⟩ := h
      have e' := congrArg (Polynomial.eval (u-1)) e
      rw [eval_add,eval_mul,eval_mul,hs,eval_C] at e'
      have ev : v.eval (u-1) = 0 := by simp [v]
      rw [ev,mul_zero,add_zero] at e'
      exact e' ▸ dvd_mul_left _ _
    · have zero := eval (shifted A l)
      rw [(poly_ker hl basis _).mpr dvd_rfl,map_zero,hs] at zero
      rintro ⟨b,rfl⟩
      rw [map_mul,map_mul,← zero,zero_mul]

end

def blockEval (A : Type) [CommRing A] (q l : ℕ) :
    Polynomial (PowerSeries A) →+* Block A q l :=
  (timeEval (CyclicBlock A q) l).comp (spatialEval A q)

theorem blockEval_unit (q l : ℕ) (P : Polynomial (PowerSeries A)) :
    IsUnit (blockEval A q l P) ↔ IsUnit (constantCoeff (P.eval 1)) := by
  rw [blockEval,RingHom.comp_apply,cycleAug_unit,timeEval_aug,spatial_origin]

theorem blockEval_factor (q l : ℕ) (P Q : Polynomial (PowerSeries A)) (U : PowerSeries A)
    (eq : P = (Polynomial.X - Polynomial.C U)*Q) (unit : IsUnit (Q.eval 1))
    (z : Block A q l) :
    blockEval A q l P ∣ z ↔
      cycleRoot (CyclicBlock A q) l - intoY A q l (blockMap (cycleRel A q) U) ∣ z := by
  have good := (blockEval_unit q l Q).mpr (isUnit_iff_constantCoeff.mp unit)
  have e : blockEval A q l Polynomial.X = cycleRoot (CyclicBlock A q) l := by
    change timeEval _ l (Polynomial.map _ Polynomial.X) = _
    rw [Polynomial.map_X,timeEval_X]
  have c : blockEval A q l (Polynomial.C U) =
      intoY A q l (blockMap (cycleRel A q) U) := by
    change timeEval _ l (Polynomial.map _ (Polynomial.C U)) = _
    rw [Polynomial.map_C,timeEval_C]
    rfl
  rw [eq,map_mul,map_sub,e,c]
  exact good.mul_right_dvd

abbrev TwoRelations (q l : ℕ) (U : PowerSeries A) :=
  PowerSeries A ⧸ Ideal.span {cycleRel A q,U^l-1}

def modProj (a : A) : A →+* ModBy A a := Ideal.Quotient.mk _

theorem modProj_onto (a : A) : Surjective (modProj a) := Ideal.Quotient.mk_surjective

theorem modProj_ker (a z : A) : modProj a z = 0 ↔ a ∣ z := Ideal.Quotient.eq_zero_iff_dvd _ _

def scalar_quotient [Nontrivial A] {q l : ℕ} (hl : l ≠ 0)
    (basis : Bijective (shortMap l (cycleRel (CyclicBlock A q) l)))
    (P Q : Polynomial (PowerSeries A)) (U : PowerSeries A)
    (eq : P = (Polynomial.X - Polynomial.C U)*Q) (unit : IsUnit (Q.eval 1)) :
    TwoRelations q l U ≃+* ModBy (Block A q l) (blockEval A q l P) := by
  let _ := (cycleAug A q).domain_nontrivial
  let f := blockMap (cycleRel A q)
  let g := modProj (A := Block A q l) (blockEval A q l P)
  have k (z : Block A q l) : g z = 0 ↔ cycleRoot (CyclicBlock A q) l - intoY A q l (f U) ∣ z :=
    (modProj_ker (A := Block A q l) _ z).trans (blockEval_factor q l P Q U eq unit z)
  obtain ⟨sur,h⟩ := linear_factor (A := CyclicBlock A q)
    (C := ModBy (Block A q l) (blockEval A q l P)) hl basis (f U) g (modProj_onto _) k
  let b := g.comp (intoY A q l)
  have sf : Surjective f := Ideal.Quotient.mk_surjective
  have kl : ∀ z, f z = 0 ↔ cycleRel A q ∣ z := Ideal.Quotient.eq_zero_iff_dvd _
  have kr : ∀ z, b z = 0 ↔ f (U^l-1) ∣ z := by
    intro z
    rw [map_sub,map_pow,map_one]
    exact h z
  exact quotient (A := PowerSeries A) (B := ModBy (Block A q l) (blockEval A q l P)) (b.comp f) (sur.comp sf)
    (pair_ker (A := PowerSeries A) (B := CyclicBlock A q)
      (D := ModBy (Block A q l) (blockEval A q l P)) f b _ _ sf kl kr)

def twoProj (q l : ℕ) (U : PowerSeries A) : PowerSeries A →+* TwoRelations q l U :=
  Ideal.Quotient.mk _

theorem scalar_quotient_mk [Nontrivial A] {q l : ℕ} (hl : l ≠ 0)
    (basis : Bijective (shortMap l (cycleRel (CyclicBlock A q) l)))
    (P Q : Polynomial (PowerSeries A)) (U : PowerSeries A)
    (eq : P = (Polynomial.X - Polynomial.C U)*Q) (unit : IsUnit (Q.eval 1))
    (z : PowerSeries A) :
    scalar_quotient hl basis P Q U eq unit (twoProj q l U z) =
      modProj (A := Block A q l) (blockEval A q l P)
        (intoY A q l (blockMap (cycleRel A q) z)) := rfl

section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A presentation of the cokernel by a surjective additive map with
the given kernel and scalar action. -/
def Presents (M : Matrix I I A) (φ : A →+* B) : Prop :=
  ∃ f : (I → A) →+ B, Surjective f ∧
    (∀ v, f v = 0 ↔ ∃ w, M *ᵥ w = v) ∧ ∀ a v, f (a • v) = φ a * f v

theorem diagonal_cokernel (M : Matrix I I A) (φ : A →+* B)
    (onto : Surjective φ) (d : A) (ker : ∀ a, φ a = 0 ↔ d ∣ a)
    (i : I) (L R : (Matrix I I A)ˣ)
    (eq : (L : Matrix I I A)*M*R = diag i d) : Presents M φ := by
  let f : (I → A) →+ B := AddMonoidHom.mk' (fun v => φ (((L : Matrix I I A) *ᵥ v) i))
    (fun v w => by rw [mulVec_add,Pi.add_apply,map_add])
  have same (v : I → A) :
      (L : Matrix I I A) *ᵥ (M *ᵥ ((R : Matrix I I A) *ᵥ v)) = diag i d *ᵥ v := by
    rw [mulVec_mulVec,mulVec_mulVec,eq]
  refine ⟨f,?_,?_,?_⟩
  · intro z
    obtain ⟨b,rfl⟩ := onto z
    refine ⟨(↑L⁻¹ : Matrix I I A) *ᵥ (fun _ => b),?_⟩
    change φ (((L : Matrix I I A) *ᵥ _) i) = φ b
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
  · intro v
    change φ (((L : Matrix I I A) *ᵥ v) i) = 0 ↔ _
    rw [ker]
    constructor
    · rintro ⟨b,hb⟩
      let w := fun j => if j = i then b else ((L : Matrix I I A) *ᵥ v) j
      have e : diag i d *ᵥ w = (L : Matrix I I A) *ᵥ v := by
        funext j
        rw [diag,mulVec_diagonal]
        by_cases h : j = i
        · subst j
          simp [w,hb]
        · simp [h,w]
      refine ⟨(R : Matrix I I A) *ᵥ w,?_⟩
      have hv := congrArg (fun u => (↑L⁻¹ : Matrix I I A) *ᵥ u) ((same w).trans e)
      simpa only [mulVec_mulVec,← mul_assoc,Units.inv_mul,one_mul,one_mulVec] using hv
    · rintro ⟨w,rfl⟩
      have h := same ((↑R⁻¹ : Matrix I I A) *ᵥ w)
      have hw : (R : Matrix I I A) *ᵥ ((↑R⁻¹ : Matrix I I A) *ᵥ w) = w := by
        rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
      rw [hw] at h
      rw [h,diag,mulVec_diagonal,ite_eq_left rfl]
      exact dvd_mul_right _ _
  · intro a v
    change φ (((L : Matrix I I A) *ᵥ (a • v)) i) = φ a * φ (((L : Matrix I I A) *ᵥ v) i)
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,map_mul]

end

section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The scalar action of A[[X]] on this presentation is the canonical one. -/
def BlockCokernel (M : Matrix I I (Polynomial (PowerSeries A)))
    (q l : ℕ) (U : PowerSeries A) : Prop :=
  ∃ φ : Block A q l →+* TwoRelations q l U,
    (∀ z, φ (intoY A q l (blockMap (cycleRel A q) z)) = twoProj q l U z) ∧
    Presents ((blockEval A q l).mapMatrix M) φ

theorem eliminate_time [Nontrivial A] {q l : ℕ} (hl : l ≠ 0)
    (basis : Bijective (shortMap l (cycleRel (CyclicBlock A q) l)))
    (M : Matrix I I (Polynomial (PowerSeries A))) (Q : Polynomial (PowerSeries A))
    (U : PowerSeries A) (eq : M.det = (Polynomial.X - Polynomial.C U)*Q)
    (unit : IsUnit (Q.eval 1)) (i : I) (L R : (Matrix I I (Block A q l))ˣ)
    (elim : (L : Matrix I I (Block A q l)) * (blockEval A q l).mapMatrix M * R =
      diag i (blockEval A q l M.det)) : BlockCokernel M q l U := by
  let e := scalar_quotient hl basis M.det Q U eq unit
  let d := blockEval A q l M.det
  let g := modProj (A := Block A q l) d
  let φ := e.symm.toRingHom.comp g
  have onto : Surjective φ := e.symm.surjective.comp (modProj_onto (A := Block A q l) d)
  have ker (a : Block A q l) : φ a = 0 ↔ d ∣ a := by
    change e.symm (g a) = 0 ↔ _
    rw [← map_zero e.symm,e.symm.injective.eq_iff]
    exact modProj_ker (A := Block A q l) d a
  refine ⟨φ,?_,diagonal_cokernel _ _ onto d ker i L R elim⟩
  intro z
  apply e.injective
  change e (e.symm _) = _
  rw [e.apply_symm_apply]
  exact (scalar_quotient_mk hl basis M.det Q U eq unit z).symm

theorem matrix_unit_map (φ : B →+* A) (M : Matrix I I B) (h : IsUnit (φ M.det)) :
    IsUnit (φ.mapMatrix M) := by
  rw [RingHom.map_det] at h
  exact matrix_unit _ h

open CyclotomicDepth
variable (T : Tower p) (hp : p.Prime)
    (M : Matrix I I (Polynomial (PowerSeries T.Limit)))

include hp in
theorem outside (nonzero : T.red (constantCoeff (M.det.eval 1)) ≠ 0) (s r : ℕ) :
    IsUnit ((blockEval T.Limit (p^s) (p^r)).mapMatrix M) := by
  let φ := blockEval T.Limit (p^s) (p^r)
  have h : IsUnit (φ M.det) :=
    (blockEval_unit _ _ _).mpr ((T.limit_unit_iff hp _).mpr nonzero)
  exact matrix_unit_map (A := Block T.Limit (p^s) (p^r))
    (B := Polynomial (PowerSeries T.Limit)) φ M h

include hp in
theorem branch (zero : T.red (constantCoeff (M.det.eval 1)) = 0)
    (simple : T.red (constantCoeff (M.det.derivative.eval 1)) ≠ 0) :
    ∃ U, T.red (constantCoeff U) = 1 ∧ M.det.IsRoot U ∧
      (∃ Q, M.det = (Polynomial.X - Polynomial.C U)*Q ∧ IsUnit (Q.eval 1)) ∧
      ∀ V, T.red (constantCoeff V) = 1 → M.det.IsRoot V → V = U := by
  have comp := finite_comp T M
  have close (a : ℕ) : (p:T.R (a+1)) ∣
      constantCoeff ((finiteMatrix T M (a+1)).det.eval 1) := by
    have e := Polynomial.eval_map_apply (p := M.det) (PowerSeries.map (T.proj (a+1))) 1
    rw [map_one] at e
    rw [finite_det,e,← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
    simpa using map_dvd (T.proj (a+1)) ((T.red_kernel hp _).mp zero)
  have good (a : ℕ) : IsUnit (constantCoeff ((finiteMatrix T M (a+1)).det.derivative.eval 1)) := by
    have e := Polynomial.eval_map_apply (p := M.det.derivative) (PowerSeries.map (T.proj (a+1))) 1
    rw [map_one] at e
    rw [finite_det,Polynomial.derivative_map,e,← coeff_zero_eq_constantCoeff_apply,
      coeff_map,coeff_zero_eq_constantCoeff_apply]
    exact ((T.limit_unit_iff hp _).mpr simple).map _
  obtain ⟨v,cv,near,roots⟩ := implicit_family (T.co.drop hp.pos) hp T.hf T.unit
    (fun a => (finiteMatrix T M a).det) comp close good
  let U := assemble T v cv
  have red : T.red (constantCoeff U) = 1 := by
    have h := near 1
    rw [T.residue_p_zero hp,zero_dvd_iff,sub_eq_zero] at h
    rw [← coeff_zero_eq_constantCoeff_apply,Tower.red,← coeff_map]
    exact (congrArg (coeff 0) (assemble_proj T v cv 1)).trans
      ((coeff_zero_eq_constantCoeff_apply _).trans h)
  have root := assembled_root T M v cv roots
  obtain ⟨Q,hQ,u⟩ := DiagonalStep.unit_factor T hp M.det U root red simple
  refine ⟨U,red,root,⟨Q,hQ,u⟩,?_⟩
  intro V hv rv
  let π := T.red.comp constantCoeff
  have qv : IsUnit (Q.eval V) := by
    rw [isUnit_iff_constantCoeff,T.limit_unit_iff hp]
    have below : π (Q.eval 1) ≠ 0 := (T.limit_unit_iff hp _).mp (isUnit_iff_constantCoeff.mp u)
    change π (Q.eval V) ≠ 0
    have one : π V = 1 := hv
    rw [← Polynomial.eval_map_apply,one]
    rwa [← Polynomial.eval_map_apply,map_one] at below
  change M.det.eval V = 0 at rv
  rw [hQ,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at rv
  exact sub_eq_zero.mp (qv.mul_right_cancel (rv.trans (zero_mul _).symm))

include hp in
theorem matrix_block (zero : T.red (constantCoeff (M.det.eval 1)) = 0)
    (simple : T.red (constantCoeff (M.det.derivative.eval 1)) ≠ 0) :
    ∃ U, T.red (constantCoeff U) = 1 ∧ M.det.IsRoot U ∧
      ∀ s r : ℕ, let φ := blockEval T.Limit (p^s) (p^r)
      (∃ i j : I, IsUnit ((φ.mapMatrix M).adjugate i j) ∧
        ∃ L R : (Matrix I I (Block T.Limit (p^s) (p^r)))ˣ,
          (L : Matrix I I (Block T.Limit (p^s) (p^r))) * φ.mapMatrix M * R = diag i (φ M.det)) ∧
        BlockCokernel M (p^s) (p^r) U := by
  let _ := T.domain hp
  obtain ⟨U,red,root,⟨Q,hQ,u⟩,_⟩ := branch T hp M zero simple
  refine ⟨U,red,root,?_⟩
  intro s r φ
  have _ := block_local T hp (p^s) (p^r)
  have good : IsUnit (φ M.det.derivative) :=
    (blockEval_unit _ _ _).mpr ((T.limit_unit_iff hp _).mpr simple)
  obtain ⟨i,j,adj,L,R,e⟩ := simple_elimination (A := Block T.Limit (p^s) (p^r))
    (B := PowerSeries T.Limit) φ M good
  refine ⟨⟨i,j,adj,L,R,e⟩,?_⟩
  exact eliminate_time (A := T.Limit) (q := p^s) (l := p^r) (pow_ne_zero r hp.ne_zero) (((levels T hp).cycle hp s).basis hp r)
    M Q U hQ u i L R e
end

/-- Compatible separated root families give actual roots in the integral ring. -/
theorem integral_roots (T : Tower p) (hp : p.Prime) {b : ℕ} (hb : Nat.Coprime b p)
    (z : Roots (T.R 1) b) :
    ∃ w : Roots T.Limit b, ∀ i, T.red (w.val i) = z.val i := by
  obtain ⟨v,hv,co⟩ := lift_roots (T.co.drop hp.pos) hp T.hf T.unit hb z
  let w (i : Fin b) : T.Limit := ⟨fun a => (v a).val i,fun a => co a i⟩
  have red (i : Fin b) : T.red (w i) = z.val i := by
    change (v 1).val i = _
    rw [hv]
  refine ⟨⟨w,?_,?_⟩,red⟩
  · intro i
    apply T.limit_ext
    intro a
    rw [map_pow,map_one]
    exact (v a).pow_eq_one i
  · intro i j h
    let _ := T.field.nontrivial
    rw [T.limit_unit_iff hp,map_sub,red,red]
    exact (z.separated i j h).ne_zero

end
end Ducci.LocalAlgebra
