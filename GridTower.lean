module

public import Splitting

@[expose] public section

namespace Ducci.Grid

noncomputable section
open Polynomial Function

/-! A finite free monic extension, including its coordinates over the zero ring.
These descriptions commute with arbitrary changes of coefficients. -/
namespace MonicExtension
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

def low (x : Fin n → R) : R[X] := ∑ i, Polynomial.C (x i) * X ^ i.val

theorem low_add (x y : Fin n → R) : low (x+y) = low x + low y := by
  simp [low,add_mul,Finset.sum_add_distrib]

theorem low_coeff (x : Fin n → R) (i : Fin n) : (low x).coeff i.val = x i := by
  rw [low,finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ h
    rw [coeff_C_mul_X_pow,ite_eq_right (fun e => h (Fin.ext e.symm))]
  · simp

theorem low_degree (x : Fin n → R) : (low x).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [low,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow,ite_eq_right (ne_of_gt (lt_of_lt_of_le i.isLt hm))]

theorem low_recover (P : R[X]) (h : P.degree < n) :
    low (fun i : Fin n => P.coeff i.val) = P := by
  ext m
  by_cases hm : m < n
  · exact low_coeff _ ⟨m,hm⟩
  · rw [(degree_lt_iff_coeff_zero _ n).mp (low_degree _) m (le_of_not_gt hm),
      (degree_lt_iff_coeff_zero _ n).mp h m (le_of_not_gt hm)]

def relation (c : Fin n → R) := X^n + low c

theorem relation_monic (c : Fin n → R) : (relation c).Monic :=
  monic_X_pow_add (low_degree c)

theorem relation_degree [Nontrivial R] (c : Fin n → R) : (relation c).degree = n := by
  rw [relation,degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact low_degree c),
    degree_X_pow]

theorem monic_to_relation [Nontrivial R] (P : R[X]) (h : P.Monic) :
    relation (fun i : Fin P.natDegree => P.coeff i.val) = P := by
  have H : (P-X^P.natDegree).degree < ↑P.natDegree := by
    rw [degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_sub,coeff_X_pow]
    rcases hi.eq_or_lt with rfl | hi
    · rw [h.coeff_natDegree,ite_eq_left rfl,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt hi,ite_eq_right (ne_of_gt hi),sub_zero]
  have e : (fun i : Fin P.natDegree => P.coeff i.val) =
      (fun i : Fin P.natDegree => (P-X^P.natDegree).coeff i.val) := by
    funext i
    rw [coeff_sub,coeff_X_pow,ite_eq_right (ne_of_lt i.isLt),sub_zero]
  rw [relation,e,low_recover _ H,add_sub_cancel]

abbrev Extension (c : Fin n → R) := R[X] ⧸ Ideal.span {relation c}

def mk (c : Fin n → R) : R[X] →+* Extension c := Ideal.Quotient.mk _

def encode (c : Fin n → R) : (Fin n → R) →+ Extension c :=
  AddMonoidHom.mk' (fun x => mk c (low x)) (fun x y => by rw [low_add,map_add])

theorem encode_bijective (c : Fin n → R) : Bijective (encode c) := by
  rcases subsingleton_or_nontrivial R with h | h
  · constructor
    · exact fun _ _ _ => Subsingleton.elim _ _
    · intro y
      obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨0,?_⟩
      exact congrArg (mk c) (Subsingleton.elim (low 0) P)
  constructor
  · intro x y he
    have hh : relation c ∣ low (x-y) := by
      rw [← Ideal.Quotient.eq_zero_iff_dvd]
      change encode c (x-y) = 0
      rw [map_sub,he,sub_self]
    have H := (modByMonic_eq_zero_iff_dvd (relation_monic c)).mpr hh
    rw [(modByMonic_eq_self_iff (relation_monic c)).mpr
      (by rw [relation_degree]; exact low_degree _)] at H
    apply sub_eq_zero.mp
    funext i
    exact (low_coeff (x-y) i).symm.trans (by rw [H,coeff_zero]; rfl)
  · intro y
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective y
    let Q := P %ₘ relation c
    have hQ : Q.degree < n := by
      rw [← relation_degree c]
      exact degree_modByMonic_lt P (relation_monic c)
    refine ⟨fun i => Q.coeff i.val,?_⟩
    change mk c (low (fun i : Fin n => Q.coeff i.val)) = mk c P
    rw [low_recover _ hQ,show Q = _ from modByMonic_eq_sub_mul_div P (relation c),
      map_sub,map_mul,show mk c (relation c) = 0 from
        (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl,zero_mul,sub_zero]

def basis (c : Fin n → R) : Extension c ≃+ (Fin n → R) :=
  (AddEquiv.ofBijective (encode c) (encode_bijective c)).symm

theorem map_low (φ : R →+* S) (x : Fin n → R) :
    (low x).map φ = low (fun i => φ (x i)) := by
  rw [low,Polynomial.map_sum]
  simp [low]

theorem map_relation (φ : R →+* S) (c : Fin n → R) :
    (relation c).map φ = relation (fun i => φ (c i)) := by
  simp [relation,map_low]

def reduce (φ : R →+* S) {c : Fin n → R} {d : Fin n → S} (h : ∀ i, φ (c i) = d i) :
    Extension c →+* Extension d :=
  Ideal.Quotient.lift _ ((mk d).comp (Polynomial.mapRingHom φ)) (by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    change mk d ((relation c * y).map φ) = 0
    rw [Polynomial.map_mul,map_relation,funext h,map_mul,
      show mk d (relation d) = 0 from (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl,zero_mul])

theorem basis_reduce (φ : R →+* S) {c : Fin n → R} {d : Fin n → S} (h : ∀ i, φ (c i) = d i)
    (x : Extension c) (i : Fin n) :
    basis d (reduce φ h x) i = φ (basis c x i) := by
  obtain ⟨v,rfl⟩ := encode_bijective c |>.2 x
  have eval (y : Fin n → S) : basis d (encode d y) = y :=
    (basis d).apply_symm_apply _
  have ex : basis c (encode c v) = v := (basis c).apply_symm_apply _
  have red : reduce φ h (encode c v) = encode d (fun i => φ (v i)) := by
    change mk d ((low v).map φ) = mk d (low _)
    rw [map_low]
  rw [ex,red,eval]

def flatten {f : ℕ} (e : R ≃+ (Fin f → S)) :
    (Fin n → R) ≃+ (Fin (n*f) → S) where
  toFun x i := e (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  invFun y j := e.symm (fun k => y (finProdFinEquiv (j,k)))
  left_inv x := by funext j; simp
  right_inv y := by
    funext i
    simp only [AddEquiv.apply_symm_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  map_add' x y := by funext i; simp

def inclusion (c : Fin n → R) : R →+* Extension c := (mk c).comp Polynomial.C

theorem root (c : Fin n → R) :
    ((relation c).map (inclusion c)).IsRoot (mk c X) := by
  have eval : (Polynomial.evalRingHom (mk c X)).comp
      (Polynomial.mapRingHom (inclusion c)) = mk c := by
    apply Polynomial.ringHom_ext
    · intro x
      change Polynomial.eval (mk c X) ((Polynomial.C x).map (inclusion c)) = _
      rw [Polynomial.map_C,eval_C]
      rfl
    · change Polynomial.eval (mk c X) (X.map (inclusion c)) = _
      rw [Polynomial.map_X,eval_X]
  exact (DFunLike.congr_fun eval (relation c)).trans
    ((Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl)

theorem residue_field {K : Type} [Field K] (c : Fin n → K) (irr : Irreducible (relation c)) :
    IsField (Extension c) := by
  have _ : (Ideal.span {relation c}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irr
  let _ : Field (Extension c) := Ideal.Quotient.field _
  exact Field.toIsField _

end MonicExtension

/-- Compatible finite free algebras with residue field at precision one. -/
structure Tower (p : ℕ) where
  f : ℕ
  hf : 0 < f
  R : ℕ → Type
  [ring : ∀ a, CommRing (R a)]
  π : ∀ a, R (a+1) →+* R a
  e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))
  co : DigitCoordinates p f π e
  field : IsField (R 1)

attribute [instance] Tower.ring

namespace Tower
open MonicExtension
variable {p : ℕ}

def prime (hp : p.Prime) : Tower p where
  f := 1
  hf := by decide
  R a := ZMod (p^a)
  π := primeDrop p
  e a := {
    toFun x := fun _ => x
    invFun x := x 0
    left_inv _ := rfl
    right_inv x := by funext i; exact congrArg x (Subsingleton.elim _ _)
    map_add' _ _ := rfl }
  co _ _ _ := rfl
  field := by
    have _ : Nontrivial (ZMod (p^1)) :=
      ZMod.nontrivial_iff.mpr (by rw [pow_one]; exact hp.ne_one)
    exact ⟨exists_pair_ne _,mul_comm,fun {x} h => (prime_one_field hp x h).exists_right_inv⟩

variable (T : Tower p)

theorem unit (x : T.R 1) (hx : x ≠ 0) : IsUnit x := by
  let _ := T.field.toField
  exact isUnit_iff_ne_zero.mpr hx

theorem lift_coefficients (hp : p.Prime) {n : ℕ} (v : Fin n → T.R 1) :
    ∃ c : ∀ a, Fin n → T.R a, c 1 = v ∧ ∀ a i, T.π a (c (a+1) i) = c a i := by
  choose up hup using fun (a : ℕ) (x : T.R a) => (T.co.drop hp.pos a).1 x
  let seq : ∀ a, Fin n → T.R (a+1) :=
    Nat.rec v (fun a prev i => up (a+1) (prev i))
  let c : ∀ a, Fin n → T.R a := fun a => match a with
    | 0 => fun i => T.π 0 (v i)
    | a+1 => seq a
  refine ⟨c,rfl,?_⟩
  intro a i
  cases a with
  | zero => rfl
  | succ a => exact hup (a+1) _

def extend {n : ℕ} (hn : 0 < n) (c : ∀ a, Fin n → T.R a)
    (hc : ∀ a i, T.π a (c (a+1) i) = c a i)
    (irr : Irreducible (relation (c 1))) : Tower p where
  f := n*T.f
  hf := Nat.mul_pos hn T.hf
  R a := Extension (c a)
  π a := reduce (T.π a) (hc a)
  e a := (basis (c a)).trans (flatten (T.e a))
  co := by
    intro a x j
    let i := (finProdFinEquiv.symm j : Fin n × Fin T.f)
    change T.e a (basis (c a) (reduce (T.π a) (hc a) x) i.1) i.2 =
      primeDrop p a (T.e (a+1) (basis (c (a+1)) x i.1) i.2)
    rw [basis_reduce,T.co a]
  field := by
    let _ := T.field.toField
    exact residue_field _ irr

theorem one_root (hp : p.Prime) (P : (T.R 1)[X]) (nonunit : ¬IsUnit P) :
    ∃ (S : Tower p) (φ : T.R 1 →+* S.R 1) (x : S.R 1), (P.map φ).IsRoot x := by
  let _ := T.field.toField
  obtain ⟨F,hF,irr,dvd⟩ := exists_monic_irreducible_factor P nonunit
  obtain ⟨c,hc,comp⟩ := T.lift_coefficients hp (fun i : Fin F.natDegree => F.coeff i.val)
  have eq : relation (c 1) = F := by rw [hc,monic_to_relation F hF]
  have irr' : Irreducible (relation (c 1)) := eq.symm ▸ irr
  let S := T.extend (hF.natDegree_pos.mpr irr.ne_one) c comp irr'
  refine ⟨S,inclusion (c 1),MonicExtension.mk (c 1) X,?_⟩
  exact (root (c 1)).dvd (Polynomial.map_dvd _ (eq.symm ▸ dvd))

def factors {K : Type} [CommRing K] (L : List K) : K[X] :=
  (L.map (fun x => X - Polynomial.C x)).prod

theorem factors_cons {K : Type} [CommRing K] (x : K) (L : List K) :
    factors (x::L) = (X-Polynomial.C x) * factors L := by
  simp [factors]

theorem split_monic (hp : p.Prime) (n : ℕ) (P : (T.R 1)[X]) (hP : P.Monic)
    (hn : P.natDegree = n) :
    ∃ (S : Tower p) (φ : T.R 1 →+* S.R 1) (L : List (S.R 1)),
      P.map φ = factors L ∧ L.length = n := by
  induction n generalizing T with
  | zero =>
    refine ⟨T,RingHom.id _,[],?_,rfl⟩
    rw [Polynomial.map_id,hP.natDegree_eq_zero.mp hn]
    rfl
  | succ n ih =>
    have nonunit : ¬IsUnit P := by
      rw [hP.isUnit_iff,← hP.natDegree_eq_zero,hn]
      exact Nat.succ_ne_zero _
    obtain ⟨S,φ,x,hx⟩ := T.one_root hp P nonunit
    have _ := S.field.nontrivial
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hx
    have monicQ := (monic_X_sub_C x).of_mul_monic_left (hQ ▸ hP.map φ)
    have degQ : Q.natDegree = n := by
      have eq := hP.natDegree_map φ
      rw [hn,hQ,(monic_X_sub_C x).natDegree_mul monicQ,natDegree_X_sub_C] at eq
      omega
    obtain ⟨U,ψ,L,eq,len⟩ := ih S Q monicQ degQ
    refine ⟨U,ψ.comp φ,ψ x :: L,?_,by simp [len]⟩
    rw [← Polynomial.map_map,hQ,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,eq,factors_cons]

section Simple
variable {K : Type} [CommRing K]

theorem factors_root {x : K} {L : List K} (hx : x ∈ L) : (factors L).IsRoot x := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rw [factors_cons,IsRoot,eval_mul]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · rw [show Polynomial.eval x (factors L) = 0 from ih hx,mul_zero]

theorem factors_nodup (L : List K)
    (simple : ∀ x : K, (factors L).IsRoot x → (factors L).derivative.eval x ≠ 0) :
    L.Nodup := by
  induction L with
  | nil => simp
  | cons y L ih =>
    simp only [factors_cons,IsRoot,derivative_mul,eval_mul,eval_add] at simple
    rw [List.nodup_cons]
    constructor
    · intro hy
      have e : Polynomial.eval y (factors L) = 0 := factors_root hy
      exact simple y (by simp) (by simp [e])
    · apply ih
      intro x hx zero
      have e : Polynomial.eval x (factors L) = 0 := hx
      exact simple x (by rw [e,mul_zero]) (by rw [e,zero,mul_zero,mul_zero,add_zero])

end Simple

theorem split_order (hp : p.Prime) {b : ℕ} [NeZero b] (hb : Nat.Coprime b p) :
    ∃ (S : Tower p) (_ : T.R 1 →+* S.R 1), Nonempty (Roots (S.R 1) b) := by
  have _ := T.field.nontrivial
  obtain ⟨S,φ,L,eq,len⟩ := T.split_monic hp b (X^b - Polynomial.C 1)
    (monic_X_pow_sub_C _ (NeZero.ne b)) (natDegree_X_pow_sub_C _)
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_one,
    map_one] at eq
  have hpow (x : S.R 1) (hx : (factors L).IsRoot x) : x^b = 1 := by
    rw [← eq,IsRoot,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero] at hx
    exact hx
  have _ := S.field.nontrivial
  have ub : IsUnit (b:S.R 1) := by
    have unit := (ZMod.isUnit_iff_coprime b (p^1)).mpr (hb.pow_right _)
    simpa only [map_natCast] using unit.map (scalarIn (S.co.drop hp.pos 1).nil)
  have nd : L.Nodup := by
    apply factors_nodup
    intro x hx
    have ux := isUnit_of_mul_isUnit_left (x := x) (y := x^(b-1)) (by
      rw [← pow_succ',Nat.sub_add_cancel (NeZero.pos b),hpow x hx]
      exact isUnit_one)
    rw [← eq,derivative_sub,derivative_X_pow,derivative_one,sub_zero,eval_mul,
      eval_C,eval_pow,eval_X]
    exact (ub.mul (ux.pow _)).ne_zero
  refine ⟨S,φ,⟨⟨fun i => L.get (Fin.cast len.symm i),?_,?_⟩⟩⟩
  · intro i
    exact hpow _ (factors_root (L.get_mem _))
  · intro i j h
    apply S.unit
    rw [sub_ne_zero]
    exact fun e => h (Fin.cast_injective len.symm (nd.get_inj_iff.mp e))

/-- Both orders split over a common finite free tower of characteristic p^a.
Neither a splitting field nor irreducible polynomials are required as inputs. -/
theorem exists_grid (hp : p.Prime) {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, Nonempty (Roots (S.R 1) b) ∧ Nonempty (Roots (S.R 1) t) := by
  obtain ⟨S,_,⟨z⟩⟩ := (prime hp).split_order hp hb
  obtain ⟨U,φ,w⟩ := S.split_order hp ht
  exact ⟨U,⟨z.map φ⟩,w⟩

/-- A degree-size family of distinct roots contains every root in the field. -/
theorem exhaust {K α : Type} [Field K] [Fintype α] (P : K[X]) (h : P ≠ 0)
    (size : P.natDegree = Fintype.card α) (x : α → K) (inj : Injective x)
    (roots : ∀ a, P.IsRoot (x a)) (y : K) (hy : P.IsRoot y) :
    ∃ a, x a = y := by
  classical
  have eq : Finset.univ.image x = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((mem_roots h).mpr (roots _))
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,← size]
      exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have mem : y ∈ Finset.univ.image x := by
    rw [eq,Multiset.mem_toFinset,mem_roots h]
    exact hy
  simpa only [Finset.mem_image,Finset.mem_univ,true_and] using mem

theorem complete {b : ℕ} [NeZero b] (z : Roots (T.R 1) b) (x : T.R 1) :
    x^b = 1 ↔ ∃ i, z.val i = x := by
  let _ := T.field.toField
  constructor
  · intro h
    refine exhaust (X^b-Polynomial.C 1) (monic_X_pow_sub_C _ (NeZero.ne b)).ne_zero
      (by rw [natDegree_X_pow_sub_C,Fintype.card_fin]) z.val ?_ ?_ x ?_
    · intro i j he
      by_contra hn
      exact (z.separated i j hn).ne_zero (sub_eq_zero.mpr he)
    · intro i
      simp [Polynomial.IsRoot,z.pow_eq_one]
    · simp [Polynomial.IsRoot,h]
  · rintro ⟨i,rfl⟩
    exact z.pow_eq_one i

theorem residue_p_zero (hp : p.Prime) : (p:T.R 1) = 0 := by
  simpa only [pow_one] using (T.co.drop hp.pos 1).nil

def residueScalar (hp : p.Prime) : ZMod p →+* T.R 1 :=
  ZMod.castHom (ringChar.dvd (T.residue_p_zero hp)) _

theorem scalar_unit (hp : p.Prime) (x : ZMod p) (hx : x ≠ 0) : IsUnit x := by
  have h := prime_one_field hp
  rw [pow_one] at h
  exact h x hx

theorem scalar_injective (hp : p.Prime) : Injective (T.residueScalar hp) := by
  have _ := T.field.nontrivial
  intro x y e
  by_contra h
  exact ((scalar_unit hp (x-y) (sub_ne_zero.mpr h)).map (T.residueScalar hp)).ne_zero
    (by rw [map_sub,e,sub_self])

theorem scalar_pow (hp : p.Prime) (x : ZMod p) :
    T.residueScalar hp x = T.residueScalar hp x ^ p := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x,map_natCast]
  generalize x.val = n
  induction n with
  | zero => simp [zero_pow hp.ne_zero]
  | succ n ih =>
    have h := bin_expansion hp (n:T.R 1)
    rw [T.residue_p_zero hp,zero_mul,zero_mul,add_zero,sub_eq_iff_eq_add,← ih] at h
    rw [Nat.cast_succ,add_comm (n:T.R 1) 1,h,add_comm]

theorem frobenius_fixed (hp : p.Prime) (x : T.R 1) :
    x = x^p ↔ ∃ a : ZMod p, T.residueScalar hp a = x := by
  let _ := T.field.toField
  have _ : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro h
    have ne : (X^p-X : (T.R 1)[X]) ≠ 0 := by
      intro he
      have d := natDegree_X_pow_sub_X (R := T.R 1) hp.one_lt
      rw [he,natDegree_zero] at d
      exact hp.ne_zero d.symm
    refine exhaust (X^p-X) ne (by rw [natDegree_X_pow_sub_X hp.one_lt,ZMod.card])
      _ (T.scalar_injective hp) ?_ x ?_
    · intro a
      rw [IsRoot,eval_sub,eval_pow,eval_X,sub_eq_zero]
      exact (T.scalar_pow hp a).symm
    · rw [IsRoot,eval_sub,eval_pow,eval_X,sub_eq_zero]
      exact h.symm
  · rintro ⟨a,rfl⟩
    exact T.scalar_pow hp a

/-- Independence over the prime field stated directly with two scalar coefficients. -/
def independent (hp : p.Prime) (u v : T.R 1) : Prop :=
  ∀ a b : ZMod p,
    T.residueScalar hp a * u + T.residueScalar hp b * v = 0 → a = 0 ∧ b = 0

theorem slope_iff (hp : p.Prime) (u v : T.R 1) :
    T.independent hp u v ↔ v ≠ 0 ∧ ∀ c : T.R 1, c = c^p → u + c*v ≠ 0 := by
  have _ := T.field.nontrivial
  constructor
  · intro h
    constructor
    · intro hv
      have bad := (h 0 1 (by simp [hv])).2
      have one : (1:T.R 1) = 0 := by simpa using congrArg (T.residueScalar hp) bad
      exact one_ne_zero one
    · intro c hc he
      obtain ⟨b,rfl⟩ := (T.frobenius_fixed hp c).mp hc
      have bad := (h 1 b (by rwa [map_one,one_mul])).1
      have one : (1:T.R 1) = 0 := by simpa using congrArg (T.residueScalar hp) bad
      exact one_ne_zero one
  · rintro ⟨hv,h⟩ a b he
    by_cases ha : a = 0
    · subst a
      rw [map_zero,zero_mul,zero_add] at he
      exact ⟨rfl,T.scalar_injective hp (by
        rw [map_zero]
        exact (T.unit v hv).mul_right_cancel (he.trans (zero_mul v).symm))⟩
    obtain ⟨d,hd⟩ := (scalar_unit hp a ha).exists_left_inv
    exfalso
    apply h _ (T.scalar_pow hp (d*b))
    have hm := congrArg (T.residueScalar hp d * ·) he
    rwa [mul_add,← mul_assoc,← map_mul,hd,map_one,one_mul,← mul_assoc,← map_mul,mul_zero] at hm

def logarithmicTest (hp : p.Prime) (b t : ℕ) (G : Symbol2 (T.R 1)) : Prop :=
  ∀ x y : T.R 1, x^b = 1 → y^t = 1 → value G x y = 0 →
    T.independent hp (x * (G.eval (Polynomial.C y)).derivative.eval x)
      (y * value G.derivative x y)

/-- The finite-precision form of the two-shift theorem.  The extension, its
degree, its digit coordinates, and both full root systems are outputs.
The zero test and logarithmic partials refer to the original determinant. -/
theorem grid_table (hp : p.Prime) {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a)))),
        (∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det) →
        S.logarithmicTest hp b t (detAt S.co hp A 1) →
        ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t),
          Z 1 = z ∧ W 1 = w ∧
          (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
          (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
          ∀ s r, ∃ depth : Charts b t → Option ℕ,
            (∀ u ∈ zeroGrid (detAt S.co hp A 1) z w, ∀ a : ℕ,
              signedValueZero p s r (detAt S.co hp A (a+1))
                ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (depth u).getD (a+1)) ∧
            KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
              (fun a => globalCount (b*p^s) (t*p^r) (A a))
              (entries p s r (Fintype.card I) (zeroGrid (detAt S.co hp A 1) z w) depth) := by
  obtain ⟨S,⟨z⟩,⟨w⟩⟩ := exists_grid hp hb ht
  refine ⟨S,z,w,S.complete z,S.complete w,?_⟩
  intro I _ _ _ A comp reg
  apply global_kernel_profile S.co hp A S.hf S.unit hb ht z w comp
  intro i j h
  exact (S.slope_iff hp _ _).mp
    (reg _ _ (z.pow_eq_one i) (w.pow_eq_one j) h)

end Tower

/-! The p-adic integers in their inverse-limit presentation. A single
polynomial matrix with these coefficients gives all compatible reductions. -/
def integralSubring (p : ℕ) : Subring (∀ a, ZMod (p^a)) where
  carrier := {x | ∀ a, primeDrop p a (x (a+1)) = x a}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' {x y} hx hy a := by
    change primeDrop p a (x (a+1) + y (a+1)) = x a + y a
    rw [map_add,hx a,hy a]
  neg_mem' {x} hx a := by
    change primeDrop p a (-x (a+1)) = -x a
    rw [map_neg,hx a]
  mul_mem' {x y} hx hy a := by
    change primeDrop p a (x (a+1) * y (a+1)) = x a * y a
    rw [map_mul,hx a,hy a]

abbrev Integral (p : ℕ) := ↥(integralSubring p)

def projection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

theorem projection_comp (p a : ℕ) :
    (primeDrop p a).comp (projection p (a+1)) = projection p a :=
  RingHom.ext fun x => x.2 a

section Matrices
variable {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def levels (A : Matrix I I (Symbol2 (Integral p))) (a : ℕ) :=
  (mapSymbol (projection p a)).mapMatrix A

theorem levels_comp (A : Matrix I I (Symbol2 (Integral p))) (a : ℕ) :
    (mapSymbol (primeDrop p a)).mapMatrix (levels A (a+1)) = levels A a := by
  ext i j : 1
  change mapSymbol (primeDrop p a) (mapSymbol (projection p (a+1)) (A i j)) =
    mapSymbol (projection p a) (A i j)
  rw [mapSymbol_comp,projection_comp]

theorem levels_det (A : Matrix I I (Symbol2 (Integral p))) (a : ℕ) :
    mapSymbol (primeDrop p a) (levels A (a+1)).det = (levels A a).det := by
  rw [RingHom.map_det,levels_comp]

def spatialLevels (P : Matrix I I (Polynomial (Integral p))) (a : ℕ) :=
  (Polynomial.mapRingHom (projection p a)).mapMatrix P

theorem spatialLevels_comp (P : Matrix I I (Polynomial (Integral p))) (a : ℕ) :
    (Polynomial.mapRingHom (primeDrop p a)).mapMatrix (spatialLevels P (a+1)) =
    spatialLevels P a := by
  ext i j : 1
  change ((P i j).map (projection p (a+1))).map (primeDrop p a) =
    (P i j).map (projection p a)
  rw [Polynomial.map_map,projection_comp]

end Matrices

theorem integral_grid {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        S.logarithmicTest hp b t (detAt S.co hp (levels A) 1) →
        ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t),
          Z 1 = z ∧ W 1 = w ∧
          (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
          (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
          ∀ s r, ∃ depth : Charts b t → Option ℕ,
            let G := detAt S.co hp (levels A)
            let zeros := zeroGrid (G 1) z w
            let xs := entries p s r (Fintype.card I) zeros depth
            (∀ u ∈ zeros, ∀ a : ℕ,
              signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
                ↔ a+1 ≤ (depth u).getD (a+1)) ∧
            KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
              (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs := by
  obtain ⟨S,z,w,cz,cw,grid⟩ := Tower.grid_table hp hb ht
  refine ⟨S,z,w,cz,cw,?_⟩
  intro I _ _ _ A
  exact grid (levels A) (levels_det A)

/-! Constancy along Frobenius orbits at every precision. The argument uses
only polynomial evaluations on a finite set permuted by the p-th power map. -/
namespace Orbit
variable {R : Type} [CommRing R] {p : ℕ}

theorem binomial_correction (hp : p.Prime) (x y : R) :
    ∃ z, (x+y)^p = x^p + y^p + (p:R)*z := by
  have h : p-1+1 = p := Nat.sub_add_cancel hp.pos
  let f := fun i => x^i * y^(p-i) * (p.choose i : R)
  have d : (p:R) ∣ ∑ i ∈ Finset.range (p-1), f (i+1) := by
    apply Finset.dvd_sum
    intro i hi
    apply dvd_mul_of_dvd_right
    apply Nat.cast_dvd_cast
    exact hp.dvd_choose_self (Nat.succ_ne_zero i) (by
      have := Finset.mem_range.mp hi
      omega)
  obtain ⟨z,hz⟩ := d
  have step := Finset.sum_range_succ' f (p-1)
  rw [h,hz] at step
  refine ⟨z,?_⟩
  rw [add_pow,Finset.sum_range_succ]
  change (∑ i ∈ Finset.range p, f i) + f p = _
  rw [step]
  simp only [f,pow_zero,Nat.sub_zero,Nat.sub_self,Nat.choose_zero_right,
    Nat.choose_self,Nat.cast_one,mul_one,one_mul]
  ring

variable {α : Type} (σ : α → α) (G : Set (α → R))

/-- Every element of the algebra generated by equivariant coordinates has a
divided Frobenius difference inside the same algebra. -/
theorem correction (hp : p.Prime) (hg : ∀ v ∈ G, ∀ i, v (σ i) = v i ^ p)
    (v : α → R) (hv : v ∈ Subring.closure G) :
    ∃ w ∈ Subring.closure G, ∀ i, v (σ i) = v i ^ p + (p:R)*w i := by
  let B := Subring.closure G
  induction hv using Subring.closure_induction with
  | mem v h => exact ⟨0,B.zero_mem,by simp [hg v h]⟩
  | zero => exact ⟨0,B.zero_mem,by simp [zero_pow hp.ne_zero]⟩
  | one => exact ⟨0,B.zero_mem,by simp⟩
  | add x y hx hy ix iy =>
    obtain ⟨u,hu,eu⟩ := ix
    obtain ⟨v,hv,ev⟩ := iy
    obtain ⟨z,hz⟩ := binomial_correction hp (⟨x,hx⟩ : B) ⟨y,hy⟩
    refine ⟨u+v-z.val,B.sub_mem (B.add_mem hu hv) z.property,?_⟩
    intro i
    have eq := congrArg (fun t : B => t.val i) hz
    change (x i+y i)^p = x i^p + y i^p + (p:R)*z.val i at eq
    simp only [Pi.add_apply,Pi.sub_apply,eu,ev,eq]
    ring
  | neg x hx ih =>
    obtain ⟨u,hu,eu⟩ := ih
    rcases hp.eq_two_or_odd with h | h
    · subst p
      refine ⟨-u-x^2,B.sub_mem (B.neg_mem hu) (B.pow_mem hx 2),?_⟩
      intro i
      simp only [Pi.neg_apply,Pi.sub_apply,Pi.pow_apply,eu,Nat.cast_ofNat]
      ring
    · have odd : Odd p := Nat.odd_iff.mpr h
      exact ⟨-u,B.neg_mem hu,by intro i; simp only [Pi.neg_apply,eu,odd.neg_pow]; ring⟩
  | mul x y hx hy ix iy =>
    obtain ⟨u,hu,eu⟩ := ix
    obtain ⟨v,hv,ev⟩ := iy
    have m : (p:α → R) ∈ B := by
      rw [← B.coe_natCast p]
      exact (p : B).property
    refine ⟨x^p*v + y^p*u + (p:α → R)*u*v,
      B.add_mem (B.add_mem (B.mul_mem (B.pow_mem hx _) hv) (B.mul_mem (B.pow_mem hy _) hu))
        (B.mul_mem (B.mul_mem m hu) hv),?_⟩
    intro i
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.natCast_apply,eu,ev,mul_pow]
    ring

theorem invariant [Finite α] (inj : Injective σ) (P : α → Prop)
    (forward : ∀ i, P i → P (σ i)) (i : α) : P i ↔ P (σ i) := by
  refine ⟨forward i,?_⟩
  intro h
  have all (n : ℕ) : P (σ^[n] (σ i)) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [iterate_succ_apply']; exact forward _ ih
  obtain ⟨n,hn,he⟩ := mem_periodicPts.mp (inj.mem_periodicPts i)
  cases n with
  | zero => exact False.elim (hn.ne rfl)
  | succ n =>
    have e : σ^[n] (σ i) = i := he
    exact e ▸ all n

/-- Induct on the remaining precision by replacing the multiplier c by cp.
At a predecessor k of j, divisibility by p forces c(v k)^p to vanish.
The correction therefore vanishes at k after multiplication by cp and the
induction hypothesis transports that equality to j. -/
theorem scaled_zero [Finite α] (inj : Injective σ) (hp : p.Prime)
    (loc : ∀ x : R, IsUnit x ∨ (p:R) ∣ x)
    (hg : ∀ v ∈ G, ∀ i, v (σ i) = v i ^ p)
    (n : ℕ) (c : R) (hc : c * (p:R)^n = 0)
    (v : α → R) (hv : v ∈ Subring.closure G) (i : α) :
    c * v i = 0 ↔ c * v (σ i) = 0 := by
  induction n generalizing c v i with
  | zero =>
    rw [pow_zero,mul_one] at hc
    simp [hc]
  | succ n ih =>
    apply invariant σ inj (fun j => c * v j = 0)
    intro j h
    obtain ⟨w,hw,eq⟩ := correction σ G hp hg v hv
    have next : c * p * (p:R)^n = 0 := by rw [mul_assoc,← pow_succ']; exact hc
    have a : c * v j^p = 0 := by
      rw [← Nat.sub_add_cancel hp.pos,pow_succ',← mul_assoc,h,zero_mul]
    change c * v (σ j) = 0
    rw [eq,mul_add,a,zero_add,← mul_assoc]
    by_cases z : c * p = 0
    · rw [z,zero_mul]
    obtain ⟨k,rfl⟩ := Finite.surjective_of_injective inj j
    apply (ih (c*p) next w hw k).mp
    have d : c*p*v k = 0 := (ih (c*p) next v hv k).mpr (by
      rw [mul_right_comm,h,zero_mul])
    have dvd : (p:R) ∣ v k := (loc _).resolve_left (fun h =>
      z (h.mul_right_cancel (d.trans (zero_mul _).symm)))
    have e : c*v k^p = 0 := by
      obtain ⟨y,hy⟩ := dvd
      have t : c*v k^2 = 0 := by
        rw [pow_two,← mul_assoc]
        conv_lhs => lhs; rhs; rw [hy]
        rw [← mul_assoc,mul_right_comm,d,zero_mul]
      rw [← Nat.sub_add_cancel hp.two_le,pow_add,mul_left_comm,t,mul_zero]
    rw [eq,mul_add,e,zero_add,← mul_assoc] at h
    exact h

theorem value_mem {S : Type} [CommRing S] (φ : S →+* R)
    (hφ : ∀ a, (fun _ : α => φ a) ∈ Subring.closure G)
    (x y : α → R) (hx : x ∈ Subring.closure G) (hy : y ∈ Subring.closure G)
    (P : Symbol2 S) :
    (fun i => value (mapSymbol φ P) (x i) (y i)) ∈ Subring.closure G := by
  let B := Subring.closure G
  let f : S →+* B := {
    toFun a := ⟨fun _ => φ a, hφ a⟩
    map_one' := by apply Subtype.ext; funext; exact map_one φ
    map_zero' := by apply Subtype.ext; funext; exact map_zero φ
    map_add' _ _ := by apply Subtype.ext; funext; exact map_add φ _ _
    map_mul' _ _ := by apply Subtype.ext; funext; exact map_mul φ _ _ }
  let X₀ : B := ⟨x,hx⟩
  let Y₀ : B := ⟨y,hy⟩
  have e : (fun i => value (mapSymbol φ P) (x i) (y i)) =
      (value (mapSymbol f P) X₀ Y₀).val := by
    funext i
    let g : B →+* R := (Pi.evalRingHom _ i).comp B.subtype
    have eg : g.comp f = φ := rfl
    have map_value (Q : Symbol2 B) :
        g (value Q X₀ Y₀) = value (mapSymbol g Q) (g X₀) (g Y₀) := by
      unfold value mapSymbol
      rw [← Polynomial.eval_map_apply]
      have E := Polynomial.eval_map_apply (p := Q) (Polynomial.mapRingHom g) (Polynomial.C Y₀)
      simp only [Polynomial.coe_mapRingHom,Polynomial.map_C] at E
      rw [Polynomial.coe_mapRingHom,E]
    rw [← eg,← mapSymbol_comp]
    exact (map_value _).symm
  rw [e]
  exact Subtype.property _

theorem eval_pow {m : ℕ} [NeZero m] {x : R} (hx : x^m = 1) (n : ℕ) :
    x ^ (n:ZMod m).val = x^n := by
  rw [ZMod.val_natCast]
  calc
    _ = x^(n%m) * (x^m)^(n/m) := by rw [hx,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem power_shift {m : ℕ} [NeZero m] {x : R} (hx : x^m = 1) (p : ℕ) (i : ZMod m) :
    x ^ ((p:ZMod m)*i).val = (x^i.val)^p := by
  rw [← pow_mul,Nat.mul_comm,← eval_pow hx (p*i.val),Nat.cast_mul,ZMod.natCast_zmod_val]

theorem frobenius_zero {m a : ℕ} [NeZero m] (hp : p.Prime) (hm : Nat.Coprime m p)
    (nil : (p:R)^a = 0) (loc : ∀ x : R, IsUnit x ∨ (p:R) ∣ x)
    (P : Symbol2 (ZMod (p^a))) (x y : R) (hx : x^m = 1) (hy : y^m = 1) (ε δ : R)
    (he : ∃ e, scalarIn nil e = ε) (hd : ∃ d, scalarIn nil d = δ) :
    value (mapSymbol (scalarIn nil) P) (ε*x) (δ*y) = 0 ↔
    value (mapSymbol (scalarIn nil) P) (ε*x^p) (δ*y^p) = 0 := by
  let u : ZMod m → R := fun i => x^i.val
  let v : ZMod m → R := fun i => y^i.val
  let set : Set (ZMod m → R) := {u,v}
  let B := Subring.closure set
  let σ : ZMod m → ZMod m := fun i => p*i
  have perm : Injective σ := fun _ _ h =>
    ((ZMod.isUnit_iff_coprime p m).mpr hm.symm).mul_left_cancel h
  have gen : ∀ w ∈ set, ∀ i, w (σ i) = w i ^ p := by
    intro w hw i
    rcases (show w = u ∨ w = v from hw) with rfl | rfl
    · exact power_shift hx p _
    · exact power_shift hy p _
  have _ : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have constants (c : ZMod (p^a)) : (fun _ : ZMod m => scalarIn nil c) ∈ B := by
    rw [← ZMod.natCast_zmod_val c,map_natCast]
    change (c.val:ZMod m → R) ∈ B
    rw [← B.coe_natCast c.val]
    exact Subtype.property _
  obtain ⟨e,rfl⟩ := he
  obtain ⟨d,rfl⟩ := hd
  have U : u ∈ B := Subring.subset_closure (show u ∈ set from Or.inl rfl)
  have V : v ∈ B := Subring.subset_closure (show v ∈ set from Or.inr rfl)
  have mem := value_mem set (scalarIn nil) constants _ _
    (B.mul_mem (constants e) U) (B.mul_mem (constants d) V) P
  have inv := scaled_zero σ set perm hp loc gen a 1 (by rw [one_mul,nil]) _ mem (1:ZMod m)
  have X1 : u 1 = x := by simpa [u] using eval_pow hx 1
  have Y1 : v 1 = y := by simpa [v] using eval_pow hy 1
  simpa only [Pi.mul_apply,one_mul,gen u (Or.inl rfl),gen v (Or.inr rfl),X1,Y1] using inv

end Orbit

namespace Tower
variable {p b t : ℕ} (S : Tower p) (hp : p.Prime)

include hp

theorem root_unique_step {a : ℕ} [NeZero b] (hb : Nat.Coprime b p)
    {x y : S.R (a+2)} (hx : x^b = 1) (hy : y^b = 1)
    (e : S.π (a+1) x = S.π (a+1) y) : x = y := by
  let P : (S.R (a+2))[X] := X^b-1
  obtain ⟨w,hw⟩ := linear_difference P x y
  have ux := isUnit_of_mul_isUnit_left (x := y) (y := y^(b-1)) (by
    rw [← pow_succ',Nat.sub_add_cancel (NeZero.pos b),hy]
    exact isUnit_one)
  have ub : IsUnit (b:S.R (a+2)) := by
    have unit := (ZMod.isUnit_iff_coprime b (p^(a+2))).mpr (hb.pow_right _)
    simpa only [map_natCast] using unit.map (scalarIn (S.co.drop hp.pos (a+2)).nil)
  have u : IsUnit (P.derivative.eval y + (x-y)*w) := by
    apply lift_isUnit (S.co.drop hp.pos) hp S.hf S.unit
    rw [map_add,map_mul,map_sub (S.π (a+1)) x y,e,sub_self,zero_mul,add_zero]
    apply IsUnit.map
    simp only [P,derivative_sub,derivative_X_pow,derivative_one,sub_zero,
      eval_mul,eval_pow,eval_C,eval_X]
    exact ub.mul (ux.pow _)
  have z : P.eval x - P.eval y = 0 := by simp [P,hx,hy]
  exact sub_eq_zero.mp (u.mul_right_cancel (hw.symm.trans (z.trans (zero_mul _).symm)))

theorem root_unique [NeZero b] (hb : Nat.Coprime b p) (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ b = 1)
    (e : x 1 = y 1) : x = y := by
  funext a
  cases a with
  | zero => rw [← cx 0,← cy 0,e]
  | succ a =>
    induction a with
    | zero => exact e
    | succ a ih =>
      apply S.root_unique_step hp hb (hx _) (hy _)
      rw [cx,cy,ih]

theorem conjugate [NeZero b] (hb : Nat.Coprime b p)
    (Z : ∀ a, Roots (S.R a) b)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    {i j : Fin b} (e : (Z 1).val i ^ p = (Z 1).val j) (a : ℕ) :
    (Z a).val i ^ p = (Z a).val j := by
  exact congrFun (S.root_unique hp hb (fun a => (Z a).val i ^ p) (fun a => (Z a).val j)
    (by intro a; rw [map_pow,cz]) (fun a => cz a j)
    (by intro a; rw [← pow_mul,Nat.mul_comm,pow_mul,(Z a).pow_eq_one,one_pow])
    (fun a => (Z a).pow_eq_one j) e) a

theorem signed_frobenius [NeZero b] [NeZero t] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {a : ℕ} (s r : ℕ) (P : Symbol2 (ZMod (p^(a+1)))) (x y : S.R (a+1))
    (hx : x^b = 1) (hy : y^t = 1) :
    let G := mapSymbol (scalarIn (S.co.drop hp.pos (a+1)).nil) P
    signedValueZero p s r G x y ↔ signedValueZero p s r G (x^p) (y^p) := by
  have hx' : x^(b*t) = 1 := by rw [pow_mul,hx,one_pow]
  have hy' : y^(b*t) = 1 := by rw [Nat.mul_comm,pow_mul,hy,one_pow]
  let nil := (S.co.drop hp.pos (a+1)).nil
  have test := Orbit.frobenius_zero hp (hb.mul_left ht) nil
    (tower_locality (S.co.drop hp.pos) hp.pos S.unit a) P x y hx' hy'
  have pos : ∃ c, scalarIn nil c = 1 := ⟨1,map_one _⟩
  have neg : ∃ c, scalarIn nil c = -1 := ⟨-1,by simp⟩
  have pp := test _ _ pos pos
  have pn := test _ _ pos neg
  have np := test _ _ neg pos
  have nn := test _ _ neg neg
  simp only [one_mul,neg_mul] at pp pn np nn
  simp only [signedValueZero,pp,pn,np,nn]

/-- Signed depths are constant along the residue Frobenius permutation. -/
theorem depth_conjugate [NeZero b] [NeZero t] (hb : Nat.Coprime b p)
    (ht : Nat.Coprime t p) (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a)))) (s r : ℕ)
    (depth : Charts b t → Option ℕ)
    (test : ∀ u ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1), ∀ a : ℕ,
      signedValueZero p s r (detAt S.co hp A (a+1))
        ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (depth u).getD (a+1))
    {u v : Charts b t} (hu : u ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1))
    (x : (Z 1).val u.1 ^ p = (Z 1).val v.1)
    (y : (W 1).val u.2 ^ p = (W 1).val v.2) :
    v ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1) ∧ depth u = depth v := by
  have h (m n a : ℕ) : signedValueZero p m n (detAt S.co hp A (a+1))
        ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔
      signedValueZero p m n (detAt S.co hp A (a+1))
        ((Z (a+1)).val v.1) ((W (a+1)).val v.2) := by
    rw [← S.conjugate hp hb Z cz x,← S.conjugate hp ht W cw y]
    exact S.signed_frobenius hp hb ht m n (A (a+1)).det _ _
      ((Z (a+1)).pow_eq_one u.1) ((W (a+1)).pow_eq_one u.2)
  have hv : v ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1) := by
    rw [mem_zeroGrid] at hu ⊢
    have e := h 0 0 0
    simp [signedValueZero] at e
    exact e.mp hu
  refine ⟨hv,depth_ext ?_⟩
  intro a
  cases a with
  | zero => simp
  | succ a => rw [← test u hu a,← test v hv a,h]

end Tower
end
end Ducci.Grid
