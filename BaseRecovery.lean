module
public import UniformReturn

@[expose] public section
namespace Ducci.BaseRecovery
noncomputable section
open Grid Polynomial Uniform UniformReturn

variable {p b t : ℕ}

def spatial (R : Type) [CommRing R] (b : ℕ) : R[X] := X^b - 1
def temporal (R : Type) [CommRing R] (t : ℕ) : R[X] := (1+X)^t - 1

theorem monic_spatial (R : Type) [CommRing R] [NeZero b] : (spatial R b).Monic := by
  simpa [spatial] using monic_X_pow_sub_C (1 : R) (NeZero.ne b)

abbrev RingAt (p b : ℕ) := (Integral p)[X] ⧸ Ideal.span {spatial (Integral p) b}

def reduce (p b : ℕ) : (Integral p)[X] →+* RingAt p b := Ideal.Quotient.mk _
def scalar (p b : ℕ) : Integral p →+* RingAt p b := (reduce p b).comp Polynomial.C
def coord (p b : ℕ) : RingAt p b := reduce p b X

theorem coord_power : coord p b ^ b = 1 := by
  have h : reduce p b (spatial (Integral p) b) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  change reduce p b (X^b-1) = 0 at h
  rw [map_sub,map_pow,map_one,sub_eq_zero] at h
  exact h

def atRoot {R : Type} [CommRing R] (f : Integral p →+* R) (x : R) (hx : x^b = 1) :
    RingAt p b →+* R :=
  Ideal.Quotient.lift _ (Polynomial.eval₂RingHom f x) (by
    intro P h
    obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,Polynomial.coe_eval₂RingHom,spatial,eval₂_sub,eval₂_pow,eval₂_X,
      eval₂_one,hx,sub_self,zero_mul])

theorem at_reduce {R : Type} [CommRing R] (f : Integral p →+* R) (x : R) (hx : x^b = 1)
    (P : (Integral p)[X]) : atRoot f x hx (reduce p b P) = P.eval₂ f x :=
  Ideal.Quotient.lift_mk _ _ _

def frob (p b : ℕ) : RingAt p b →+* RingAt p b :=
  atRoot (scalar p b) ((coord p b)^p)
    (by rw [← pow_mul,Nat.mul_comm,pow_mul,coord_power,one_pow])

theorem frob_coeff (u : Integral p) : frob p b (scalar p b u) = scalar p b u := by
  rw [frob,scalar,RingHom.comp_apply,at_reduce,eval₂_C]
  rfl

theorem frob_X : frob p b (coord p b) = (coord p b)^p := by
  change frob p b (reduce p b X) = _
  rw [frob,at_reduce,eval₂_X]

theorem p_cancel (hp : p.Prime) [NeZero b] (u : RingAt p b) (hu : (p:RingAt p b)*u = 0) :
    u = 0 := by
  let _ : IsDomain (Integral p) := (Tower.prime hp).domain hp
  have pn : (p:Integral p) ≠ 0 := (Tower.prime hp).p_ne hp
  obtain ⟨P,rfl⟩ := (show Function.Surjective (reduce p b) from Ideal.Quotient.mk_surjective) u
  rw [← map_natCast (reduce p b),← map_mul,reduce,Ideal.Quotient.eq_zero_iff_dvd,
    ← modByMonic_eq_zero_iff_dvd (monic_spatial _),← C_eq_natCast,← smul_eq_C_mul,
    smul_modByMonic,smul_eq_C_mul] at hu
  rw [reduce,Ideal.Quotient.eq_zero_iff_dvd,← modByMonic_eq_zero_iff_dvd (monic_spatial _)]
  exact (mul_eq_zero.mp hu).resolve_left (Polynomial.C_ne_zero.mpr pn)

theorem frob_dvd (hp : p.Prime) (u : RingAt p b) : (p:RingAt p b) ∣ frob p b u - u^p := by
  obtain ⟨P,rfl⟩ := (show Function.Surjective (reduce p b) from Ideal.Quotient.mk_surjective) u
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    obtain ⟨w,hw⟩ := Orbit.binomial_correction hp (reduce p b P) (reduce p b Q)
    rw [map_add,map_add,hw,← sub_sub,add_sub_add_comm]
    exact dvd_sub (dvd_add ih jh) (dvd_mul_right _ _)
  | monomial n a =>
    let S := Tower.prime hp
    have h : (p:Integral p) ∣ a - a^p := by
      have aux (y : S.Limit) : (p:S.Limit) ∣ y-y^p := by
        apply (S.red_kernel hp _).mp
        rw [map_sub,map_pow,sub_eq_zero]
        let _ := S.field.toField
        let _ := finiteResidue S hp
        by_cases h : S.red y = 0
        · simp [h,hp.ne_zero]
        have size : Fintype.card (S.R 1) = p := by
          rw [cardResidue S hp]
          exact pow_one _
        conv_rhs => arg 2; rw [← Nat.sub_add_cancel hp.pos]
        rw [pow_succ,fermat size h,one_mul]
      exact aux a
    have hd := map_dvd (scalar p b) h
    rw [map_natCast,map_sub,map_pow] at hd
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    change (p:RingAt p b) ∣ frob p b (scalar p b a * coord p b ^ n) - (scalar p b a * coord p b ^ n)^p
    rw [map_mul,map_pow,frob_coeff,frob_X,mul_pow,← pow_mul,Nat.mul_comm p n,pow_mul,
      ← sub_mul]
    exact dvd_mul_of_dvd_left hd _

def delta (hp : p.Prime) (u : RingAt p b) := (frob_dvd hp u).choose

theorem delta_eq (hp : p.Prime) (u : RingAt p b) :
    frob p b u - u^p = p * delta hp u := (frob_dvd hp u).choose_spec

theorem cancel_mul (hp : p.Prime) [NeZero b] {u v : RingAt p b}
    (h : (p:RingAt p b)*u = p*v) : u = v :=
  sub_eq_zero.mp (p_cancel hp _ (by rw [mul_sub,h,sub_self]))

theorem delta_unique (hp : p.Prime) [NeZero b] (u v : RingAt p b) :
    frob p b u - u^p = p*v ↔ delta hp u = v := by
  rw [delta_eq hp]
  exact ⟨cancel_mul hp,fun h => congrArg ((p:RingAt p b)*·) h⟩

theorem loses_one (hp : p.Prime) [NeZero b] {u v : RingAt p b} {a : ℕ}
    (h : (p:RingAt p b)^(a+1) ∣ u-v) :
    (p:RingAt p b)^a ∣ delta hp u - delta hp v := by
  have hf := map_dvd (frob p b) h
  rw [map_pow,map_natCast,map_sub] at hf
  have ht := dvd_sub hf ((pow_dvd_pow _ (Nat.le_succ _)).trans (Unramified.power_gain h))
  rw [sub_sub_sub_comm,delta_eq hp,delta_eq hp,← mul_sub,pow_succ'] at ht
  obtain ⟨x,hx⟩ := ht
  exact ⟨x,cancel_mul hp (by rw [hx,mul_assoc])⟩

theorem precision (hp : p.Prime) [NeZero b] {u v : RingAt p b} (j a : ℕ)
    (h : (p:RingAt p b)^(a+j) ∣ u-v) :
    (p:RingAt p b)^a ∣ (delta hp)^[j] u - (delta hp)^[j] v := by
  induction j generalizing a with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact loses_one hp (ih (a+1) (by rw [show a+1+j = a+(j+1) by omega]; exact h))

def seed (p b t : ℕ) : RingAt p b := reduce p b (temporal (Integral p) t)
def digit (hp : p.Prime) (b t j : ℕ) : RingAt p b := (delta hp)^[j] (seed p b t)

theorem digit_succ (hp : p.Prime) (b t j : ℕ) :
    digit hp b t (j+1) = delta hp (digit hp b t j) := Function.iterate_succ_apply' _ _ _

def reprP (u : RingAt p b) : (Integral p)[X] :=
  (show ∃ P, reduce p b P = u from Ideal.Quotient.mk_surjective u).choose

theorem reduce_repr (u : RingAt p b) : reduce p b (reprP u) = u :=
  (show ∃ P, reduce p b P = u from Ideal.Quotient.mk_surjective u).choose_spec

def chain (hp : p.Prime) (b t : ℕ) : ℕ → (ZMod p)[X] :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  Nat.rec (OddReturn.H hp b t) (fun i H =>
    EuclideanDomain.gcd H ((reprP (digit hp b t (i+1))).map (integralRed p)))

theorem chain_dvd (hp : p.Prime) (b t i : ℕ) : chain hp b t i ∣ X^b - 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  induction i with
  | zero => exact EuclideanDomain.gcd_dvd_left (X^b-1) ((1+X)^t-1)
  | succ i ih => exact (EuclideanDomain.gcd_dvd_left _ _).trans ih

section FiniteDigits

/-- Any representatives may be used at successive precisions. Index
zero records H₁, with the first gcd input still indexed by zero. -/
def run (hp : p.Prime) (b : ℕ) (P : ℕ → (Integral p)[X]) : ℕ → (ZMod p)[X] :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  Nat.rec (EuclideanDomain.gcd (X^b-1) ((P 0).map (integralRed p))) (fun i H =>
    EuclideanDomain.gcd H ((P (i+1)).map (integralRed p)))

theorem same_digit (hp : p.Prime) (P Q : (Integral p)[X])
    (eq : (p:RingAt p b) ∣ reduce p b P - reduce p b Q)
    (D : (ZMod p)[X]) (hd : D ∣ X^b-1) :
    D ∣ P.map (integralRed p) ↔ D ∣ Q.map (integralRed p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u,hu⟩ := eq
  have h : spatial (Integral p) b ∣ P-Q-p*reprP u := by
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
    change reduce p b _ = 0
    rw [map_sub,map_sub,map_mul,map_natCast,reduce_repr,hu,sub_self]
  have e : D ∣ P.map (integralRed p) - Q.map (integralRed p) := by
    apply hd.trans
    have hz : (p:(ZMod p)[X]) = 0 := by rw [← Polynomial.C_eq_natCast,ZMod.natCast_self,Polynomial.C_0]
    simpa only [spatial,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_one,Polynomial.map_mul,Polynomial.map_natCast,hz,zero_mul,sub_zero] using Polynomial.map_dvd (integralRed p) h
  exact ⟨fun hu => (dvd_sub_right hu).mp e,fun hv => (dvd_sub_left hv).mp e⟩

theorem gcd_test {K : Type} [Field K] [DecidableEq K] (D A B : K[X]) :
    D ∣ EuclideanDomain.gcd A B ↔ D ∣ A ∧ D ∣ B := by
  exact ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),
    h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,fun h => EuclideanDomain.dvd_gcd h.1 h.2⟩

theorem finite_precision (hp : p.Prime) [NeZero b] (t N : ℕ) (P : ℕ → (Integral p)[X])
    (start : (p:RingAt p b)^(N+1) ∣ reduce p b (P 0) - seed p b t)
    (step : ∀ i < N, (p:RingAt p b)^(N-i) ∣
      reduce p b (P (i+1)) - delta hp (reduce p b (P i))) :
    ∀ j ≤ N, (run hp b P j).natDegree = (chain hp b t j).natDegree := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  have approx (i : ℕ) (hi : i ≤ N) :
      (p:RingAt p b)^(N-i+1) ∣ reduce p b (P i) - digit hp b t i := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have h := loses_one hp (ih (by omega))
      rw [digit_succ,show N-(i+1)+1=N-i by omega]
      simpa using dvd_add (step i hi) h
  have test (i : ℕ) (hi : i ≤ N) (D : (ZMod p)[X]) :
      D ∣ run hp b P i ↔ D ∣ chain hp b t i := by
    induction i with
    | zero =>
      change D ∣ EuclideanDomain.gcd (X^b-1) ((P 0).map (integralRed p)) ↔
        D ∣ EuclideanDomain.gcd (X^b-1) ((1+X)^t-1)
      rw [gcd_test,gcd_test]
      apply and_congr_right
      intro hd
      have e := same_digit hp (P 0) (temporal (Integral p) t)
        ((dvd_pow_self _ (Nat.succ_ne_zero N)).trans start) D hd
      simpa [temporal] using e
    | succ i ih =>
      change D ∣ EuclideanDomain.gcd (run hp b P i) ((P (i+1)).map (integralRed p)) ↔
        D ∣ EuclideanDomain.gcd (chain hp b t i)
          ((reprP (digit hp b t (i+1))).map (integralRed p))
      rw [gcd_test,gcd_test,ih (by omega)]
      apply and_congr_right
      intro hd
      apply same_digit hp _ _ _ D (hd.trans (chain_dvd hp b t i))
      rw [reduce_repr]
      exact (dvd_pow_self _ (Nat.succ_ne_zero _)).trans (approx _ hi)
  intro j hj
  have forward := (test j hj _).mp (dvd_refl _)
  have reverse := (test j hj _).mpr (dvd_refl _)
  exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
    (associated_of_dvd_dvd forward reverse))

end FiniteDigits

section Evaluate

variable (hp : p.Prime) (T : Tower p) (X₀ : SectionLift T)
local instance residueField (T : Tower p) : Field (T.R 1) := T.field.toField

theorem fixes_base (a : Integral p) : (X₀.unramified hp).σ (T.incl hp a) = T.incl hp a := by
  let σ := (X₀.unramified hp).σ
  apply sub_eq_zero.mp
  apply T.separated hp
  intro i
  obtain ⟨n,h⟩ := T.approx_incl hp a i
  have ha := map_dvd σ h
  rw [map_pow,map_natCast,map_sub,map_natCast] at ha
  simpa using dvd_sub ha h

theorem frob_eval (z : T.Limit) (hz : z^b = 1) (hz' : (X₀.unramified hp).σ z = z^p)
    (u : RingAt p b) :
    atRoot (T.incl hp) z hz (frob p b u) =
      (X₀.unramified hp).σ (atRoot (T.incl hp) z hz u) := by
  let g := atRoot (T.incl hp) z hz
  let A := X₀.unramified hp
  have e : (g.comp (frob p b)).comp (reduce p b) = (A.σ.toRingHom.comp g).comp (reduce p b) := by
    apply Polynomial.ringHom_ext
    · intro a
      change g (frob _ _ (scalar p b a)) = (X₀.unramified hp).σ (g (scalar p b a))
      rw [frob_coeff]
      have eg : g (scalar p b a) = T.incl hp a := by
        change atRoot _ _ _ (reduce p b (Polynomial.C a)) = _
        rw [at_reduce,eval₂_C]
      rw [eg,fixes_base]
    · change g (frob _ _ (coord p b)) = (X₀.unramified hp).σ (g (coord p b))
      rw [frob_X,map_pow]
      have eg : g (coord p b) = z := by
        change atRoot _ _ _ (reduce p b X) = _
        rw [at_reduce,eval₂_X]
      rw [eg,hz']
  have h := DFunLike.congr_fun e (reprP u)
  simp only [RingHom.comp_apply,reduce_repr] at h
  exact h

theorem loss_test (z : T.Limit) (hz : z^b = 1) (hz' : (X₀.unramified hp).σ z = z^p)
    (u : RingAt p b) (n : ℕ) :
    (p:T.Limit)^(n+1) ∣ atRoot (T.incl hp) z hz u ↔ (p:T.Limit) ∣ atRoot (T.incl hp) z hz u ∧ (p:T.Limit)^n ∣ atRoot (T.incl hp) z hz (delta hp u) := by
  let A := X₀.unramified hp
  let g := atRoot (T.incl hp) z hz
  have h := congrArg g (delta_eq hp u)
  rw [map_sub,map_pow,map_mul,map_natCast] at h
  have eq : A.σ (g u) = (g u)^p + p*g (delta hp u) :=
    (frob_eval hp T X₀ z hz hz' u).symm.trans (sub_eq_iff_eq_add'.mp h)
  have inv (m : ℕ) :
      (p:T.Limit)^m ∣ (g u)^p + p*g (delta hp u) ↔ (p:T.Limit)^m ∣ g u := by
    rw [← eq,A.frob_dvd]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← inv (n+2),step_test T hp n _ _ (inv (n+1)),Iff.intro ih.mp ih.mpr,and_assoc]
    exact and_congr_right fun _ => and_iff_right_of_imp
      (fun h => (pow_dvd_pow _ (Nat.le_succ n)).trans h)

theorem sequence_test (z : T.Limit) (hz : z^b = 1) (hz' : (X₀.unramified hp).σ z = z^p)
    (u : RingAt p b) (n : ℕ) :
    (p:T.Limit)^(n+1) ∣ atRoot (T.incl hp) z hz u ↔
      (p:T.Limit)^n ∣ atRoot (T.incl hp) z hz u ∧ (p:T.Limit) ∣ atRoot (T.incl hp) z hz ((delta hp)^[n] u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [loss_test hp T X₀ z hz hz' u (n+1),ih (delta hp u),
      loss_test hp T X₀ z hz hz' u n,Function.iterate_succ_apply,and_assoc]

theorem residue_eval [CharP (T.R 1) p] (z : T.Limit) (hz : z^b = 1)
    (u : RingAt p b) :
    eval₂ (T.residueScalar hp) (T.red z) ((reprP u).map (integralRed p)) = 0 ↔
      (p:T.Limit) ∣ atRoot (T.incl hp) z hz u := by
  rw [eval₂_map,← residue_comp hp T,← T.red_kernel hp]
  conv_rhs => rw [← reduce_repr u,at_reduce,hom_eval₂]

theorem chain_test [CharP (T.R 1) p] (x : T.R 1) (i : ℕ) :
    (chain hp b t i).eval₂ (T.residueScalar hp) x = 0 ↔
      x^b=1 ∧ (1+x)^t=1 ∧ (p:T.Limit)^(i+1) ∣ (1+X₀.val x)^t - 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  let z := X₀.val x
  have red : T.red z = x := X₀.section_eq x
  induction i with
  | zero =>
    change (OddReturn.H hp b t).eval₂ _ x = 0 ↔ _
    have he : (p:T.Limit) ∣ (1+X₀.val x)^t - 1 ↔ (1+x)^t = 1 := by
      rw [← T.red_kernel hp,map_sub,map_pow,map_add,map_one,X₀.section_eq,sub_eq_zero]
    simp only [OddReturn.H,root_gcd_iff_root_left_right,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,
      eval₂_add,sub_eq_zero,Nat.zero_add,pow_one,he,and_self]
  | succ i ih =>
    change (EuclideanDomain.gcd (chain hp b t i)
      ((reprP (digit hp b t (i+1))).map (integralRed p))).eval₂ _ _ = 0 ↔ _
    rw [root_gcd_iff_root_left_right,Iff.intro ih.mp ih.mpr]
    by_cases hx : x^b=1
    · let A := X₀.unramified hp
      have hz : z^b = 1 := (A.lift_pow x b).symm.trans (by rw [hx,A.lift_one])
      have hσ : A.σ z = z^p := A.frob x
      have he := residue_eval hp T z hz (digit hp b t (i+1))
      rw [red] at he
      have eq := sequence_test hp T X₀ z hz hσ (seed p b t) (i+1)
      have value : atRoot (T.incl hp) z hz (seed p b t) = (1+X₀.val x)^t - 1 := by
        rw [seed,at_reduce,temporal,eval₂_sub,eval₂_pow,eval₂_add,eval₂_X,eval₂_one]
      rw [value] at eq
      rw [he,eq,and_assoc,and_assoc]
      rfl
    · simp [hx]

include hp in
theorem translated_dvd [CharP (T.R 1) p] [NeZero t] (ht : t.Coprime p)
    (x y : T.Limit) (hy : y^t=1) (eq : T.red x = T.red y) (n : ℕ) :
    (p:T.Limit)^n ∣ x^t-1 ↔ (p:T.Limit)^n ∣ x-y := by
  obtain ⟨a,ha⟩ := linear_difference (X^t) x y
  rw [eval_pow,eval_X,eval_pow,eval_X,hy,derivative_X_pow,eval_mul,
    eval_C,eval_pow,eval_X] at ha
  rw [ha]
  apply IsUnit.dvd_mul_right
  rw [T.limit_unit_iff hp,map_add,map_mul,map_mul,map_sub,eq,sub_self,zero_mul,add_zero,
    map_natCast,map_pow]
  have ht0 : (t:T.R 1) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp ht.symm
  have hy0 : T.red y ≠ 0 := by
    intro h
    have e := congrArg T.red hy
    rw [map_pow,h,zero_pow (NeZero.ne t),map_one] at e
    exact zero_ne_one e
  exact mul_ne_zero ht0 (pow_ne_zero _ hy0)

end Evaluate

/-- At level j, infinity counts at every threshold. -/
def above (j : ℕ) (C : OddReturn.Exponents) :=
  ((C : Multiset (Option ℕ)).filter (fun e => j ≤ e.getD j)).card

theorem formula (hp : p.Prime) (odd : p ≠ 2) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) {C : OddReturn.Exponents}
    (hc : OddReturn.IsBase p b t C) (i : ℕ) :
    above (i+1) C = (chain hp b t i).natDegree := by
  classical
  obtain ⟨T,⟨z⟩,⟨w⟩⟩ := Tower.exists_grid hp hb ht
  let _ := T.field.toField
  let _ : CharP (T.R 1) p := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  obtain ⟨Z,_,cz⟩ := lift_roots (T.co.drop hp.pos) hp T.hf T.unit hb z
  obtain ⟨W,_,cw⟩ := lift_roots (T.co.drop hp.pos) hp T.hf T.unit ht w
  obtain ⟨X₀⟩ := section_exists T hp
  let A := X₀.unramified hp
  let Q (x : T.R 1) := (p:T.Limit)^(i+1) ∣ (1+X₀.val x)^t - 1
  have e := OddReturn.count_gcd (Z 1) (W 1) hp (T.residueScalar hp)
    (chain hp b t i) (chain_dvd hp b t i) Q (fun x => chain_test hp T X₀ x i)
  have cperm : (C : Multiset (Option ℕ)) = OddReturn.base T Z W :=
    Quot.sound (hc.perm hp (OddReturn.base_isBase T hp odd hb ht Z W cz cw))
  rw [← e,above,cperm,OddReturn.base,OddReturn.baseList,← Multiset.map_coe,
    Finset.coe_toList,Multiset.filter_map,Multiset.card_map,← Finset.filter_val,Finset.card_val]
  congr 1
  apply Finset.filter_congr
  intro u hu
  let x := (Z 1).val u.1
  have res : (1+x)^t=1 := by rw [← (OddReturn.pair_iff _ _ _).mp hu]; exact (W 1).pow_eq_one _
  have he : A.lift (1+x)^t = 1 := by rw [← A.lift_pow,res,A.lift_one]
  have rel := translated_dvd hp T ht (1+A.lift x) (A.lift (1+x)) he
    (by rw [map_add,map_one]; change 1 + A.red (A.lift x) = A.red (A.lift (1+x))
        rw [A.section_eq,A.section_eq]) (i+1)
  exact (depth_delta T hp hb ht X₀ Z W cz cw u hu _).symm.trans rel.symm

section Cubic

def singular (n d : ℕ) : Prop := 3 ∣ n ∧ 6 ∣ d
instance singularDecidable (n d : ℕ) : Decidable (singular n d) := by unfold singular; infer_instance

def common (R : Type) [CommRing R] (n d : ℕ) : R[X] :=
  if singular n d then X^2+X+1 else 1

theorem common_monic (R : Type) [CommRing R] [Nontrivial R] (n d : ℕ) :
    (common R n d).Monic := by
  rw [common]
  split
  · rw [add_assoc]
    apply monic_X_pow_add
    rw [← Polynomial.C_1,degree_X_add_C]
    exact WithBot.coe_lt_coe.mpr (by decide : (1:ℕ) < 2)
  · exact monic_one

theorem common_degree (R : Type) [CommRing R] [Nontrivial R] (n d : ℕ) :
    (common R n d).natDegree = if singular n d then 2 else 0 := by
  rw [common]
  split
  · rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    rw [← Polynomial.C_1,natDegree_X_add_C,natDegree_X_pow]
    decide
  · exact natDegree_one

theorem cubic_orders {R : Type} [CommRing R] {x : R} (hx : x^2+x+1=0) :
    x^3=1 ∧ (1+x)^6=1 := by
  have h : x^3=1 := sub_eq_zero.mp (by
    rw [show x^3-1=(x-1)*(x^2+x+1) by ring,hx,mul_zero])
  have h' : (1+x)^2=x := sub_eq_zero.mp (by
    rw [show (1+x)^2-x=x^2+x+1 by ring,hx])
  exact ⟨h,by rw [show 6=2*3 from rfl,pow_mul,h',h]⟩

theorem common_dvd (R : Type) [CommRing R] (n d : ℕ) :
    common R n d ∣ spatial R n ∧ common R n d ∣ temporal R d := by
  by_cases h : singular n d
  · let φ := Ideal.Quotient.mk (Ideal.span ({common R n d} : Set R[X]))
    have h0 : φ (common R n d) = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
    have eq : common R n d = X^2+X+1 := ite_eq_left h
    have h' := (congrArg φ eq.symm).trans h0
    rw [map_add,map_add,map_pow,map_one] at h'
    obtain ⟨hx,hy⟩ := cubic_orders h'
    constructor
    · apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
      change φ (spatial R n) = 0
      rw [spatial,map_sub,map_pow,map_one,sub_eq_zero]
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hx).trans h.1)
    · apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
      change φ (temporal R d) = 0
      rw [temporal,map_sub,map_pow,map_add,map_one,sub_eq_zero]
      exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hy).trans h.2)
  · simp [common,h]

theorem common_root {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {x : R} (hx : x^n=1) (hy : (1+x)^d=1) :
    singular n d ∧ x^2+x+1=0 := by
  have h := torsion_translate hn hd hx hy
  have no : x ≠ 1 := by
    intro eq
    simp [eq,show (1:R)+1+1=3 by norm_num] at h
  have ord : orderOf x = 3 :=
    ((show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _
      (orderOf_dvd_iff_pow_eq_one.mpr (cubic_orders h).1)).resolve_left
      (fun e => no (orderOf_eq_one_iff.mp e))
  have ox (m : ℕ) (hm : x^m=1) : 3 ∣ m := ord ▸ orderOf_dvd_iff_pow_eq_one.mpr hm
  have h' : (1+x)^2=x := sub_eq_zero.mp (by
    rw [show (1+x)^2-x=x^2+x+1 by ring,h])
  have hd3 := ox d (by rw [← h',← pow_mul,Nat.mul_comm,pow_mul,hy,one_pow])
  have hd2 : 2 ∣ d := by
    have cube : (1+x)^3 = -1 := by
      rw [pow_succ,h',eq_neg_iff_add_eq_zero]
      exact (show x*(1+x)+1=x^2+x+1 by ring).trans h
    rcases Nat.even_or_odd d with he | ho
    · exact even_iff_two_dvd.mp he
    have z : (-1:R) = 1 := by
      calc
        _ = (-1:R)^d := ho.neg_one_pow.symm
        _ = 1 := by rw [← cube,← pow_mul,Nat.mul_comm,pow_mul,hy,one_pow]
    exact (by norm_num : (-1:R) ≠ 1).elim z
  exact ⟨⟨ox n hx,(show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hd2 hd3⟩,h⟩

theorem field_gcd (K : Type) [Field K] [CharZero K] {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (P : K[X]) :
    P ∣ common K n d ↔ P ∣ spatial K n ∧ P ∣ temporal K d := by
  classical
  have h := common_dvd K n d
  refine ⟨fun hp => ⟨hp.trans h.1,hp.trans h.2⟩,fun hp => ?_⟩
  let G := EuclideanDomain.gcd (spatial K n) (temporal K d)
  obtain ⟨r,hr⟩ := (show common K n d ∣ G from EuclideanDomain.dvd_gcd h.1 h.2)
  have unit : IsUnit r := by
    by_contra hu
    obtain ⟨q,_,irr,hq⟩ := exists_monic_irreducible_factor _ hu
    let I := Ideal.span ({q} : Set K[X])
    let _ : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible irr
    let L := K[X] ⧸ I
    let _ : Field L := Ideal.Quotient.field I
    let φ : K[X] →+* L := Ideal.Quotient.mk I
    let c : K →+* L := φ.comp Polynomial.C
    let _ : CharZero L := ⟨by
      intro m l he
      exact Nat.cast_injective (R := K) (c.injective (by rw [map_natCast,map_natCast,he]))⟩
    have gq : q ∣ G := hq.trans (by rw [hr]; exact dvd_mul_left _ _)
    have ez : φ (spatial K n) = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      (gq.trans (EuclideanDomain.gcd_dvd_left _ _))
    have et : φ (temporal K d) = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      (gq.trans (EuclideanDomain.gcd_dvd_right _ _))
    rw [spatial,map_sub,map_pow,map_one,sub_eq_zero] at ez
    rw [temporal,map_sub,map_pow,map_add,map_one,sub_eq_zero] at et
    obtain ⟨hs,e⟩ := common_root hn hd ez et
    have zero : φ (common K n d) = 0 := by
      rw [common,ite_eq_left hs,map_add,map_add,map_pow,map_one]
      exact e
    have zr : φ r = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hq
    obtain ⟨s,hs⟩ := (show G ∣ spatial K n from EuclideanDomain.gcd_dvd_left _ _)
    have dn : φ (derivative (spatial K n)) = 0 := by
      rw [hs,hr,derivative_mul,derivative_mul]
      simp [zero,zr]
    have nx : φ X ≠ 0 := by
      intro he
      rw [he,zero_pow hn.ne'] at ez
      exact zero_ne_one ez
    rw [spatial,derivative_sub,derivative_X_pow,derivative_one,sub_zero,map_mul,
      C_eq_natCast,map_natCast,map_pow] at dn
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ nx) dn
  have pG : P ∣ G := EuclideanDomain.dvd_gcd hp.1 hp.2
  rw [hr] at pG
  exact unit.dvd_mul_right.mp pG

theorem integer_gcd {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (P : ℤ[X]) :
    P ∣ common ℤ n d ↔ P ∣ spatial ℤ n ∧ P ∣ temporal ℤ d := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have h := common_dvd ℤ n d
  refine ⟨fun hp => ⟨hp.trans h.1,hp.trans h.2⟩,fun hp => ?_⟩
  let f := Int.castRingHom ℚ
  have inj : Function.Injective f := Int.cast_injective
  have he : P.map f ∣ (common ℤ n d).map f := by
    have c : (common ℤ n d).map f = common ℚ n d := by unfold common; split <;> simp
    rw [c,field_gcd ℚ hn hd]
    exact ⟨by simpa [spatial] using Polynomial.map_dvd f hp.1,
      by simpa [temporal] using Polynomial.map_dvd f hp.2⟩
  have aux (A : ℤ[X]) (ha : A.Monic) (hdv : A.map f ∣ (common ℤ n d).map f) :
      A ∣ common ℤ n d := by
    rw [← modByMonic_eq_zero_iff_dvd ha]
    apply Polynomial.map_injective f inj
    rw [Polynomial.map_zero,map_modByMonic f ha,modByMonic_eq_zero_iff_dvd (ha.map f)]
    exact hdv
  obtain ⟨q,hq⟩ := hp.1
  have mo : P.leadingCoeff * q.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul,← hq]
    exact monic_spatial _ (b := n)
  rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ mo) with pos | neg
  · exact aux P pos he
  · have monic : (-P).Monic := by rw [Monic,leadingCoeff_neg,neg,neg_neg]
    exact neg_dvd.mp (aux _ monic (by rwa [Polynomial.map_neg,neg_dvd]))

end Cubic

/-- The infinite entries consist precisely of the two cubic contacts,
when those orders are present. -/
theorem infinite_count (hp : p.Prime) (odd : p ≠ 2) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) {C : OddReturn.Exponents}
    (hc : OddReturn.IsBase p b t C) :
    C.count none = if singular b t then 2 else 0 := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  obtain ⟨T,⟨z⟩,⟨w⟩⟩ := Tower.exists_grid hp hb ht
  let _ := T.field.toField
  let _ : CharP (T.R 1) p := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ := T.domain hp
  let _ := limit_char T hp
  let _ := finiteResidue T hp
  obtain ⟨Z,_,cz⟩ := lift_roots (T.co.drop hp.pos) hp T.hf T.unit hb z
  obtain ⟨W,_,cw⟩ := lift_roots (T.co.drop hp.pos) hp T.hf T.unit ht w
  obtain ⟨X₀⟩ := section_exists T hp
  let A := X₀.unramified hp
  let φ := T.residueScalar hp
  let P := common (ZMod p) b t
  have dv := common_dvd (ZMod p) b t
  have test (x : T.R 1) :
      P.eval₂ φ x = 0 ↔ x^b = 1 ∧ (1+x)^t = 1 ∧ P.eval₂ φ x = 0 := by
    refine ⟨fun h => ⟨?_,?_,h⟩,fun h => h.2.2⟩
    · obtain ⟨q,hq⟩ := dv.1
      have e : (spatial (ZMod p) b).eval₂ φ x = 0 := by rw [hq,eval₂_mul,h,zero_mul]
      simpa [spatial,sub_eq_zero] using e
    · obtain ⟨q,hq⟩ := dv.2
      have e : (temporal (ZMod p) t).eval₂ φ x = 0 := by rw [hq,eval₂_mul,h,zero_mul]
      simpa only [temporal,eval₂_sub,eval₂_pow,eval₂_add,eval₂_one,eval₂_X,sub_eq_zero] using e
  have e := OddReturn.count_gcd (Z 1) (W 1) hp φ P dv.1 (fun x => P.eval₂ φ x = 0) test
  have cperm : (C : Multiset (Option ℕ)) = OddReturn.base T Z W :=
    Quot.sound (hc.perm hp (OddReturn.base_isBase T hp odd hb ht Z W cz cw))
  have cc : C.count none = Multiset.count none (C : Multiset (Option ℕ)) := by
    rw [List.count_eq_countP,List.countP_eq_length_filter,Multiset.count_eq_card_filter_eq]
    simp
    congr 1
    apply List.filter_congr
    intro a _
    cases a <;> simp
  rw [← common_degree (ZMod p),← e,cc,cperm,
    Multiset.count_eq_card_filter_eq,OddReturn.base,OddReturn.baseList,← Multiset.map_coe,
    Finset.coe_toList,Multiset.filter_map,Multiset.card_map,← Finset.filter_val,Finset.card_val]
  congr 1
  apply Finset.filter_congr
  intro u hu
  let x := (Z 1).val u.1
  have ht' : (1+x)^t = 1 := by rw [← (OddReturn.pair_iff _ _ _).mp hu]; exact (W 1).pow_eq_one _
  have zt : none = OddReturn.depth T Z W u ↔ A.delta x = 0 := by
    constructor
    · intro h
      apply T.separated hp
      intro n
      rw [depth_delta T hp hb ht X₀ Z W cz cw u hu n,← h]
      exact le_rfl
    · intro h
      by_contra hn
      obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp (Ne.symm hn)
      have hle := (depth_delta T hp hb ht X₀ Z W cz cw u hu (k+1)).mp
        (by change _ ∣ A.delta x; rw [h]; exact dvd_zero _)
      rw [hk] at hle
      exact (Nat.not_succ_le_self k) hle
  change none = OddReturn.depth T Z W u ↔ P.eval₂ φ x = 0
  rw [zt]
  constructor
  · intro h
    have hz : A.lift x ^ b = 1 := by rw [← A.lift_pow,(Z 1).pow_eq_one,A.lift_one]
    have hy : (1+A.lift x)^t=1 := by
      rw [sub_eq_zero.mp h,← A.lift_pow,ht',A.lift_one]
    obtain ⟨hs,eq⟩ := common_root (NeZero.pos b) (NeZero.pos t) hz hy
    have r := congrArg A.red eq
    rw [map_add,map_add,map_pow,A.section_eq,map_one,map_zero] at r
    simp only [P,common,ite_eq_left hs,eval₂_add,eval₂_pow,eval₂_X,eval₂_one,r]
  · intro he
    by_cases hs : singular b t
    · have ne : p ≠ 3 := fun h => (hp.coprime_iff_not_dvd.mp hb.symm) (h.symm ▸ hs.1)
      have large : 5 ≤ p := by
        have := hp.two_le
        have h4 : p ≠ 4 := fun h => (show ¬Nat.Prime 4 by decide) (h ▸ hp)
        omega
      have ny : 1+x ≠ 0 := by
        intro h
        rw [h,zero_pow (NeZero.ne t)] at ht'
        exact zero_ne_one ht'
      apply (A.cube_iff large (hp.odd_of_ne_two odd) (OddReturn.root_ne _ _) ny).mpr
      simpa [P,common,hs] using he
    · simp [P,common,hs] at he

theorem above_succ (j : ℕ) (C : OddReturn.Exponents) :
    above j C = above (j+1) C + C.count (some j) := by
  induction C with
  | nil => simp [above]
  | cons e es ih =>
    have h (i : ℕ) : above i (e::es) = (if i ≤ e.getD i then 1 else 0) + above i es := by
      simp [above,List.filter_cons]
      split <;> simp [Nat.add_comm]
    rw [h,h,ih,List.count_cons]
    cases e with
    | none => simp [Nat.add_assoc]
    | some k =>
      simp only [Option.getD_some,beq_iff_eq,Option.some.injEq]
      split_ifs <;> omega

theorem above_end (j : ℕ) (C : OddReturn.Exponents) :
    C.count none ≤ above j C ∧
    (above j C = C.count none ↔ ∀ k, some k ∈ C → k < j) := by
  induction C with
  | nil => simp [above]
  | cons e es ih =>
    have h : above j (e::es) = (if j ≤ e.getD j then 1 else 0) + above j es := by
      simp [above,List.filter_cons]
      split <;> simp [Nat.add_comm]
    rw [h,List.count_cons]
    cases e with
    | none => simpa [Nat.add_comm] using ih
    | some k =>
      simp only [Option.getD_some,beq_iff_eq,reduceCtorEq,ite_false,add_zero,
        List.mem_cons,Option.some.injEq]
      constructor
      · omega
      constructor
      · intro he m hm
        rcases hm with rfl | hm
        · split_ifs at he <;> omega
        · apply ih.2.mp _ m hm
          split_ifs at he <;> omega
      · intro h'
        have hk := h' k (Or.inl rfl)
        rw [ite_eq_right (Nat.not_le.mpr hk),zero_add]
        exact ih.2.mpr (fun m hm => h' m (Or.inr hm))

/-- The adjacent degree differences give all finite positive
multiplicities. The first occurrence of the final degree is a stopping
criterion. It occurs after finitely many divisions. -/
theorem recover (hp : p.Prime) (odd : p ≠ 2) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) {C : OddReturn.Exponents}
    (hc : OddReturn.IsBase p b t C) :
    let H := chain hp b t
    let r := (common ℤ b t).natDegree
    C.count none = r ∧
    (∀ i, above (i+1) C = (H i).natDegree ∧
      C.count (some (i+1)) = (H i).natDegree - (H (i+1)).natDegree ∧
      ((H i).natDegree = r ↔ ∀ k, some k ∈ C → k ≤ i)) ∧
    ∃ a, ∀ i ≥ a, (H i).natDegree = r := by
  have endCount : C.count none = (common ℤ b t).natDegree :=
    (infinite_count hp odd hb ht hc).trans (common_degree _ _ _).symm
  have f := formula hp odd hb ht hc
  refine ⟨endCount,fun i => ⟨f i,?_,?_⟩,?_⟩
  · rw [← f,← f,above_succ (i+1)]
    omega
  · rw [← f,← endCount,(above_end _ _).2]
    simp only [Nat.lt_succ_iff]
  · have bounded (xs : OddReturn.Exponents) : ∃ a, ∀ k, some k ∈ xs → k ≤ a := by
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons e xs ih =>
        obtain ⟨a,ha⟩ := ih
        refine ⟨max a (e.getD 0),fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hm
        · exact le_max_right _ _
        · exact (ha _ hm).trans (le_max_left _ _)
    obtain ⟨a,ha⟩ := bounded C
    refine ⟨a,fun i hi => ?_⟩
    rw [← f,← endCount,(above_end _ _).2]
    exact fun k hk => Nat.lt_succ_of_le ((ha k hk).trans hi)

/-! The reduced and original integer polynomial quotients differ by a
free summand. We exhibit the maps, their exactness, and the rank. -/
section Quotients

abbrev Both (F G : ℤ[X]) := ℤ[X] ⧸ Ideal.span {F,G}
abbrev Single (F : ℤ[X]) := ℤ[X] ⧸ Ideal.span {F}
abbrev mkBoth (F G : ℤ[X]) : ℤ[X] →+* Both F G := Ideal.Quotient.mk _

theorem quotient_mul_zero (F G Z : ℤ[X]) (nz : Z ≠ 0) (P : ℤ[X]) :
    mkBoth (Z*F) (Z*G) (Z*P) = 0 ↔ mkBoth F G P = 0 := by
  rw [mkBoth,mkBoth,Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_pair,Ideal.mem_span_pair]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨x,y,mul_left_cancel₀ nz (by rw [← h]; ring)⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨x,y,by ring⟩

theorem quotient_exact (F G Z : ℤ[X]) (mo : Z.Monic) :
    ∃ (i : Both F G →+ Both (Z*F) (Z*G)) (π : Both (Z*F) (Z*G) →+* Single Z),
      (∀ P, i (mkBoth F G P) = mkBoth (Z*F) (Z*G) (Z*P)) ∧
      (∀ P, π (mkBoth (Z*F) (Z*G) P) = Ideal.Quotient.mk _ P) ∧
      Function.Injective i ∧ Function.Surjective π ∧
      (∀ x, π x = 0 ↔ ∃ y, i y = x) ∧
      Nonempty (Single Z ≃+ (Fin Z.natDegree → ℤ)) := by
  let f := mkBoth F G
  let g := mkBoth (Z*F) (Z*G)
  choose r hr using (show Function.Surjective f from Ideal.Quotient.mk_surjective)
  let u (x : Both F G) := g (Z*r x)
  have eq (P : ℤ[X]) : u (f P) = g (Z*P) := by
    unfold u
    rw [← sub_eq_zero,← map_sub,← mul_sub]
    exact (quotient_mul_zero F G Z mo.ne_zero _).mpr (by change f _ = 0; rw [map_sub,hr,sub_self])
  let i : Both F G →+ Both (Z*F) (Z*G) := {
    toFun := u
    map_zero' := by rw [← map_zero f,eq,mul_zero,map_zero]
    map_add' := by
      intro x y
      have e : x+y = f (r x+r y) := by rw [map_add,hr,hr]
      rw [e,eq,mul_add,map_add] }
  let h : ℤ[X] →+* Single Z := Ideal.Quotient.mk _
  let π : Both (Z*F) (Z*G) →+* Single Z :=
    Ideal.Quotient.lift _ h (by
      intro a ha
      obtain ⟨x,y,rfl⟩ := Ideal.mem_span_pair.mp ha
      exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr ⟨x*F+y*G,by ring⟩)
  have ep (P : ℤ[X]) : π (g P) = h P := Ideal.Quotient.lift_mk _ _ _
  refine ⟨i,π,eq,ep,?_,?_,?_,?_⟩
  · intro x y e
    apply sub_eq_zero.mp
    have he : i (x-y) = 0 := by rw [map_sub,e,sub_self]
    exact (hr (x-y)).symm.trans ((quotient_mul_zero F G Z mo.ne_zero (r (x-y))).mp he)
  · intro x
    obtain ⟨P,rfl⟩ := (show Function.Surjective h from Ideal.Quotient.mk_surjective) x
    exact ⟨_,ep P⟩
  · intro x
    obtain ⟨P,rfl⟩ := (show Function.Surjective g from Ideal.Quotient.mk_surjective) x
    rw [ep]
    constructor
    · intro e
      obtain ⟨q,rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).mp e
      exact ⟨_,eq q⟩
    · rintro ⟨y,he⟩
      have e : h P = h (Z*r y) := (ep P).symm.trans ((congrArg π he.symm).trans (ep _))
      rw [e]
      exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)
  · let c (j : Fin Z.natDegree) := Z.coeff j.val
    have a : Nonempty (Single (MonicExtension.relation c) ≃+ (Fin Z.natDegree → ℤ)) :=
      ⟨MonicExtension.basis c⟩
    rwa [show MonicExtension.relation c = Z from MonicExtension.monic_to_relation _ mo] at a

end Quotients

/-! Reduction of any given integral Smith coordinates of the Ducci
return operator, including its zero entries. -/
section IntegerTable

variable {n d : ℕ}

def integerStep (x : ZMod n → ℤ) := fun j => x j + x (j+1)

def Diagonal (n d : ℕ) (xs : List ℕ) : Prop :=
  xs.length = n ∧
    ∃ u v : (ZMod n → ℤ) ≃+ (Fin xs.length → ℤ),
      ∀ x i, v (integerStep^[d] x - x) i = (xs.get i:ℤ) * u x i

variable {I J : Type}

def modVec (m : ℕ) (x : I → ℤ) := fun i => (x i : ZMod m)
def liftVec {m : ℕ} (x : I → ZMod m) := fun i => (x i).cast (R := ℤ)

theorem mod_lift {m : ℕ} (x : I → ZMod m) : modVec m (liftVec x) = x :=
  funext fun _ => ZMod.intCast_zmod_cast _

theorem map_mod (m : ℕ) (u : (I → ℤ) ≃+ (J → ℤ)) {x y : I → ℤ}
    (h : modVec m x = modVec m y) : modVec m (u x) = modVec m (u y) := by
  have aux (i : I) : ∃ a : ℤ, y i - x i = (m:ℤ)*a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp (congrFun h i)
  choose z hz using aux
  have eq : y-x = (m:ℤ) • z := funext fun i => by
    rw [Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,hz]
    simp
  have he := congrArg u eq
  rw [map_sub,map_zsmul] at he
  funext j
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr
  exact ⟨u z j,by simpa [zsmul_eq_mul] using congrFun he j⟩

def modEquiv (m : ℕ) (u : (I → ℤ) ≃+ (J → ℤ)) : (I → ZMod m) ≃ (J → ZMod m) where
  toFun x := modVec m (u (liftVec x))
  invFun y := modVec m (u.symm (liftVec y))
  left_inv x := (map_mod m u.symm (mod_lift (modVec m (u (liftVec x))))).trans
    (by rw [u.symm_apply_apply,mod_lift])
  right_inv y := (map_mod m u (mod_lift (modVec m (u.symm (liftVec y))))).trans
    (by rw [u.apply_symm_apply,mod_lift])

theorem modEquiv_reduce (m : ℕ) (u : (I → ℤ) ≃+ (J → ℤ)) (x : I → ℤ) :
    modEquiv m u (modVec m x) = modVec m (u x) := map_mod m u (mod_lift _)

theorem reduction_iterate (m d : ℕ) (x : ZMod n → ℤ) :
    modVec m (integerStep^[d] x - x) = step^[d] (modVec m x) - modVec m x := by
  have h : modVec m (integerStep^[d] x) = step^[d] (modVec m x) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      funext j
      simp [step,modVec,integerStep]
  rw [← h]
  funext i
  simp [modVec]

def exponent (p m : ℕ) := if m=0 then (none : Option ℕ) else some (m.factorization p)

theorem kernel_test (hp : p.Prime) (a m : ℕ) (y : ZMod (p^a)) :
    (m:ZMod (p^a))*y = 0 ↔ diagEntry p a (exponent p m)*y = 0 := by
  by_cases hm : m=0
  · simp [hm,exponent,diagEntry,← Nat.cast_pow]
  have unit := (ZMod.isUnit_iff_coprime (m / p^(m.factorization p)) (p^a)).mpr
    ((Nat.coprime_ordCompl hp hm).symm.pow_right _)
  have eq := congrArg (fun r : ℕ => (r:ZMod (p^a))) (Nat.ordProj_mul_ordCompl_eq_self m p)
  simp only [Nat.cast_mul,Nat.cast_pow] at eq
  conv_lhs => lhs; lhs; rw [← eq]
  rw [mul_right_comm,unit.mul_left_eq_zero]
  simp [diagEntry,exponent,hm]

theorem diagonal_profile (hp : p.Prime) {xs : List ℕ} (h : Diagonal n d xs) :
    Profile p n d (xs.map (exponent p)) := by
  obtain ⟨len,u,v,eq⟩ := h
  let es := xs.map (exponent p)
  have width : es.length = xs.length := List.length_map _
  refine ⟨width.trans len,fun a => ?_⟩
  let m := p^a
  let f : Word m n ≃ (Fin es.length → ZMod m) :=
    (modEquiv m u).trans (Equiv.arrowCongr (finCongr width).symm (Equiv.refl _))
  let q (i : Fin es.length) (y : ZMod m) := diagEntry p a (es.get i) * y = 0
  have test (x : Word m n) : step^[d] x = x ↔ ∀ i, q i (f x i) := by
    let y := liftVec x
    have red : modVec m y = x := mod_lift _
    have zero : modEquiv m v 0 = 0 := by
      have h₀ : modVec m (0 : ZMod n → ℤ) = 0 := by funext; simp [modVec]
      rw [← h₀,modEquiv_reduce,map_zero]
      funext; simp [modVec]
    rw [← sub_eq_zero,← red,← reduction_iterate,← (modEquiv m v).injective.eq_iff,zero,
      modEquiv_reduce,funext_iff]
    rw [(finCongr width).surjective.forall]
    apply forall_congr'
    intro i
    let j := finCongr width i
    have hget : es.get i = exponent p (xs.get j) := by
      simp [es,List.get_eq_getElem,j]
    have ef : f (modVec m y) i = modVec m (u y) j :=
      congrFun (modEquiv_reduce m u y) j
    unfold q
    rw [ef,hget]
    change (v (integerStep^[d] y-y) j:ZMod m) = 0 ↔ _
    rw [eq,Int.cast_mul,Int.cast_natCast]
    exact kernel_test hp a _ _
  let e := Equiv.subtypeEquiv (p := fun x => step^[d] x = x)
    (q := fun y => ∀ i, q i (y i)) f test
  rw [one_mul]
  exact (Nat.card_congr (e.trans (Equiv.subtypePiEquivPi (p := q)))).trans
    (diagonal_card p a hp.pos es)

def sortedFinite (xs : List (Option ℕ)) : List ℕ :=
  (xs.filterMap id).mergeSort fun a b => decide (a ≤ b)

def rebuild (R k z : ℕ) (E : ℕ → List (Option ℕ)) : List ℕ :=
  (List.ofFn fun i : Fin k =>
    ∏ p ∈ R.primeFactors, p ^ ((sortedFinite (E p))[i.val]?.getD 0)) ++ List.replicate z 0

variable {k z : ℕ}

theorem sorted_exponents (hp : p.Prime) (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (ordered : ∀ i j, i < j → a i ∣ a j)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0)) {E : List (Option ℕ)}
    (he : Profile p n d E) :
    sortedFinite E = List.ofFn fun i => (a i).factorization p := by
  have h := KernelProfile.unique hp.two_le (by decide) he (diagonal_profile hp diag)
  have perm := h.filterMap id
  have eq : exponent p ∘ a = some ∘ (fun i => (a i).factorization p) := by
    funext i
    simp [exponent,pos]
  rw [List.map_append,List.map_replicate,List.filterMap_append,List.filterMap_replicate,
    List.map_ofFn,eq,← List.map_ofFn,List.filterMap_map] at perm
  simp only [Function.id_comp,exponent,id_eq] at perm
  apply List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ _) _ ((List.mergeSort_perm _ _).trans _)
  · rw [List.pairwise_ofFn]
    exact fun i j h => (Nat.factorization_le_iff_dvd (pos i) (pos j)).mpr (ordered i j h) p
  · simpa using perm

theorem coordinate_product (x R : ℕ) (hx : x ≠ 0) (hr : R ≠ 0) (h : x ∣ R) :
    ∏ p ∈ R.primeFactors, p ^ x.factorization p = x := by
  have e := Nat.prod_factorization_pow_eq_self hx
  rw [Finsupp.prod,Nat.support_factorization] at e
  refine Eq.trans (Finset.prod_subset (Nat.primeFactors_mono h hr) ?_).symm e
  intro p hp hp'
  have np : ¬ p ∣ x := fun d => hp' (Nat.mem_primeFactors.mpr
    ⟨(Nat.mem_primeFactors.mp hp).1,d,hx⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd np,pow_zero]

/-- With the product of the nonzero integer factors as the prime source,
the modular profiles recover each of the ordered factors. -/
theorem reconstruct (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (ordered : ∀ i j, i < j → a i ∣ a j)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0))
    (E : ℕ → List (Option ℕ)) (he : ∀ p, p.Prime → Profile p n d (E p)) :
    rebuild (∏ i, a i) k z E = List.ofFn a ++ List.replicate z 0 := by
  unfold rebuild
  congr 2
  funext i
  have pn : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pos i)
  refine Eq.trans (Finset.prod_congr rfl ?_)
    (coordinate_product _ _ (pos i) pn (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  intro p hp
  have prime := (Nat.mem_primeFactors.mp hp).1
  rw [sorted_exponents prime a pos ordered diag (he p prime),List.getElem?_ofFn,
    dite_eq_left i.isLt]
  rfl

end IntegerTable

section Wendt

def indexDistance (i j : ℕ) := i-j+(j-i)

theorem pascal_sum (f : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ Finset.range (m+2), ((m+1).choose k:ℤ) * f k) =
      (∑ k ∈ Finset.range (m+1), (m.choose k:ℤ)*f k) +
      (∑ k ∈ Finset.range (m+1), (m.choose k:ℤ)*f (k+1)) := by
  have pad : (∑ k ∈ Finset.range (m+2), (m.choose k:ℤ)*f k) =
      ∑ k ∈ Finset.range (m+1), (m.choose k:ℤ)*f k := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),
      Nat.cast_zero, zero_mul, add_zero]
  rw [← pad,Finset.sum_range_succ',Finset.sum_range_succ' (fun k => (m.choose k:ℤ)*f k)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib,Nat.choose_zero_right]
  ring

theorem binomial {n : ℕ} (x : ZMod n → ℤ) (m : ℕ) (i : ZMod n) :
    integerStep^[m] x i =
      ∑ k ∈ Finset.range (m+1), (m.choose k:ℤ)*x (i+k) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',integerStep,ih,ih]
    rw [pascal_sum (fun k => x (i+k)) m]
    simp only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ZMod n)]

/-- Entry in row i, column j of the integer return matrix at d=n.
The natural distance in the subscript is |i-j| for the standard representatives. -/
theorem wendt_entry {n : ℕ} [NeZero n] (i j : ZMod n) :
    let x := fun l : ZMod n => if l=j then (1:ℤ) else 0
    (integerStep^[n] x - x) i = n.choose (indexDistance i.val j.val) := by
  let x := fun l : ZMod n => if l=j then (1:ℤ) else 0
  change integerStep^[n] x i - x i = _
  rw [binomial, Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,
    ZMod.natCast_self,add_zero,add_sub_cancel_right]
  rw [Finset.sum_eq_single (j-i).val]
  · unfold x
    rw [ZMod.natCast_zmod_val,add_sub_cancel,ite_eq_left rfl,mul_one]
    congr 1
    by_cases h : i.val ≤ j.val
    · simp [ZMod.val_sub h,indexDistance,Nat.sub_eq_zero_of_le h]
    · have hi : i.val > j.val := lt_of_not_ge h
      let _ : NeZero (i-j) := ⟨sub_ne_zero.mpr (fun e => h (by rw [e]))⟩
      rw [← neg_sub, ZMod.val_neg_of_ne_zero,Nat.choose_symm (ZMod.val_lt _).le,
        ZMod.val_sub hi.le]
      simp [indexDistance,Nat.sub_eq_zero_of_le hi.le]
  · intro k hk ne
    have h : i+k ≠ j := by
      intro e
      have he : (k:ZMod n) = j-i := by rw [← e,add_sub_cancel_left]
      apply ne
      rw [← he,ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    simp [x,h]
  · intro h
    exact (h (Finset.mem_range.mpr (ZMod.val_lt _))).elim

end Wendt

section Compression

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

/-- A factorization by additive maps suffices to compare determinants
when the two ranks are equal. -/
def Factors (A : U → U) (B : V → V) : Prop :=
  ∃ (l : V →+ U) (r : U →+ V), ∀ x, A x = l (B (r x))

theorem Factors.trans {A : U → U} {B : V → V} {C : W → W}
    (h : Factors A B) (g : Factors B C) : Factors A C := by
  obtain ⟨l,r,eq⟩ := h
  obtain ⟨s,t,hg⟩ := g
  exact ⟨l.comp s,t.comp r,fun x => by rw [eq,hg]; rfl⟩

abbrev VectorZ (k : ℕ) := Fin k → ℤ

variable {k : ℕ}

theorem det_divides (M N : Matrix (Fin k) (Fin k) ℤ)
    (h : Factors M.mulVec N.mulVec) : N.det ∣ M.det := by
  obtain ⟨l,r,h⟩ := h
  let L := LinearMap.toMatrix' l.toIntLinearMap
  let R := LinearMap.toMatrix' r.toIntLinearMap
  have hm : M = L * (N * R) := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro x
    rw [Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]
    simp only [L,R,LinearMap.toMatrix'_mulVec]
    rfl
  rw [hm,Matrix.det_mul,Matrix.det_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem diagonal_factors {n d z : ℕ} (a : Fin k → ℕ)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0)) :
    let A := fun x : ZMod n → ℤ => integerStep^[d] x - x
    let D := Matrix.diagonal (fun i => (a i:ℤ))
    Factors A D.mulVec ∧ Factors D.mulVec A := by
  obtain ⟨_,u,v,e⟩ := diag
  let xs := List.ofFn a ++ List.replicate z 0
  let D := Matrix.diagonal (fun i => (a i:ℤ))
  let A := fun x : ZMod n → ℤ => integerStep^[d] x - x
  let j (i : Fin k) : Fin xs.length := ⟨i.val,by simp [xs]; omega⟩
  let get : (Fin xs.length → ℤ) →+ VectorZ k :=
    AddMonoidHom.mk' (fun x i => x (j i)) (fun _ _ => rfl)
  let pad : VectorZ k →+ (Fin xs.length → ℤ) :=
    AddMonoidHom.mk' (fun x i => if h : i.val < k then x ⟨i.val,h⟩ else 0)
      (by intro x y; funext i; by_cases h : i.val < k <;> simp [h])
  have eg (x : VectorZ k) : get (pad x) = x := by
    funext i
    change (if h : i.val < k then x ⟨i.val,h⟩ else 0) = _
    rw [dite_eq_left i.isLt]
  have ef (x : ZMod n → ℤ) : v (A x) = pad (D.mulVec (get (u x))) := by
    funext i
    rw [show v (A x) i = _ from e x i]
    change (xs.get i:ℤ) * u x i =
      if h : i.val < k then D.mulVec _ ⟨i.val,h⟩ else 0
    rw [List.get_eq_getElem]
    split
    · rename_i h
      rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn]
      rw [Matrix.mulVec_diagonal]
      rfl
    · rename_i h
      rw [List.getElem_append_right (by simpa using (Nat.le_of_not_gt h)),List.getElem_replicate]
      simp
  refine ⟨⟨v.symm.toAddMonoidHom.comp pad,get.comp u.toAddMonoidHom,fun x => ?_⟩,
    ⟨get.comp v.toAddMonoidHom,u.symm.toAddMonoidHom.comp pad,fun x => ?_⟩⟩
  · exact v.injective ((ef x).trans (v.apply_symm_apply _).symm)
  · change D.mulVec x = get (v (A (u.symm (pad x))))
    rw [ef,u.apply_symm_apply,eg,eg]

end Compression

section Monic

abbrev mkSingle (F : ℤ[X]) : ℤ[X] →+* Single F := Ideal.Quotient.mk _

def vectors (F : ℤ[X]) (k : ℕ) : VectorZ k →+ Single F :=
  AddMonoidHom.mk' (fun x => mkSingle F (MonicExtension.low x)) (by
    intro x y
    rw [MonicExtension.low_add,map_add])

def coordinates {F : ℤ[X]} {k : ℕ} (mo : F.Monic) (deg : F.natDegree=k) :
    VectorZ k ≃+ Single F :=
  AddEquiv.ofBijective (vectors F k) (by
    subst k
    let c := fun i : Fin F.natDegree => F.coeff i.val
    have e : Function.Bijective (vectors (MonicExtension.relation c) F.natDegree) :=
      MonicExtension.encode_bijective c
    rwa [show MonicExtension.relation c = F from MonicExtension.monic_to_relation _ mo] at e)

def repSingle (F : ℤ[X]) (h : F.Monic) : Single F →+ ℤ[X] :=
  AddMonoidHom.mk' (fun x => MonicExtension.low ((coordinates h rfl).symm x))
    (by intro x y; rw [map_add,MonicExtension.low_add])

theorem rep_eq (F : ℤ[X]) (h : F.Monic) (x : Single F) :
    mkSingle F (repSingle F h x) = x := (coordinates h rfl).apply_symm_apply _

def multiply (F G : ℤ[X]) : Single F →+ Single F :=
  AddMonoidHom.mk' (fun x => mkSingle F G * x) (fun _ _ => mul_add _ _ _)

def productMatrix {F : ℤ[X]} {k : ℕ} (mo : F.Monic) (deg : F.natDegree=k) (G : ℤ[X]) :=
  let e := coordinates mo deg
  LinearMap.toMatrix' ((e.symm.toAddMonoidHom.comp (multiply F G)).comp
    e.toAddMonoidHom).toIntLinearMap

theorem product_spec {F : ℤ[X]} {k : ℕ} (mo : F.Monic) (deg : F.natDegree=k) (G : ℤ[X]) :
    Factors (productMatrix mo deg G).mulVec (multiply F G) ∧
    Factors (multiply F G) (productMatrix mo deg G).mulVec := by
  let e := coordinates mo deg
  have eq (x : VectorZ k) : (productMatrix mo deg G).mulVec x =
      e.symm (multiply F G (e x)) := LinearMap.toMatrix'_mulVec _ _
  exact ⟨⟨e.symm.toAddMonoidHom,e.toAddMonoidHom,eq⟩,
    ⟨e.toAddMonoidHom,e.symm.toAddMonoidHom,fun y => by
      change _ = e ((productMatrix _ _ _).mulVec (e.symm y))
      rw [eq,e.apply_symm_apply,e.apply_symm_apply]⟩⟩

/-- Split off the common monic factor on both sides of multiplication.
Dividing the output by Z and reducing the input modulo F gives the
smaller multiplication operator. -/
theorem reduced_factors (F G Z : ℤ[X]) (hf : F.Monic) (hz : Z.Monic) :
    Factors (multiply (Z*F) (Z*G)) (multiply F G) ∧
    Factors (multiply F G) (multiply (Z*F) (Z*G)) := by
  let f := mkSingle F
  let g := mkSingle (Z*F)
  let r := repSingle F hf
  let s := repSingle (Z*F) (hz.mul hf)
  have a (x : Single F) : f (r x) = x := rep_eq _ _ _
  have b (x : Single (Z*F)) : g (s x) = x := rep_eq _ _ _
  let i : Single F →+ Single (Z*F) :=
    AddMonoidHom.mk' (fun x => g (Z * r x)) (by intro x y; rw [map_add,mul_add,map_add])
  let q : Single (Z*F) →+ Single F := f.toAddMonoidHom.comp s
  let j : Single F →+ Single (Z*F) := g.toAddMonoidHom.comp r
  let d : Single (Z*F) →+ Single F :=
    AddMonoidHom.mk' (fun x => f ((s x) /ₘ Z)) (by intro x y; rw [map_add,add_divByMonic,map_add])
  have ins (P : ℤ[X]) : i (f P) = g (Z*P) := by
    change g (Z*r (f P)) = _
    rw [← sub_eq_zero,← map_sub,← mul_sub]
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
    apply mul_dvd_mul_left
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
    change f _ = 0
    rw [map_sub,a,sub_self]
  have out (P : ℤ[X]) : d (g (Z*P)) = f P := by
    have h : Z*F ∣ s (g (Z*P))-Z*P := by
      apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
      change g _ = 0
      rw [map_sub,b,sub_self]
    change f (s (g (Z*P)) /ₘ Z) = f P
    rw [← sub_eq_zero,← map_sub]
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
    obtain ⟨u,hu⟩ := h
    have he := congrArg (fun v => v /ₘ Z) hu
    rw [sub_divByMonic,mul_divByMonic_cancel_left _ hz,mul_assoc,
      mul_divByMonic_cancel_left _ hz] at he
    exact ⟨u,he⟩
  constructor
  · refine ⟨i,q,fun x => ?_⟩
    change g (Z*G)*x = i (f G * f (s x))
    rw [← map_mul,ins,← mul_assoc Z G,map_mul g (Z*G),b]
  · refine ⟨d,j,fun x => ?_⟩
    change f G*x = d (g (Z*G)*g (r x))
    rw [← map_mul,mul_assoc,out,map_mul,a]

end Monic

section Words
variable {n : ℕ} [NeZero n]

def ofFin (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := i.val
  invFun i := ⟨i.val,ZMod.val_lt _⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])
  right_inv i := ZMod.natCast_zmod_val i

def reverseWord (n : ℕ) [NeZero n] : (ZMod n → ℤ) ≃+ VectorZ n where
  toFun x i := x (-ofFin n i)
  invFun v i := v ((ofFin n).symm (-i))
  left_inv x := by funext; simp
  right_inv v := by funext; simp
  map_add' _ _ := rfl

def cyclic (n : ℕ) [NeZero n] : (ZMod n → ℤ) ≃+ Single (spatial ℤ n) :=
  (reverseWord n).trans (coordinates (monic_spatial ℤ)
    (by simpa [spatial] using natDegree_X_pow_sub_C (n := n) (1:ℤ)))

theorem cyclic_sum (x : ZMod n → ℤ) :
    let q := mkSingle (spatial ℤ n)
    cyclic n x = ∑ i : ZMod n, q (Polynomial.C (x (-i))) * q X ^ i.val := by
  let q := mkSingle (spatial ℤ n)
  change q (MonicExtension.low (reverseWord n x)) = ∑ i : ZMod n, _
  rw [MonicExtension.low,map_sum,← (ofFin n).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow]
  have hv : (ofFin n i).val = i.val := congrArg Fin.val ((ofFin n).symm_apply_apply i)
  simp only [hv]
  rfl

theorem cyclic_step (x : ZMod n → ℤ) :
    cyclic n (integerStep x) = (1+mkSingle (spatial ℤ n) X) * cyclic n x := by
  let q := mkSingle (spatial ℤ n)
  have hx : q X ^ n = 1 := by
    rw [← map_pow,← map_one q,← sub_eq_zero,← map_sub]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  have turn (i : ZMod n) : q X ^ (i+1).val = q X ^ i.val * q X := by
    have h := Orbit.eval_pow hx (i.val+1)
    rwa [Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_one,pow_succ] at h
  simp only [cyclic_sum,integerStep,map_add,add_mul,Finset.sum_add_distrib,one_mul]
  apply congrArg (_+·)
  rw [← Equiv.sum_comp (Equiv.addRight (1:ZMod n)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change q (Polynomial.C (x (-(i+1)+1))) * q X ^ (i+1).val = _
  rw [turn,show -(i+1)+1 = -i by ring]
  change _ = q X * (q (Polynomial.C (x (-i))) * q X ^ i.val)
  ring

theorem word_factors (d : ℕ) :
    let A := fun x : ZMod n → ℤ => integerStep^[d] x - x
    let B := multiply (spatial ℤ n) (temporal ℤ d)
    Factors A B ∧ Factors B A := by
  let q := mkSingle (spatial ℤ n)
  have h (x : ZMod n → ℤ) (t : ℕ) :
      cyclic n (integerStep^[t] x) = (1+q X)^t * cyclic n x := by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply',cyclic_step,ih,pow_succ',mul_assoc]
  have eq (x : ZMod n → ℤ) : cyclic n (integerStep^[d] x - x) =
      multiply (spatial ℤ n) (temporal ℤ d) (cyclic n x) := by
    change _ = q ((1+X)^d-1) * cyclic n x
    rw [map_sub,h,map_sub,map_pow,map_add,map_one,sub_mul,one_mul]
  let e := cyclic n
  refine ⟨⟨e.symm.toAddMonoidHom,e.toAddMonoidHom,fun x => ?_⟩,
    ⟨e.toAddMonoidHom,e.symm.toAddMonoidHom,fun x => ?_⟩⟩
  · exact e.injective ((eq x).trans (e.apply_symm_apply _).symm)
  · have he := eq (e.symm x)
    rw [show cyclic n (e.symm x) = x from e.apply_symm_apply _] at he
    exact he.symm

end Words

section Resultants

variable {n d k z : ℕ}

def reducedF (n d : ℕ) := spatial ℤ n /ₘ common ℤ n d
def reducedG (n d : ℕ) := temporal ℤ d /ₘ common ℤ n d

theorem spatial_eq (n d : ℕ) : spatial ℤ n = common ℤ n d * reducedF n d := by
  unfold reducedF
  obtain ⟨f,h⟩ := (common_dvd ℤ n d).1
  rw [h,mul_divByMonic_cancel_left _ (common_monic _ _ _)]

theorem temporal_eq (n d : ℕ) : temporal ℤ d = common ℤ n d * reducedG n d := by
  unfold reducedG
  obtain ⟨f,h⟩ := (common_dvd ℤ n d).2
  rw [h,mul_divByMonic_cancel_left _ (common_monic _ _ _)]

theorem reduced_monic (n d : ℕ) [NeZero n] : (reducedF n d).Monic :=
  (common_monic ℤ n d).of_mul_monic_left (by rw [← spatial_eq]; exact monic_spatial _)

/-- The resultant of a monic F and G, using the determinant of
multiplication by G on the power basis modulo F. -/
def monicResultant (F G : ℤ[X]) (mo : F.Monic) : ℤ :=
  (productMatrix mo rfl G).det

theorem diagonal_rank [NeZero n] [NeZero d] (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0)) :
    z = (common ℤ n d).natDegree ∧ (reducedF n d).natDegree = k := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (n+d+3)
  have hb : n.Coprime p := (h.coprime_iff_not_dvd.mpr (fun hdv => by
    have := Nat.le_of_dvd (NeZero.pos n) hdv
    omega)).symm
  have ht : d.Coprime p := (h.coprime_iff_not_dvd.mpr (fun hdv => by
    have := Nat.le_of_dvd (NeZero.pos d) hdv
    omega)).symm
  have co := OddReturn.base_of_smith h
    (BinaryReturn.return_smith_of_profile h (diagonal_profile h diag))
  have cnt := infinite_count h (by omega) hb ht co
  have he : (List.map (exponent p) (List.ofFn a)).count none = 0 := by
    rw [List.count_eq_zero]
    intro e
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp e
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    simp [exponent,pos] at eq
  rw [List.count_filter (by decide),List.map_append,List.count_append,he,
    List.map_replicate,List.count_replicate] at cnt
  have hz : z = (common ℤ n d).natDegree := by
    rw [common_degree]
    simpa [exponent] using cnt
  have len := diag.1
  rw [List.length_append,List.length_ofFn,List.length_replicate] at len
  have eq : (spatial ℤ n).natDegree = n := by
    simpa [spatial] using natDegree_X_pow_sub_C (n := n) (1:ℤ)
  rw [spatial_eq n d,(common_monic _ _ _).natDegree_mul (reduced_monic n d)] at eq
  exact ⟨hz,by omega⟩

theorem resultant_product [NeZero n] [NeZero d] (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0)) :
    (monicResultant (reducedF n d) (reducedG n d) (reduced_monic n d)).natAbs = ∏ i, a i := by
  have len := (diagonal_rank a pos diag).2
  subst k
  obtain ⟨ad,da⟩ := diagonal_factors a diag
  obtain ⟨aw,wa⟩ := word_factors (n := n) d
  rw [spatial_eq n d,temporal_eq n d] at aw wa
  obtain ⟨wb,bw⟩ := reduced_factors _ (reducedG n d) _ (reduced_monic n d) (common_monic ℤ n d)
  obtain ⟨mb,bm⟩ := product_spec (reduced_monic n d) rfl (reducedG n d)
  have f := det_divides _ _ (mb.trans (bw.trans (wa.trans ad)))
  have g := det_divides _ _ (da.trans (aw.trans (wb.trans bm)))
  have e := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr g) (Int.natAbs_dvd_natAbs.mpr f)
  simpa [monicResultant,Matrix.det_diagonal,Int.natAbs_prod] using e

/-- Recover the integer diagonal using only the primes supplied by the
reduced resultant and the modular profiles at those primes. -/
theorem integer_reconstruction [NeZero n] [NeZero d] (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (ordered : ∀ i j, i < j → a i ∣ a j)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0))
    (E : ℕ → List (Option ℕ)) (he : ∀ p, p.Prime → Profile p n d (E p)) :
    let F := reducedF n d
    let G := reducedG n d
    let R := (monicResultant F G (reduced_monic n d)).natAbs
    R ≠ 0 ∧ rebuild R F.natDegree (common ℤ n d).natDegree E =
      List.ofFn a ++ List.replicate z 0 := by
  have h := resultant_product a pos diag
  obtain ⟨hz,hk⟩ := diagonal_rank a pos diag
  dsimp only
  rw [h,hk,← hz]
  exact ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => pos i),reconstruct a pos ordered diag E he⟩

end Resultants

theorem all_profiles {p n d : ℕ} (hp : p.Prime) [NeZero n] [NeZero d] :
    Profile p n d (table p n d) := by
  have ex : ∃ xs, Actual p n d xs := by
    by_cases h : p = 2
    · subst p
      obtain ⟨len,pres,_⟩ := BinaryReturn.binary_return (NeZero.pos n) (NeZero.pos d)
      refine ⟨_,⟨len,fun a => ?_⟩,BinaryReturn.return_limit_smith pres⟩
      have e : Nat.card {x : Word (2^a) n // step^[d] x - x = 0} = fixedCount (2^a) n d :=
        Nat.card_congr (Equiv.subtypeEquivRight fun x => sub_eq_zero)
      rw [one_mul]
      exact e.symm.trans (smith_kernel_card hp.pos (pres.level a).forget)
    · obtain ⟨⟨C,hc⟩,res⟩ := OddReturn.integral_odd_return hp h (NeZero.pos n) (NeZero.pos d)
      exact ⟨_,(res C hc).2⟩
  rw [table,dite_eq_left ex]
  exact ex.choose_spec.1

theorem integer_formula {n d k z : ℕ} [NeZero n] [NeZero d]
    (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0) (ordered : ∀ i j, i < j → a i ∣ a j)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0)) :
    let F := reducedF n d
    let G := reducedG n d
    let R := (monicResultant F G (reduced_monic n d)).natAbs
    R ≠ 0 ∧ rebuild R F.natDegree (common ℤ n d).natDegree (fun p => table p n d) =
      List.ofFn a ++ List.replicate z 0 :=
  integer_reconstruction a pos ordered diag _ (fun _ hp => all_profiles hp)

end
end Ducci.BaseRecovery
