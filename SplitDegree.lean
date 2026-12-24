module
public import GridTower
@[expose] public section
namespace Ducci.Grid.Tower

open Function Polynomial
variable {p b t d : ℕ} (T : Tower p)

theorem residue_size (hp : p.Prime) : Nat.card (T.R 1) = p^T.f := by
  let _ : NeZero (p^1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (T.e 1).toEquiv,Nat.card_fun,Nat.card_fin,
    Nat.card_eq_fintype_card,ZMod.card,pow_one]

section
variable {K : Type} [Field K]

theorem root_bound {P : K[X]} (nz : P ≠ 0) (v : Fin b → K)
    (inj : Injective v) (roots : ∀ i, P.eval (v i) = 0) : b ≤ P.natDegree := by
  classical
  by_contra! small
  apply nz
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P (Finset.univ.image v)
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact roots j
  rwa [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

/-- A divisor of a polynomial having a full set of distinct roots
also has a full set of distinct roots. -/
theorem divisor_roots (F P : K[X]) (nz : F ≠ 0) (dvd : P ∣ F)
    (v : Fin F.natDegree → K) (inj : Injective v) (roots : ∀ i, F.eval (v i) = 0) :
    ∃ z : Fin P.natDegree → K, Injective z ∧ ∀ i, P.eval (z i) = 0 := by
  classical
  obtain ⟨Q,rfl⟩ := dvd
  obtain ⟨np,nq⟩ := mul_ne_zero_iff.mp nz
  have sub : Finset.univ.image v ⊆ P.roots.toFinset ∪ Q.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_union,Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots np,
      mem_roots nq,IsRoot,IsRoot,← mul_eq_zero,← eval_mul]
    exact roots i
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,
    natDegree_mul np nq] at le
  have place : P.roots.toFinset.card = P.natDegree := by
    have h := (Multiset.toFinset_card_le _).trans (card_roots' Q)
    have g := (Multiset.toFinset_card_le _).trans (card_roots' P)
    omega
  let e := (Finset.equivFinOfCardEq place).symm
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => (mem_roots np).mp (Multiset.mem_toFinset.mp (e i).property)⟩

theorem roots_in_field [Finite K] [NeZero b] :
    Nonempty (Roots K b) ↔ b ∣ Nat.card K - 1 := by
  classical
  let n := Nat.card K - 1
  have hn : n = Nat.card Kˣ := (Nat.card_units K).symm
  have pos : 0 < n := hn.symm ▸ Nat.card_pos
  have pow (u : Kˣ) : (u : K)^n = 1 := by
    rw [orderOf_dvd_iff_pow_eq_one.symm,orderOf_units,hn]
    exact orderOf_dvd_natCard _
  constructor
  · rintro ⟨z⟩
    change b ∣ n
    have inj : Injective z.val := by
      intro i j e
      by_contra h
      exact (z.separated i j h).ne_zero (sub_eq_zero.mpr e)
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra h
    have low := root_bound (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero h) (1:K)) z.val inj
      (fun i => by
        have nz : z.val i ≠ 0 := by
          intro e
          simpa [e,zero_pow (NeZero.ne b)] using z.pow_eq_one i
        have e : z.val i ^ n = 1 := pow (Units.mk0 _ nz)
        rw [← Nat.mod_add_div n b,pow_add,pow_mul,z.pow_eq_one,one_pow,mul_one] at e
        rw [eval_sub,eval_X_pow,eval_C,e,sub_self])
    rw [natDegree_X_pow_sub_C] at low
    exact (Nat.mod_lt n (NeZero.pos b)).not_ge low
  · intro h
    let F := X^n - Polynomial.C (1:K)
    let P := X^b - Polynomial.C (1:K)
    have dv : P ∣ F := by
      change b ∣ n at h
      obtain ⟨k,hk⟩ := h
      unfold P F
      rw [hk,pow_mul,map_one]
      simpa using sub_dvd_pow_sub_pow (X^b : K[X]) 1 k
    let _ := Fintype.ofFinite Kˣ
    have len : Fintype.card Kˣ = F.natDegree := by
      rw [← Nat.card_eq_fintype_card,← hn]
      exact (natDegree_X_pow_sub_C _).symm
    let e := (Fintype.equivFinOfCardEq len).symm
    obtain ⟨v,inj,hv⟩ := divisor_roots F P (X_pow_sub_C_ne_zero pos _) dv
      (fun i => (e i : K)) (Units.val_injective.comp e.injective)
      (fun i => by unfold F; rw [eval_sub,eval_X_pow,eval_C,pow,sub_self])
    have size : P.natDegree = b := natDegree_X_pow_sub_C _
    refine ⟨⟨fun i => v (Fin.cast size.symm i),?_,?_⟩⟩
    · intro i
      have hi := hv (Fin.cast size.symm i)
      simpa only [P,eval_sub,eval_X_pow,eval_C,sub_eq_zero] using hi
    · intro i j h
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        (fun he => h (Fin.cast_injective size.symm (inj he))))
end

theorem roots_iff_degree (hp : p.Prime) [NeZero b] :
    Nonempty (Roots (T.R 1) b) ↔ b ∣ p^T.f - 1 := by
  let _ := T.field.toField
  let _ := Nat.finite_of_card_ne_zero (by
    rw [T.residue_size hp]; exact pow_ne_zero _ hp.ne_zero : Nat.card (T.R 1) ≠ 0)
  rw [roots_in_field,T.residue_size hp]

theorem two_orders (hp : p.Prime) [NeZero b] [NeZero t] :
    (Nonempty (Roots (T.R 1) b) ∧ Nonempty (Roots (T.R 1) t)) ↔
      b ∣ p^T.f - 1 ∧ t ∣ p^T.f - 1 := by
  rw [T.roots_iff_degree hp,T.roots_iff_degree hp]

theorem order_condition (hp : p.Prime) (d b : ℕ) :
    b ∣ p^d - 1 ↔ orderOf (p : ZMod b) ∣ d := by
  rw [orderOf_dvd_iff_pow_eq_one,← Nat.cast_pow,← Nat.cast_one (R := ZMod b),eq_comm,
    ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (pow_pos hp.pos d)]

theorem degree_criterion (hp : p.Prime) [NeZero b] [NeZero t] :
    (Nonempty (Roots (T.R 1) b) ∧ Nonempty (Roots (T.R 1) t)) ↔
      orderOf (p : ZMod b) ∣ T.f ∧ orderOf (p : ZMod t) ∣ T.f := by
  rw [T.two_orders hp,order_condition hp,order_condition hp]

theorem degree_one (hp : p.Prime) :
    Nonempty (Roots (T.R 1) 1) ∧ orderOf (p : ZMod 1) = 1 :=
  ⟨(T.roots_iff_degree hp).mpr (one_dvd _),orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)⟩

theorem common_degree (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, orderOf (p : ZMod b) ∣ S.f ∧ orderOf (p : ZMod t) ∣ S.f ∧
      Nonempty (Roots (S.R 1) b) ∧ Nonempty (Roots (S.R 1) t) := by
  obtain ⟨S,u⟩ := exists_grid hp hb ht
  exact ⟨S,((S.degree_criterion hp).mp u).1,((S.degree_criterion hp).mp u).2,u⟩

/-! Realizing a prescribed positive degree, using only the monic extensions
and splitting construction from GridTower. -/
section
variable {K : Type} [Field K]

theorem avoiding_polynomial (hp : p.Prime) (n : ℕ) :
    ∃ P : K[X], P ≠ 0 ∧ P.natDegree < p^(n+1)-1 ∧
      ∀ i : ℕ, 0 < i → i ≤ n → ∀ x : K, x^(p^i-1) = 1 → P.eval x = 0 := by
  induction n with
  | zero =>
    exact ⟨1,one_ne_zero,by rw [natDegree_one]; exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) hp.one_lt),
      fun _ h h' => by omega⟩
  | succ n ih =>
    obtain ⟨P,hP,len,ev⟩ := ih
    have pos := Nat.one_lt_pow (Nat.succ_ne_zero n) hp.one_lt
    have nz := X_pow_sub_C_ne_zero (Nat.sub_pos_of_lt pos) (1:K)
    refine ⟨P * (X^(p^(n+1)-1) - Polynomial.C 1),mul_ne_zero hP nz,?_,?_⟩
    · rw [natDegree_mul hP nz,natDegree_X_pow_sub_C,pow_succ p (n+1)]
      change P.natDegree + (p^(n+1)-1) < p^(n+1)*p-1
      have le := Nat.mul_le_mul_left (p^(n+1)) hp.two_le
      omega
    · intro i hi le x eq
      rw [eval_mul]
      rcases le.eq_or_lt with h|h
      · subst i
        rw [eval_sub,eval_X_pow,eval_C,eq,sub_self,mul_zero]
      rw [ev i hi (by omega) x eq,zero_mul]

theorem full_orbit (hp : p.Prime) (hz : (p:K) = 0) (hd : 0 < d)
    (z : Roots K (p^d-1)) :
    ∃ x : K, x^(p^d) = x ∧ Injective (fun i : Fin d => x^(p^i.val)) := by
  have q := Nat.one_lt_pow hd.ne' hp.one_lt
  have inj : Injective z.val := by
    intro i j e
    by_contra h
    exact (z.separated i j h).ne_zero (sub_eq_zero.mpr e)
  obtain ⟨P,hP,len,ev⟩ := avoiding_polynomial (K := K) hp (d-1)
  rw [Nat.sub_add_cancel hd] at len
  obtain ⟨a,ha⟩ : ∃ i, P.eval (z.val i) ≠ 0 := by
    by_contra! h
    exact len.not_ge (root_bound hP z.val inj h)
  let x := z.val a
  have hx : x^(p^d-1) = 1 := z.pow_eq_one a
  have xn : x ≠ 0 := by
    intro e
    simp [e,zero_pow (Nat.sub_pos_of_lt q).ne'] at hx
  have avoid (i : ℕ) (hi : 0 < i) (lt : i < d) (eq : x^(p^i) = x) : False := by
    apply ha
    apply ev i hi (by omega)
    apply mul_right_cancel₀ xn
    rw [← pow_succ,Nat.sub_add_cancel (pow_pos hp.pos i),eq,one_mul]
  have distinct {i j : ℕ} (lt : i < j) (le : j < d) (eq : x^(p^i) = x^(p^j)) : False := by
    apply avoid (j-i) (by omega) (by omega)
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (pow_ne_zero i hp.ne_zero)).mp
    rw [prime_difference_power hp hz,← pow_mul,← pow_add,Nat.sub_add_cancel lt.le,eq,sub_self]
  refine ⟨x,?_,?_⟩
  · conv => lhs; arg 2; rw [← Nat.sub_add_cancel (pow_pos hp.pos d)]
    rw [pow_succ,hx,one_mul]
  · intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (distinct h j.isLt e).elim
    · exact Fin.ext h
    exact (distinct h i.isLt e.symm).elim

theorem orbit_polynomial (hp : p.Prime) (hz : (p:K) = 0) (hd : 0 < d)
    (x : K) (close : x^(p^d) = x) :
    ∃ P : K[X], P.Monic ∧ P.natDegree = d ∧ P.IsRoot x ∧
      ∀ j, P.coeff j = P.coeff j ^ p := by
  let σ : K →+* K := {
    toFun := fun a => a^p
    map_one' := one_pow _
    map_mul' := fun a b => mul_pow a b p
    map_zero' := zero_pow hp.ne_zero
    map_add' := prime_sum_power hp hz }
  let f := fun i : ℕ => X-Polynomial.C (x^(p^i))
  let P := ∏ i ∈ Finset.range d, f i
  have mon (i : ℕ) (_ : i ∈ Finset.range d) : (f i).Monic := monic_X_sub_C _
  refine ⟨P,monic_prod_of_monic _ f mon,?_,?_,?_⟩
  · rw [show P = ∏ i ∈ Finset.range d, f i from rfl,natDegree_prod_of_monic _ f mon]
    simp only [f,natDegree_X_sub_C,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]
  · have dv := Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hd)
    apply dvd_iff_isRoot.mp
    simpa [f,P] using dv
  · have step (i : ℕ) : (f i).map σ = f (i+1) := by
      simp only [f,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,pow_succ,pow_mul]
      rfl
    have last : f d = f 0 := by simp only [f,close,pow_zero,pow_one]
    have eq : P.map σ = P := by
      unfold P
      rw [Polynomial.map_prod]
      simp only [step]
      have e := Finset.prod_range_succ' f d
      rw [Finset.prod_range_succ,last] at e
      exact mul_right_cancel₀ (mon 0 (Finset.mem_range.mpr hd)).ne_zero e.symm
    intro j
    have e := (coeff_map (p := P) σ j).symm
    rw [eq] at e
    exact e.symm
end

section
variable {F K : Type} [Field F] [Field K]

theorem orbit_irreducible (hp : p.Prime) (hz : (p:K) = 0)
    (φ : F →+* K) (fixed : ∀ c, φ c = (φ c)^p)
    (hd : 0 < d) (x : K) (inj : Injective (fun i : Fin d => x^(p^i.val)))
    (P : F[X]) (deg : P.natDegree = d) (root : (P.map φ).IsRoot x) : Irreducible P := by
  let σ : K →+* K := {
    toFun := fun a => a^p
    map_one' := one_pow _
    map_mul' := fun a b => mul_pow a b p
    map_zero' := zero_pow hp.ne_zero
    map_add' := prime_sum_power hp hz }
  have same : σ.comp φ = φ := RingHom.ext (fun c => (fixed c).symm)
  have bound (Q : F[X]) (nonzero : Q ≠ 0) (hx : (Q.map φ).eval x = 0) :
      d ≤ Q.natDegree := by
    have all (i : ℕ) : (Q.map φ).eval (x^(p^i)) = 0 := by
      induction i with
      | zero => simpa using hx
      | succ i ih =>
        rw [pow_succ,pow_mul]
        have e := eval_map_apply (p := Q.map φ) σ (x^(p^i))
        rw [Polynomial.map_map,same,ih,map_zero] at e
        exact e
    rw [← natDegree_map (p := Q) φ]
    exact root_bound (fun h => nonzero (Polynomial.map_injective φ φ.injective (by
      rw [h,Polynomial.map_zero]))) _ inj (fun i => all i.val)
  refine irreducible_iff.mpr ⟨fun h => hd.ne' (deg.symm.trans (natDegree_eq_zero_of_isUnit h)),?_⟩
  intro A B eq
  have nz : A*B ≠ 0 := by
    rw [← eq]
    intro e
    rw [e,natDegree_zero] at deg
    exact hd.ne deg
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
  rw [eq,natDegree_mul a b] at deg
  rw [eq,Polynomial.map_mul,IsRoot,eval_mul,mul_eq_zero] at root
  rcases root with h|h
  · have := bound A a h
    exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree b,
      show B.natDegree = 0 by omega,Nat.cast_zero]))
  · have := bound B b h
    exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree a,
      show A.natDegree = 0 by omega,Nat.cast_zero]))
end

open MonicExtension

theorem irreducible_degree (hp : p.Prime) (hd : 0 < d) :
    ∃ c : Fin d → (prime hp).R 1, Irreducible (relation c) := by
  have q := Nat.one_lt_pow hd.ne' hp.one_lt
  let _ : NeZero (p^d-1) := ⟨(Nat.sub_pos_of_lt q).ne'⟩
  have tame : Nat.Coprime (p^d-1) p :=
    Nat.Coprime.of_dvd_right (dvd_pow_self p hd.ne')
      ((Nat.coprime_self_sub_right q.le).mpr (Nat.coprime_one_right _)).symm
  obtain ⟨S,_,⟨z⟩⟩ := (prime hp).split_order hp tame
  let _ := S.field.toField
  let _ := (prime hp).field.toField
  obtain ⟨x,close,inj⟩ := full_orbit hp (S.residue_p_zero hp) hd z
  obtain ⟨P,mon,deg,root,coeff⟩ := orbit_polynomial hp (S.residue_p_zero hp) hd x close
  let e : (prime hp).R 1 ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  let φ := (S.residueScalar hp).comp e.toRingHom
  have fixed (a : (prime hp).R 1) : φ a = (φ a)^p := S.scalar_pow hp (e a)
  choose c hc using fun i : Fin d => (S.frobenius_fixed hp _).mp (coeff i.val)
  let v := fun i : Fin d => e.symm (c i)
  have h (i : Fin d) : φ (v i) = P.coeff i.val :=
    (congrArg (S.residueScalar hp) (e.apply_symm_apply (c i))).trans (hc i)
  have recover (H : P.natDegree = d) :
      relation (fun i : Fin d => P.coeff i.val) = P := by
    subst d
    exact monic_to_relation P mon
  have eq : (relation v).map φ = P := by
    rw [map_relation]
    simpa only [h] using recover deg
  refine ⟨v,orbit_irreducible hp (S.residue_p_zero hp) φ fixed hd x inj _ ?_ ?_⟩
  · rw [← natDegree_map (p := relation v) φ,eq,deg]
  · rwa [eq]

theorem prescribed_degree (hp : p.Prime) (hd : 0 < d) :
    ∃ S : Tower p, S.f = d := by
  obtain ⟨v,irr⟩ := irreducible_degree hp hd
  obtain ⟨c,hc,co⟩ := (prime hp).lift_coefficients hp v
  have ir : Irreducible (relation (c 1)) := hc.symm ▸ irr
  exact ⟨(prime hp).extend hd c co ir,Nat.mul_one d⟩

/-- Every positive common multiple of the two orders can be used.
For a modulus equal to one the corresponding order is one. -/
theorem splitting_degree (hp : p.Prime) (hd : 0 < d) [NeZero b] [NeZero t] :
    (∃ S : Tower p, S.f = d ∧
      Nonempty (Roots (S.R 1) b) ∧ Nonempty (Roots (S.R 1) t)) ↔
      orderOf (p : ZMod b) ∣ d ∧ orderOf (p : ZMod t) ∣ d := by
  constructor
  · rintro ⟨S,rfl,h⟩
    exact (S.degree_criterion hp).mp h
  · intro h
    obtain ⟨S,e⟩ := prescribed_degree hp hd
    exact ⟨S,e,(S.degree_criterion hp).mpr (e.symm ▸ h)⟩

end Ducci.Grid.Tower
