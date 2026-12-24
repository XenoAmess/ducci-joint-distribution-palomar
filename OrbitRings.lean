module
public import GridTower
public import LiftRealization
@[expose] public section

namespace Ducci.Grid.Orbit
noncomputable section

variable {R L : Type} [CommRing R] [Field L] {p : ℕ}

/-- The subring approximable at each p-adic precision by the same generators. -/
def completed (p : ℕ) (A : Subring R) : Subring R where
  carrier := {u | ∀ n : ℕ, ∃ v ∈ A, (p:R)^n ∣ u-v}
  one_mem' n := ⟨1,A.one_mem,by simp⟩
  zero_mem' n := ⟨0,A.zero_mem,by simp⟩
  add_mem' := by
    intro a b ha hb n
    obtain ⟨x,hx,u⟩ := ha n
    obtain ⟨y,hy,v⟩ := hb n
    refine ⟨x+y,A.add_mem hx hy,?_⟩
    rw [show a+b-(x+y) = a-x+(b-y) by ring]
    exact dvd_add u v
  neg_mem' := by
    intro a ha n
    obtain ⟨x,hx,u⟩ := ha n
    refine ⟨-x,A.neg_mem hx,?_⟩
    rwa [show -a- -x = -(a-x) by ring, dvd_neg]
  mul_mem' := by
    intro a b ha hb n
    obtain ⟨x,hx,u⟩ := ha n
    obtain ⟨y,hy,v⟩ := hb n
    refine ⟨x*y,A.mul_mem hx hy,?_⟩
    rw [show a*b-x*y = (a-x)*b+(b-y)*x by ring]
    exact dvd_add (dvd_mul_of_dvd_left u _) (dvd_mul_of_dvd_left v _)

theorem sub_completed (p : ℕ) (A : Subring R) : A ≤ completed p A :=
  fun x hx _ => ⟨x,hx,by simp⟩

variable {α : Type} [Finite α] (σ : α → α) (G : Set (α → R))
variable [domainR : IsDomain R] (hp : p.Prime) (nz : (p:R) ≠ 0)
  (φ : R →+* L) (ker : ∀ z, φ z = 0 ↔ (p:R) ∣ z)
  (perm : Function.Injective σ)
  (gen : ∀ v ∈ G, ∀ i, v (σ i) = v i ^ p)

include hp nz ker perm gen in
theorem approx_div (A : Subring R) (mem : ∀ v ∈ Subring.closure G, ∀ i, v i ∈ A)
    (v : α → R) (hv : v ∈ Subring.closure G) (n : ℕ) (i : α)
    (z : R) (eq : v i = p*z) :
    ∃ w ∈ A, (p:R)^n ∣ z-w := by
  obtain ⟨w,hw,step⟩ := correction σ G hp gen v hv
  induction n generalizing i z with
  | zero => exact ⟨0,A.zero_mem,by simp⟩
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective perm i
    have hz : φ (v (σ j)) = 0 := (ker _).mpr ⟨_,eq⟩
    have pz : φ p = 0 := (ker _).mpr (dvd_refl _)
    rw [step,map_add,map_pow,map_mul,pz,zero_mul,add_zero] at hz
    obtain ⟨y,hy⟩ := (ker _).mp (eq_zero_of_pow_eq_zero hz)
    obtain ⟨a,ha,err⟩ := ih j y hy
    have e : z = (v j)^(p-1)*y + w j := by
      apply mul_left_cancel₀ nz
      rw [← eq,step,mul_add,add_left_inj]
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hp.pos]
      rw [pow_succ,hy]
      ring
    refine ⟨v j^(p-1)*a + w j,A.add_mem (A.mul_mem (A.pow_mem (mem v hv j) _) ha)
      (mem w hw j),?_⟩
    rw [e,add_sub_add_right_eq_sub,← mul_sub,pow_succ']
    exact mul_dvd_mul ((show (p:R) ∣ v j from ⟨_,hy⟩).trans
      (dvd_pow_self _ (by have := hp.two_le; omega))) err

include hp nz ker perm gen in
theorem saturated (A : Subring R) (mem : ∀ v ∈ Subring.closure G, ∀ i, v i ∈ A)
    (full : ∀ u ∈ A, ∃ v ∈ Subring.closure G, ∃ i, v i = u) (z : R)
    (hz : (p:R)*z ∈ completed p A) : z ∈ completed p A := by
  intro n
  obtain ⟨u,hu,t⟩ := hz (n+1)
  obtain ⟨v,hv,i,rfl⟩ := full u hu
  have d := dvd_sub (show (p:R) ∣ p*z from dvd_mul_right _ _) ((dvd_pow_self _ n.succ_ne_zero).trans t)
  rw [sub_sub_cancel] at d
  obtain ⟨a,ha⟩ := d
  obtain ⟨x,hx,e⟩ := approx_div σ G hp nz φ ker perm gen A mem v hv n i a ha
  rw [ha,← mul_sub,pow_succ',mul_dvd_mul_iff_left nz] at t
  refine ⟨x,hx,?_⟩
  simpa using dvd_add t e

include hp nz ker in
theorem pair_saturated {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {x y : R} (hx : x^b = 1) (hy : y^t = 1) (z : R)
    (hz : (p:R)*z ∈ completed p (Subring.closure {x,y})) :
    z ∈ completed p (Subring.closure {x,y}) := by
  let m := b*t
  let A := Subring.closure ({x,y} : Set R)
  let X : ZMod m → R := fun i => x^i.val
  let Y : ZMod m → R := fun i => y^i.val
  let H : Set (ZMod m → R) := {X,Y}
  let s : ZMod m → ZMod m := fun i => p*i
  have px : x^m = 1 := by rw [show m=b*t from rfl,pow_mul,hx,one_pow]
  have py : y^m = 1 := by rw [show m=b*t from rfl,Nat.mul_comm,pow_mul,hy,one_pow]
  have perm : Function.Injective s := fun _ _ h =>
    ((ZMod.isUnit_iff_coprime p m).mpr (hb.mul_left ht).symm).mul_left_cancel h
  have gen : ∀ v ∈ H, ∀ i, v (s i) = v i ^ p := by
    intro v hv i
    rcases (show v = X ∨ v = Y from hv) with rfl | rfl
    · exact power_shift px p i
    · exact power_shift py p i
  apply saturated s H hp nz φ ker perm gen A _ _ z hz
  · intro v hv i
    have h : Subring.closure H ≤ A.comap (Pi.evalRingHom _ i) := by
      rw [Subring.closure_le]
      intro f hf
      rcases (show f = X ∨ f = Y from hf) with rfl | rfl
      · exact A.pow_mem (Subring.subset_closure (show x ∈ ({x,y} : Set R) from Or.inl rfl)) _
      · exact A.pow_mem (Subring.subset_closure (show y ∈ ({x,y} : Set R) from Or.inr rfl)) _
    exact h hv
  · intro u hu
    have h : A ≤ (Subring.closure H).map (Pi.evalRingHom _ 1) := by
      apply Subring.closure_le.mpr
      intro f hf
      rcases (show f = x ∨ f = y from hf) with he | he <;> subst f
      · exact ⟨X,Subring.subset_closure (show X ∈ H from Or.inl rfl),
          show X 1 = x by simpa [X] using eval_pow px 1⟩
      · exact ⟨Y,Subring.subset_closure (show Y ∈ H from Or.inr rfl),
          show Y 1 = y by simpa [Y] using eval_pow py 1⟩
    obtain ⟨v,hv,e⟩ := h hu
    exact ⟨v,hv,1,e⟩

open LiftRealization

def small (x y : L) : Subring L := Subring.closure {x,y}

theorem small_field [Finite L] (x y : L) : IsField (small x y) := by
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro a ha
  exact Finite.surjective_of_injective (f := fun b => a*b) (fun _ _ h => mul_left_cancel₀ ha h) 1

theorem small_char [CharP L p] (x y : L) : CharP (small x y) p where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff L p]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

variable [Fact p.Prime] [CharP L p]

theorem small_power {x y : L} {d : ℕ} (hx : x^(p^d) = x) (hy : y^(p^d) = y)
    (z : L) (hz : z ∈ small x y) : z^(p^d) = z := by
  let f := primePower p L
  have e (i : ℕ) (u : L) : f^[i] u = u^(p^i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,pow_succ,pow_mul]; rfl
  let F := f^d
  have t (u : L) : F u = u^(p^d) := (e d u)
  change z ∈ Subring.closure {x,y} at hz
  rw [← t]
  induction hz using Subring.closure_induction with
  | mem u h => rcases (show u = x ∨ u = y from h) with a | a <;> subst u <;> rw [t] <;> assumption
  | zero => exact map_zero F
  | one => exact map_one F
  | add _ _ _ _ a b => rw [map_add,a,b]
  | neg _ _ a => rw [map_neg,a]
  | mul _ _ _ _ a b => rw [map_mul,a,b]

theorem finite_card [Fintype L] : ∃ e : ℕ, 0 < e ∧ Fintype.card L = p^e := by
  have h0 : IsField (ZMod p) := by
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro x hx
    exact (Tower.scalar_unit (Fact.out : p.Prime) x hx).exists_right_inv
  let _ := h0.toField
  let _ : Algebra (ZMod p) L := (scalarMap p L).toAlgebra
  classical
  obtain ⟨b,_,hs,hi⟩ := exists_linearIndependent (ZMod p) (Set.univ : Set L)
  have span : ⊤ ≤ Submodule.span (ZMod p) (Set.range (fun x : b => x.val)) := by
    rw [Subtype.range_coe,hs,Submodule.span_univ]
  have h := Module.card_fintype (Module.Basis.mk hi span)
  rw [ZMod.card] at h
  refine ⟨_,Nat.pos_of_ne_zero ?_,h⟩
  intro z
  rw [z,pow_zero] at h
  exact (Fintype.one_lt_card.ne' h)

theorem card_frob [Fintype L] (x : L) : x ^ Fintype.card L = x := by
  classical
  by_cases h : x = 0
  · rw [h, zero_pow (Fintype.card_pos.ne')]
  let u := Units.mk0 x h
  have eq : x^(Fintype.card L - 1) = 1 := by
    rw [← Fintype.card_units]
    exact congrArg Units.val (pow_card_eq_one (x := u))
  conv_lhs => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ Fintype.card L from Fintype.card_pos)]
  rw [pow_succ,eq,one_mul]

theorem small_size [Finite L] {x y : L} {d : ℕ} (pos : 0 < d)
    (hx : x^(p^d) = x) (hy : y^(p^d) = y)
    (least : ∀ e : ℕ, 0 < e → x^(p^e) = x → y^(p^e) = y → d ≤ e) :
    Nat.card (small x y) = p^d := by
  classical
  let _ := Fintype.ofFinite (small x y)
  let _ := (small_field x y).toField
  let _ := small_char (p := p) x y
  rw [Nat.card_eq_fintype_card]
  have hp := (Fact.out : p.Prime)
  apply Nat.le_antisymm
  · let P : Polynomial L := Polynomial.X^(p^d)-Polynomial.X
    have deg : P.natDegree = p^d := Polynomial.natDegree_X_pow_sub_X
      (one_lt_pow₀ hp.one_lt pos.ne')
    have ne : P ≠ 0 := by
      intro h
      rw [h,Polynomial.natDegree_zero] at deg
      exact (pow_ne_zero _ hp.ne_zero) deg.symm
    have sub : Finset.univ.image ((small x y).subtype) ⊆ P.roots.toFinset := by
      apply Finset.image_subset_iff.mpr
      intro a _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ne]
      change P.IsRoot a.val
      simp [Polynomial.IsRoot,P,small_power hx hy _ a.property]
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (show Function.Injective ((small x y).subtype) from
      fun _ _ h => Subtype.ext h), Finset.card_univ] at c
    exact c.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans deg.le))
  · obtain ⟨e,he,card⟩ := finite_card (p := p) (L := small x y)
    have fix (z : L) (hz : z ∈ small x y) : z^(p^e) = z := by
      rw [← card]
      exact congrArg Subtype.val (card_frob (⟨z,hz⟩ : small x y))
    rw [card]
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mpr (least e he
      (fix x (Subring.subset_closure (show x ∈ ({x,y} : Set L) from Or.inl rfl)))
      (fix y (Subring.subset_closure (show y ∈ ({x,y} : Set L) from Or.inr rfl))))

omit [IsDomain R] [Fact p.Prime] [CharP L p]

def ring (p : ℕ) (x y : R) : Subring R := completed p (Subring.closure {x,y})

include ker in
theorem reduce_mem {x y z : R} (hz : z ∈ ring p x y) : φ z ∈ small (φ x) (φ y) := by
  obtain ⟨v,hv,d⟩ := hz 1
  rw [pow_one,← ker,map_sub,sub_eq_zero] at d
  rw [d]
  have h : Subring.closure ({x,y} : Set R) ≤ (small (φ x) (φ y)).comap φ := by
    apply Subring.closure_le.mpr
    intro u hu
    rcases (show u = x ∨ u = y from hu) with h | h <;> subst u
    · exact Subring.subset_closure (show φ x ∈ ({φ x,φ y} : Set L) from Or.inl rfl)
    · exact Subring.subset_closure (show φ y ∈ ({φ x,φ y} : Set L) from Or.inr rfl)
  exact h hv

def reduce (p : ℕ) (φ : R →+* L) (ker : ∀ z, φ z = 0 ↔ (p:R) ∣ z)
    (x y : R) : ring p x y →+* small (φ x) (φ y) :=
  (φ.comp (ring p x y).subtype).codRestrict _ fun a => reduce_mem φ ker a.property

theorem left_mem (p : ℕ) (x y : R) : x ∈ ring p x y :=
  sub_completed p _ (Subring.subset_closure (show x ∈ ({x,y} : Set R) from Or.inl rfl))

theorem right_mem (p : ℕ) (x y : R) : y ∈ ring p x y :=
  sub_completed p _ (Subring.subset_closure (show y ∈ ({x,y} : Set R) from Or.inr rfl))

include ker in
theorem reduce_surj (x y : R) : Function.Surjective (reduce p φ ker x y) := by
  have h : small (φ x) (φ y) ≤ (ring p x y).map φ := by
    apply Subring.closure_le.mpr
    intro u hu
    rcases (show u = φ x ∨ u = φ y from hu) with h | h <;> subst u
    · exact ⟨x,left_mem p x y,rfl⟩
    · exact ⟨y,right_mem p x y,rfl⟩
  intro a
  obtain ⟨z,hz,e⟩ := h a.property
  exact ⟨⟨z,hz⟩,Subtype.ext e⟩

include hp nz ker domainR in
theorem reduce_kernel {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) {x y : R}
    (hx : x^b = 1) (hy : y^t = 1) (a : ring p x y) :
    reduce p φ ker x y a = 0 ↔ (p:ring p x y) ∣ a := by
  have h : reduce p φ ker x y a = 0 ↔ φ a.val = 0 :=
    ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [h, ker]
  constructor
  · rintro ⟨z,hz⟩
    have hz' : (p:R)*z ∈ ring p x y := hz ▸ a.property
    exact ⟨⟨z,pair_saturated hp nz φ ker hb ht hx hy z hz'⟩,Subtype.ext hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,rfl⟩

end
end Ducci.Grid.Orbit
