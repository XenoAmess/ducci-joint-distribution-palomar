module

public import FiveCases
public import SmallTable

@[expose] public section
namespace Ducci.FourierSix
noncomputable section
open Grid Function CoefficientLaw FiveCases

/-! Labelled arrays, including the time edge from d-1 back to zero. -/

theorem array_kernel {m n d : ℕ} (u : Array2 (ZMod m) n d) :
    matrixAct (BinaryReturn.matrix (ZMod m)) (fun _ => u) = 0 ↔
      ∀ t, u (t+1) = step (u t) := by
  rw [BinaryReturn.matrix, timeSymbol_kernel]
  constructor
  · intro h t
    simpa only [spatial_ducci] using congrFun (h t) 0
  · intro h t
    funext i
    rw [Subsingleton.elim i 0, spatial_ducci, h]

/-- The inverse records precisely the successive states of a returning word. -/
def recordEquiv (m n d : ℕ) [NeZero d] :
    {x : Word m n // IsPeriodicPt step d x} ≃
      {u : Array2 (ZMod m) n d //
        matrixAct (BinaryReturn.matrix (ZMod m)) (fun _ => u) = 0} :=
  (cyclicEquiv d step).symm.trans (Equiv.subtypeEquivRight fun u => (array_kernel u).symm)

theorem record_time {m n d : ℕ} [NeZero d] (x : {x : Word m n // IsPeriodicPt step d x})
    (t : ZMod d) : (recordEquiv m n d x).val t = step^[t.val] x.val := rfl

/-! The integral transform cannot be onto if either period is wild.
We work with the reduction map alone, so arbitrary integral extensions are allowed. -/

section Wild
variable {R K : Type*} [CommRing R] [Field K] {n d p : ℕ}

theorem collide (π : R →+* K) (hp : p.Prime) [CharP K p] [NeZero n]
    (hd : p ∣ n) (z : Fin n → R) (hz : ∀ i, z i ^ n = 1) :
    ∃ i j, i ≠ j ∧ π (z i) = π (z j) := by
  classical
  by_contra bad
  have inj : Injective (fun i => π (z i)) := by
    intro i j e
    by_contra h
    exact bad ⟨i,j,h,e⟩
  let f : Polynomial K := Polynomial.X ^ (n/p) - Polynomial.C 1
  have less := Nat.div_lt_self (NeZero.pos n) hp.one_lt
  have pos : 0 < n/p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) hp.pos
  apply Polynomial.X_pow_sub_C_ne_zero pos (1:K)
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f
    (Finset.univ.image (fun i => π (z i)))
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have sub (x y : K) : (x-y)^p = x^p - y^p := by
      simpa only [pow_one] using prime_difference_power hp (CharP.cast_eq_zero K p) x y 1
    apply eq_zero_of_pow_eq_zero (n := p)
    rw [show f = Polynomial.X ^ (n/p) - Polynomial.C 1 by rfl,
      Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C,
      sub, ← pow_mul, Nat.div_mul_cancel hd, ← map_pow, hz,
      map_one, one_pow, sub_self]
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin,
      show f = Polynomial.X ^ (n/p) - Polynomial.C 1 by rfl,
      Polynomial.natDegree_X_pow_sub_C]
    exact less

def integralFourier [NeZero n] [NeZero d] (z : Fin n → R) (w : Fin d → R)
    (u : Array2 R n d) (c : Charts n d) : R :=
  ∑ t : ZMod d, w c.2 ^ t.val * ∑ i : ZMod n, z c.1 ^ i.val * u (-t) (-i)

theorem nonunimodular (π : R →+* K) (hp : p.Prime) [CharP K p] [NeZero n] [NeZero d]
    (hd : p ∣ n ∨ p ∣ d) (z : Fin n → R) (w : Fin d → R)
    (hz : ∀ i, z i ^ n = 1) (hw : ∀ j, w j ^ d = 1) :
    ¬ Surjective (integralFourier z w) := by
  obtain ⟨a,b,ne,eq₁,eq₂⟩ : ∃ a b : Charts n d, a ≠ b ∧
      π (z a.1) = π (z b.1) ∧ π (w a.2) = π (w b.2) := by
    rcases hd with h|h
    · obtain ⟨i,j,e,f⟩ := collide π hp h z hz
      exact ⟨(i,0),(j,0),fun g => e (congrArg Prod.fst g),f,rfl⟩
    · obtain ⟨i,j,e,f⟩ := collide π hp h w hw
      exact ⟨(0,i),(0,j),fun g => e (congrArg Prod.snd g),rfl,f⟩
  intro onto
  obtain ⟨u,hu⟩ := onto (fun c => if c = a then 1 else 0)
  have same : π (integralFourier z w u a) = π (integralFourier z w u b) := by
    simp only [integralFourier,map_sum,map_mul,map_pow,eq₁,eq₂]
  rw [hu] at same
  simp [ne.symm] at same

end Wild

section Tame
variable {R : Type*} [CommRing R] {n d p : ℕ} [NeZero n] [NeZero d]

/-- Injectivity descends from the field transform. The interpolation vectors
already live in the integral ring since the differences of roots are units. -/
def coordinate [IsDomain R] (z : Roots R n) : (ZMod n → R) ≃ₗ[R] (Fin n → R) := by
  let L : (ZMod n → R) →ₗ[R] (Fin n → R) :=
    { toFun := tame z
      map_add' := map_add _
      map_smul' := fun a x => funext (tame_scale z x a) }
  apply LinearEquiv.ofBijective L
  constructor
  · let ι := algebraMap R (FractionRing R)
    have eq (x : ZMod n → R) :
        Six.transform (z.map ι) (fun i => ι (x i)) = fun j => ι (L x j) := by
      funext j
      change (∑ i : ZMod n, ι (z.val j) ^ i.val * ι (x (-i))) =
        ι (∑ i : ZMod n, z.val j ^ i.val * x (-i))
      rw [map_sum]
      simp only [map_mul,map_pow]
    intro x y h
    have same : (fun i => ι (x i)) = (fun i => ι (y i)) := by
      apply (Six.transform (z.map ι)).injective
      rw [eq,eq,h]
    funext i
    exact IsFractionRing.injective R (FractionRing R) (congrFun same i)
  · intro v
    choose x hx hz using fun j => tame_basis z j (v j) Finset.univ
    refine ⟨∑ j, x j,?_⟩
    change tame z (∑ j, x j) = _
    rw [map_sum]
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · exact hx j
    · exact fun k _ h => hz k j (Finset.mem_univ _) h
    · simp

/-- The same integral formula, now a linear equivalence at unequal orders. -/
def transform [IsDomain R] (z : Roots R n) (w : Roots R d) :
    Array2 R n d ≃ₗ[R] (Charts n d → R) :=
  let first : Array2 R n d ≃ₗ[R] (ZMod d → Fin n → R) :=
    LinearEquiv.piCongrRight (fun _ => coordinate z)
  let flip : (ZMod d → Fin n → R) ≃ₗ[R] (Fin n → ZMod d → R) :=
    (Equiv.piComm (fun _ _ => R)).toLinearEquiv ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  let second : (Fin n → ZMod d → R) ≃ₗ[R] (Fin n → Fin d → R) :=
    LinearEquiv.piCongrRight (fun _ => coordinate w)
  first.trans (flip.trans (second.trans (LinearEquiv.curry R R (Fin n) (Fin d)).symm))

theorem transform_eq [IsDomain R] (z : Roots R n) (w : Roots R d) (u : Array2 R n d) :
    transform z w u = integralFourier z.val w.val u := rfl

theorem shifts [IsDomain R] (z : Roots R n) (w : Roots R d) (u : Array2 R n d) (i : Fin n) (j : Fin d) :
    transform z w (fun t a => u t (a+1)) (i,j) = z.val i * transform z w u (i,j) ∧
    transform z w (fun t => u (t+1)) (i,j) = w.val j * transform z w u (i,j) := by
  let y (t : ZMod d) := tame z (u t) i
  constructor
  · change tame w (fun t => tame z (fun a => u t (a+1)) i) j = z.val i * tame w y j
    simp only [tame_shift]
    exact tame_scale w y (z.val i) j
  · exact tame_shift w y j

theorem extend (T : Tower p) (hp : p.Prime) (hn : Nat.Coprime n p)
    (z : Roots (T.R 1) n) : Nonempty (Roots T.Limit n) := by
  let _ := T.field.toField
  choose u hu hv using fun i => Orbit.root_in_limit T hp hn z (z.val i) (z.pow_eq_one i)
  refine ⟨⟨u,hv,fun i j h => ?_⟩⟩
  rw [T.limit_unit_iff hp,map_sub,hu,hu]
  exact (z.separated i j h).ne_zero

/-- For prime-to-p periods a single unramified tower suffices for both shifts. -/
theorem tame_orders (hp : p.Prime) (hn : Nat.Coprime n p) (hd : Nat.Coprime d p) :
    ∃ (T : Tower p) (z : Roots T.Limit n) (w : Roots T.Limit d)
      (L : Array2 T.Limit n d ≃ₗ[T.Limit] (Charts n d → T.Limit)),
      (∀ u, L u = integralFourier z.val w.val u) ∧
      ∀ u i j, L (fun t a => u t (a+1)) (i,j) = z.val i * L u (i,j) ∧
        L (fun t => u (t+1)) (i,j) = w.val j * L u (i,j) := by
  obtain ⟨T,⟨x⟩,⟨y⟩⟩ := Tower.exists_grid hp hn hd
  obtain ⟨z⟩ := extend T hp hn x
  obtain ⟨w⟩ := extend T hp hd y
  let _ := T.domain hp
  exact ⟨T,z,w,transform z w,transform_eq z w,shifts z w⟩

end Tame


/-- The characteristic-zero argument applies in particular to the complex spectrum.
Among the sixth roots only the two nonidentity cube roots have a matching y. -/
theorem vanishing_iff {K : Type*} [Field K] [CharZero K] {x : K} (hx : x^6 = 1) :
    (∃ y : K, y^6 = 1 ∧ y-1-x = 0) ↔ x^3 = 1 ∧ x ≠ 1 := by
  constructor
  · rintro ⟨y,hy,eq⟩
    have ey : y = 1+x := by rw [sub_eq_zero,sub_eq_iff_eq_add,add_comm] at eq; exact eq
    rw [ey] at hy
    have h : (x^3 - 1)*(x^3 + 1) = 0 := by
      rw [show (x^3 - 1)*(x^3 + 1) = x^6-1 by ring,hx,sub_self]
    refine ⟨?_,fun e => by rw [e] at hy; norm_num at hy⟩
    rcases mul_eq_zero.mp h with e|e
    · exact sub_eq_zero.mp e
    have q : (1+x)*(x^2-x+1) = 0 := by
      rw [show (1+x)*(x^2-x+1) = x^3+1 by ring,e]
    rcases mul_eq_zero.mp q with a|a
    · rw [a] at hy; norm_num at hy
    have z : (1+x)^2 = 3*x := by
      rw [show (1+x)^2 = 3*x + (x^2-x+1) by ring,a,add_zero]
    rw [show 6 = 2*3 by rfl,pow_mul,z,mul_pow,eq_neg_of_add_eq_zero_left e] at hy
    norm_num at hy
  · rintro ⟨h,e⟩
    exact ⟨1+x,(cube_identity h e).2,by ring⟩


/-! The two-adic values are measured in the integral tower at every precision.
The sign bit true negates the unique odd-order lift. -/

abbrev Site := Fin 3 × Bool
abbrev Pair := Charts 3 3 × (Bool × Bool)

structure System where
  T : Tower 2
  z : Roots (T.R 1) 3
  u : Fin 3 → T.Limit
  projects : ∀ i, T.red (u i) = z.val i
  cube : ∀ i, u i ^ 3 = 1

theorem system_exists : Nonempty System := by
  obtain ⟨S,⟨z⟩,_⟩ := Tower.exists_grid Nat.prime_two
    (by decide : Nat.Coprime 3 2) (by decide : Nat.Coprime 3 2)
  let _ := S.field.toField
  choose u hu hv using fun i => Orbit.root_in_limit S Nat.prime_two
    (by decide : Nat.Coprime 3 2) z (z.val i) (z.pow_eq_one i)
  exact ⟨⟨S,z,u,hu,hv⟩⟩

namespace System
variable (A : System)

local instance dom (A : System) : IsDomain A.T.Limit := A.T.domain Nat.prime_two
local instance field (A : System) : Field (A.T.R 1) := A.T.field.toField

theorem two_zero : (2 : A.T.R 1) = 0 := by simpa using A.T.residue_p_zero Nat.prime_two

theorem two_ne : (2 : A.T.Limit) ≠ 0 := by simpa using A.T.p_ne Nat.prime_two

theorem neg_fixed (v : A.T.R 1) : -v = v :=
  neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,A.two_zero,zero_mul])

def root (i : Site) : A.T.Limit := if i.2 then -A.u i.1 else A.u i.1

theorem root_res (i : Site) : A.T.red (A.root i) = A.z.val i.1 := by
  rw [root]
  split <;> simp only [map_neg,A.neg_fixed,A.projects]

theorem root_six (i : Site) : A.root i ^ 6 = 1 := by
  rw [root]
  split
  · rw [show (-A.u i.1)^6 = (A.u i.1 ^ 3)^2 by ring,A.cube,one_pow]
  · rw [show 6 = 3*2 by rfl,pow_mul,A.cube,one_pow]

theorem unit_cube (i : Fin 3) : IsUnit (A.u i) :=
  (A.T.limit_unit_iff Nat.prime_two _).mpr (by rw [A.projects]; exact BinaryReturn.ne_root_zero A.z i)

theorem root_inj : Injective A.root := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have e := congrArg A.T.red h
  rw [A.root_res,A.root_res] at e
  have eq : i = j := BinaryReturn.root_injective A.z e
  subst j
  have nz : A.u i ≠ -A.u i := by
    intro eq
    apply (mul_ne_zero A.two_ne (A.unit_cube i).ne_zero)
    rw [two_mul,← neg_eq_iff_add_eq_zero]
    exact eq.symm
  cases s <;> cases t
  · rfl
  · exact (nz h).elim
  · exact (nz h.symm).elim
  · rfl

def exceptional := zeroGrid (BinaryReturn.symbol (A.T.R 1)) A.z A.z

theorem exceptions : A.exceptional.card = 2 := Six.cube_sites A.two_zero A.z

theorem lift_pair {c : Charts 3 3} (h : c ∈ A.exceptional) : A.u c.2 = -(1+A.u c.1) := by
  rw [exceptional,mem_zeroGrid,BinaryReturn.value_zero] at h
  have ne : A.u c.1 ≠ 1 := by
    intro e
    have red := A.projects c.1
    rw [e,map_one] at red
    exact BinaryReturn.ne_root_zero A.z c.2 (by rw [h,← red,one_add_one_eq_two,A.two_zero])
  have pow : (-(1+A.u c.1))^3 = 1 := by
    rw [(cube_identity (A.cube c.1) ne).1,neg_neg,← pow_mul,Nat.mul_comm,
      pow_mul,A.cube,one_pow]
  have eq := A.T.root_unique Nat.prime_two (b:=3) (by decide)
    (fun a => A.T.proj a (A.u c.2)) (fun a => A.T.proj a (-(1+A.u c.1)))
    (fun a => A.T.proj_comp a _) (fun a => A.T.proj_comp a _)
    (fun a => by rw [← map_pow,A.cube,map_one])
    (fun a => by rw [← map_pow,pow,map_one])
    (by change A.T.red (A.u c.2) = A.T.red (-(1+A.u c.1))
        rw [map_neg,map_add,map_one,A.neg_fixed,A.projects,A.projects,h])
  exact A.T.limit_ext (congrFun eq)

def valueAt (c : Charts 3 3) (s : Bool × Bool) : A.T.Limit :=
  A.root (c.2,s.2) - 1 - A.root (c.1,s.1)

def depth (c : Charts 3 3) (s : Bool × Bool) :=
  scalarDepth (fun a => A.T.proj a (A.valueAt c s))

theorem depth_unit {x : A.T.Limit} (hx : IsUnit x) :
    scalarDepth (fun a => A.T.proj a x) = some 0 := by
  have n : ¬ (↑(2:ℕ) : A.T.Limit)^1 ∣ x := by
    rw [pow_one,← A.T.red_kernel Nat.prime_two]
    exact (A.T.limit_unit_iff Nat.prime_two x).mp hx
  rw [A.T.limit_depth Nat.prime_two] at n
  cases e : scalarDepth (fun a => A.T.proj a x) <;> rw [e] at n <;> simp at n ⊢
  exact n

theorem depth_twice {x : A.T.Limit} (hx : IsUnit x) :
    scalarDepth (fun a => A.T.proj a (2*x)) = some 1 := by
  have one : (↑(2:ℕ) : A.T.Limit)^1 ∣ 2*x := by simp
  have two : ¬ (↑(2:ℕ) : A.T.Limit)^2 ∣ 2*x := by
    rw [sq,Nat.cast_ofNat,mul_dvd_mul_iff_left A.two_ne]
    have nz := (A.T.limit_unit_iff Nat.prime_two x).mp hx
    rw [Ne,A.T.red_kernel Nat.prime_two,Nat.cast_ofNat] at nz
    exact nz
  rw [A.T.limit_depth Nat.prime_two] at one two
  cases e : scalarDepth (fun a => A.T.proj a (2*x)) <;> rw [e] at one two <;>
    simp only [Option.getD_none,Option.getD_some,Option.some.injEq] at one two ⊢ <;> omega

theorem depths (c : Charts 3 3) (s : Bool × Bool) :
    A.depth c s = if c ∈ A.exceptional then
      (if s = (false,true) then none else some 1) else some 0 := by
  rw [depth]
  by_cases h : c ∈ A.exceptional
  · rw [ite_eq_left h]
    have sign := A.lift_pair h
    rcases s with ⟨_|_,_|_⟩
    · have e : A.valueAt c (false,false) = 2*A.u c.2 := by
        change A.u c.2 - 1 - A.u c.1 = _
        rw [sign]; ring
      rw [e]
      exact A.depth_twice (A.unit_cube _)
    · have e : A.valueAt c (false,true) = 0 := by
        change -A.u c.2 - 1 - A.u c.1 = _
        rw [sign]; ring
      simp [e,scalarDepth]
    · have e : A.valueAt c (true,false) = 2*(-1) := by
        change A.u c.2 - 1 - -A.u c.1 = _
        rw [sign]; ring
      rw [e]
      exact A.depth_twice isUnit_one.neg
    · have e : A.valueAt c (true,true) = 2*A.u c.1 := by
        change -A.u c.2 - 1 - -A.u c.1 = _
        rw [sign]; ring
      rw [e]
      exact A.depth_twice (A.unit_cube _)
  · rw [ite_eq_right h]
    apply A.depth_unit
    rw [A.T.limit_unit_iff Nat.prime_two,valueAt,map_sub,map_sub,map_one,
      A.root_res,A.root_res,Ne,sub_eq_zero,sub_eq_iff_eq_add,add_comm]
    rwa [exceptional,mem_zeroGrid,BinaryReturn.value_zero] at h


/-- One label per integral eigenvalue, with both time and space signs retained. -/
def labels : Fin 6 ≃ Site := Fintype.equivOfCardEq (by decide)

def positions : Pair ≃ Charts 6 6 where
  toFun v := (labels.symm (v.1.1,v.2.1), labels.symm (v.1.2,v.2.2))
  invFun v := (((labels v.1).1,(labels v.2).1),((labels v.1).2,(labels v.2).2))
  left_inv v := by simp
  right_inv v := by simp

abbrev K := FractionRing A.T.Limit

def embed := algebraMap A.T.Limit A.K

theorem embed_inj : Injective A.embed := IsFractionRing.injective _ _

def roots : Roots A.K 6 where
  val i := A.embed (A.root (labels i))
  pow_eq_one i := by rw [← map_pow,A.root_six,map_one]
  separated i j h := isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun e => h (labels.injective (A.root_inj (A.embed_inj e)))))

/-- The following computation uses an invertible Fourier change of basis over
the fraction field. Its diagonal entries are the images of the integral values. -/
theorem diagonal (x : Fin 1 → Array2 A.K 6 6) (v : Pair) :
    Six.fourier A.roots (matrixAct (BinaryReturn.matrix A.K) x 0) (positions v) =
      A.embed (A.valueAt v.1 v.2) * Six.fourier A.roots (x 0) (positions v) := by
  rw [Six.eigenvalues]
  simp only [roots,positions,Equiv.coe_fn_mk,Equiv.apply_symm_apply,valueAt,
    map_sub,map_one]

theorem zero_iff (c : Charts 3 3) (s : Bool × Bool) :
    A.embed (A.valueAt c s) = 0 ↔ c ∈ A.exceptional ∧ s = (false,true) := by
  have e : A.valueAt c s = 0 ↔ A.depth c s = none := by
    constructor
    · intro h
      simp [depth,h,scalarDepth]
    · intro h
      apply A.T.separated Nat.prime_two
      intro n
      rw [A.T.limit_depth Nat.prime_two]
      rw [depth] at h
      rw [h,Option.getD_none]
  rw [map_eq_zero_iff A.embed A.embed_inj,e,A.depths]
  split_ifs <;> simp_all

def multiplicity (v : Option ℕ) :=
  (Finset.univ.filter (fun i : Pair => A.depth i.1 i.2 = v)).card

theorem multiplicities :
    A.multiplicity (some 0) = 28 ∧ A.multiplicity (some 1) = 6 ∧ A.multiplicity none = 2 := by
  let hit (s : Bool × Bool) : Option ℕ := if s = (false,true) then none else some 1
  let count (f : Bool × Bool → Option ℕ) (v : Option ℕ) :=
    ∑ s, if f s = v then 1 else 0
  have two : (Finset.univ.filter (fun c => c ∈ A.exceptional)).card = 2 := by
    simpa [Finset.filter_mem_eq_inter] using A.exceptions
  have seven : (Finset.univ.filter (fun c => c ∉ A.exceptional)).card = 7 := by
    have total := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun c => c ∈ A.exceptional)
    rw [two,show (Finset.univ : Finset (Charts 3 3)).card = 9 by decide] at total
    omega
  have mass (v : Option ℕ) :
      A.multiplicity v = 2 * count hit v + 7 * count (fun _ => some 0) v := by
    rw [multiplicity,Finset.card_filter,Fintype.sum_prod_type]
    have term (c : Charts 3 3) (_ : c ∈ Finset.univ) :
        (∑ s, if A.depth c s = v then 1 else 0) =
          if c ∈ A.exceptional then count hit v else count (fun _ => some 0) v := by
      by_cases h : c ∈ A.exceptional <;> simp only [A.depths,h,ite_true,ite_false,count,hit]
    rw [Finset.sum_congr rfl term,Finset.sum_ite,Finset.sum_const,Finset.sum_const,
      smul_eq_mul,smul_eq_mul,two,seven]
  rw [mass,mass,mass]
  unfold count hit
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  decide

end System

/-- At modulus four truncating the Fourier valuations as if they were Smith
entries would give the wrong fixed count. The actual integral profile also
yields the return factor of the height-two, period-six entry of Table 1. -/
theorem table_comparison (A : System) :
    let smith := List.replicate 32 (some 0) ++ [some 1,some 1,none,none]
    let spectrum := List.replicate (A.multiplicity (some 0)) (some 0) ++
      List.replicate (A.multiplicity (some 1)) (some 1) ++ List.replicate (A.multiplicity none) none
    globalCount 6 6 (BinaryReturn.matrix (ZMod 4)) = 2^(truncMass 2 smith) ∧
      2^(truncMass 2 smith) = 64 ∧ 2^(truncMass 2 spectrum) = 1024 ∧
      fixedCount 4 6 6 = 64 ∧ jointCount 4 6 2 6 = 192 := by
  dsimp only
  obtain ⟨h0,h1,h2⟩ := A.multiplicities
  rw [h0,h1,h2]
  refine ⟨Six.six_profile.2 2, by decide, by decide, ?_, ?_⟩
  · exact congrArg (fun L : List ℕ => L[1]?.getD 0) table_one_factors.2.1
  · exact congrArg (fun L : List (List ℕ) => (L[2]?.getD [])[2]?.getD 0) table_one

end
end Ducci.FourierSix
