module
public import IntegerSmith
public import WendtCases

@[expose] public section

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.UniformReturn Ducci.BaseRecovery Polynomial
open Ducci.OddReturn (Exponents IsBase)
variable {p b t n d k z : ℕ}

def baseStep {p n : ℕ} (x : ZMod n → Integral p) : ZMod n → Integral p :=
  fun i => x i + x (i+1)

def baseProjection (p a : ℕ) : Integral p →+* ZMod (p^a) where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

def baseReduce (p : ℕ) : Integral p →+* ZMod p :=
  (ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)).comp (baseProjection p 1)

def baseActual (p n d : ℕ) (xs : Exponents) : Prop :=
  Profile p n d xs ∧
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (baseStep^[d] x - x) i =
        limitEntry (Integral p) p (xs.get i) * u x i

open scoped Classical in
def baseSmithList (p n d : ℕ) : Exponents :=
  if h : ∃ xs, baseActual p n d xs then h.choose else []
abbrev RingAt (p b : ℕ) := (Integral p)[X] ⧸ Ideal.span {spatial (Integral p) b}

def reduce (p b : ℕ) : (Integral p)[X] →+* RingAt p b := Ideal.Quotient.mk _
def scalar (p b : ℕ) : Integral p →+* RingAt p b := (reduce p b).comp Polynomial.C
def coord (p b : ℕ) : RingAt p b := reduce p b X
def seed (p b t : ℕ) : RingAt p b := reduce p b (temporal (Integral p) t)

/-- The substituted endomorphism fixes the scalars. -/
def baseLift (φ : RingAt p b →+* RingAt p b) : Prop :=
  (∀ x, φ (scalar p b x) = scalar p b x) ∧ φ (coord p b) = (coord p b)^p

/-- The operation is specified by its integral equation. -/
def baseOperation (δ : RingAt p b → RingAt p b) : Prop :=
  ∃ φ : RingAt p b →+* RingAt p b, baseLift φ ∧ ∀ u, φ u - u^p = p * δ u

/-- Computation through level N+1, discarding one digit at each step. -/
def baseInput (δ : RingAt p b → RingAt p b) (t N : ℕ)
    (P : ℕ → (Integral p)[X]) : Prop :=
  (p:RingAt p b)^(N+1) ∣ reduce p b (P 0) - seed p b t ∧
  ∀ i < N, (p:RingAt p b)^(N-i) ∣ reduce p b (P (i+1)) - δ (reduce p b (P i))

/-- The first gcd has index zero. -/
def baseRun (hp : p.Prime) (b : ℕ) (P : ℕ → (Integral p)[X]) : ℕ → (ZMod p)[X] :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  Nat.rec (EuclideanDomain.gcd (X^b-1) ((P 0).map (baseReduce p))) (fun i H =>
    EuclideanDomain.gcd H ((P (i+1)).map (baseReduce p)))

/-- The additive power basis in the quotient by a monic polynomial. -/
def basePowerBasis {F : ℤ[X]} (e : VectorZ F.natDegree ≃+ Single F) : Prop :=
  ∀ x, e x = mkSingle F (∑ i, Polynomial.C (x i) * X ^ i.val)

/-- The determinant formula for a monic resultant. -/
def baseResultant {F : ℤ[X]} (e : VectorZ F.natDegree ≃+ Single F) (G : ℤ[X]) : ℤ :=
  (LinearMap.toMatrix' ((e.symm.toAddMonoidHom.comp (multiply F G)).comp
    e.toAddMonoidHom).toIntLinearMap).det


private theorem lift_eq (φ : RingAt p b →+* RingAt p b) (h : baseLift φ) :
    φ = frob p b := by
  have eq : φ.comp (reduce p b) = (frob p b).comp (reduce p b) := by
    apply Polynomial.ringHom_ext
    · intro x
      exact (h.1 x).trans (frob_coeff x).symm
    · exact h.2.trans frob_X.symm
  exact DFunLike.ext _ _ (fun x => by
    have q := DFunLike.congr_fun eq (reprP x)
    simpa only [RingHom.comp_apply, show reduce p b (reprP x) = x from reduce_repr _] using q)

private theorem delta_eq_op (hp : p.Prime) [NeZero b] {δ : RingAt p b → RingAt p b}
    (h : baseOperation δ) : δ = delta hp := by
  obtain ⟨φ,hφ,H⟩ := h
  rw [lift_eq φ hφ] at H
  exact funext fun u => ((delta_unique hp u _).mp (H u)).symm

theorem baseFrobenius (p b : ℕ) :
    ∃! φ : RingAt p b →+* RingAt p b, baseLift φ := ⟨frob p b,⟨fun x => frob_coeff x,frob_X⟩,lift_eq⟩

theorem baseDelta (hp : p.Prime) (b : ℕ) [NeZero b] :
    Function.Injective (fun u : RingAt p b => (p:RingAt p b)*u) ∧
    ∃! δ : RingAt p b → RingAt p b, baseOperation δ := ⟨fun _ _ h => cancel_mul hp h,
  delta hp,⟨frob p b,⟨fun x => frob_coeff x,frob_X⟩,delta_eq hp⟩,fun _ => delta_eq_op hp⟩

theorem basePrecision (hp : p.Prime) [NeZero b] {δ : RingAt p b → RingAt p b}
    (h : baseOperation δ) (u v : RingAt p b) (j a : ℕ)
    (hu : (p:RingAt p b)^(a+j) ∣ u-v) :
    (p:RingAt p b)^a ∣ δ^[j] u - δ^[j] v := by
  rw [delta_eq_op hp h]
  exact precision hp j a hu

theorem basePrimeProfile (hp : p.Prime) [NeZero n] [NeZero d] :
    baseActual p n d (baseSmithList p n d) := by
  have h : Profile p n d (baseSmithList p n d) := all_profiles hp
  have ex : ∃ xs, baseActual p n d xs := by
    by_contra hx
    rw [baseSmithList,dite_eq_right hx] at h
    exact NeZero.ne n h.1.symm
  rw [baseSmithList,dite_eq_left ex]
  exact ex.choose_spec

theorem baseListExists (hp : p.Prime) [NeZero b] [NeZero t] :
    let L := (baseSmithList p b t).filter (· != some 0)
    IsBase p b t L ∧ ∀ C, IsBase p b t C → List.Perm L C := by
  have h : IsBase p b t ((baseSmithList p b t).filter (· != some 0)) := by
    refine ⟨by simp,fun a => ?_⟩
    rw [nonunit_mass]
    simpa only [one_mul] using (basePrimeProfile (n:=b) (d:=t) hp).1.2 a
  exact ⟨h,fun _ h' => OddReturn.IsBase.perm hp h h'⟩

theorem baseInputExists (hp : p.Prime) [NeZero b] {δ : RingAt p b → RingAt p b}
    (h : baseOperation δ) (t : ℕ) :
    ∃ P : ℕ → (Integral p)[X], P 0 = temporal (Integral p) t ∧
      (∀ j, reduce p b (P j) = δ^[j] (seed p b t)) ∧ ∀ N, baseInput δ t N P := by
  rw [delta_eq_op hp h]
  let P : ℕ → (Integral p)[X]
    | 0 => temporal (Integral p) t
    | i+1 => reprP (digit hp b t (i+1))
  have eq (j : ℕ) : reduce p b (P j) = digit hp b t j := by
    cases j with
    | zero => rfl
    | succ i => exact reduce_repr _
  refine ⟨P,rfl,eq,fun N => ⟨by
    rw [sub_eq_zero.mpr (show reduce p b (P 0) = seed p b t from eq 0)]
    exact dvd_zero _,fun i _ => ?_⟩⟩
  have q : reduce p b (P (i+1)) = delta hp (reduce p b (P i)) :=
    (eq (i+1)).trans ((digit_succ hp b t i).trans (congrArg _ (eq i).symm))
  rw [sub_eq_zero.mpr q]
  exact dvd_zero _

theorem baseInputIndependence (hp : p.Prime) [NeZero b] {δ : RingAt p b → RingAt p b}
    (h : baseOperation δ) (t N : ℕ) (P Q : ℕ → (Integral p)[X])
    (hP : baseInput δ t N P) (hQ : baseInput δ t N Q) :
    ∀ j ≤ N, (baseRun hp b P j).natDegree = (baseRun hp b Q j).natDegree := by
  rw [delta_eq_op hp h] at hP hQ
  intro j hj
  exact (finite_precision hp t N P hP.1 hP.2 j hj).trans
    (finite_precision hp t N Q hQ.1 hQ.2 j hj).symm

theorem baseGcdDegrees (hp : p.Prime) (odd : p ≠ 2) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) {C : Exponents} (hc : IsBase p b t C)
    {δ : RingAt p b → RingAt p b} (h : baseOperation δ) (N : ℕ)
    (P : ℕ → (Integral p)[X]) (hP : baseInput δ t N P) :
    ∀ j ≤ N, above (j+1) C = (baseRun hp b P j).natDegree := by
  rw [delta_eq_op hp h] at hP
  intro j hj
  exact (formula hp odd hb ht hc j).trans (finite_precision hp t N P hP.1 hP.2 j hj).symm

theorem baseTermination (hp : p.Prime) (odd : p ≠ 2) [NeZero b] [NeZero t]
    (hb : b.Coprime p) (ht : t.Coprime p) {C : Exponents} (hc : IsBase p b t C)
    {δ : RingAt p b → RingAt p b} (h : baseOperation δ) :
    let r := if singular b t then 2 else 0
    C.count none = r ∧ ∃ a, ∀ N (P : ℕ → (Integral p)[X]), baseInput δ t N P →
      ∀ i ≤ N, let H := baseRun hp b P
        above (i+1) C = (H i).natDegree ∧
        (i+1 ≤ N → C.count (some (i+1)) = (H i).natDegree - (H (i+1)).natDegree) ∧
        ((H i).natDegree = r ↔ ∀ k, some k ∈ C → k ≤ i) ∧
        (a ≤ i → (H i).natDegree = r) := by
  rw [delta_eq_op hp h]
  obtain ⟨cnt,eq,a,stop⟩ := recover hp odd hb ht hc
  dsimp only
  rw [← common_degree ℤ b t]
  refine ⟨cnt,a,fun N P hP i hi => ?_⟩
  have q : ∀ j ≤ N, (baseRun hp b P j).natDegree = (chain hp b t j).natDegree :=
    finite_precision hp t N P hP.1 hP.2
  rw [q i hi]
  exact ⟨(eq i).1,fun hi' => by rw [q _ hi']; exact (eq i).2.1,(eq i).2.2,stop i⟩

theorem baseEvaluation (hp : p.Prime) [NeZero b] (T : Tower p)
    (φ : RingAt p b →+* RingAt p b) (hφ : baseLift φ)
    {δ : RingAt p b → RingAt p b} (h : baseOperation δ) :
    Nonempty (SectionLift T) ∧ ∀ (L : SectionLift T) (x : T.R 1), x^b = 1 →
      ∃ (f : Integral p →+* T.Limit) (σ : T.Limit ≃+* T.Limit)
        (g : RingAt p b →+* T.Limit),
        Function.Injective f ∧ (∀ a, σ (f a) = f a) ∧
        (∀ y, σ (L.val y) = L.val y^p) ∧
        (∀ P, g (reduce p b P) = P.eval₂ f (L.val x)) ∧
        ∀ u, g (φ u) = σ (g u) ∧ (g u = 0 → g (δ u) = 0) ∧
          ∀ j : ℕ,
            ((p:T.Limit)^(j+1) ∣ g u ↔ (p:T.Limit) ∣ g u ∧ (p:T.Limit)^j ∣ g (δ u)) ∧
            ((p:T.Limit)^(j+1) ∣ g u ↔ (p:T.Limit)^j ∣ g u ∧ (p:T.Limit) ∣ g (δ^[j] u)) := by
  rw [lift_eq φ hφ,delta_eq_op hp h]
  refine ⟨section_exists T hp,fun L x hx => ?_⟩
  let _ := T.field.toField
  let A := L.unramified hp
  have hz : L.val x ^ b = 1 := (A.lift_pow x b).symm.trans (by rw [hx,A.lift_one])
  have hs : A.σ (L.val x) = L.val x^p := A.frob x
  let g := atRoot (T.incl hp) _ hz
  refine ⟨T.incl hp,A.σ,g,T.incl_injective hp,fixes_base hp T L,A.frob,
    at_reduce _ _ _,fun u => ⟨frob_eval hp T L _ hz hs u,?_,fun j => ?_⟩⟩
  · intro hu
    exact T.separated hp _ fun j => ((loss_test hp T L _ hz hs u j).mp
      (show (p:T.Limit)^(j+1) ∣ g u by rw [hu]; exact dvd_zero _)).2
  · exact ⟨loss_test hp T L _ hz hs u j,sequence_test hp T L _ hz hs u j⟩

theorem baseTranslation (hp : p.Prime) (T : Tower p) [CharP (T.R 1) p] [NeZero t]
    (ht : t.Coprime p) (x y : T.Limit) (hy : y^t=1) (eq : T.red x = T.red y) (j : ℕ) :
    (p:T.Limit)^j ∣ x^t-1 ↔ (p:T.Limit)^j ∣ x-y := translated_dvd hp T ht x y hy eq j

theorem baseRootTest (hp : p.Prime) (b t : ℕ) [NeZero b] {δ : RingAt p b → RingAt p b}
    (h : baseOperation δ) :
    ∃ P : ℕ → (Integral p)[X], P 0 = temporal (Integral p) t ∧
      (∀ j, reduce p b (P j) = δ^[j] (seed p b t)) ∧
      (∀ j, baseRun hp b P j ∣ X^b - 1) ∧
      ∀ (T : Tower p) [CharP (T.R 1) p] (L : SectionLift T),
        ∃ f : ZMod p →+* T.R 1, Function.Injective f ∧
          ∀ (x : T.R 1) (j : ℕ), (baseRun hp b P j).eval₂ f x = 0 ↔
            x^b=1 ∧ (1+x)^t=1 ∧ (p:T.Limit)^(j+1) ∣ (1+L.val x)^t - 1 := by
  rw [delta_eq_op hp h]
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  let P : ℕ → (Integral p)[X]
    | 0 => temporal (Integral p) t
    | i+1 => reprP (digit hp b t (i+1))
  have eq (j : ℕ) : reduce p b (P j) = digit hp b t j := by
    cases j with
    | zero => rfl
    | succ i => exact reduce_repr _
  have deg (j : ℕ) : baseRun hp b P j = chain hp b t j := by
    induction j with
    | zero =>
      change EuclideanDomain.gcd (X^b-1) ((temporal (Integral p) t).map (baseReduce p)) =
        EuclideanDomain.gcd (X^b-1) ((1+X)^t-1)
      simp [temporal]
    | succ i ih =>
      change EuclideanDomain.gcd (baseRun hp b P i) _ =
        EuclideanDomain.gcd (chain hp b t i) _
      rw [ih]
      rfl
  refine ⟨P,rfl,eq,fun j => by rw [deg]; exact chain_dvd hp b t j,fun T _ L =>
    ⟨T.residueScalar hp,T.scalar_injective hp,fun x j => ?_⟩⟩
  rw [deg]
  exact chain_test hp T L x j

theorem baseCommonRoots {R : Type} [CommRing R] [IsDomain R] [CharZero R] (hn : 0 < n) (hd : 0 < d) (x : R) :
    (x^n=1 ∧ (1+x)^d=1 ↔ singular n d ∧ x^2+x+1=0) ∧
      (x^2+x+1=0 → orderOf x = 3 ∧ orderOf (1+x) = 6) := by
  constructor
  · refine ⟨fun h => common_root hn hd h.1 h.2,fun h => ?_⟩
    obtain ⟨hx,hy⟩ := cubic_orders h.2
    exact ⟨orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hx).trans h.1.1),
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hy).trans h.1.2)⟩
  · intro h
    obtain ⟨hx,hy⟩ := cubic_orders h
    have dx := orderOf_dvd_iff_pow_eq_one.mpr hx
    have dy := orderOf_dvd_iff_pow_eq_one.mpr hy
    have e := (common_root (Nat.pos_of_dvd_of_pos dx (by decide))
      (Nat.pos_of_dvd_of_pos dy (by decide)) (pow_orderOf_eq_one x)
      (pow_orderOf_eq_one (1+x))).1
    exact ⟨Nat.dvd_antisymm dx e.1,Nat.dvd_antisymm dy e.2⟩

theorem baseFieldGcd (K : Type) [Field K] [CharZero K] (hn : 0 < n) (hd : 0 < d) :
    (common K n d).Monic ∧
    (common K n d).natDegree = (if singular n d then 2 else 0) ∧
    ∀ P : K[X], P ∣ common K n d ↔ P ∣ spatial K n ∧ P ∣ temporal K d := ⟨common_monic K n d,common_degree K n d,field_gcd K hn hd⟩

theorem baseIntegralGcd (n d : ℕ) [NeZero n] [NeZero d] :
    (common ℤ n d).Monic ∧ (reducedF n d).Monic ∧
    (common ℤ n d).natDegree = (if singular n d then 2 else 0) ∧
    spatial ℤ n = common ℤ n d * reducedF n d ∧
    temporal ℤ d = common ℤ n d * reducedG n d ∧
    ∀ P : ℤ[X], P ∣ common ℤ n d ↔ P ∣ spatial ℤ n ∧ P ∣ temporal ℤ d := ⟨common_monic ℤ n d,reduced_monic n d,common_degree ℤ n d,
    spatial_eq n d,temporal_eq n d,integer_gcd (NeZero.pos n) (NeZero.pos d)⟩

theorem baseExactSequence (F G Z : ℤ[X]) (mo : Z.Monic) :
    ∃ (i : Both F G →+ Both (Z*F) (Z*G)) (π : Both (Z*F) (Z*G) →+* Single Z),
      (∀ P, i (mkBoth F G P) = mkBoth (Z*F) (Z*G) (Z*P)) ∧
      (∀ P, π (mkBoth (Z*F) (Z*G) P) = Ideal.Quotient.mk _ P) ∧
      Function.Injective i ∧ Function.Surjective π ∧
      (∀ x, π x = 0 ↔ ∃ y, i y = x) ∧
      Nonempty (Single Z ≃+ (Fin Z.natDegree → ℤ)) := quotient_exact F G Z mo

theorem baseCyclic (n : ℕ) [NeZero n] :
    ∃ e : (ZMod n → ℤ) ≃+ Single (spatial ℤ n),
      (∀ x, e (integerStep x) = (1+mkSingle (spatial ℤ n) X) * e x) ∧
      (∀ d x, e (integerStep^[d] x - x) = multiply (spatial ℤ n) (temporal ℤ d) (e x)) := by
  let e := cyclic n
  let q := mkSingle (spatial ℤ n)
  have iter (x : ZMod n → ℤ) (m : ℕ) : e (integerStep^[m] x) = (1+q X)^m * e x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',show ∀ x, e (integerStep x) = (1+q X)*e x
        from cyclic_step,ih,pow_succ',mul_assoc]
  refine ⟨e,cyclic_step,fun d x => ?_⟩
  change e (integerStep^[d] x - x) = q (temporal ℤ d) * e x
  rw [map_sub,iter,temporal,map_sub,map_pow,map_add,map_one,sub_mul,one_mul]

theorem basePowerCoordinates (F : ℤ[X]) (h : F.Monic) :
    ∃! e : VectorZ F.natDegree ≃+ Single F, basePowerBasis e := by
  exact ⟨coordinates h rfl,fun _ => rfl,fun e he => AddEquiv.ext (fun x => he x)⟩

theorem baseRank [NeZero n] [NeZero d] (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0)) :
    z = (if singular n d then 2 else 0) ∧ (reducedF n d).natDegree = k := by
  rw [← common_degree ℤ n d]
  exact diagonal_rank a pos diag

theorem baseResultantProduct [NeZero n] [NeZero d] (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0))
    (e : VectorZ (reducedF n d).natDegree ≃+ Single (reducedF n d)) (he : basePowerBasis e) :
    (baseResultant e (reducedG n d)).natAbs = ∏ i, a i := by
  have eq : e = coordinates (reduced_monic n d) rfl := AddEquiv.ext (fun x => he x)
  rw [eq]
  exact resultant_product a pos diag

theorem baseDiagonalProfile (hp : p.Prime) {xs : List ℕ} (h : Diagonal n d xs) :
    Profile p n d (xs.map (exponent p)) := diagonal_profile hp h

theorem baseSorted (hp : p.Prime) (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (ordered : ∀ i j, i < j → a i ∣ a j)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0)) {E : Exponents}
    (he : Profile p n d E) :
    sortedFinite E = List.ofFn fun i => (a i).factorization p := sorted_exponents hp a pos ordered diag he

theorem baseCandidatePrimes [NeZero n] [NeZero d] (a : Fin k → ℕ) (pos : ∀ i, a i ≠ 0)
    (ordered : ∀ i j, i < j → a i ∣ a j)
    (diag : Diagonal n d (List.ofFn a ++ List.replicate z 0))
    (e : VectorZ (reducedF n d).natDegree ≃+ Single (reducedF n d)) (he : basePowerBasis e) :
    let R := (baseResultant e (reducedG n d)).natAbs
    R ≠ 0 ∧ ∀ E : ℕ → Exponents, (∀ p ∈ R.primeFactors, Profile p n d (E p)) →
      rebuild R (reducedF n d).natDegree (common ℤ n d).natDegree E =
        List.ofFn a ++ List.replicate z 0 := by
  obtain ⟨hz,hk⟩ := diagonal_rank a pos diag
  dsimp only
  rw [baseResultantProduct a pos diag e he,hk,← hz]
  have pn : ∏ i, a i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pos i)
  refine ⟨pn,fun E hE => ?_⟩
  unfold rebuild
  congr 2
  funext i
  refine Eq.trans (Finset.prod_congr rfl ?_)
    (coordinate_product _ _ (pos i) pn (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  intro p hp
  have prime := (Nat.mem_primeFactors.mp hp).1
  rw [sorted_exponents prime a pos ordered diag (hE p hp),List.getElem?_ofFn,
    dite_eq_left i.isLt]
  rfl

theorem baseIntegerRecovery (n d : ℕ) [NeZero n] [NeZero d] :
    let F := reducedF n d
    let G := reducedG n d
    ∃ e : VectorZ F.natDegree ≃+ Single F, basePowerBasis e ∧
      (∀ p, p.Prime → baseActual p n d (baseSmithList p n d)) ∧
      ∀ {k z : ℕ} (a : Fin k → ℕ), (∀ i, a i ≠ 0) → (∀ i j, i < j → a i ∣ a j) →
        Diagonal n d (List.ofFn a ++ List.replicate z 0) →
        let R := (baseResultant e G).natAbs
        R ≠ 0 ∧ rebuild R F.natDegree (common ℤ n d).natDegree (fun p => baseSmithList p n d) =
          List.ofFn a ++ List.replicate z 0 := by
  refine ⟨coordinates (reduced_monic n d) rfl,fun _ => rfl,fun _ hp => basePrimeProfile hp,
    fun a pos ordered diag => ?_⟩
  exact integer_formula a pos ordered diag

theorem baseBinomial (x : ZMod n → ℤ) (m : ℕ) (i : ZMod n) :
    integerStep^[m] x i = ∑ k ∈ Finset.range (m+1), (m.choose k:ℤ)*x (i+k) := binomial x m i

theorem baseWendt [NeZero n] (i j : ZMod n) :
    let x := fun l : ZMod n => if l=j then (1:ℤ) else 0
    (integerStep^[n] x - x) i = n.choose (indexDistance i.val j.val) := wendt_entry i j

theorem baseSmithExistence (g : VectorZ n →+ VectorZ n) :
    ∃ (k z : ℕ) (a : Fin k → ℕ), (∀ i, a i ≠ 0) ∧ (∀ i j, i < j → a i ∣ a j) ∧
      let xs := List.ofFn a ++ List.replicate z 0
      xs.length = n ∧ ∃ u v : VectorZ n ≃+ VectorZ xs.length,
        ∀ x i, v (g x) i = (xs.get i:ℤ) * u x i := IntegerSmith.integer_coordinates g

theorem baseReturnSmith (n d : ℕ) [NeZero n] :
    ∃ (k z : ℕ) (a : Fin k → ℕ), (∀ i, a i ≠ 0) ∧ (∀ i j, i < j → a i ∣ a j) ∧
      Diagonal n d (List.ofFn a ++ List.replicate z 0) := IntegerSmith.return_diagonal n d

theorem baseSingularity (n d : ℕ) [NeZero n] [NeZero d] :
    Function.Injective (fun x : ZMod n → ℤ => integerStep^[d] x - x) ↔ ¬ singular n d := IntegerSmith.return_injective n d

theorem baseReconstructed (n d : ℕ) [NeZero n] [NeZero d] :
    let F := reducedF n d
    let G := reducedG n d
    ∃ e : VectorZ F.natDegree ≃+ Single F, basePowerBasis e ∧
      let R := (baseResultant e G).natAbs
      let z := (common ℤ n d).natDegree
      let xs := rebuild R F.natDegree z (fun p => baseSmithList p n d)
      R ≠ 0 ∧ Diagonal n d xs ∧ ∃ a : Fin F.natDegree → ℕ,
        (∀ i, a i ≠ 0) ∧ (∀ i j, i < j → a i ∣ a j) ∧ R = ∏ i, a i ∧
        xs = List.ofFn a ++ List.replicate z 0 := ⟨coordinates (reduced_monic n d) rfl,fun _ => rfl,IntegerSmith.reconstructed n d⟩
def baseH (hp : p.Prime) (b t : ℕ) : Polynomial (ZMod p) :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := OddReturn.primeField hp
  EuclideanDomain.gcd (X^b-1) ((1+X)^t-1)

/-- The Wendt matrix in the indicial order of the labelled sites. -/
def baseWendtMatrix (n : ℕ) : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.of fun i j => (n.choose (indexDistance i.val j.val) : ℤ)

/-- The given integral lift of the second level. -/
def baseB (R : Type) [CommRing R] : R[X] :=
  X^6+3*X^5+7*X^4+9*X^3+7*X^2+3*X+1

def baseDigit (R : Type) [CommRing R] : R[X] := 4+X+5*X^2+8*X^3+4*X^4

def baseCorrection (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, Polynomial.C ((p.choose i / p : ℕ) : ℤ) * X ^ i

def baseE (K : Type*) [CommRing K] (p : ℕ) : K[X] :=
  (baseCorrection p).map (Int.castRingHom K)

def baseNumerator (O : Type*) [CommRing O] (p i : ℕ) (H : O[X]) :=
  ((baseE O p).comp (X^(p^i))) %ₘ H
def baseStatistic (p j n d : ℕ) := finiteAbove ((n*d).factorization p + j) (baseSmithList p n d)
def baseRecurrence (p : ℕ) (B : ℕ → (ZMod p)[X]) : Prop :=
  ∀ j, 2 ≤ j → B j ≠ 1 →
    ∀ H : (Integral p)[X], H.Monic → H.map (baseReduce p) = B j →
      ∃ q : (Integral p)[X],
        baseNumerator (Integral p) p (j-1) H = Polynomial.C ((p:Integral p)^(j-1)) * q ∧
        ∀ b : (ZMod p)[X], b ∣ B (j+1) ↔ b ∣ B j ∧ b ∣ q.map (baseReduce p)

private theorem polyB (R : Type) [CommRing R] :
    WendtCases.poly R WendtCases.sixth = baseB R := by
  simp [WendtCases.poly,WendtCases.sixth,baseB,map_ofNat]
  ring

private theorem polyDigit (R : Type) [CommRing R] :
    WendtCases.poly R WendtCases.digit = baseDigit R := by
  simp [WendtCases.poly,WendtCases.digit,baseDigit,map_ofNat]
  ring

theorem baseWendtAction (n : ℕ) [NeZero n] :
    (∀ x, (baseWendtMatrix n).mulVec x = integerStep^[n] x - x) ∧
    (Function.Injective (baseWendtMatrix n).mulVec ↔ ¬ 6 ∣ n) ∧
    (6 ∣ n → (baseWendtMatrix n).det = 0) := by
  have h : (baseWendtMatrix n).mulVec = fun x => integerStep^[n] x - x :=
    funext WendtCases.wendt_action
  refine ⟨congrFun h,?_,WendtCases.singular⟩
  rw [h,baseSingularity]
  exact not_congr ⟨fun h => h.2,fun h => ⟨(show 3 ∣ 6 by decide).trans h,h⟩⟩

theorem baseCorrectionEleven (R : Type) [CommRing R] [CharP R 11] :
    baseE R 11 = (X*(1+X))*(X^2+X+1)*baseB R ∧
    ∃ A B : R[X], A * baseE R 11 + B * (X^11-X) = X*(1+X) := by
  rw [← polyB]
  exact ⟨WendtCases.E_factor R,_,_,WendtCases.no_rational R⟩

theorem baseWendtFactors (hp : Nat.Prime 11) :
    (baseB (ZMod 11)).Monic ∧ (baseB (ZMod 11)).natDegree = 6 ∧
    (baseB (ZMod 11) ∣ X^60-1 ∧ baseB (ZMod 11) ∣ (1+X)^60-1) ∧
    (baseH hp 60 60).natDegree = 29 := by
  rw [← polyB]
  let _ : Nontrivial (ZMod 11) := ZMod.nontrivial_iff.mpr hp.ne_one
  have e := WendtCases.sixth_degree (ZMod 11)
  exact ⟨e.1,e.2,WendtCases.sixth_orders,WendtCases.gcd_degree⟩

theorem baseWendtDigit :
    (∃ q : ℤ[X], baseNumerator ℤ 11 1 (baseB ℤ) = Polynomial.C (11:ℤ)*q ∧
      q.map (Int.castRingHom (ZMod 11)) = baseDigit (ZMod 11)) ∧
    IsCoprime (baseB (ZMod 11)) (baseDigit (ZMod 11)) := by
  rw [← polyB,← polyB,← polyDigit]
  refine ⟨⟨_,WendtCases.numerator_eq ℤ,?_⟩,⟨_,_,WendtCases.digit_bezout _⟩⟩
  rw [WendtCases.poly_map,WendtCases.quotient_mod]

theorem baseWendtSharp :
    ∃ B : ℕ → (ZMod 11)[X], baseRecurrence 11 B ∧ B 2 = baseB (ZMod 11) ∧ B 3 = 1 ∧
      (∀ n d, 0 < n → 0 < d → baseStatistic 11 2 n d ≤ 6 ∧ baseStatistic 11 3 n d = 0) ∧
      baseStatistic 11 2 60 60 = 6 := by
  rw [← polyB,show baseStatistic = U from rfl]
  exact WendtCases.sharp

theorem baseWendtSixty :
    let xs := baseSmithList 11 60 60
    (baseWendtMatrix 60).det = 0 ∧ baseActual 11 60 60 xs ∧
      xs.count (some 0) = 31 ∧ xs.count (some 1) = 21 ∧
      xs.count (some 2) = 6 ∧ xs.count none = 2 := by
  rw [show baseSmithList = table from rfl,show baseActual = Actual from rfl]
  exact ⟨WendtCases.singular_sixty,WendtCases.multiplicities⟩

end
end DucciClaims
