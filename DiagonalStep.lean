module
public import CyclotomicDepth

@[expose] public section
namespace Ducci.DiagonalStep
noncomputable section
open PowerSeries Grid Function

/-! Lemma 2.1. The indices i and i+1 below are the lower and upper
    indices of a step. We use kernel counts of the original multiplier
    at every precision, with the rank retained to account for units. -/

variable {p : ℕ} (T : Tower p) (hp : p.Prime)

abbrev F (i a : ℕ) := iterLift p (X (R := T.R a)) i

abbrev G (U : ∀ a, PowerSeries (T.R a)) (i a : ℕ) := (U a)^(p^i)-1

def profile (w : ℕ) (h g : ∀ a, PowerSeries (T.R a)) (xs : List (Option ℕ)) :=
  KernelProfile p T.f w (fun a => blockCount (h a) (g a)) xs

abbrev D (U : ∀ a, PowerSeries (T.R a)) (i : ℕ) :=
  profile T (p^i) (F T i) (G T U i)

def Regular (U : ∀ a, PowerSeries (T.R a)) :=
  (∀ a, PowerSeries.map (T.π a) (U (a+1)) = U a) ∧
  constantCoeff (U 1) = 1 ∧ coeff 1 (U 1) ≠ coeff 1 (U 1)^p

def represents (U c : ∀ a, PowerSeries (T.R a)) (b : ∀ a, T.R a) :=
  ∀ a, U a = 1+tangentSeed p (c a) (b a)

section
variable {U c : ∀ a, PowerSeries (T.R a)} {b : ∀ a, T.R a}

include hp in
theorem prepare (r : Regular T U) :
    ∃ (v : ∀ a, PowerSeries (T.R a)) (z : ∀ a, T.R a),
      TangentTower p T.f T.π v z ∧ represents T U v z ∧
      (∀ a, coeff 1 (U a) = constantCoeff (v a)) := by
  have co (a : ℕ) : T.π a (constantCoeff (U (a+1))-1) = constantCoeff (U a)-1 := by
    rw [map_sub,map_one,← coeff_zero_eq_constantCoeff_apply,← coeff_map,r.1,
      coeff_zero_eq_constantCoeff_apply]
  have dv (a : ℕ) : (p:T.R a) ∣ constantCoeff (U a)-1 := by
    cases a with
    | zero =>
      rw [precision_zero_eq (T.co.drop hp.pos 0) (constantCoeff (U 0)-1)]
      exact dvd_zero _
    | succ a =>
      exact tower_dvd_at_one (T.co.drop hp.pos) hp T.hf T.unit
        (fun i => constantCoeff (U i)-1) co (sub_eq_zero.mpr r.2.1) a
  obtain ⟨v,z,hv,hz,h,e⟩ := decompose_root (T.co.drop hp.pos) U r.1 dv
  exact ⟨v,z,T.co.tower hp T.unit hv hz (by rw [← e]; exact r.2.2),h,e⟩

theorem counts_eq (u : represents T U c b) (i : ℕ) :
    (fun a => blockCount (F T i a) (G T U i a)) = towerCounts p i c b := by
  funext a
  rw [G,u a]
  rfl

include hp in
theorem determine {i : ℕ} {xs ys : List (Option ℕ)} (x : D T U i xs) (y : D T U i ys) :
    xs.Perm ys := KernelProfile.unique hp.two_le T.hf x y

theorem permutation {i : ℕ} {xs ys : List (Option ℕ)} (x : D T U i xs)
    (eq : xs.Perm ys) : D T U i ys := by
  refine ⟨eq.length_eq.symm.trans x.1,?_⟩
  intro a
  rw [x.2 a,truncMass,truncMass,(eq.map _).sum_eq]

include hp in
theorem diagonal_list (r : Regular T U) (i : ℕ) :
    ∃ xs, D T U i xs ∧ ∀ ys, D T U i ys ↔ ys.Perm xs := by
  obtain ⟨v,z,t,h,_⟩ := prepare T hp r
  have x : D T U i (towerList p i (t.localDepth i)) := by
    rw [D,profile,counts_eq T h]
    exact equal_kernel_formula t hp T.unit i
  exact ⟨_,x,fun _ => ⟨fun y => determine T hp y x,fun e => permutation T x e.symm⟩⟩

include hp in
theorem initial (r : Regular T U) :
    D T U 0 [scalarDepth (fun a => constantCoeff (U a)-1)] := by
  obtain ⟨v,z,t,h,_⟩ := prepare T hp r
  have eq : (fun a => constantCoeff (U a)-1) = fun a => (p:T.R a)*z a := by
    funext a
    rw [h a,tangentSeed,map_add,map_one,add_sub_cancel_left,map_add,map_mul,constantCoeff_X,
      mul_zero,zero_add,map_mul,map_natCast,constantCoeff_C]
  rw [eq,D,profile,counts_eq T h,← towerList_zero p]
  exact t.initial hp (tower_locality (T.co.drop hp.pos) hp.pos T.unit)

include hp in
theorem rectangular (r : Regular T U) :
    ∃ (v : ∀ a, PowerSeries (T.R a)) (z : ∀ a, T.R a)
      (t : TangentTower p T.f T.π v z), represents T U v z ∧
        ∀ s j, profile T (p^s) (F T s) (G T U j) (t.fullList s j) := by
  obtain ⟨v,z,t,h,_⟩ := prepare T hp r
  refine ⟨v,z,t,h,?_⟩
  intro s j
  have e := all_kernel_formula t hp T.unit s j
  refine ⟨e.1,?_⟩
  intro a
  simp only [G,h a]
  exact e.2 a

end

/-! The divided series itself commutes with reduction. This includes
    rings in which p is a zero divisor. -/

theorem project_divided {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (p : ℕ) (x y c b : A) (i : ℕ) :
    f (dividedAt p x y c b i) = dividedAt p (f x) (f y) (f c) (f b) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [dividedAt,dividedAt]
    simp only [dividedH,dividedU,dividedA,dividedJ,binTail,iterLift,map_sub,map_add,map_mul,
      map_sum,map_natCast,map_pow,map_one,ih]

abbrev H (c : ∀ a, PowerSeries (T.R a)) (b : ∀ a, T.R a) (i a : ℕ) :=
  middleAt p (c a) (b a) (i+1)

section
variable {U c : ∀ a, PowerSeries (T.R a)} {b : ∀ a, T.R a}
    (t : TangentTower p T.f T.π c b)

include t in
theorem project_H (i a : ℕ) :
    PowerSeries.map (T.π a) (H T c b i (a+1)) = H T c b i a := by
  rw [H,middleAt,project_divided,project_seed,map_C,map_X,(t a).2.1,(t a).2.2.1]
  rfl

theorem project_F (i a : ℕ) : PowerSeries.map (T.π a) (F T i (a+1)) = F T i a := by
  rw [F,project_lift,map_X]

include t hp in
theorem H_order (i a : ℕ) : InitialOrder (p:T.R a) (p^i) (H T c b i a) := by
  cases a with
  | zero =>
    rw [← project_H T t]
    exact (middle_order hp (t 0).1.2.2.1 _ _ (t 0).2.2.2 i).project _ _
  | succ a => exact middle_order hp (t a).1.2.2.1 _ _ (t a).2.2.2 _

include hp in
theorem upper_relation (u : represents T U c b) (i a : ℕ) :
    G T U (i+1) a = (c a)^(p^(i+1)) * F T (i+1) a + (p:PowerSeries (T.R a))*H T c b i a := by
  rw [G,u a]
  exact seed_relation hp _ _ _

include t hp in
theorem associates (u : represents T U c b) (i : ℕ) (hi : p = 2 → 0 < i) (a : ℕ) :
    (∃ v : (PowerSeries (T.R (a+1)))ˣ,
      F T i (a+1) ∣ H T c b i (a+1) - (v:PowerSeries (T.R (a+1))) * G T U i (a+1)) ∧
    (∃ l : (PowerSeries (T.R (a+1)))ˣ,
      H T c b i (a+1) ∣ F T (i+1) (a+1) -
        (l:PowerSeries (T.R (a+1)))*((p:PowerSeries (T.R (a+1)))*F T i (a+1))) := by
  have nil := (t a).1.2.2.1
  have ordf := iter_order hp nil i
  have slope := slope_power hp _ (t a).2.2.2 i
  have delta : p = 2 → atOrigin p (middleAt p (c (a+1)) (b (a+1)) i) = 0 :=
    fun h => middle_residue hp nil _ _ (hi h)
  obtain ⟨_,ha,⟨l,hl⟩,e⟩ := divided_units (atOrigin p) hp (scalar_zero p)
    (origin_lift_unit nil) _ _ _ _ (seed_relation hp (c (a+1)) (b (a+1)) i)
    (ordf.at_zero (pow_pos hp.pos i)) slope delta
  rw [G,u (a+1)]
  refine ⟨⟨ha.unit,?_⟩,⟨l,?_⟩⟩
  · rw [ha.unit_spec]
    exact e
  · rw [F,iterLift_step]
    exact hl

include t hp in
theorem lower_exchange (u : represents T U c b) (i : ℕ) (hi : p = 2 → 0 < i) (a : ℕ) :
    blockCount (H T c b i a) (F T i a) = blockCount (F T i a) (H T c b i a) ∧
      blockCount (F T i a) (H T c b i a) = blockCount (F T i a) (G T U i a) := by
  have nil := (t a).1.nil
  refine ⟨block_exchange nil (H_order T hp t i a) (iter_order hp nil i),?_⟩
  cases a with
  | zero => rw [blockCount_zero_precision (t 0).1,blockCount_zero_precision (t 0).1]
  | succ a =>
    obtain ⟨v,hv⟩ := (associates T hp t u i hi a).1
    exact block_associate v hv

include t hp in
theorem first_shift (u : represents T U c b) (i : ℕ) (hi : p = 2 → 0 < i) (a : ℕ) :
    blockCount (H T c b i (a+1)) (F T (i+1) (a+1)) =
      p^(T.f*p^i)*blockCount (H T c b i a) (F T i a) := by
  obtain ⟨l,hl⟩ := (associates T hp t u i hi a).2
  rw [block_associate l hl,(t a).1.lift hp.pos (H_order T hp t i (a+1)),
    project_H T t,project_F]

include t hp in
theorem final_shift (u : represents T U c b) (i a : ℕ) :
    blockCount (F T (i+1) (a+1)) (G T U (i+1) (a+1)) =
      p^(T.f*p^(i+1))*blockCount (F T (i+1) a) (H T c b i a) := by
  have dv : F T (i+1) (a+1) ∣ G T U (i+1) (a+1) -
      (↑(1:(PowerSeries (T.R (a+1)))ˣ):PowerSeries (T.R (a+1))) *
        ((p:PowerSeries (T.R (a+1)))*H T c b i (a+1)) := by
    rw [upper_relation T hp u,Units.val_one,one_mul,add_sub_cancel_right]
    exact dvd_mul_left _ _
  rw [block_associate 1 dv,(t a).1.lift hp.pos (iter_order hp (t a).1.2.2.1 (i+1)),
    project_F,project_H T t]

end

abbrev increment (p i : ℕ) (xs : List (Option ℕ)) :=
  List.replicate ((p-1)*p^i) (some 1) ++ shiftEntries 2 xs

theorem two_raises (xs : List (Option ℕ)) :
    raiseEntries (raiseEntries xs) = shiftEntries 2 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> exact congrArg (List.cons _) ih

theorem add_units (p i : ℕ) (xs : List (Option ℕ)) :
    raiseEntries (List.replicate (p^(i+1)-p^i) (some 0) ++ raiseEntries xs) =
      increment p i xs := by
  unfold increment
  rw [Nat.sub_mul,one_mul,← pow_succ',← two_raises]
  simp only [raiseEntries,List.map_append,List.map_replicate,Option.map_some]

/-- Every intermediate list in the proof, including the padded list
    before the last multiplication by p. -/
def Intermediate (U c : ∀ a, PowerSeries (T.R a)) (b : ∀ a, T.R a)
    (i : ℕ) (xs : List (Option ℕ)) :=
  profile T (p^i) (F T i) (H T c b i) xs ∧
  profile T (p^i) (H T c b i) (F T i) xs ∧
  profile T (p^i) (H T c b i) (F T (i+1)) (raiseEntries xs) ∧
  profile T (p^(i+1)) (F T (i+1)) (H T c b i)
    (List.replicate (p^(i+1)-p^i) (some 0) ++ raiseEntries xs) ∧
  D T U (i+1) (increment p i xs)

section
variable {U c : ∀ a, PowerSeries (T.R a)} {b : ∀ a, T.R a}

include hp in
theorem double_exchange (t : TangentTower p T.f T.π c b) (u : represents T U c b)
    (i : ℕ) (hi : p = 2 → 0 < i) {xs : List (Option ℕ)}
    (x : D T U i xs) : Intermediate T U c b i xs := by
  have lower := lower_exchange T hp t u i hi
  have x₁ : profile T (p^i) (F T i) (H T c b i) xs :=
    ⟨x.1,fun a => (lower a).2.trans (x.2 a)⟩
  have x₂ : profile T (p^i) (H T c b i) (F T i) xs :=
    ⟨x.1,fun a => (lower a).1.trans (x₁.2 a)⟩
  have x₃ : profile T (p^i) (H T c b i) (F T (i+1)) (raiseEntries xs) :=
    KernelProfile.bump x₂ (blockCount_zero_precision (t 0).1 _ _) (first_shift T hp t u i hi)
  have le := Nat.pow_le_pow_right hp.pos (Nat.le_succ i)
  have y := KernelProfile.pad x₃ le
  have x₄ : profile T (p^(i+1)) (F T (i+1)) (H T c b i)
      (List.replicate (p^(i+1)-p^i) (some 0) ++ raiseEntries xs) := by
    refine ⟨y.1,?_⟩
    intro a
    exact (block_exchange (t a).1.nil (iter_order hp (t a).1.nil (i+1))
      (H_order T hp t i a)).trans (y.2 a)
  refine ⟨x₁,x₂,x₃,x₄,?_⟩
  rw [← add_units]
  exact KernelProfile.bump x₄ (blockCount_zero_precision (t 0).1 _ _) (final_shift T hp t u i)

include hp in
/-- A compatible input and the first residue coefficient suffice.
    One choice of intermediates works for every admissible step and
    for every ordering of the input and output lists. -/
theorem lemma_2_1 (r : Regular T U) :
    (∀ i, ∃ xs, D T U i xs ∧ ∀ ys, D T U i ys ↔ ys.Perm xs) ∧
    D T U 0 [scalarDepth (fun a => constantCoeff (U a)-1)] ∧
    ∃ (v : ∀ a, PowerSeries (T.R a)) (z : ∀ a, T.R a),
      represents T U v z ∧ (∀ a, coeff 1 (U a) = constantCoeff (v a)) ∧
      ∀ i, (p = 2 → 0 < i) → ∀ xs, D T U i xs →
        Intermediate T U v z i xs ∧
        ∀ ys, D T U (i+1) ys ↔ ys.Perm (increment p i xs) := by
  obtain ⟨v,z,t,h,slope⟩ := prepare T hp r
  refine ⟨diagonal_list T hp r,initial T hp r,v,z,h,slope,?_⟩
  intro i hi xs x
  have chain := double_exchange T hp t h i hi x
  have k := chain.2.2.2.2
  exact ⟨chain,fun _ => ⟨fun y => determine T hp y k,fun e => permutation T k e.symm⟩⟩
end

/-! The exceptional first dyadic layer. -/

include hp in
theorem exact_depth {k : ℕ} {u : T.Limit} (hu : IsUnit u) :
    scalarDepth (fun a => T.proj a ((p:T.Limit)^k*u)) = some k := by
  let _ := T.domain hp
  let _ := T.field.nontrivial
  apply depth_ext
  intro a
  rw [← T.limit_depth hp,Option.getD_some,hu.dvd_mul_right]
  refine ⟨?_,fun le => pow_dvd_pow _ le⟩
  intro dv
  by_contra h
  obtain ⟨v,hv⟩ := dvd_trans (pow_dvd_pow (p:T.Limit) (show k+1 ≤ a by omega)) dv
  have eq : (p:T.Limit)*v = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero k (T.p_ne hp))
    rw [← mul_assoc,← pow_succ,← hv,mul_one]
  have bad := congrArg T.red eq
  rw [map_mul,map_natCast,T.residue_p_zero hp,zero_mul,map_one] at bad
  exact zero_ne_one bad

section
variable {A : Type*} [CommRing A]

theorem first_H (k : PowerSeries A) :
    middleAt 2 k 1 1 = dividedH 2 X (tangentSeed 2 k 1) k (PowerSeries.C 1) := by
  rw [middleAt,dividedAt,iterLift_zero,iterLift_zero,pow_zero,pow_one,dividedAt]

theorem H_constant (k : PowerSeries A) :
    constantCoeff (middleAt 2 k 1 1) = 4 := by
  rw [first_H]
  simp only [dividedH,dividedA,binTail,Nat.sub_self,Finset.range_zero,Finset.sum_empty,
    mul_zero,add_zero,pow_zero,mul_one,map_one,map_add,map_mul,constantCoeff_X,
    zero_mul,zero_add,map_natCast]
  ring

theorem dyadic_mod_four (h₂ : (2:A) ≠ 0) (h₄ : (4:A) = 0) (k : PowerSeries A) :
    blockMap X (middleAt 2 k 1 1) = 0 ∧
      blockMap X (tangentSeed 2 k 1) ≠ 0 ∧
      ¬ ∃ v : (SeriesBlock (X (R := A)))ˣ,
        blockMap X (middleAt 2 k 1 1) =
          (v:SeriesBlock X) * blockMap X (tangentSeed 2 k 1) := by
  have zero : blockMap X (middleAt 2 k 1 1) = 0 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      (X_dvd_iff.mpr ((H_constant k).trans h₄))
  have seed : tangentSeed 2 k 1 = k*X + 2 := by rw [tangentSeed,map_one,mul_one,Nat.cast_ofNat]
  refine ⟨zero,?_,?_⟩
  · intro eq
    have co := X_dvd_iff.mp ((Ideal.Quotient.eq_zero_iff_dvd _ _).mp eq)
    rw [seed,map_add,map_mul,constantCoeff_X,mul_zero,zero_add,map_ofNat] at co
    exact h₂ co
  · rw [first_H,seed,map_one]
    exact dyadic_obstruction h₂ h₄ k

/-- Multiplication in the basis 1,x of the first dyadic quotient. -/
def pairValue (a b : A) : SeriesBlock (iterLift 2 (X (R := A)) 1) :=
  blockMap (iterLift 2 X 1) (PowerSeries.C a + PowerSeries.C b * X)

theorem pair_product (u v x y : A) :
    pairValue u v * pairValue x y = pairValue (u*x) (v*x + (u-2*v)*y) := by
  unfold pairValue
  rw [← map_mul,cut_eq,binary_cyclic]
  refine ⟨PowerSeries.C v * PowerSeries.C y,?_⟩
  rw [map_mul,map_add,map_mul,map_mul,map_sub,map_mul,map_ofNat]
  ring

theorem dyadic_matrix (c : PowerSeries A) (b t : A) (ht : X+2 ∣ c-PowerSeries.C t) :
    (∀ x y : A, blockMap (iterLift 2 X 1) (iterLift 2 (tangentSeed 2 c b) 1) * pairValue x y =
      2 * pairValue (binaryA b*x) (binaryE b t*x + (binaryA b-2*binaryE b t)*y)) ∧
    binaryA b * (binaryA b - 2*binaryE b t) = 4*b*(1+b)*(b-t)*(1+b-t) := by
  refine ⟨?_,binary_product _ _⟩
  intro x y
  rw [(cut_eq _ _ _).mpr (binary_linearization c b t ht),map_mul,map_ofNat,mul_assoc,
    ← pair_product]
  rfl
end

section
variable (S : Tower 2)

abbrev slopeSeries (c : S.Limit) (a : ℕ) := PowerSeries.C (S.proj a c)
abbrev three (c : S.Limit) (a : ℕ) := 3+slopeSeries S c a*X

theorem three_tower {c : S.Limit} (h : S.red c ≠ (S.red c)^2) :
    TangentTower 2 S.f S.π (slopeSeries S c) (fun _ => 1) := by
  apply S.co.tower Nat.prime_two S.unit
  · intro a
    rw [slopeSeries,map_C,S.proj_comp]
  · intro a
    exact map_one _
  · rw [slopeSeries,constantCoeff_C]
    exact h

theorem three_repr (c : S.Limit) : represents S (three S c) (slopeSeries S c) (fun _ => 1) := by
  intro a
  rw [three,tangentSeed,map_one]
  ring

theorem three_product {c : S.Limit} (h : S.red c ≠ (S.red c)^2) :
    originDepth 2 (three_tower S h).signProduct = some 2 := by
  let t := three_tower S h
  have co (a : ℕ) : t.sample a = S.proj a c :=
    (sample_unique (t a).1.nil (slopeSeries S c a)).unique (t.sample_spec a)
      (by rw [slopeSeries,sub_self]; exact dvd_zero _)
  have unit : IsUnit ((1-c)*(2-c)) := by
    rw [S.limit_unit_iff Nat.prime_two,map_mul,map_sub,map_one,map_sub,map_ofNat,
      show (2:S.R 1) = 0 from S.residue_p_zero Nat.prime_two,zero_sub]
    obtain ⟨hc,hl,_⟩ := t.sample_units 0
    rw [co] at hc hl
    let _ := S.field.nontrivial
    exact (hl.mul hc.neg).ne_zero
  have eq : (fun a => (↑(2:ℕ):S.R a)*t.signProduct a) =
      fun a => S.proj a ((↑(2:ℕ):S.Limit)^2*((1-c)*(2-c))) := by
    funext a
    rw [TangentTower.signProduct,co,map_mul,map_pow,map_natCast,map_mul,map_sub,
      map_one,map_sub,map_ofNat]
    ring
  rw [originDepth,eq]
  exact exact_depth S Nat.prime_two (k := 2) unit

theorem three_exception {c : S.Limit} (h : S.red c ≠ (S.red c)^2) :
    D S (three S c) 0 [some 1] ∧ D S (three S c) 1 [some 1,some 4] ∧
      ¬D S (three S c) 1 (increment 2 0 [some 1]) ∧
      blockMap X (middleAt 2 (slopeSeries S c 2) 1 1) = 0 ∧
      blockMap X (tangentSeed 2 (slopeSeries S c 2) 1) ≠ 0 := by
  let t := three_tower S h
  have d : originDepth 2 (fun i => (1:S.R i)) = some 1 := by
    have e := exact_depth S Nat.prime_two (k := 1) (u := 1) isUnit_one
    simpa only [originDepth,pow_one,mul_one,map_natCast] using e
  have x₀ := t.initial Nat.prime_two
    (tower_locality (S.co.drop Nat.prime_two.pos) Nat.prime_two.pos S.unit)
  rw [towerList_zero,d] at x₀
  have x₁ := t.binary_profile S.unit
  rw [three_product S h] at x₁
  have bad : ¬D S (three S c) 1 (increment 2 0 [some 1]) := by
    intro e
    have eq : D S (three S c) 1 [some 1,some 4] := by
      rw [D,profile,counts_eq S (three_repr S c)]
      exact x₁
    have k := (e.2 4).symm.trans (eq.2 4)
    have em := Nat.eq_of_mul_eq_mul_left S.hf (Nat.pow_right_injective Nat.prime_two.two_le k)
    exact (by decide : truncMass 4 (increment 2 0 [some 1]) ≠
      truncMass 4 [some 1,some 4]) em
  have h₂ : (2:S.R 2) ≠ 0 := by
    intro z
    have dv : S.proj 2 ((↑(2:ℕ):S.Limit)^1*1) = 0 := by
      rw [pow_one,mul_one,map_natCast,Nat.cast_ofNat,z]
    have le := (S.limit_depth Nat.prime_two _ 2).mp ((S.proj_kernel Nat.prime_two _ _).mp dv)
    rw [exact_depth S Nat.prime_two (k := 1) (u := 1) isUnit_one,Option.getD_some] at le
    omega
  have h₄ : (4:S.R 2) = 0 := by
    have e := (t 2).1.nil
    rw [show (4:S.R 2) = (↑(2:ℕ))^2 by ring,e]
  have dz := dyadic_mod_four h₂ h₄ (slopeSeries S c 2)
  refine ⟨?_,?_,bad,dz.1,dz.2.1⟩
  · rw [D,profile,counts_eq S (three_repr S c)]
    exact x₀
  · rw [D,profile,counts_eq S (three_repr S c)]
    exact x₁
end

/-! Division by a series of finite residual order.  The finite inverse
    is the sum of iterates of -pL.  Its uniqueness makes all the
    precision changes compatible. -/

section
variable {A B : Type*} [CommRing A] [CommRing B] {w a : ℕ}

theorem high_map (f : A →+* B) (z : PowerSeries A) :
    PowerSeries.map f (highPart w z) = highPart w (PowerSeries.map f z) := by
  apply PowerSeries.ext
  intro j
  rw [coeff_map,highPart,coeff_mk,highPart,coeff_mk,coeff_map]

def correction (p w : ℕ) (u : (PowerSeries A)ˣ) (v x : PowerSeries A) :=
  -(p:PowerSeries A) * ((↑(u⁻¹):PowerSeries A)*highPart w (v*x))

theorem correction_add (p w : ℕ) (u : (PowerSeries A)ˣ) (v x y : PowerSeries A) :
    correction p w u v (x+y) = correction p w u v x + correction p w u v y := by
  unfold correction
  rw [mul_add,high_add,mul_add,mul_add]

theorem correction_small (p w : ℕ) (u : (PowerSeries A)ˣ) (v x : PowerSeries A) (n : ℕ) :
    (p:PowerSeries A)^n ∣ (correction p w u v)^[n] x := by
  induction n with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    rw [iterate_succ_apply',hy,correction,mul_left_comm v]
    have eq : (p:PowerSeries A)^n = PowerSeries.C ((p:A)^n) := by rw [map_pow,map_natCast]
    rw [eq,high_scale,← eq]
    refine ⟨-((↑(u⁻¹):PowerSeries A)*highPart w (v*y)),?_⟩
    rw [pow_succ]
    ring

theorem finite_sum_inverse (p w : ℕ) (u : (PowerSeries A)ˣ) (v y : PowerSeries A) (n : ℕ) :
    let C := correction p w u v
    let z := ∑ j ∈ Finset.range n, C^[j] y
    z - C z = y-C^[n] y := by
  dsimp only
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,iterate_zero_apply,sub_self]
    simp [correction,high_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,correction_add,iterate_succ_apply']
    rw [show ∀ a b c d : PowerSeries A, a+b-(c+d) = (a-c)+b-d by
      intros; ring,ih]
    ring

theorem high_factor {h : PowerSeries A} (u : (PowerSeries A)ˣ) (v : PowerSeries A)
    (eq : h = X^w * (u:PowerSeries A) + PowerSeries.C (p:A)*v) (z : PowerSeries A) :
    highPart w (h*z) = (u:PowerSeries A)*(z-correction p w u v z) := by
  rw [eq,add_mul,mul_assoc,mul_assoc,high_add,high_shift,high_scale,map_natCast,
    correction,mul_sub,mul_left_comm (u:PowerSeries A) (-(p:PowerSeries A)),
    u.mul_inv_cancel_left]
  ring

theorem finite_inverse (nil : (p:A)^a = 0) {h : PowerSeries A}
    (u : (PowerSeries A)ˣ) (v : PowerSeries A)
    (eq : h = X^w * (u:PowerSeries A) + PowerSeries.C (p:A)*v) (x : PowerSeries A) :
    highPart w (h * ∑ j ∈ Finset.range a,
      (correction p w u v)^[j] ((↑(u⁻¹):PowerSeries A)*x)) = x := by
  have kill := correction_small p w u v ((↑(u⁻¹):PowerSeries A)*x) a
  rw [← map_natCast (PowerSeries.C (R := A)),← map_pow,nil,map_zero,zero_dvd_iff] at kill
  rw [high_factor u v eq,finite_sum_inverse,kill,sub_zero,u.mul_inv_cancel_left]

end

section
open CyclotomicDepth
variable {w : ℕ} {h : PowerSeries T.Limit}

include hp in
theorem integral_division (ord : InitialOrder (p:T.Limit) w h) :
    Bijective (fun z => highPart w (h*z)) := by
  have bij (a : ℕ) := finite_division (T.co.drop hp.pos a).nil ((ord.project (T.proj a) h))
  constructor
  · intro x y eq
    apply series_ext T
    intro a
    have e := congrArg (PowerSeries.map (T.proj a)) eq
    simp only [high_map,map_mul] at e
    exact (bij a).1 e
  · intro z
    choose q hq using fun a => (bij a).2 (PowerSeries.map (T.proj a) z)
    have co (a : ℕ) : PowerSeries.map (T.π a) (q (a+1)) = q a := by
      apply (bij a).1
      have e := congrArg (PowerSeries.map (T.π a)) (hq (a+1))
      simp only [high_map,map_mul,map_compat] at e
      exact e.trans (hq a).symm
    refine ⟨assemble T q co,?_⟩
    apply series_ext T
    intro a
    simp only [high_map,map_mul,assemble_proj]
    exact hq a

include hp in
theorem integral_remainder (ord : InitialOrder (p:T.Limit) w h) (z : PowerSeries T.Limit) :
    ∃! pair : PowerSeries T.Limit × (Fin w → T.Limit),
      z = h*pair.1 + shortSeries w pair.2 := by
  obtain ⟨q,hq⟩ := (integral_division T hp ord).2 (highPart w z)
  have low : highPart w (z-h*q) = 0 := by
    apply add_right_cancel (b := highPart w (h*q))
    rw [← high_add,sub_add_cancel,zero_add]
    exact hq.symm
  let v := fun i : Fin w => coeff i.val (z-h*q)
  have ev : shortSeries w v = z-h*q := short_recovery low
  refine ⟨(q,v),by dsimp only; rw [ev,add_sub_cancel],?_⟩
  rintro ⟨r,x⟩ e
  change z = h*r+shortSeries w x at e
  have er : r = q := by
    apply (integral_division T hp ord).1
    have h₁ := congrArg (highPart w) e
    rw [high_add,high_short,add_zero] at h₁
    exact h₁.symm.trans hq.symm
  subst r
  refine Prod.ext rfl ?_
  funext i
  have eq : shortSeries w x = z-h*q := by rw [e,add_sub_cancel_left]
  exact (low_short x i).symm.trans (congrArg (coeff i.val) eq)

include hp in
theorem short_basis (ord : InitialOrder (p:T.Limit) w h) :
    Bijective (shortMap w h) := by
  constructor
  · intro x y eq
    obtain ⟨q,hq⟩ := (cut_eq h (shortSeries w x) (shortSeries w y)).mp eq
    have un := integral_remainder T hp ord (shortSeries w x)
    have e : ((0,x) : PowerSeries T.Limit × (Fin w → T.Limit)) = (q,y) :=
      un.unique (by simp) (sub_eq_iff_eq_add.mp hq)
    exact congrArg Prod.snd e
  · intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨q,y⟩,e,_⟩ := integral_remainder T hp ord z
    refine ⟨y,Eq.symm ((cut_eq h z (shortSeries w y)).mpr ⟨q,?_⟩)⟩
    rw [e,add_sub_cancel_right]
end

/-! The middle series and its leading symbol in characteristic zero. -/

section
variable {A : Type*} [CommRing A]

theorem geometric_J (p : ℕ) (g t : A) :
    dividedJ p g t = ∑ j ∈ Finset.range (p-2+1), g^j*t^(p-2-j) := by
  rw [dividedJ,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,add_comm,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have lt := Finset.mem_range.mp hj
  rw [mul_left_comm,← pow_succ',show p-2-1-j+1 = p-2-j by omega]

include hp in
theorem pth_difference (g k f z : A) (eq : g = k*f + p*z) :
    g^p - (k*f)^p = p*z*(g^(p-1)+k*f*dividedJ p g (k*f)) := by
  have bound := hp.two_le
  have e := geom_sum₂_mul g (k*f) p
  have hz : (p:A)*z = g-k*f := by rw [eq]; ring
  rw [hz,geometric_J,show p-2+1 = p-1 by omega,mul_comm (g-k*f)]
  conv_lhs => rw [← e]
  congr 1
  have sp : p = (p-1)+1 := by omega
  conv_lhs =>
    arg 1
    rw [sp]
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,add_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [mul_left_comm,← pow_succ',show p-2-i+1 = p-1-i by omega]

include hp in
theorem lift_formula (v z : A) (e : z = p*v) :
    (1+z)^p - 1 = (p:A)*z*(1+z*binTail p z+v*z^(p-2)) := by
  have b := hp.two_le
  have h : z^p = z*z*z^(p-2) := by rw [← sq,← pow_add,show 2+(p-2) = p by omega]
  rw [bin_expansion hp,h,e]
  ring

include hp in
theorem middle_constant (c : PowerSeries A) (b : A) (i : ℕ) :
    (p:A)*constantCoeff (middleAt p c b i) = (1+p*b)^(p^i)-1 := by
  have e := congrArg constantCoeff (seed_relation hp c b i)
  simp only [iterLift,tangentSeed,map_sub,map_add,map_mul,map_pow,map_natCast,map_one,
    constantCoeff_C,constantCoeff_X,mul_zero,zero_add,add_zero,one_pow,sub_self] at e
  exact e.symm

end

section
open CyclotomicDepth
variable (c : PowerSeries T.Limit) (b : T.Limit)

include hp in
theorem order_iff (h : PowerSeries T.Limit) (w : ℕ) :
    InitialOrder (p:T.Limit) w h ↔
      coeff w (PowerSeries.map T.red h) ≠ 0 ∧
        ∀ j < w, coeff j (PowerSeries.map T.red h) = 0 := by
  simp only [InitialOrder,T.limit_unit_iff hp,coeff_map,T.red_kernel hp]

include hp in
theorem integral_F (i : ℕ) :
    InitialOrder (p:T.Limit) (p^i) (iterLift p X i) := by
  let _ := T.field.nontrivial
  rw [order_iff T hp,project_lift,map_X,iterLift,charp_X hp (T.residue_p_zero hp)]
  refine ⟨by simp [coeff_X_pow],fun j hj => ?_⟩
  rw [coeff_X_pow,ite_eq_right hj.ne]

include hp in
theorem leading_symbol (i : ℕ) :
    let γ := T.red (constantCoeff c)
    let Hbar := PowerSeries.map T.red (middleAt p c b (i+1))
    (∀ j < p^i, coeff j Hbar = 0) ∧
    coeff (p^i) Hbar = (γ-γ^p)^(p^i) := by
  let f := iterLift p (X (R := T.Limit)) i
  let g := iterLift p (tangentSeed p c b) i
  let δ := middleAt p c b i
  let E := dividedU p f g (c^(p^i)) δ
  let r := T.red.comp constantCoeff
  have hf : r f = 0 := by simp [r,f,iterLift]
  have he := (divided_residue r hp.two_le (T.residue_p_zero hp)
    f g (c^(p^i)) δ (seed_relation hp c b i) hf).2.1
  have lead : T.red (constantCoeff E) = (T.red (constantCoeff c) - T.red (constantCoeff c)^p)^(p^i) := by
    rw [prime_difference_power hp (T.residue_p_zero hp)]
    rw [map_pow,← pow_mul,Nat.mul_comm (p^i) p,pow_mul] at he
    exact he
  have eq : PowerSeries.map T.red (middleAt p c b (i+1)) =
      X^(p^i)*PowerSeries.map T.red E := by
    have zero : (p:PowerSeries (T.R 1)) = 0 := by
      simpa only [map_natCast,map_zero] using congrArg PowerSeries.C (T.residue_p_zero hp)
    change PowerSeries.map T.red (f * E + (p:PowerSeries T.Limit)*δ*dividedA p g δ) = _
    rw [map_add,map_mul,map_mul,map_mul,map_natCast,zero,zero_mul,zero_mul,add_zero,
      show f = iterLift p X i from rfl,project_lift,map_X,iterLift,charp_X hp (T.residue_p_zero hp)]
  dsimp only
  rw [eq]
  constructor
  · intro j hj
    rw [coeff_X_pow_mul',ite_eq_right (by omega)]
  · rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_map,
      coeff_zero_eq_constantCoeff_apply,lead]

include hp in
theorem integral_H (i : ℕ) :
    InitialOrder (p:T.Limit) (p^i) (middleAt p c b (i+1)) ↔
      T.red (constantCoeff c) ≠ T.red (constantCoeff c)^p := by
  let _ := T.field.toField
  obtain ⟨low,lead⟩ := leading_symbol T hp c b i
  rw [order_iff T hp,lead,and_iff_left low]
  refine ⟨fun hz eq => hz (by rw [sub_eq_zero.mpr eq,zero_pow (pow_pos hp.pos i).ne']),?_⟩
  exact fun h => pow_ne_zero _ (sub_ne_zero.mpr h)

include hp in
theorem integral_bases (slope : T.red (constantCoeff c) ≠ T.red (constantCoeff c)^p)
    (i : ℕ) :
    Bijective (shortMap (p^i) (iterLift p (X (R := T.Limit)) i)) ∧
    Bijective (shortMap (p^i) (middleAt p c b (i+1))) :=
  ⟨short_basis T hp (integral_F T hp i),short_basis T hp ((integral_H T hp c b i).mpr slope)⟩

include hp in
theorem dyadic_even (i : ℕ) (hi : 0 < i) :
    (p:T.Limit) ∣ constantCoeff (middleAt p c b i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [← T.red_kernel hp,← coeff_zero_eq_constantCoeff_apply,← coeff_map]
  exact (leading_symbol T hp c b j).1 _ (pow_pos hp.pos j)

end

/-! Normalized local matrices. The same compatible implicit branch
    gives a linear factor at characteristic zero and the original
    shift-kernel counts in each positive precision. -/

section
open CyclotomicDepth
variable {I : Type*} [Fintype I] [DecidableEq I]

include hp in
theorem unit_factor (P : Polynomial (PowerSeries T.Limit)) (u : PowerSeries T.Limit)
    (hu : P.IsRoot u) (near : T.red (constantCoeff u) = 1)
    (simple : T.red (constantCoeff (P.derivative.eval 1)) ≠ 0) :
    ∃ Q, P = (Polynomial.X - Polynomial.C u)*Q ∧ IsUnit (Q.eval 1) := by
  obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hu
  refine ⟨Q,hQ,?_⟩
  rw [isUnit_iff_constantCoeff,T.limit_unit_iff hp]
  rw [hQ] at simple
  simpa [Polynomial.derivative_mul,near] using simple

include hp in
theorem matrix_profile (A : Matrix I I (Polynomial (PowerSeries T.Limit)))
    (zero : constantCoeff ((finiteMatrix T A 1).det.eval 1) = 0)
    (simple : constantCoeff ((finiteMatrix T A 1).det.derivative.eval 1) ≠ 0)
    (outside : ∀ z : T.R 1, z = z^p →
      coeff 1 ((finiteMatrix T A 1).det.eval 1) +
        z*constantCoeff ((finiteMatrix T A 1).det.derivative.eval 1) ≠ 0) :
    ∃ U : PowerSeries T.Limit,
      A.det.IsRoot U ∧
      (∃ Q, A.det = (Polynomial.X - Polynomial.C U)*Q ∧ IsUnit (Q.eval 1)) ∧
      Regular T (fun a => PowerSeries.map (T.proj a) U) ∧
      (∀ s j a, shiftBlockCount (p^s) (p^j) (finiteMatrix T A (a+1)) =
        blockCount (F T s (a+1)) ((PowerSeries.map (T.proj (a+1)) U)^(p^j)-1)) ∧
      (∀ i, ∃ xs, D T (fun a => PowerSeries.map (T.proj a) U) i xs ∧
        ∀ ys, D T (fun a => PowerSeries.map (T.proj a) U) i ys ↔ ys.Perm xs) ∧
      (∀ i, (p = 2 → 0 < i) → ∀ xs, D T (fun a => PowerSeries.map (T.proj a) U) i xs →
        ∀ ys, D T (fun a => PowerSeries.map (T.proj a) U) (i+1) ys ↔
          ys.Perm (increment p i xs)) := by
  obtain ⟨c,b,t,roots,ker⟩ := normalized_matrix_profile T.co hp T.hf T.unit
    (finiteMatrix T A) (finite_comp T A) zero simple outside
  let V := fun a => 1+tangentSeed p (c a) (b a)
  have co (a : ℕ) : PowerSeries.map (T.π a) (V (a+1)) = V a := by
    simp only [V,map_add,map_one,project_seed,(t a).2.1,(t a).2.2.1]
  have origin : constantCoeff (V 1) = 1 := by
    simp only [V,tangentSeed,map_add,map_one,map_mul,constantCoeff_X,mul_zero,
      map_natCast,T.residue_p_zero hp,zero_mul,add_zero]
  have regular : Regular T V := by
    refine ⟨co,origin,?_⟩
    intro h
    exact outside _ h (first_order_root _ _ (roots 1) origin)
  let U := assemble T V co
  have near : T.red (constantCoeff U) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,Tower.red,← coeff_map,show U = assemble T V co from rfl,
      assemble_proj,coeff_zero_eq_constantCoeff_apply,origin]
  have sd : T.red (constantCoeff (A.det.derivative.eval 1)) ≠ 0 := by
    have e := Polynomial.eval_map_apply (p := A.det.derivative) (PowerSeries.map T.red) 1
    rw [map_one] at e
    rw [← coeff_zero_eq_constantCoeff_apply,← coeff_map,← e,coeff_zero_eq_constantCoeff_apply,
      ← Polynomial.derivative_map,Tower.red,← finite_det]
    exact simple
  have root := assembled_root T A V co roots
  refine ⟨U,root,unit_factor T hp A.det U root near sd,?_⟩
  simp only [U,assemble_proj]
  refine ⟨regular,?_,diagonal_list T hp regular,?_⟩
  · intro s j a
    rw [ker]
    exact ((all_kernel_formula t hp T.unit s j).2 (a+1)).symm
  · obtain ⟨v,z,_,_,all⟩ := (lemma_2_1 T hp regular).2.2
    exact fun i hi xs x => (all i hi xs x).2
end

/-- A residue root of Y^2-Y-1 supplies a nontrivial slope. Thus the
    exceptional first layer actually occurs over a finite free tower. -/
theorem three_exists :
    ∃ (S : Tower 2) (c : S.Limit), S.red c ≠ (S.red c)^2 ∧
      D S (three S c) 0 [some 1] ∧ D S (three S c) 1 [some 1,some 4] ∧
      ¬D S (three S c) 1 (increment 2 0 [some 1]) := by
  let R := Tower.prime Nat.prime_two
  let _ := R.field.nontrivial
  let P : Polynomial (R.R 1) := Polynomial.X^2 - (Polynomial.X+1)
  have m : P.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [← map_one (Polynomial.C (R := R.R 1)),Polynomial.degree_X_add_C]
    exact_mod_cast (by decide : (1:ℕ) < 2)
  have h : ¬IsUnit P := by
    intro z
    have e := congrArg (fun q : Polynomial (R.R 1) => q.coeff 1) (m.isUnit_iff.mp z)
    simp [P,Polynomial.coeff_X_pow,Polynomial.coeff_one] at e
  obtain ⟨S,f,x,hx⟩ := R.one_root Nat.prime_two P h
  obtain ⟨c,hc⟩ := S.red_onto Nat.prime_two x
  have slope : S.red c ≠ (S.red c)^2 := by
    rw [hc]
    intro eq
    let _ := S.field.nontrivial
    simp only [P,Polynomial.IsRoot,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_X,
      Polynomial.map_one,Polynomial.map_pow,Polynomial.eval_sub,Polynomial.eval_add,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one] at hx
    rw [← eq,sub_add_eq_sub_sub,sub_self,zero_sub,neg_eq_zero] at hx
    exact one_ne_zero hx
  obtain ⟨x₀,x₁,bad,_⟩ := three_exception S slope
  exact ⟨S,c,slope,x₀,x₁,bad⟩

/-! Signed depths at two. The sum is stated at every positive cap,
    so it also records the case in which a signed value is exactly zero. -/

section
variable (S : Tower 2) {c : ∀ i, PowerSeries (S.R i)} {b : ∀ i, S.R i}
    (t : TangentTower 2 S.f S.π c b)

def half (s : Bool × Bool) (a : ℕ) : S.R a :=
  b a + ((if s.1 then -t.sample a else 0) + (if s.2 then 1 else 0))

def signDepth (s : Bool × Bool) : Option ℕ := scalarDepth (fun i => 2*half S t s i)

theorem first_digit : t.sample 1 = constantCoeff (c 1) := by
  have e := t.sample_spec 1
  have hz : (2:PowerSeries (S.R 1)) = 0 := by
    simpa only [map_natCast,map_zero,Nat.cast_ofNat,map_ofNat] using
      congrArg PowerSeries.C (S.residue_p_zero Nat.prime_two)
  rw [hz,add_zero,X_dvd_iff,map_sub,constantCoeff_C,sub_eq_zero] at e
  exact e.symm

theorem four_digits :
    Injective (fun s => half S t s 1) ∧
      ∀ s, half S t s 1 = b 1 + ((if s.1 then constantCoeff (c 1) else 0) +
        (if s.2 then 1 else 0)) := by
  let _ := S.field.toField
  let _ : CharP (S.R 1) 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (S.residue_p_zero Nat.prime_two)
  have hz : (2:S.R 1) = 0 := S.residue_p_zero Nat.prime_two
  have ne : -t.sample 1 = t.sample 1 := by
    rw [neg_eq_iff_add_eq_zero,← two_mul,hz,zero_mul]
  have eq : (fun s => half S t s 1) = signedDigit (b 1) (t.sample 1) 1 := by
    funext s
    rw [half,ne]
    rfl
  obtain ⟨h₁,h₂,_⟩ := t.sample_units 0
  refine ⟨?_,?_⟩
  · rw [eq]
    exact signed_digit_injective _ _ _ h₁.ne_zero one_ne_zero
      (Ne.symm (sub_ne_zero.mp h₂.ne_zero))
  · intro s
    rw [half,ne,first_digit]

theorem signDepth_test (s : Bool × Bool) (a : ℕ) :
    a ≤ (signDepth S t s).getD a ↔ 2*half S t s a = 0 := by
  have co (i : ℕ) : S.π i (2*half S t s (i+1)) = 2*half S t s i := by
    simp only [half,map_mul,map_ofNat,map_add,(t i).2.2.1,apply_ite (S.π i),map_zero,
      map_neg,map_one,t.sample_compat]
  exact (scalarDepth_spec (π := S.π) (x := fun i => 2*half S t s i) co
    (precision_zero_eq (t 0).1 _) a).symm

theorem signed_test (G : ∀ i, Polynomial (PowerSeries (S.R i)))
    (root : ∀ i, (G i).IsRoot (1+tangentSeed 2 (c i) (b i)))
    (simple : ∀ i, IsUnit (constantCoeff ((G (i+1)).derivative.eval 1)))
    (s : Bool × Bool) (a : ℕ) :
    (if s.1 then X+2 else X) ∣ (G (a+1)).eval (if s.2 then -1 else 1) ↔
      a+1 ≤ (signDepth S t s).getD (a+1) := by
  let _ := (tower_level (S.co.drop Nat.prime_two.pos) Nat.prime_two S.hf S.unit a).2
  obtain ⟨e₁,e₂,e₃,e₄⟩ := binary_tests t _ (root (a+1)) (simple a)
  rw [signDepth_test]
  rcases s with ⟨i,j⟩
  cases i <;> cases j <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,e₁,e₂,e₃,e₄,half] <;>
    apply iff_of_eq <;> congr 1 <;> ring

theorem single_layer {s : Bool × Bool} (h : half S t s 1 ≠ 0) : signDepth S t s = some 1 := by
  have one := (signDepth_test S t s 1).mpr (by
    rw [show (2:S.R 1) = 0 from S.residue_p_zero Nat.prime_two,zero_mul])
  have two : ¬ 2 ≤ (signDepth S t s).getD 2 := by
    rw [signDepth_test]
    intro e
    have hz : S.π 1 (half S t s 2) = 0 := (t 1).1.2.1 _ |>.mp e
    have co : S.π 1 (half S t s (1+1)) = half S t s 1 := by
      simp only [half,map_add,(t 1).2.2.1,apply_ite (S.π 1),map_zero,map_neg,map_one,
        t.sample_compat]
    exact h (co.symm.trans hz)
  cases e : signDepth S t s with
  | none => rw [e,Option.getD_none] at two; exact (two le_rfl).elim
  | some n =>
    rw [e,Option.getD_some] at one two
    congr 1
    omega

theorem signed_sum (L : Finset (Bool × Bool)) (h : L.Nonempty) :
    ∃ s ∈ L, (∀ r ∈ L, r ≠ s → signDepth S t r = some 1) ∧
      (∀ a, a ≤ (signDepth S t s).getD a ↔ ∃ r ∈ L, a ≤ (signDepth S t r).getD a) ∧
      ∀ a : ℕ, 0 < a →
        (∑ r ∈ L, min a ((signDepth S t r).getD a)) =
          L.card-1 + min a ((signDepth S t s).getD a) := by
  have choose : ∃ s ∈ L, ∀ r ∈ L, r ≠ s → half S t r 1 ≠ 0 := by
    by_cases ex : ∃ s ∈ L, half S t s 1 = 0
    · obtain ⟨s,hs,es⟩ := ex
      exact ⟨s,hs,fun r _ ne er => ne ((four_digits S t).1 (er.trans es.symm))⟩
    · obtain ⟨s,hs⟩ := h
      exact ⟨s,hs,fun r hr _ er => ex ⟨r,hr,er⟩⟩
  obtain ⟨s,hs,uniq⟩ := choose
  have lo := (signDepth_test S t s 1).mpr (by
    rw [show (2:S.R 1) = 0 from S.residue_p_zero Nat.prime_two,zero_mul])
  have one := fun r hr ne => single_layer S t (uniq r hr ne)
  refine ⟨s,hs,one,?_,?_⟩
  · intro a
    refine ⟨fun e => ⟨s,hs,e⟩,?_⟩
    rintro ⟨r,hr,e⟩
    by_cases eq : r = s
    · rwa [← eq]
    rw [one r hr eq,Option.getD_some] at e
    cases f : signDepth S t s with
    | none => exact le_rfl
    | some n => rw [f,Option.getD_some] at lo; exact e.trans lo
  · intro a ha
    rw [← Finset.sum_erase_add _ _ hs]
    congr 1
    calc
      _ = ∑ _r ∈ L.erase s, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro r hr
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hr
        rw [one r mem ne,Option.getD_some,min_eq_right ha]
      _ = _ := by simp [Finset.card_erase_of_mem hs]
end

end
end Ducci.DiagonalStep
