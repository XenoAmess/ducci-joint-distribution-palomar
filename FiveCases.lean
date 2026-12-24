module
public import MatrixCases
public import OrbitLift
public import BinaryReturn
public import CoefficientLaw

@[expose] public section
namespace Ducci.FiveCases
noncomputable section
open Grid CoefficientLaw Polynomial Function

/-! Residue geometry at b=3 and t=6. -/

theorem excludes_one {K : Type*} [Field K] [CharP K 5] :
    (1+(1:K))^6 ≠ 1 := by
  have h := (ZMod.castHom_injective (n := 5) K).ne
    (by decide : (1+(1:ZMod 5))^6 ≠ 1)
  rwa [map_pow,map_add,map_one] at h

theorem sixth_order {K : Type*} [Field K] [CharP K 5] {x : K} (hx : x^3 = 1)
    (nx : x ≠ 1) : orderOf (1+x) = 6 := by
  obtain ⟨e,h⟩ := cube_identity hx nx
  apply orderOf_eq_of_pow_and_pow_div_prime h
  intro p hp hdiv
  have ep : p = 2 ∨ p = 3 := by
    have z := hp.dvd_mul.mp (show p ∣ 2*3 from hdiv)
    exact z.imp (fun u => (Nat.dvd_prime Nat.prime_two).mp u |>.resolve_left hp.ne_one)
      (fun u => (Nat.dvd_prime Nat.prime_three).mp u |>.resolve_left hp.ne_one)
  rcases ep with rfl|rfl
  · have ne := (ZMod.castHom_injective (n := 5) K).ne (by decide : -(1:ZMod 5) ≠ 1)
    rw [map_neg,map_one] at ne
    change (1+x)^3 ≠ 1
    rw [e,show (-x^2)^3 = -(x^3)^2 by ring,hx,one_pow]
    exact ne
  · change (1+x)^2 ≠ 1
    rw [e,show (-x^2)^2=x^3*x by ring,hx,one_mul]
    exact nx

def basic (K : Type*) [CommRing K] : Symbol2 K := scalarTime (1 + Polynomial.X)

section Residue
variable {K : Type*} [Field K] [CharP K 5] (z : Roots K 3) (w : Roots K 6)

theorem good_point {y x : K} (hy : y^6=1) (e : value (basic K) x y = 0) :
    x ≠ 1 ∧ y = 1+x := by
  simp [basic,scalarTime_zero] at e
  exact ⟨fun h => excludes_one (K:=K) (by rw [e,h] at hy; exact hy),e⟩

theorem point_count : (zeroGrid (basic K) z w).card = 2 := by
  rw [← MatrixCases.nontrivial_card z]
  apply Finset.card_bij (fun u _ => u.1)
  · intro u hu
    rw [MatrixCases.mem_nontrivialRoots]
    exact (good_point (w.pow_eq_one _) ((mem_zeroGrid _ _ _ _).mp hu)).1
  · intro u hu v hv eq
    apply Prod.ext eq
    apply BinaryReturn.root_injective w
    rw [(good_point (w.pow_eq_one _) ((mem_zeroGrid _ _ _ _).mp hu)).2,
      (good_point (w.pow_eq_one _) ((mem_zeroGrid _ _ _ _).mp hv)).2,eq]
  · intro i hi
    obtain ⟨j,hj⟩ := w.exhaustive
      (cube_identity (z.pow_eq_one i) ((MatrixCases.mem_nontrivialRoots _ _).mp hi)).2
    exact ⟨(i,j),by rw [mem_zeroGrid,basic,scalarTime_zero]; simpa using hj,rfl⟩

theorem regular_at (i : Fin 3) (j : Fin 6) :
    independentAt 5 (basic K) (z.val i) (w.val j) := by
  apply (scalarTime_test Nat.prime_five (LiftRealization.scalarMap 5 K) z w
    (1 + Polynomial.X)).mpr _ i j
  intro x hx hy
  simp only [eval_add,eval_one,eval_X] at hy
  have nx : x ≠ 1 := fun e => excludes_one (K:=K) (e ▸ hy)
  rintro ⟨a,ha⟩
  apply five_slope hx nx a
  simpa using ha.symm

theorem one_orbit {u v : Charts 3 6} (hu : u ∈ zeroGrid (basic K) z w)
    (hv : v ∈ zeroGrid (basic K) z w) :
    v = u ∨ (z.val u.1)^5 = z.val v.1 ∧ (w.val u.2)^5 = w.val v.2 := by
  obtain ⟨nx,ey⟩ := good_point (w.pow_eq_one _) ((mem_zeroGrid _ _ _ _).mp hu)
  obtain ⟨_,ef⟩ := good_point (w.pow_eq_one _) ((mem_zeroGrid _ _ _ _).mp hv)
  have hx := z.pow_eq_one u.1
  rcases (five_residue_grid hx nx (z.val v.1)).mp
      ⟨z.pow_eq_one _,by rw [← ef,w.pow_eq_one]⟩ with e|e
  · exact Or.inl (Prod.ext (MatrixCases.injective_roots z e)
      (BinaryReturn.root_injective w (by rw [ey,ef,e])))
  · have ep := (five_frobenius hx nx).1.trans e.symm
    exact Or.inr ⟨ep,by rw [ey,ef,prime_sum_power Nat.prime_five
      (CharP.cast_eq_zero K 5),one_pow,ep]⟩
end Residue

/-! A single integral lift, and its specializations to all levels. -/

abbrev Ring5 := Integral 5

def poly (B : Ring5[X]) := 1 + X + Polynomial.C (5:Ring5)*B

def rule (B : Ring5[X]) : Matrix (Fin 1) (Fin 1) Ring5[X] :=
  Matrix.of fun _ _ => poly B

def array (B : Ring5[X]) := timeSymbol (rule B)

theorem projected_det (S : Tower 5) (B : Ring5[X]) (a : ℕ) :
    detAt S.co Nat.prime_five (levels (array B)) a =
      scalarTime ((poly B).map ((S.proj a).comp (S.incl Nat.prime_five))) := by
  rw [detAt,levels,← RingHom.map_det,array,map_timeSymbol_det,map_timeSymbol_det,scalarTime_det]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply,Polynomial.coe_mapRingHom,rule,
    Matrix.of_apply,Polynomial.map_map]
  rfl

theorem residue_det (S : Tower 5) (B : Ring5[X]) :
    detAt S.co Nat.prime_five (levels (array B)) 1 = basic (S.R 1) := by
  have h : (5:S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_five
  rw [projected_det]
  have hz : (5 : Polynomial (S.R 1)) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C (R := S.R 1)) h
  simp [poly,basic,map_ofNat,hz]

theorem regular (S : Tower 5) (B : Ring5[X]) (z : Roots (S.R 1) 3) (w : Roots (S.R 1) 6) :
    S.logarithmicTest Nat.prime_five 3 6 (detAt S.co Nat.prime_five (levels (array B)) 1) := by
  let _ := S.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr (S.residue_p_zero Nat.prime_five)
  rw [residue_det]
  intro x y hx hy e
  obtain ⟨i,rfl⟩ := z.exhaustive hx
  obtain ⟨j,rfl⟩ := w.exhaustive hy
  exact (S.slope_iff Nat.prime_five _ _).mpr (regular_at z w i j e)

theorem lifted_pair (S : Tower 5) (x y : S.Limit) (hx : x^3=1) (hy : y^6=1)
    (nx : S.red x ≠ 1) (e : S.red y = 1+S.red x) : y = 1+x := by
  let _ := S.domain Nat.prime_five
  have ne : x ≠ 1 := fun h => nx (by rw [h,map_one])
  have hc := (cube_identity hx ne).2
  have eq := S.root_unique Nat.prime_five (b:=6) (by decide)
    (fun a => S.proj a y) (fun a => S.proj a (1+x))
    (fun a => S.proj_comp a _) (fun a => S.proj_comp a _)
    (fun a => by rw [← map_pow,hy,map_one])
    (fun a => by rw [← map_pow,hc,map_one])
    (by change S.red y = S.red (1+x); rw [map_add,map_one,e])
  exact S.limit_ext (congrFun eq)

def residual (S : Tower 5) (x : S.Limit) (B : Ring5[X]) :=
  5 * B.eval₂ (S.incl Nat.prime_five) x

theorem lifted_test (S : Tower 5) (B : Ring5[X]) (x : S.Limit) (s r a : ℕ) :
    signedValueZero 5 s r (detAt S.co Nat.prime_five (levels (array B)) a)
      (S.proj a x) (S.proj a (1+x)) ↔ (5:S.Limit)^a ∣ residual S x B := by
  rw [projected_det]
  simp only [signedValueZero,show (5:ℕ) ≠ 2 by decide,false_and,or_false,scalarTime_zero,
    eval_map,← Polynomial.hom_eval₂]
  have ker := S.proj_kernel Nat.prime_five a (residual S x B)
  simp only [Nat.cast_ofNat] at ker
  rw [← ker]
  simp [poly,eval₂_add,eval₂_mul,residual,map_ofNat,eq_comm]

/-- The two conjugate terminal entries have a single depth, measured
in the integral splitting tower independently of both cycle orders. -/
def Reads (B : Ring5[X]) (c : Option ℕ) : Prop :=
  ∃ (S : Tower 5) (x : S.Limit), x^3 = 1 ∧ S.red x ≠ 1 ∧
    ∀ a, (5:S.Limit)^a ∣ residual S x B ↔ a ≤ c.getD a

def table (w s r : ℕ) (c : Option ℕ) : List (Option ℕ) :=
  List.replicate (w-2*5^min s r) (some 0) ++ middleRow 5 s r 2 (min s r) ++
    List.replicate 2 (c.map (fun k => s+r+k))

theorem table_eq (s r : ℕ) (U : Finset (Charts 3 6)) (d : Charts 3 6 → Option ℕ)
    (c : Option ℕ) (card : U.card = 2) (e : ∀ u ∈ U, d u = c) :
    entries 5 s r 1 U d = table (3*5^s*(6*5^r)) s r c := by
  have eq : U.toList.map (fun u => (d u).map (fun n => n+(s+r))) =
      U.toList.map (fun _ => c.map (fun n => s+r+n)) := by
    apply List.map_congr_left
    intro u hu
    rw [e _ (Finset.mem_toList.mp hu)]
    simp only [Nat.add_comm _ (s+r)]
  rw [entries,eq,List.map_const',Finset.length_toList,card,one_mul]
  rfl

def GridProfile (B : Ring5[X]) (s r : ℕ) (c : Option ℕ) : Prop :=
  KernelProfile 5 1 (3*5^s*(6*5^r))
    (fun a => globalCount (3*5^s) (6*5^r) (levels (array B) a))
    (table (3*5^s*(6*5^r)) s r c)

def ReturnProfile (B : Ring5[X]) (s r : ℕ) (c : Option ℕ) : Prop :=
  KernelProfile 5 1 (3*5^s)
    (fun a => returnCount (3*5^s) (6*5^r) (spatialLevels (rule B) a))
    (table (3*5^s) s r c)

theorem grid_data (B : Ring5[X]) : ∃ c, Reads B c ∧ ∀ s r, GridProfile B s r c := by
  obtain ⟨S,z,w,_,_,G⟩ := integral_smith Nat.prime_five
    (by decide : Nat.Coprime 3 5) (by decide : Nat.Coprime 6 5)
  let _ := S.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr (S.residue_p_zero Nat.prime_five)
  obtain ⟨Z,W,hZ,hW,cZ,cW,H⟩ := G _ (regular S B z w)
  subst z w
  let A := levels (array B)
  let U := zeroGrid (detAt S.co Nat.prime_five A 1) (Z 1) (W 1)
  have eu : U = zeroGrid (basic (S.R 1)) (Z 1) (W 1) := by
    unfold U A
    rw [residue_det]
  have hu2 : U.card = 2 := by rw [eu,point_count]
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have hu' : u ∈ zeroGrid (basic (S.R 1)) (Z 1) (W 1) := eu ▸ hu
  let x : S.Limit := ⟨fun a => (Z a).val u.1,fun a => cZ a _⟩
  let y : S.Limit := ⟨fun a => (W a).val u.2,fun a => cW a _⟩
  have hx : x^3 = 1 := by
    apply S.limit_ext
    intro a
    rw [map_pow,map_one]
    exact (Z a).pow_eq_one _
  have hy : y^6 = 1 := by
    apply S.limit_ext
    intro a
    rw [map_pow,map_one]
    exact (W a).pow_eq_one _
  obtain ⟨nx,ey⟩ := good_point ((W 1).pow_eq_one _) ((mem_zeroGrid _ _ _ _).mp hu')
  have exactY : y = 1+x := lifted_pair S x y hx hy nx ey
  let c := scalarDepth (fun a => S.proj a (residual S x B))
  have depth (a : ℕ) : (5:S.Limit)^a ∣ residual S x B ↔ a ≤ c.getD a := by
    simpa only [Nat.cast_ofNat] using S.limit_depth Nat.prime_five (residual S x B) a
  refine ⟨c,⟨S,x,hx,nx,depth⟩,fun s r => ?_⟩
  obtain ⟨d,test,profile,_⟩ := H s r
  have eq : d u = c := by
    apply depth_ext
    intro a
    cases a with
    | zero => simp
    | succ a =>
      rw [← test u hu a,← depth]
      change signedValueZero 5 s r _ (S.proj (a+1) x) (S.proj (a+1) y) ↔ _
      rw [exactY,lifted_test]
  have atAll (v : Charts 3 6) (hv : v ∈ U) : d v = c := by
    rcases one_orbit (Z 1) (W 1) hu' (eu ▸ hv) with rfl|⟨xx,yy⟩
    · exact eq
    · exact (S.depth_conjugate Nat.prime_five (by decide) (by decide) Z W cZ cW
        A s r d test hu xx yy).2.symm.trans eq
  unfold GridProfile
  rw [← table_eq s r U d c hu2 atAll]
  simpa only [Fintype.card_fin,one_mul] using profile

theorem table_width (s r : ℕ) (c : Option ℕ) :
    (table (3*5^s) s r c).length = 3*5^s := by
  have le : 2*5^min s r ≤ 3*5^s :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) (min_le_left _ _))
  have m := middle_length (p:=5) (by decide) s r 2 (min s r)
  simp only [table,List.length_append,List.length_replicate]
  omega

theorem return_of_grid {B : Ring5[X]} {s r : ℕ} {c : Option ℕ}
    (grid : GridProfile B s r c) : ReturnProfile B s r c := by
  refine ⟨table_width _ _ _,fun a => ?_⟩
  have h := grid.2 a
  dsimp only [levels,array] at h
  rw [map_timeSymbol,return_count] at h
  simpa only [table,truncMass,List.map_append,List.sum_append,List.map_replicate,
    List.sum_replicate,Option.getD_some,Nat.min_zero,smul_eq_mul,mul_zero,zero_add,
    spatialLevels] using h

theorem grid_smith {B : Ring5[X]} {s r : ℕ} {c : Option ℕ} (grid : GridProfile B s r c) :
    let xs := table (3*5^s*(6*5^r)) s r c
    ∃ u v : (Fin 1 → Array2 Ring5 (3*5^s) (6*5^r)) ≃ₗ[Ring5] (Fin xs.length → Ring5),
      ∀ x i, v (matrixAct (array B) x) i = limitEntry Ring5 5 (xs.get i) * u x i := by
  apply matrixAct_limit_smith (projection 5) (fun a x => x.2 a)
    (fun _ _ h => Subtype.ext (funext h))
    (fun x hx => ⟨⟨x,hx⟩,fun _ => rfl⟩) Nat.prime_five
  simpa only [levels,GridProfile,Fintype.card_fin,one_mul] using grid

/-! The examples with infinite depth and a prescribed finite depth. -/

def perturb (h : ℕ) : Ring5[X] := Polynomial.C (5^(h-1))

theorem literal_rule (h : ℕ) (hh : 1 ≤ h) : poly (perturb h) = 1+X+5^h := by
  rw [poly,perturb,← map_mul,← pow_succ',Nat.sub_add_cancel hh,map_pow,map_ofNat]

theorem depth_zero {c : Option ℕ} (hd : Reads 0 c) : c = none := by
  obtain ⟨S,x,_,_,H⟩ := hd
  cases c with
  | none => rfl
  | some k =>
    exact False.elim (Nat.not_succ_le_self k ((H (k+1)).mp (by simp [residual])))

theorem depth_finite {c : Option ℕ} {h : ℕ} (hh : 1 ≤ h)
    (hd : Reads (perturb h) c) : c = some h := by
  obtain ⟨S,x,_,_,H⟩ := hd
  let _ := S.domain Nat.prime_five
  have nz : (5:S.Limit) ≠ 0 := by simpa only [Nat.cast_ofNat] using S.p_ne Nat.prime_five
  have nu : ¬ IsUnit (5:S.Limit) := by
    rw [S.limit_unit_iff Nat.prime_five,map_ofNat]
    have hz : (5:S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_five
    simp [hz]
  have e : residual S x (perturb h) = 5^h := by
    rw [residual,perturb,eval₂_C,map_pow,map_ofNat,← pow_succ',Nat.sub_add_cancel hh]
  apply depth_ext
  intro a
  rw [← H,e,pow_dvd_pow_iff nz nu,Option.getD_some]

/-- The common middle rows remain unchanged for every s and r. -/
theorem both_orders (s r h : ℕ) (hh : 1 ≤ h) :
    GridProfile 0 s r none ∧ ReturnProfile 0 s r none ∧
    GridProfile (perturb h) s r (some h) ∧ ReturnProfile (perturb h) s r (some h) := by
  obtain ⟨c,hc,G⟩ := grid_data 0
  obtain ⟨d,hd,H⟩ := grid_data (perturb h)
  rw [depth_zero hc] at G
  rw [depth_finite hh hd] at H
  exact ⟨G s r,return_of_grid (G s r),H s r,return_of_grid (H s r)⟩

theorem five_fixed (s r : ℕ) :
    KernelProfile 5 1 (3*5^s) (fun a => fixedCount (5^a) (3*5^s) (6*5^r))
      (table (3*5^s) s r none) := by
  have h := (both_orders s r 1 le_rfl).2.1
  have atLevel (a : ℕ) : spatialLevels (rule 0) a = ducciP (ZMod (5^a)) := by
    ext i j : 1
    simp [spatialLevels,rule,poly,ducciP]
  refine ⟨h.1,fun a => ?_⟩
  have e := h.2 a
  dsimp only at e ⊢
  rw [atLevel,← return_count,ducci_fixed_count] at e
  exact e

theorem integral_ducci (s r : ℕ) :
    let xs := table (3*5^s) s r none
    ∃ u v : (ZMod (3*5^s) → Ring5) ≃ₗ[Ring5] (Fin xs.length → Ring5),
      ∀ x i, v (BinaryReturn.integralStep^[6*5^r] x - x) i =
        limitEntry Ring5 5 (xs.get i) * u x i :=
  BinaryReturn.return_limit_smith
    (BinaryReturn.return_smith_of_profile Nat.prime_five (five_fixed s r))

theorem order_450 :
    KernelProfile 5 1 450 (fun a => globalCount 15 30 (levels (array 0) a))
      (List.replicate 440 (some 0) ++ List.replicate 8 (some 1) ++ [none,none]) ∧
    KernelProfile 5 1 15 (fun a => fixedCount (5^a) 15 30)
      (List.replicate 5 (some 0) ++ List.replicate 8 (some 1) ++ [none,none]) :=
  ⟨(both_orders 1 1 1 le_rfl).1,five_fixed 1 1⟩

theorem finite_order_450 (h : ℕ) (hh : 1 ≤ h) :
    KernelProfile 5 1 450 (fun a => globalCount 15 30 (levels (array (perturb h)) a))
      (List.replicate 440 (some 0) ++ List.replicate 8 (some 1) ++ [some (2+h),some (2+h)]) ∧
    KernelProfile 5 1 15 (fun a => returnCount 15 30 (spatialLevels (rule (perturb h)) a))
      (List.replicate 5 (some 0) ++ List.replicate 8 (some 1) ++ [some (2+h),some (2+h)]) :=
  (both_orders 1 1 h hh).2.2

/-! Integral return bases, including perturbations of arbitrary degree. -/
namespace Scalar
variable {R K : Type} [CommRing R] [CommRing K] {n : ℕ}

/-- Evaluation on the spatial shift, with unrestricted polynomial support. -/
def spatial (P : R[X]) : (ZMod n → R) →+ (ZMod n → R) where
  toFun x i := ∑ k ∈ P.support, P.coeff k * x (i+k)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]

def action (P : R[X]) (d : ℕ) : (ZMod n → R) →+ (ZMod n → R) where
  toFun x := (spatial P)^[d] x - x
  map_zero' := by
    have hz : (spatial P)^[d] (0 : ZMod n → R) = 0 := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ_apply',ih,map_zero]
    rw [hz,sub_self]
  map_add' x y := by
    have eq : (spatial P)^[d] (x+y) = (spatial P)^[d] x + (spatial P)^[d] y := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ_apply',ih,map_add,iterate_succ_apply',iterate_succ_apply']
    rw [eq,add_sub_add_comm]

theorem reduction (φ : R →+* K) (P : R[X]) (d : ℕ) (x : ZMod n → R) (j : ZMod n) :
    φ (action P d x j) = action (P.map φ) d (fun i => φ (x i)) j := by
  have h : Semiconj (fun f : ZMod n → R => fun i => φ (f i)) (spatial P) (spatial (P.map φ)) := by
    intro f
    funext i
    simp only [spatial,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_mul,coeff_map]
    symm
    apply Finset.sum_subset (support_map_subset φ _)
    intro k _ hn
    simp only [mem_support_iff,coeff_map,not_not] at hn
    rw [hn,zero_mul]
  change φ ((spatial P)^[d] x j - x j) =
    (spatial (P.map φ))^[d] (fun i => φ (x i)) j - φ (x j)
  rw [map_sub]
  exact congrArg (· - φ (x j)) (congrFun (h.iterate_right d x) j)

theorem scalar_count (Q : Matrix (Fin 1) (Fin 1) R[X]) (n d : ℕ) :
    returnCount n d Q =
      Nat.card {x : ZMod n → R // action (Q default default) d x = 0} := by
  let e := Equiv.funUnique (Fin 1) (ZMod n → R)
  have h : Semiconj e (spatialAct Q) (spatial (Q default default)) := by
    intro x
    change spatialAct Q x default = spatial (Q default default) (x default)
    funext j
    rw [spatialAct,Fintype.sum_unique,Polynomial.sum_def,Finset.sum_apply]
    rfl
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  rw [← e.injective.eq_iff]
  change e ((spatialAct Q)^[d] x) - e x = 0 ↔
    (spatial (Q default default))^[d] (e x) - e x = 0
  rw [h.iterate_right d x]

theorem integral_of_profile {p n d : ℕ} [NeZero n] (hp : p.Prime)
    (Q : Matrix (Fin 1) (Fin 1) (Integral p)[X]) {xs : List (Option ℕ)}
    (prof : KernelProfile p 1 n (fun a => returnCount n d (spatialLevels Q a)) xs) :
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (action (Q default default) d x) i =
        limitEntry (Integral p) p (xs.get i) * u x i := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let T (a : ℕ) := action (n:=n) (spatialLevels Q a default default) d
  have comp (a : ℕ) (x : Word (p^(a+1)) n) (j : ZMod n) :
      primeDrop p a (T (a+1) x j) = T a (fun i => primeDrop p a (x i)) j := by
    have e : (spatialLevels Q (a+1) default default).map (primeDrop p a) =
        spatialLevels Q a default default :=
      congrArg (fun M => M default default) (spatialLevels_comp Q a)
    dsimp only [T]
    rw [reduction,e]
  obtain ⟨ys,len,diag⟩ := additive_linear_smith_tower hp T comp
  have hy : KernelProfile p 1 n (fun a => returnCount n d (spatialLevels Q a)) ys := by
    refine ⟨len.trans (ZMod.card n),fun a => ?_⟩
    dsimp only
    rw [one_mul,scalar_count]
    exact smith_kernel_card hp.pos (diag.level a).forget
  obtain ⟨u,v,cu,cv,eq⟩ := diag.reorder (hy.unique hp.two_le (by decide) prof)
  obtain ⟨U,hu⟩ := BinaryReturn.lift_change u cu
  obtain ⟨V,hv⟩ := BinaryReturn.lift_change v cv
  refine ⟨U,V,fun x i => Subtype.ext (funext fun a => ?_)⟩
  change projection p a (V (action (Q default default) d x) i) =
    projection p a (limitEntry (Integral p) p (xs.get i) * U x i)
  rw [hv,map_mul,project_limitEntry,hu,
    show (fun k => projection p a (action (Q default default) d x k)) =
      T a (fun k => projection p a (x k)) from funext (reduction _ _ _ x)]
  exact eq a (fun k => projection p a (x k)) i

end Scalar

theorem integral_perturbed (s r h : ℕ) (hh : 1 ≤ h) :
    let xs := table (3*5^s) s r (some h)
    ∃ u v : (ZMod (3*5^s) → Ring5) ≃ₗ[Ring5] (Fin xs.length → Ring5),
      ∀ x i, v (Scalar.action (1+X+5^h) (6*5^r) x) i =
        limitEntry Ring5 5 (xs.get i) * u x i := by
  rw [← literal_rule h hh]
  exact Scalar.integral_of_profile Nat.prime_five (rule (perturb h)) (both_orders s r h hh).2.2.2

/-! Actual return counts and the coefficient experiment at precision two. -/

def digits (B : Ring5[X]) : Triple :=
  (integralRed 5 (B.coeff 0),integralRed 5 (B.coeff 1),integralRed 5 (B.coeff 2))

def sample (t : Triple) : Ring5[X] :=
  MonicExtension.low (n:=3) ![(t.1.val:Ring5),(t.2.1.val:Ring5),(t.2.2.val:Ring5)]

theorem sample_spec (t : Triple) : (sample t).degree < 3 ∧ digits (sample t) = t := by
  let v : Fin 3 → Ring5 := ![t.1.val,t.2.1.val,t.2.2.val]
  refine ⟨MonicExtension.low_degree v,?_⟩
  change digits (MonicExtension.low v) = _
  unfold digits
  rw [show (MonicExtension.low v).coeff 0 = v 0 from MonicExtension.low_coeff v 0,
    show (MonicExtension.low v).coeff 1 = v 1 from MonicExtension.low_coeff v 1,
    show (MonicExtension.low v).coeff 2 = v 2 from MonicExtension.low_coeff v 2]
  simp [v]

theorem residue_evaluation (S : Tower 5) [CharP (S.R 1) 5] (x : S.Limit)
    (B : Ring5[X]) (hB : B.degree < 3) :
    let _ := S.field.toField
    S.red (B.eval₂ (S.incl Nat.prime_five) x) = evalFive (digits B) (S.red x) := by
  let _ := S.field.toField
  have e := MonicExtension.low_recover (n:=3) B hB
  dsimp only
  conv => lhs; rw [← e]
  simp [MonicExtension.low,Fin.sum_univ_succ,eval₂_add,eval₂_mul,eval₂_pow,
    evalFive,digits,S.red_incl,add_assoc]

/-- All hypotheses of the abstract depth criterion are supplied by
the actual integral lift and the polynomial coefficients. -/
theorem depth_two {B : Ring5[X]} (hB : B.degree < 3) {c : Option ℕ} (hc : Reads B c) :
    2 ≤ c.getD 2 ↔ diagonal (digits B) := by
  obtain ⟨S,x,hx,nx,H⟩ := hc
  let _ := S.domain Nat.prime_five
  let _ := S.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr (S.residue_p_zero Nat.prime_five)
  have ker (v : S.Limit) : S.red v = 0 ↔ (5:S.Limit) ∣ v := by
    simpa only [Nat.cast_ofNat] using S.red_kernel Nat.prime_five v
  have nz : (5:S.Limit) ≠ 0 := by simpa only [Nat.cast_ofNat] using S.p_ne Nat.prime_five
  have criterion := five_depth S.red ker nz x hx nx (digits B) _
    (residue_evaluation S x B hB)
  have ne : x ≠ 1 := fun e => nx (by rw [e,map_one])
  rw [← H]
  rw [← (cube_identity hx ne).1,show (1+x)-(1+x+5*B.eval₂ (S.incl Nat.prime_five) x) =
    -(5*B.eval₂ (S.incl Nat.prime_five) x) by ring,dvd_neg] at criterion
  exact criterion

theorem middle_capped (s r k : ℕ) :
    aboveLevel (s+r+1) (middleRow 5 s r 2 k) = 0 := by
  induction k with
  | zero => simp [aboveLevel,middleRow]
  | succ k ih =>
    unfold aboveLevel middleRow at *
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_append,List.sum_append,ih,List.map_replicate,List.sum_replicate,
      Option.getD_some,not_lt.mpr (Nat.sub_le _ _),ite_false,smul_eq_mul,mul_zero,zero_add]

theorem table_capped (w s r : ℕ) (c : Option ℕ) :
    aboveLevel (s+r+1) (table w s r c) = if 2 ≤ c.getD 2 then 2 else 0 := by
  have hm := middle_capped s r (min s r)
  unfold aboveLevel at hm ⊢
  simp only [table,List.map_append,List.sum_append,hm,List.map_replicate,List.sum_replicate,
    Option.getD_some,smul_eq_mul]
  cases c <;> simp
  split_ifs <;> omega

/-- Compute H_sr(2) without referring to a chosen list, by differencing
the kernel lengths of the original return operators. -/
def H (B : Ring5[X]) (s r : ℕ) : ℕ :=
  let N a := returnCount (3*5^s) (6*5^r) (spatialLevels (rule B) a)
  Nat.log 5 (N (s+r+2)) - Nat.log 5 (N (s+r+1))

theorem H_eq {B : Ring5[X]} {s r : ℕ} {c : Option ℕ} (g : ReturnProfile B s r c) :
    H B s r = aboveLevel (s+r+1) (table (3*5^s) s r c) := by
  unfold H
  have lo := g.2 (s+r+1)
  have hi := g.2 (s+r+2)
  dsimp only at lo hi ⊢
  rw [lo,hi,Nat.log_pow (by decide),Nat.log_pow (by decide),one_mul,one_mul,
    mass_succ (s+r+1),Nat.add_sub_cancel_left]

open scoped Classical in
theorem H_digits (B : Ring5[X]) (hB : B.degree < 3) (s r : ℕ) :
    H B s r = if diagonal (digits B) then 2 else 0 := by
  obtain ⟨c,hc,grid⟩ := grid_data B
  rw [H_eq (return_of_grid (grid s r)),table_capped]
  exact if_congr (depth_two hB hc) rfl rfl

theorem sample_observation (B : Triple) (s r : ℕ) (o : Signs) :
    H (sample B) s r = fiveTable B o := by
  classical
  rw [H_digits _ (sample_spec B).1,(sample_spec B).2,five_table]

theorem histogram :
    Nat.card {t // ∀ s r, H (sample t) s r = 2} = 5 ∧
    Nat.card {t // ∀ s r, H (sample t) s r = 0} = 120 ∧
    Nat.card {t // H (sample t) 0 0 = 2 ∧ H (sample t) 1 0 = 0 ∧
      H (sample t) 0 1 = 0 ∧ H (sample t) 1 1 = 0} = 0 ∧
    (Nat.card {t // H (sample t) 0 0 = 2} : ℚ) / Nat.card Triple = 1/25 := by
  classical
  have two (t : Triple) (s r : ℕ) : H (sample t) s r = 2 ↔ diagonal t := by
    rw [sample_observation _ _ _ (false,false),five_table]
    split <;> simp_all
  have zero (t : Triple) (s r : ℕ) : H (sample t) s r = 0 ↔ ¬diagonal t := by
    rw [sample_observation _ _ _ (false,false),five_table]
    by_cases h : diagonal t <;> simp [h]
  simp only [two,zero,forall_const]
  exact ⟨five_counts.2.1,five_counts.2.2.1,by simp,five_counts.2.2.2⟩

/-! The comparison at n=d=6. -/
namespace Six

theorem cube_sites {K : Type*} [Field K] (h2 : (2:K)=0) (z : Roots K 3) :
    (zeroGrid (BinaryReturn.symbol K) z z).card = 2 := by
  rw [← MatrixCases.nontrivial_card z]
  apply Finset.card_bij (fun u _ => u.1)
  · intro u hu
    rw [MatrixCases.mem_nontrivialRoots]
    rw [mem_zeroGrid,BinaryReturn.value_zero] at hu
    intro e
    exact BinaryReturn.ne_root_zero z u.2 (by rw [hu,e,one_add_one_eq_two,h2])
  · intro u hu v hv eq
    apply Prod.ext eq
    apply MatrixCases.injective_roots z
    rw [mem_zeroGrid,BinaryReturn.value_zero] at hu hv
    rw [hu,hv,eq]
  · intro i hi
    have hx := z.pow_eq_one i
    have e := (cube_identity hx ((MatrixCases.mem_nontrivialRoots _ _).mp hi)).1
    have neg : -(z.val i)^2 = (z.val i)^2 :=
      neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul,h2,zero_mul])
    have p : (1+z.val i)^3 = 1 := by
      rw [e,neg,← pow_mul,Nat.mul_comm,pow_mul,hx,one_pow]
    obtain ⟨j,hj⟩ := z.exhaustive p
    exact ⟨(i,j),by rw [mem_zeroGrid,BinaryReturn.value_zero]; exact hj,rfl⟩

theorem six_profile :
    KernelProfile 2 1 36 (fun a => globalCount 6 6 (BinaryReturn.matrix (ZMod (2^a))))
      (List.replicate 32 (some 0) ++ [some 1,some 1,none,none]) := by
  obtain ⟨S,⟨z⟩,_⟩ := Tower.exists_grid Nat.prime_two
    (by decide : Nat.Coprime 3 2) (by decide : Nat.Coprime 3 2)
  let _ := S.field.toField
  have h2 : (2:S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_two
  have m : BinaryReturn.M 3 3 = 2 :=
    (BinaryReturn.grid_card z z h2).symm.trans (cube_sites h2 z)
  have h := (BinaryReturn.binary_profile S.co S.hf S.unit
    (by decide : Odd 3) (by decide : Odd 3) z z 1 1).1
  rw [BinaryReturn.entries,m,show BinaryReturn.E 3 3 1 = 2 by decide] at h
  refine ⟨by decide,fun a => ?_⟩
  change globalCount 6 6 (timeSymbol (ducciP (ZMod (2^a)))) = _
  rw [ducci_fixed_count]
  have mass : ∀ n : ℕ, truncMass a
      (List.replicate n (some 0) ++ [some 1,some 1,none,none]) =
        truncMass a [some 1,some 1,none,none] :=
    fun n => by simp [truncMass,List.sum_replicate]
  rw [mass,← mass 2]
  exact h.2 a

theorem six_smith :
    let xs := List.replicate 32 (some 0) ++ [some 1,some 1,none,none]
    ∃ u v : (Fin 1 → Array2 (Integral 2) 6 6) ≃ₗ[Integral 2] (Fin xs.length → Integral 2),
      ∀ x i, v (matrixAct (BinaryReturn.matrix (Integral 2)) x) i =
        limitEntry (Integral 2) 2 (xs.get i) * u x i := by
  apply matrixAct_limit_smith (projection 2) (fun a x => x.2 a)
    (fun _ _ h => Subtype.ext (funext h))
    (fun x hx => ⟨⟨x,hx⟩,fun _ => rfl⟩) Nat.prime_two
  have e (a : ℕ) : (mapSymbol (projection 2 a)).mapMatrix
      (BinaryReturn.matrix (Integral 2)) = BinaryReturn.matrix (ZMod (2^a)) := by
    rw [BinaryReturn.matrix,map_timeSymbol,BinaryReturn.matrix]
    congr 1
    ext i j : 1
    simp [ducciP]
  simp only [e,Fintype.card_fin,one_mul]
  exact six_profile

section Fourier

variable {K : Type*} [Field K] {b : ℕ} [NeZero b] (z : Roots K b)

/-- The tame transform over a field of any cardinality. -/
def transform : (ZMod b → K) ≃ₗ[K] (Fin b → K) := by
  let L : (ZMod b → K) →ₗ[K] (Fin b → K) :=
    { toFun := tame z
      map_add' := map_add _
      map_smul' := fun a x => funext (tame_scale z x a) }
  have onto : Surjective L := by
    intro v
    choose x hx hz using fun j => tame_basis z j (v j) Finset.univ
    refine ⟨∑ j, x j,?_⟩
    change tame z (∑ j, x j) = _
    rw [map_sum]
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · exact hx j
    · exact fun k _ h => hz k j (Finset.mem_univ _) h
    · simp
  let P := LinearEquiv.funCongrLeft K K (ZMod.finEquiv b).symm.toEquiv
  have inj := IsNoetherian.injective_of_surjective_endomorphism (P.toLinearMap.comp L)
    (P.surjective.comp onto)
  exact LinearEquiv.ofBijective L ⟨fun _ _ e => inj (congrArg P e),onto⟩

theorem transform_shift (x : ZMod b → K) (j : Fin b) :
    transform z (fun i => x (i+1)) j = z.val j * transform z x j :=
  tame_shift z x j

def fourier : Array2 K b b ≃ₗ[K] (Charts b b → K) :=
  let first : Array2 K b b ≃ₗ[K] (ZMod b → Fin b → K) :=
    LinearEquiv.piCongrRight (fun _ => transform z)
  let flip : (ZMod b → Fin b → K) ≃ₗ[K] (Fin b → ZMod b → K) :=
    (Equiv.piComm (fun _ _ => K)).toLinearEquiv ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  let second : (Fin b → ZMod b → K) ≃ₗ[K] (Fin b → Fin b → K) :=
    LinearEquiv.piCongrRight (fun _ => transform z)
  first.trans (flip.trans (second.trans (LinearEquiv.curry K K (Fin b) (Fin b)).symm))

omit [NeZero b] in
theorem spatial (x : Fin 1 → ZMod b → K) :
    spatialAct (ducciP K) x 0 = x 0 + (fun i => x 0 (i+1)) := by
  rw [spatialAct,Fintype.sum_unique]
  change (1 + X : Polynomial K).sum (fun k c => fun i => c*x 0 (i+k)) = _
  rw [Polynomial.sum_add_index,Polynomial.sum_X_index,← Polynomial.C_1,Polynomial.sum_C_index]
  · funext i
    simp
  · funext i; exact zero_mul _
  · funext i; exact zero_mul _
  · intro _; funext i; exact zero_mul _
  · intro _ _ _; funext i; exact add_mul _ _ _

theorem eigenvalues (x : Fin 1 → Array2 K b b) (i j : Fin b) :
    fourier z (matrixAct (BinaryReturn.matrix K) x 0) (i,j) =
      (z.val j - 1 - z.val i) * fourier z (x 0) (i,j) := by
  let t (a : ZMod b) := transform z (x 0 a) i
  have e : (fun a => transform z (matrixAct (BinaryReturn.matrix K) x 0 a) i) =
      (fun a => t (a+1)) - (t + z.val i • t) := by
    funext a
    rw [BinaryReturn.matrix,act_timeSymbol,spatial,map_sub,map_add,Pi.sub_apply,Pi.add_apply,
      transform_shift]
    rfl
  change transform z (fun a => transform z (matrixAct (BinaryReturn.matrix K) x 0 a) i) j =
    (z.val j - 1 - z.val i) * transform z t j
  rw [e,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    transform_shift]
  ring

end Fourier


end Six

end
end Ducci.FiveCases
