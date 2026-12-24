module

public import IntegralTest
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace Ducci.Boundary
noncomputable section
open Grid SlopeTest PowerSeries Matrix

/-! When one order is prime to p, the one-variable lifting calculation
requires no assumption about the slope of the implicit branch. -/

section Axis
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d i j : ℕ} {c : ∀ a, PowerSeries (R a)} {b : ∀ a, R a}

theorem axis_zero (drop : ∀ a, DigitDrop p a d (π a)) (s r : ℕ) :
    mixedCounts p s r c b 0 = 1 := by
  have e : (1:R 0) = 0 := precision_zero_eq (π := π) (drop 0) _
  have z : (1:PowerSeries (R 0)) = 0 := by
    rw [← map_one (PowerSeries.C (R := R 0)),e,map_zero]
  have v : (1:SeriesBlock (iterLift p (X (R := R 0)) s)) = 0 := by
    rw [← map_one (blockMap _),z,map_zero]
  unfold mixedCounts blockCount
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨?_⟩,⟨0,by rw [mul_zero]⟩⟩
  intro x y
  apply Subtype.ext
  rw [← one_mul x.val,← one_mul y.val,v,zero_mul,zero_mul]

theorem axis_step (drop : ∀ a, DigitDrop p a d (π a))
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (hb : ∀ a, π a (b (a+1)) = b a) (hp : p.Prime)
    (le : i ≤ j) (hj : p = 2 → 0 < j) (a : ℕ) :
    mixedCounts p i (j+1) c b (a+1) = p^(d*p^i)*mixedCounts p i j c b a := by
  have r := drop a
  have nil := r.2.2.1
  let u := c (a+1)
  let v := b (a+1)
  have eq : iterLift p X i ∣ iterLift p (tangentSeed p u v) j -
      (p:PowerSeries (R (a+1)))*middleAt p u v j := by
    rw [seed_relation hp u v j,add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (iter_dvd hp _ le) _
  have e := raised_count hp r (iter_order hp nil i) (pow_pos hp.pos i) _ eq
    (fun h => middle_residue hp nil u v (hj h))
  unfold u v at e
  rw [project_lift,project_lift,project_seed,map_X,hc,hb] at e
  unfold mixedCounts
  rw [iterLift_step]
  exact e

theorem binary_first (drop : ∀ a, DigitDrop 2 a d (π a))
    (hb : ∀ a, π a (b (a+1)) = b a)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (y : ∀ a, R a)
    (hy : ∀ a, π a (y (a+1)) = y a)
    (hunit : ∀ a, IsUnit (b (a+1)-y (a+1))) :
    KernelProfile 2 d 1 (fun a => scalarCount (2*(2*(b a*y a))))
      (shiftEntries 1 [pairDepth b y]) := by
  have loc := tower_locality (π := π) (fun a => (drop a)) (by decide) field
  have pr (z : ∀ a, R a) (hz : ∀ a, π a (z (a+1)) = z a) (a : ℕ) :
      a ≤ (originDepth 2 z).getD a ↔ 2*z a = 0 := by
    have comp (i : ℕ) : π i ((↑(2:ℕ):R (i+1))*z (i+1)) = (↑(2:ℕ):R i)*z i := by
      rw [map_mul,map_natCast,hz]
    simpa only [originDepth,Nat.cast_ofNat] using
      (scalarDepth_spec (x := fun i => (↑(2:ℕ):R i)*z i) comp
        (precision_zero_eq (π := π) (drop 0) _) a).symm
  let z : ∀ a, R a := fun a => 2*(b a*y a)
  have compat (a : ℕ) : π a (z (a+1)) = z a := by
    unfold z
    rw [map_mul,map_mul,map_ofNat,hb a,hy]
  have dep : scalarDepth z = pairDepth b y := by
    apply depth_ext
    rintro (_|a)
    · simp
    · rw [← scalarDepth_spec compat (precision_zero_eq (π := π) (drop 0) _),
        pairDepth,depthMax_spec,pr b (fun i => hb i),pr y hy]
      exact split_zero _ _ _ (unit_choice (drop a).2.2.1 (loc a) _ _ (hunit a))
  have core : KernelProfile 2 d 1 (fun a => scalarCount (z a)) [pairDepth b y] := by
    refine ⟨rfl,?_⟩
    intro a
    rw [← dep]
    simpa only [truncMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
      scalar_tower (π := π) (fun i => (drop i)) loc z compat a
  rw [shiftEntries_step 0,shiftEntries_zero]
  apply core.bump
  · rw [precision_zero_eq (π := π) (drop 0) (2*z 0),scalarCount_zero,(drop 0).2.2.2.2]
    simp
  · intro a
    have r := (drop a)
    have h := reduction_kernel r.1 r.2.1 (z (a+1))
    rw [r.size (by decide),compat,Nat.cast_ofNat] at h
    rw [Nat.mul_one]
    exact h

def axisDepth (p : ℕ) (b : ∀ a, R a) :=
  if p = 2 then rightDepth b else originDepth p b

theorem axis_profile (drop : ∀ a, DigitDrop p a d (π a)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hc : ∀ a, PowerSeries.map (π a) (c (a+1)) = c a)
    (hb : ∀ a, π a (b (a+1)) = b a) (j : ℕ) :
    KernelProfile p d 1 (mixedCounts p 0 (j+1) c b)
      (shiftEntries (j+1) [axisDepth p b]) := by
  induction j with
  | zero =>
    by_cases eq : p = 2
    · subst p
      have e : mixedCounts 2 0 1 c b = fun a => scalarCount (2*(2*(b a*(1+b a)))) := by
        funext a
        exact axis_right (drop a).nil _ _
      rw [e,axisDepth,ite_eq_left rfl]
      exact binary_first drop hb field (fun i => 1+b i)
        (fun a => by rw [map_add,map_one,hb])
        (fun a => by rw [show b (a+1)-(1+b (a+1)) = -1 by ring]; exact isUnit_one.neg)
    have base : KernelProfile p d 1 (mixedCounts p 0 0 c b) [originDepth p b] := by
      refine ⟨rfl,fun a => ?_⟩
      change tangentCount p 0 (c a) (b a) = _
      rw [tangent_initial hp (drop a).nil]
      simp only [truncMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,originDepth]
      exact scalar_tower drop (tower_locality drop hp.pos field) (fun i => (p:R i)*b i)
        (fun i => by rw [map_mul,map_natCast,hb]) a
    rw [axisDepth,ite_eq_right eq,shiftEntries_step,shiftEntries_zero]
    exact base.bump (axis_zero drop _ _) (by
      simpa using axis_step drop hc hb hp (le_refl 0) (fun h => (eq h).elim))
  | succ j ih =>
    rw [shiftEntries_step]
    exact ih.bump (axis_zero drop _ _) (by
      simpa using axis_step drop hc hb hp (Nat.zero_le (j+1)) (fun _ => Nat.succ_pos j))

theorem depth_spec (drop : ∀ a, DigitDrop p a d (π a)) (hp : p.Prime)
    (hb : ∀ a, π a (b (a+1)) = b a) {a : ℕ} [IsLocalRing (R (a+1))]
    (G : Polynomial (PowerSeries (R (a+1)))) (c : PowerSeries (R (a+1)))
    (root : G.IsRoot (1+tangentSeed p c (b (a+1))))
    (simple : IsUnit (constantCoeff (G.derivative.eval 1))) (j : ℕ) :
    signedZero p 0 (j+1) G ↔ a+1 ≤ (axisDepth p b).getD (a+1) := by
  have nil : IsNilpotent (p:R (a+1)) := ⟨_,(drop a).2.2.1⟩
  have pr (v : ∀ i, R i) (compat : ∀ i, π i (v (i+1)) = v i) :
      a+1 ≤ (originDepth p v).getD (a+1) ↔ (p:R (a+1))*v (a+1) = 0 :=
    (scalarDepth_spec (x := fun i => (p:R i)*v i)
      (fun i => by rw [map_mul,map_natCast,compat]) (precision_zero_eq (drop 0) _) _).symm
  have pos : X ∣ G.eval 1 ↔ a+1 ≤ (originDepth p b).getD (a+1) := by
    rw [local_sign_test G nil _ _ root simple 1 (by simp),X_dvd_iff,pr b hb]
    simp [tangentSeed]
  by_cases eq : p = 2
  · subst p
    have neg : X ∣ G.eval (-1) ↔ a+1 ≤ (originDepth 2 (fun i => 1+b i)).getD (a+1) := by
      rw [local_sign_test G nil _ _ root simple (-1) (by
        rw [map_neg,map_one,Nat.cast_ofNat,show (-1:R (a+1))-1 = -2 by ring]
        exact dvd_neg.mpr dvd_rfl),X_dvd_iff,pr _ (fun i => by rw [map_add,map_one,hb])]
      simp only [tangentSeed,map_sub,map_neg,map_one,map_add,map_mul,constantCoeff_X,
        mul_zero,zero_add,Nat.cast_ofNat,map_ofNat,constantCoeff_C]
      apply iff_of_eq
      congr 1
      ring
    simp only [signedZero,ite_true,axisDepth,rightDepth,pairDepth,depthMax_spec,pos,neg]
  · simp [signedZero,axisDepth,eq,pos]

end Axis
section AxisMatrix
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {π : ∀ a, R (a+1) →+* R a}
    {p d : ℕ} {e : ∀ a, R a ≃+ (Fin d → ZMod (p^a))}
    {I : Type*} [Fintype I] [DecidableEq I]

theorem axis_matrix (co : DigitCoordinates p d π e) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) (j : ℕ) :
    ∃ z, (∀ a, signedZero p 0 (j+1) (A (a+1)).det ↔ a+1 ≤ Option.getD z (a+1)) ∧
      ∀ a, shiftBlockCount 1 (p^(j+1)) (A (a+1)) =
        p^(d*truncMass (a+1) (shiftEntries (j+1) [z])) := by
  have drops := co.drop hp.pos
  let G := fun a => (A a).det
  have c0 := origin_compat G (π := π) comp
  have cd := origin_compat (fun a => (G a).derivative) (π := π)
    (fun a => by rw [← Polynomial.derivative_map,show (G (a+1)).map _ = _ from comp a])
  have dv := tower_dvd_at_one drops hp hd field (fun a => constantCoeff ((G a).eval 1)) c0 zero
  have unit := tower_unit_at_one drops hp.pos field
    (fun a => constantCoeff ((G a).derivative.eval 1)) cd simple
  obtain ⟨U,hU,near,root⟩ := implicit_family drops hp hd field G comp dv unit
  obtain ⟨c,b,hc,hb,eu,slope⟩ := decompose_root drops U hU near
  have rt (a : ℕ) : (A a).det.IsRoot (1 + tangentSeed p (c a) (b a)) := by
    rw [← eu]
    exact root a
  refine ⟨axisDepth p b,?_,?_⟩
  · intro a
    have _ := (tower_level drops hp hd field a).2
    exact depth_spec drops hp hb _ _ (rt _) (unit a) _
  · intro a
    obtain ⟨fin,loc⟩ := tower_level drops hp hd field a
    have nil := (drops a).2.2.1
    have small : ¬IsUnit (1-constantCoeff (1+tangentSeed p (c (a+1)) (b (a+1)))) := by
      have hn : IsNilpotent ((p:R (a+1)) * b (a+1)) :=
        ⟨a+1,by rw [mul_pow,nil,zero_mul]⟩
      simpa [tangentSeed] using hn.neg.not_isUnit
    have cnt := shift_block_count hp nil 0 (j+1) _ _ (rt (a+1)) small (unit a)
    rw [pow_zero] at cnt
    rw [cnt]
    exact (axis_profile drops hp field hc hb j).2 (a+1)

end AxisMatrix

section Origin
variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I] {p a : ℕ}

theorem aug_bijective (hp : p.Prime) (nil : (p:K)^a = 0) :
    Function.Bijective (cycleAug K 1) := by
  have ord := iter_order hp nil 0
  rw [pow_zero] at ord
  have h : Function.Bijective (constantIn (cycleRel K 1)) := rank_one_bijective nil ord
  have eq (x : K) : cycleAug K 1 (constantIn (cycleRel K 1) x) = x := constantCoeff_C _
  constructor
  · intro x y e
    obtain ⟨x,rfl⟩ := h.2 x
    obtain ⟨y,rfl⟩ := h.2 y
    rw [eq,eq] at e
    rw [e]
  · exact fun x => ⟨_,eq x⟩

theorem origin_count (hp : p.Prime) (nil : (p:K)^a = 0)
    (A : Matrix I I (Symbol2 K)) (z w : K) :
    shiftBlockCount 1 1 ((normalize z w).mapMatrix A) =
      Nat.card {x // residual A z w *ᵥ x = 0} := by
  let M := (symbol K 1 1).mapMatrix ((normalize z w).mapMatrix A)
  let h : Function.Bijective (aug K 1 1) := (aug_bijective hp nil).comp
    (aug_bijective hp (cycle_nil nil))
  let e := Equiv.arrowCongr (Equiv.refl I) (Equiv.ofBijective _ h)
  have om : (aug K 1 1).mapMatrix M = residual A z w := by
    ext i j : 1
    change aug K 1 1 (symbol K 1 1 (normalize z w (A i j))) = value (A i j) z w
    rw [symbol_origin,normalize_origin]
  change Nat.card {x // M *ᵥ x = 0} = _
  rw [← om]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  rw [← e.injective.eq_iff]
  have eq : e (M *ᵥ x) = (aug K 1 1).mapMatrix M *ᵥ e x := by
    funext i
    change aug K 1 1 (∑ j, M i j * x j) = ∑ j, aug K 1 1 (M i j) * aug K 1 1 (x j)
    rw [map_sum]
    simp only [map_mul]
  have ez : e 0 = 0 := funext fun i => map_zero (aug K 1 1)
  rw [eq,ez]

theorem pivot_count (M : Matrix I I K) (unit : ∃ i j, IsUnit (M.adjugate i j)) :
    Nat.card {x // M *ᵥ x = 0} = scalarCount M.det := by
  obtain ⟨i,j,h⟩ := unit
  obtain ⟨e,_⟩ := matrix_kernel_equiv M i (Pi.single j 1) (by
    simpa [cramer_eq_adjugate_mulVec,mulVec_single] using h)
  exact Nat.card_congr e

theorem one_residue [Finite K] [Nontrivial K] (field : ∀ x : K, x ≠ 0 → IsUnit x)
    (M : Matrix I I K) (zero : M.det = 0) (one : corank M = 1)
    (isfield : IsField K) : ∃ i j, M.adjugate i j ≠ 0 := by
  let _ := isfield.toField
  apply (residue_kernel field M zero).2
  rw [corank_card,one,pow_one]

end Origin

section Vertical
variable {K L I : Type*} [CommRing K] [CommRing L] [Finite K] [Finite L]
    [Nontrivial K] [Fintype I] [DecidableEq I] {p l : ℕ}

theorem vertical_strict (u : Rectangle K L 1 l)
    (field : ∀ x : K, x ≠ 0 → IsUnit x) (A : Matrix I I L) (det : u.ρ A.det = 0)
    (hl : 1 < l) (a b : L) (ex : A.det = u.x*a + u.y*b) (dy : u.ρ b = 0) :
    Nat.card K < Nat.card {x // A *ᵥ x = 0} := by
  let m := u.y^(l-1)
  have xx : u.x = 0 := by simpa using u.xp
  have lane (i : Fin 1) : u.lane 1 i = u.y := by
    simp [Rectangle.lane]
  have up : u.y*m = 0 := by
    rw [show m = _ from rfl,← pow_succ',Nat.sub_add_cancel (by omega),u.yp]
  have h := (u.frame (by decide : 1-1 ≤ 1) hl).strict field A det (by decide) m 1
    (fun i => by change u.lane 1 i * m = 0; rw [lane,up])
    (by change 1*m = u.top 1; simp [u.repr,m])
  rw [pow_one] at h
  apply h
  intro z hz
  obtain ⟨c,hc⟩ := hz 0
  change u.lane 1 0 * z = u.top c at hc
  rw [lane] at hc
  rw [one_mul,ex,xx,zero_mul,zero_add,mul_comm u.y,mul_assoc,hc,u.act,dy,zero_mul,map_zero]

theorem vertical_necessary (hp : p.Prime) (hz : (p:K) = 0)
    (field : ∀ x : K, x ≠ 0 → IsUnit x)
    (A : Matrix I I (Polynomial (PowerSeries K))) (j : ℕ)
    (zero : constantCoeff (A.det.eval 1) = 0)
    (minimal : shiftBlockCount 1 (p^(j+1)) A = Nat.card K) :
    constantCoeff (A.det.derivative.eval 1) ≠ 0 := by
  let l := p^(j+1)
  have hl : 1 < l := Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt
  have nil : (p:K)^1 = 0 := by rw [pow_one,hz]
  have nil' : (p:CyclicBlock K 1)^1 = 0 := cycle_nil nil
  have hz' : (p:CyclicBlock K 1) = 0 := by simpa using nil'
  have hx : cycleRel K 1 = X^1 := by simp [cycleRel]
  let _ : Finite (CyclicBlock K 1) := Finite.of_injective _ (aug_bijective hp nil).1
  let _ := cycle_finite hp nil' (j+1)
  let F := rectangle hx (charp_X hp hz' (j+1)) Nat.one_pos (by omega)
  let M := (symbol K 1 l).mapMatrix A
  have om : M.det = symbol K 1 l A.det := by
    unfold M
    rw [← RingHom.map_det]
  have det : F.ρ M.det = 0 := by
    change aug K 1 l M.det = _
    rw [om,symbol_origin,zero]
  intro bad
  obtain ⟨a,b,dec,_,dy⟩ := symbol_expand (q := 1) (l := l) A.det zero
  exact (ne_of_lt (vertical_strict F field M det hl a b (om.trans dec) (dy.trans bad)))
    minimal.symm

end Vertical

structure PointLaw (p f n : ℕ) (good : Prop) (sign : ℕ → Prop) (count : ℕ → ℕ) : Prop where
  lower : p^f ≤ count 1
  necessary : count 1 = p^f → good
  sufficient : good → ∃ z, (∀ a : ℕ, sign (a+1) ↔ a+1 ≤ Option.getD z (a+1)) ∧
    ∀ a, count (a+1) = p^(f*truncMass (a+1) (shiftEntries n [z]))

section Local
variable {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (M : ∀ a, Matrix I I (Symbol2 (S.R a))) (z w : ∀ a, S.R a)
    (cm : ∀ a, (mapSymbol (S.π a)).mapMatrix (M (a+1)) = M a)
    (hz : ∀ a, S.π a (z (a+1)) = z a) (hw : ∀ a, S.π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)

def chart (a : ℕ) := (normalize (z a) (w a)).mapMatrix (M a)

theorem chart_det (a : ℕ) :
    (chart S M z w a).det = normalize (z a) (w a) (M a).det := by
  unfold chart
  rw [← RingHom.map_det]

include cm hz hw in
theorem chart_compat (a : ℕ) :
    (chart S M z w (a+1)).det.map (PowerSeries.map (S.π a)) = (chart S M z w a).det := by
  rw [chart_det,chart_det,normalize_map,hz,hw,RingHom.map_det,cm]

include cm hz hw in
theorem residual_compat (a : ℕ) :
    (S.π a).mapMatrix (residual (M (a+1)) (z (a+1)) (w (a+1))) = residual (M a) (z a) (w a) := by
  ext i j : 1
  change S.π a (value (M (a+1) i j) (z (a+1)) (w (a+1))) = value (M a i j) (z a) (w a)
  rw [← hz a,← hw a,← cm a]
  unfold value
  rw [← Polynomial.eval_map_apply]
  have h := Polynomial.eval_map_apply (p := M (a+1) i j) (Polynomial.mapRingHom (S.π a))
    (Polynomial.C (w (a+1)))
  simp only [Polynomial.coe_mapRingHom,Polynomial.map_C] at h
  rw [← h]
  rfl

include hp cm hz hw zero in
theorem at_origin :
    PointLaw p S.f 0 (corank (residual (M 1) (z 1) (w 1)) = 1)
      (fun a => signedValueZero p 0 0 (M a).det (z a) (w a))
      (fun a => shiftBlockCount 1 1 (chart S M z w a)) := by
  let _ := S.field.toField
  have _ : Finite (S.R 1) := (tower_level (S.co.drop hp.pos) hp S.hf S.unit 0).1
  let D := fun a => residual (M a) (z a) (w a)
  have cd : ∀ a, (S.π a).mapMatrix (D (a+1)) = D a := residual_compat S M z w cm hz hw
  have dz : (D 1).det = 0 := by rw [show D 1 = _ from rfl,residual_det,zero]
  have eq (a : ℕ) : shiftBlockCount 1 1 (chart S M z w a) =
      Nat.card {x // D a *ᵥ x = 0} := origin_count hp (S.co.drop hp.pos a).nil _ _ _
  have card : Nat.card (S.R 1) = p^S.f := by simpa using (S.co.drop hp.pos 1).2.2.2.2
  have lower := (residue_kernel S.unit (D 1) dz).1
  refine ⟨by rw [eq,← card]; exact lower,?_,?_⟩
  · intro min
    rw [eq,corank_card,card,← pow_mul] at min
    exact Nat.eq_of_mul_eq_mul_left S.hf
      ((Nat.pow_right_injective hp.two_le min).trans (Nat.mul_one _).symm)
  intro good
  obtain ⟨i,j,ne⟩ := one_residue S.unit (D 1) dz good S.field
  have unit := tower_unit_at_one (S.co.drop hp.pos) hp.pos S.unit
    (fun a => (D a).adjugate i j) (by
      intro a
      change (S.π a).mapMatrix (D (a+1)).adjugate i j = _
      rw [RingHom.map_adjugate,cd]) ne
  have comp (a : ℕ) : S.π a (D (a+1)).det = (D a).det := by rw [RingHom.map_det,cd]
  refine ⟨scalarDepth (fun a => (D a).det),?_,?_⟩
  · intro a
    rw [← scalarDepth_spec comp (precision_zero_eq (S.co.drop hp.pos 0) _)]
    simp [signedValueZero,D,residual_det]
  · intro a
    rw [eq,pivot_count _ ⟨i,j,unit a⟩,shiftEntries_zero]
    simpa only [truncMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
      scalar_tower (S.co.drop hp.pos) (tower_locality (S.co.drop hp.pos) hp.pos S.unit)
        (fun a => (D a).det) comp (a+1)

include hp cm hz hw zero in
theorem at_vertical (j : ℕ) :
    PointLaw p S.f (j+1) (w 1 * value (M 1).det.derivative (z 1) (w 1) ≠ 0)
      (fun a => signedValueZero p 0 (j+1) (M a).det (z a) (w a))
      (fun a => shiftBlockCount 1 (p^(j+1)) (chart S M z w a)) := by
  let _ := S.field.toField
  have _ : Finite (S.R 1) := (tower_level (S.co.drop hp.pos) hp S.hf S.unit 0).1
  have card : Nat.card (S.R 1) = p^S.f := by simpa using (S.co.drop hp.pos 1).2.2.2.2
  have origin : constantCoeff ((chart S M z w 1).det.eval 1) = 0 := by
    rw [chart_det,normalize_origin,zero]
  have simple : constantCoeff ((chart S M z w 1).det.derivative.eval 1) =
      w 1 * value (M 1).det.derivative (z 1) (w 1) := by
    rw [chart_det,normalize_dy]
  rw [← simple]
  refine ⟨?_,?_,?_⟩
  · have le := block_corank hp (S.residue_p_zero hp) 0 (j+1) (M 1) (z 1) (w 1)
    have pos := positive_corank (residual (M 1) (z 1) (w 1)) (by rw [residual_det,zero])
    simp only [Nat.min_eq_left (Nat.zero_le _),pow_zero,mul_one,card] at le
    exact (Nat.le_self_pow (Nat.ne_of_gt pos) _).trans le
  · rw [← card]
    exact vertical_necessary hp (S.residue_p_zero hp) S.unit _ _ origin
  · intro good
    obtain ⟨d,signed,counts⟩ := axis_matrix S.co hp S.hf S.unit (chart S M z w)
      (chart_compat S M z w cm hz hw) origin good j
    refine ⟨d,fun a => ?_,counts⟩
    rw [← signed,chart_det,signed_value_iff (S.co.drop hp.pos (a+1)).nil]

end Local

/-- Appropriate local test at a boundary point. The factors z and w
in the logarithmic derivatives are units on the root grid. -/
def valid {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    (s r : ℕ) (M : Matrix I I (Symbol2 K)) (z w : K) :=
  if s = 0 then
    if r = 0 then corank (residual M z w) = 1
    else w * value M.det.derivative z w ≠ 0
  else z * (M.det.eval (Polynomial.C w)).derivative.eval z ≠ 0

section Point
variable {p s r : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (M : ∀ a, Matrix I I (Symbol2 (S.R a))) (z w : ∀ a, S.R a)
    (cm : ∀ a, (mapSymbol (S.π a)).mapMatrix (M (a+1)) = M a)
    (hz : ∀ a, S.π a (z (a+1)) = z a) (hw : ∀ a, S.π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)

include hp cm hz hw zero in
theorem point_law (edge : s = 0 ∨ r = 0) :
    PointLaw p S.f (s+r) (valid s r (M 1) (z 1) (w 1))
      (fun a => signedValueZero p s r (M a).det (z a) (w a))
      (fun a => shiftBlockCount (p^s) (p^r) (chart S M z w a)) := by
  cases s with
  | zero =>
    cases r with
    | zero => simpa [valid] using at_origin S hp M z w cm hz hw zero
    | succ j => simpa [valid] using at_vertical S hp M z w cm hz hw zero j
  | succ j =>
    obtain rfl : r = 0 := edge.resolve_left (Nat.succ_ne_zero j)
    let T := fun a => (exchange (S.R a)).mapMatrix (M a)
    have ct (a : ℕ) : (mapSymbol (S.π a)).mapMatrix (T (a+1)) = T a := by
      ext i k : 1
      change mapSymbol (S.π a) (exchange _ (M (a+1) i k)) = exchange _ (M a i k)
      rw [exchange_map,← cm a]
      rfl
    have dt (a : ℕ) : (T a).det = exchange _ (M a).det := by
      unfold T
      rw [← RingHom.map_det]
    have zt : value (T 1).det (w 1) (z 1) = 0 := by rw [dt,exchange_value,zero]
    have count (a : ℕ) :
        shiftBlockCount (p^(j+1)) (p^0) (chart S M z w a) =
        shiftBlockCount 1 (p^(j+1)) (chart S T w z a) := by
      have _ : Finite (S.R a) := Nat.finite_of_card_ne_zero (by
        rw [(S.co.drop hp.pos a).2.2.2.2]
        exact pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))
      simpa only [pow_zero,chart,T] using exchange_count hp (S.co.drop hp.pos a).nil
        (j+1) 0 (z a) (w a) (M a)
    have law := at_vertical S hp T w z ct hw hz zt j
    simp only [valid,Nat.succ_ne_zero,ite_false,dt,exchange_dy,signedValueZero,
      exchange_value,count,Nat.add_zero,lt_self_iff_false,and_false,false_and,or_false,
      false_or] at law ⊢
    exact law

end Point

section Assembly
variable {p d n : ℕ} {U : Type*} (Z : Finset U)
    (good : U → Prop) (sign : U → ℕ → Prop) (count : U → ℕ → ℕ)
    (hp : p.Prime) (hd : 0 < d)
    (test : ∀ u ∈ Z, PointLaw p d n (good u) (sign u) (count u))

include hp test in
theorem minimal_criterion (eq : (∏ u ∈ Z, count u 1) = p^(d*Z.card)) :
    ∀ u ∈ Z, good u := by
  intro u hu
  apply (test u hu).necessary
  by_contra h
  have lt : (∏ _u ∈ Z, p^d) < ∏ u ∈ Z, count u 1 :=
    Finset.prod_lt_prod₀ (fun _ _ => pow_pos hp.pos _) (fun u hu => (test u hu).lower)
      ⟨u,hu,lt_of_le_of_ne (test u hu).lower (Ne.symm h)⟩
  rw [Finset.prod_const,← pow_mul,eq] at lt
  exact lt_irrefl _ lt

include hp hd test in
theorem masses (xs : List (Option ℕ))
    (eq : ∀ a, (∏ u ∈ Z, count u (a+1)) = p^(d*truncMass (a+1) xs))
    (all : ∀ u ∈ Z, good u) :
    ∃ depth : U → Option ℕ, (∀ u ∈ Z, ∀ a, sign u (a+1) ↔ a+1 ≤ (depth u).getD (a+1)) ∧
      ∀ a, truncMass (a+1) xs =
        ∑ u ∈ Z, truncMass (a+1) (shiftEntries n [depth u]) := by
  classical
  choose! depth h using fun u (hu : u ∈ Z) => (test u hu).sufficient (all u hu)
  refine ⟨depth,fun u hu => (h u hu).1,fun a => ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hd
  apply Nat.pow_right_injective hp.two_le
  dsimp only
  rw [← eq,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun u hu => (h u hu).2 a
end Assembly

section Global
variable {p b t s r : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p)))

def extended (a : ℕ) :=
  (mapSymbol (scalarIn (S.co.drop hp.pos a).nil)).mapMatrix (levels A a)

theorem extended_det (a : ℕ) :
    (extended S hp A a).det = detAt S.co hp (levels A) a := by
  unfold extended detAt
  rw [← RingHom.map_det]

theorem extended_compat (a : ℕ) :
    (mapSymbol (S.π a)).mapMatrix (extended S hp A (a+1)) = extended S hp A a := by
  ext i j : 1
  change mapSymbol (S.π a) (mapSymbol (scalarIn (S.co.drop hp.pos (a+1)).nil)
      (levels A (a+1) i j)) =
    mapSymbol (scalarIn (S.co.drop hp.pos a).nil) (levels A a i j)
  rw [mapSymbol_comp,scalarIn_comp hp.pos _ (S.co.drop hp.pos a).nil,← mapSymbol_comp,
    ← levels_comp A a]
  rfl

def condition (s r : ℕ) :=
  ∀ u ∈ zeroGrid (detAt S.co hp (levels A) 1) z w,
    valid s r (extended S hp A 1) (z.val u.1) (w.val u.2)

omit [NeZero b] [NeZero t] in
theorem entries_boundary (p a m : ℕ) (Z : Finset (Charts b t))
    (depth : Charts b t → Option ℕ) (edge : s = 0 ∨ r = 0) :
    truncMass a (entries p s r m Z depth) =
      ∑ u ∈ Z, truncMass a (shiftEntries (s+r) [depth u]) := by
  rw [entries_mass]
  apply Finset.sum_congr rfl
  intro u _
  have h0 : min s r = 0 := by omega
  have hm : max s r-min s r = s+r := by omega
  rw [localEntries,hm,h0,towerList_zero]
  simp [truncMass,List.sum_replicate]

omit [NeZero b] [NeZero t] in
theorem table_nonunits {xs : List (Option ℕ)} (edge : s = 0 ∨ r = 0)
    (table : SignedTable S.co hp (levels A) z w s r xs) :
    aboveLevel 0 xs = (zeroGrid (detAt S.co hp (levels A) 1) z w).card := by
  obtain ⟨Z,W,depth,hZ,hW,_,_,sign,perm⟩ := table
  let U := zeroGrid (detAt S.co hp (levels A) 1) z w
  have one (u : Charts b t) (hu : u ∈ U) :
      truncMass 1 (shiftEntries (s+r) [depth u]) = 1 := by
    have d : 1 ≤ (depth u).getD 1 := by
      apply (sign u hu 0).mp
      left
      rw [hZ,hW]
      exact (mem_zeroGrid _ _ _ _).mp hu
    cases e : depth u <;> simp [e,truncMass,shiftEntries] at d ⊢
    omega
  rw [← mass_start]
  have eq : truncMass 1 xs =
      truncMass 1 (entries p s r (Fintype.card I) U depth) := (perm.map _).sum_eq
  rw [eq,entries_boundary _ _ _ _ _ edge]
  simpa using Finset.sum_congr (s₁ := U) rfl one

variable [Nonempty I] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)

include hb ht in
/-- For a boundary order the nonunit count alone detects the complete
table with its signed last row. -/
theorem boundary_equivalence {xs : List (Option ℕ)} (edge : s = 0 ∨ r = 0)
    (profile : KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs) :
    let regular := condition S hp z w A s r
    let table := SignedTable S.co hp (levels A) z w s r xs
    let minimal := aboveLevel 0 xs = (zeroGrid (detAt S.co hp (levels A) 1) z w).card
    (regular ↔ table) ∧ (table ↔ minimal) := by
  classical
  obtain ⟨Z,hZ,cZ⟩ := lift_roots (S.co.drop hp.pos) hp S.hf S.unit hb z
  obtain ⟨W,hW,cW⟩ := lift_roots (S.co.drop hp.pos) hp S.hf S.unit ht w
  let U := zeroGrid (detAt S.co hp (levels A) 1) z w
  let M := extended S hp A
  let good := fun u : Charts b t => valid s r (M 1) (z.val u.1) (w.val u.2)
  let signed := fun (u : Charts b t) a => signedValueZero p s r (M a).det
    ((Z a).val u.1) ((W a).val u.2)
  let count := fun u a => shiftBlockCount (p^s) (p^r) (charts S.co hp Z W (levels A) a u)
  have localLaw (u) (hu : u ∈ U) : PointLaw p S.f (s+r) (good u) (signed u) (count u) := by
    have zero : value (M 1).det ((Z 1).val u.1) ((W 1).val u.2) = 0 := by
      unfold M
      rw [extended_det,hZ,hW]
      exact (mem_zeroGrid _ _ _ _).mp hu
    have law := point_law S hp M (fun a => (Z a).val u.1) (fun a => (W a).val u.2)
      (extended_compat S hp A) (fun a => cZ a u.1) (fun a => cW a u.2) zero edge
    rw [hZ,hW] at law
    exact law
  have split (a : ℕ) : (∏ u ∈ U, count u (a+1)) = p^(S.f*truncMass (a+1) xs) := by
    have _ := (tower_level (S.co.drop hp.pos) hp S.hf S.unit a).1
    have _ : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let nil := (S.co.drop hp.pos (a+1)).nil
    have prof : globalCount (b*p^s) (t*p^r) (levels A (a+1)) = p^truncMass (a+1) xs := by
      simpa only [one_mul] using profile.2 (a+1)
    rw [Nat.mul_comm S.f,pow_mul,← prof,← global_count_descent (scalarIn nil) (S.e (a+1)),
      global_count_split (Z (a+1)) (W (a+1)) hp nil s r hb ht]
    unfold U zeroGrid
    apply Finset.prod_filter_of_ne
    intro u _ hne
    by_contra ne
    have nonzero : constantCoeff ((charts S.co hp Z W (levels A) 1 u).det.eval 1) ≠ 0 := by
      rw [charts_det,hZ,hW,normalize_origin]
      exact ne
    have unit := tower_unit_at_one (S.co.drop hp.pos) hp.pos S.unit
      (fun i => constantCoeff ((charts S.co hp Z W (levels A) i u).det.eval 1))
      (origin_compat (π := S.π) (fun i => (charts S.co hp Z W (levels A) i u).det)
        (charts_compat S.co hp Z W (levels A) cZ cW (levels_det A) u)) nonzero a
    exact hne (shift_block_unit _ _ _ unit)
  have back (eq : aboveLevel 0 xs = U.card) : condition S hp z w A s r := by
    apply minimal_criterion U good signed count hp localLaw
    rw [split 0,mass_start,eq]
  have forward (h : condition S hp z w A s r) : SignedTable S.co hp (levels A) z w s r xs := by
    obtain ⟨d,sign,mass⟩ := masses U good signed count hp S.hf localLaw xs split h
    refine ⟨Z,W,d,hZ,hW,cZ,cW,?_,?_⟩
    · intro u hu a
      rw [← extended_det]
      exact sign u hu a
    · apply recover_with_rank (profile.1.trans
        (entries_length hp.pos s r Fintype.card_pos U d).symm)
      rintro (_|a)
      · simp [truncMass]
      · rw [entries_boundary _ _ _ _ _ edge]
        exact mass a
  have read := table_nonunits S hp z w A (xs := xs) edge
  exact ⟨⟨forward,fun d => back (read d)⟩,⟨read,fun h => forward (back h)⟩⟩

end Global

/-- The three boundary criteria in terms of the original residue matrix
and the unscaled partial derivatives of its determinant. -/
def criterion {p b t : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p)
    (hp : p.Prime) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (s r : ℕ) :=
  let P := detAt S.co hp (levels A) 1
  ∀ u ∈ zeroGrid P z w,
    let x := z.val u.1
    let y := w.val u.2
    match s,r with
    | 0,0 => corank (residual (extended S hp A 1) x y) = 1
    | 0,_+1 => value P.derivative x y ≠ 0
    | _+1,_ => (P.eval (Polynomial.C y)).derivative.eval x ≠ 0

theorem criterion_iff {p b t : ℕ} [NeZero b] [NeZero t]
    {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p))) (s r : ℕ) :
    criterion S hp z w A s r ↔ condition S hp z w A s r := by
  let _ := S.field.toField
  have nz {n : ℕ} [NeZero n] (v : Roots (S.R 1) n) (i : Fin n) : v.val i ≠ 0 := by
    intro h
    have e := v.pow_eq_one i
    rw [h,zero_pow (NeZero.ne n)] at e
    exact zero_ne_one e
  unfold criterion condition
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  cases s <;> cases r <;> simp [valid,extended_det,nz z,nz w]

/-- The boundary test constructed over the integral base for every symbol,
with no postulate about the Smith list or the extension ring. -/
theorem integral_boundary {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))) (s r : ℕ), s = 0 ∨ r = 0 →
        ∃ xs : List (Option ℕ),
          GridLinearSmith p (b*p^s) (t*p^r) (levels A) xs ∧
          KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
            (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
          IntegralDiagonal (b*p^s) (t*p^r) A xs ∧
          (criterion S hp z w A s r ↔ SignedTable S.co hp (levels A) z w s r xs) ∧
          (SignedTable S.co hp (levels A) z w s r xs ↔
            aboveLevel 0 xs = (zeroGrid (detAt S.co hp (levels A) 1) z w).card) := by
  obtain ⟨S,⟨z⟩,⟨w⟩⟩ := Tower.exists_grid hp hb ht
  refine ⟨S,z,w,S.complete z,S.complete w,?_⟩
  intro I _ _ _ A s r edge
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨xs,fin,prof,diag⟩ := integral_diagonal hp A (b*p^s) (t*p^r)
  obtain ⟨e₁,e₂⟩ := boundary_equivalence S hp z w A hb ht edge prof
  exact ⟨xs,fin,prof,diag,(criterion_iff S hp z w A s r).trans e₁,e₂⟩

/-! The strengthened local dimension bounds. We use the last two
homogeneous components of a truncated polynomial module. A second
weight on x also handles a missing y derivative in unequal orders. -/

section Layers
variable {K L : Type*} [CommRing K] [CommRing L] {q l k : ℕ}
    (u : Rectangle K L q l)

def layer (hi : Fin q → L) : AddSubgroup L where
  carrier := {x | ∀ i, ∃ a, hi i*x = u.top a}
  zero_mem' := fun i => ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨a,ha⟩ := hx i
    obtain ⟨b,hb⟩ := hy i
    exact ⟨a+b,by rw [map_add,← ha,← hb,mul_add]⟩
  neg_mem' := by
    intro x hx i
    obtain ⟨a,ha⟩ := hx i
    exact ⟨-a,by rw [map_neg,← ha,mul_neg]⟩

theorem paired_layers [Finite K] [Finite L]
    (hi : Fin q → L) (lo : Fin k → L)
    (H : Fin q → K → L) (D : Fin k → K → L)
    (ph : ∀ i j a, hi i * H j a = if i=j then u.top a else 0)
    (pd : ∀ i j a, lo i * D j a = if i=j then u.top a else 0)
    (off : ∀ i j a, hi i * D j a = 0)
    (g : L) (zero : u.ρ g = 0)
    (kill : ∀ x ∈ layer u hi, ∀ i, lo i * (g*x) = 0) :
    Nat.card K ^ (q+k) ≤ scalarCount g := by
  let W := layer u hi
  let T : W →+ L := AddMonoidHom.mk' (fun x => g*x.val) (fun x y => mul_add _ _ _)
  let first := fun x : Fin q → K => ∑ i, H i (x i)
  let second := fun y : Fin k → K => ∑ i, D i (y i)
  have f (x : Fin q → K) (i) : hi i * first x = u.top (x i) := by
    simp [first,Finset.mul_sum,ph]
  have d (y : Fin k → K) (i) : lo i * second y = u.top (y i) := by
    simp [second,Finset.mul_sum,pd]
  have v (y : Fin k → K) (i) : hi i * second y = 0 := by
    simp [second,Finset.mul_sum,off]
  have r (z : T.range) (i) : hi i * z.val = 0 := by
    obtain ⟨x,hx⟩ := AddMonoidHom.mem_range.mp z.property
    obtain ⟨a,ha⟩ := x.property i
    rw [← hx]
    change hi i * (g*x.val) = 0
    rw [mul_left_comm,ha,u.act,zero,zero_mul,map_zero]
  have t (z : T.range) (i) : lo i * z.val = 0 := by
    obtain ⟨x,hx⟩ := AddMonoidHom.mem_range.mp z.property
    rw [← hx]
    exact kill _ x.property i
  let E : ((Fin q → K) × (Fin k → K)) × T.range → W := fun p =>
    ⟨first p.1.1 + (second p.1.2 + p.2.val),by
      intro i
      exact ⟨p.1.1 i,by rw [mul_add,mul_add,f,v,r,add_zero,add_zero]⟩⟩
  have inj : Function.Injective E := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩ eq
    have e : first x + (second y + z.val) = first x' + (second y' + z'.val) :=
      congrArg Subtype.val eq
    have a : x = x' := by
      funext i
      apply u.inj
      simpa only [mul_add,f,v,r,add_zero] using congrArg (hi i * ·) e
    subst x'
    have e' := add_left_cancel e
    have b : y = y' := by
      funext i
      apply u.inj
      simpa only [mul_add,d,t,add_zero] using congrArg (lo i * ·) e'
    subst y'
    exact Prod.ext rfl (Subtype.ext (add_left_cancel e'))
  have bound := Nat.card_le_card_of_injective E inj
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,
    ← pow_add,rank_nullity T] at bound
  have ker : Nat.card T.ker ≤ scalarCount g := by
    let i : T.ker → {z : L // g*z = 0} := fun x => ⟨x.val.val,x.property⟩
    exact Nat.card_le_card_of_injective i
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : {z : L // g*z = 0} => x.val) h)))
  exact (Nat.le_of_mul_le_mul_right bound (Nat.card_pos (α := T.range))).trans ker

def lane (w n i : ℕ) := u.x^i * u.y^(n-w*i)
def dual (w n i : ℕ) (a : K) :=
  u.x^(q-1-i) * u.y^(l-1-(n-w*i)) * u.ι a

theorem monomial_zero (i j m n : ℕ) (a : K)
    (over : q ≤ i+m ∨ l ≤ j+n) :
    u.x^i*u.y^j*(u.x^m*u.y^n*u.ι a) = 0 := by
  rw [show u.x^i*u.y^j*(u.x^m*u.y^n*u.ι a) = u.x^(i+m)*u.y^(j+n)*u.ι a by
    rw [pow_add,pow_add]; ring]
  rcases over with h|h
  · have z := pow_dvd_pow u.x h
    rw [u.xp,zero_dvd_iff] at z
    rw [z,zero_mul,zero_mul]
  · have z := pow_dvd_pow u.y h
    rw [u.yp,zero_dvd_iff] at z
    rw [z,mul_zero,zero_mul]

theorem weighted_pair {w n i j : ℕ} (hw : 0 < w) (nhi : n < l)
    (hj : j < q) (fit : w*j ≤ n) (a : K) :
    lane u w n i * dual u w n j a = if i = j then u.top a else 0 := by
  unfold lane dual
  split
  · next eq =>
    subst i
    rw [show u.x^j*u.y^(n-w*j)*(u.x^(q-1-j)*u.y^(l-1-(n-w*j))*u.ι a) =
      u.x^(j+(q-1-j))*u.y^((n-w*j)+(l-1-(n-w*j)))*u.ι a by rw [pow_add,pow_add]; ring,
      Nat.add_sub_of_le (by omega : j ≤ q-1),Nat.add_sub_of_le (by omega : n-w*j ≤ l-1),u.repr]
  · next ne =>
    apply monomial_zero
    rcases lt_or_gt_of_ne ne with lt|gt
    · have := Nat.mul_lt_mul_of_pos_left lt hw
      omega
    · omega

theorem weighted_off {w n i j : ℕ} (nhi : n < l)
    (hj : j < q) (fit : w*j < n) (a : K) :
    lane u w n i * dual u w (n-1) j a = 0 := by
  apply monomial_zero
  by_cases h : i ≤ j
  · have := Nat.mul_le_mul_left w h
    omega
  · omega

theorem weighted_scalar [Finite K] [Finite L] (w n k : ℕ)
    (weight : w = 1 ∨ w = 2) (nhi : n < l)
    (high : ∀ i : Fin q, w*i.val ≤ n)
    (low : ∀ i : Fin k, i.val < q ∧ w*i.val < n)
    (g a b : L) (zero : u.ρ g = 0) (ex : g = u.x*a + u.y*b)
    (dy : u.ρ b = 0) (dx : w = 1 → u.ρ a = 0)
    (yx : u.ρ u.y = 0) :
    Nat.card K ^ (q+k) ≤ scalarCount g := by
  let upper := fun i : Fin q => lane u w n i.val
  let lower := fun i : Fin k => lane u w (n-1) i.val
  refine paired_layers u upper lower (fun i => dual u w n i.val)
    (fun i => dual u w (n-1) i.val) ?_ ?_ ?_ g zero ?_
  · intro i j z
    simpa only [Fin.val_inj] using
      weighted_pair u (i := i.val) (by omega : 0 < w) nhi j.isLt (high j) z
  · intro i j z
    simpa only [Fin.val_inj] using weighted_pair u (i := i.val) (by omega : 0 < w)
      (by omega : n-1 < l) (low j).1 (Nat.le_sub_one_of_lt (low j).2) z
  · intro i j z
    exact weighted_off u nhi (low j).1 (low j).2 z
  intro z hz i
  obtain ⟨hi,fit⟩ := low i
  have killY : lower i * u.y * z * b = 0 := by
    obtain ⟨c,hc⟩ := hz ⟨i.val,hi⟩
    have e : lower i * u.y = upper ⟨i.val,hi⟩ := by
      unfold lower upper lane
      rw [mul_assoc,← pow_succ,show n-1-w*i.val+1 = n-w*i.val by omega]
    rw [e,hc,mul_comm,u.act,dy,zero_mul,map_zero]
  have killX : lower i * u.x * z * a = 0 := by
    have e : lower i * u.x = u.x^(i.val+1) * u.y^(n-1-w*i.val) := by
      unfold lower lane
      rw [pow_succ,mul_right_comm]
    rw [e]
    by_cases h : i.val+1 < q
    · let j : Fin q := ⟨i.val+1,h⟩
      obtain ⟨c,hc⟩ := hz j
      have hu : w*(i.val+1) ≤ n := high j
      rw [Nat.mul_succ] at hu
      have rel : u.x^(i.val+1) * u.y^(n-1-w*i.val) =
          u.y^(w-1)*upper j := by
        change _ = u.y^(w-1)*(u.x^(i.val+1)*u.y^(n-w*(i.val+1)))
        rw [mul_left_comm,← pow_add,Nat.mul_succ,show w-1+(n-(w*i.val+w)) = n-1-w*i.val by omega]
      rw [rel,mul_assoc _ (upper j) z,hc]
      rcases weight with hw|hw
      · rw [hw,Nat.sub_self,pow_zero,one_mul,mul_comm,u.act,dx hw,zero_mul,map_zero]
      · rw [hw,show 2-1 = 1 by decide,pow_one,u.act,yx,zero_mul,map_zero,zero_mul]
    · rw [show i.val+1 = q by omega,u.xp,zero_mul,zero_mul,zero_mul]
  change lower i * (g*z) = 0
  rw [ex,show lower i * ((u.x*a+u.y*b)*z) =
    lower i*u.x*z*a + lower i*u.y*z*b by ring,killX,killY,zero_add]

end Layers

section Singularity
variable {K I : Type*} [Field K] [Finite K] [Fintype I] [DecidableEq I] {p s r : ℕ}

theorem pivotal_block
    (s r : ℕ) (A : Matrix I I (Symbol2 K)) (z w : K)
    (zero : value A.det z w = 0) (one : corank (residual A z w) = 1) :
    shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) =
      scalarCount (symbol K (p^s) (p^r) (normalize z w A.det)) := by
  let q := p^s
  let l := p^r
  let M := (symbol K q l).mapMatrix ((normalize z w).mapMatrix A)
  have eq : (aug K q l).mapMatrix M = residual A z w := by
    ext i j : 1
    change aug K q l (symbol K q l (normalize z w (A i j))) = value (A i j) z w
    rw [symbol_origin,normalize_origin]
  have zd : (residual A z w).det = 0 := by rw [residual_det,zero]
  obtain ⟨i,j,nz⟩ := one_residue (fun x hx => isUnit_iff_ne_zero.mpr hx) _ zd one
    (Field.toIsField _)
  have unit : IsUnit (M.adjugate i j) := by
    rw [cycleAug_unit,cycleAug_unit]
    change IsUnit ((aug K q l).mapMatrix M.adjugate i j)
    rw [RingHom.map_adjugate (aug K q l) M,eq]
    exact isUnit_iff_ne_zero.mpr nz
  have det : M.det = symbol K q l (normalize z w A.det) := by
    unfold M
    rw [← RingHom.map_det,← RingHom.map_det]
  rw [← det]
  exact pivot_count M ⟨i,j,unit⟩

theorem singular_bound (hp : p.Prime) (hz : (p:K) = 0)
    (A : Matrix I I (Symbol2 K)) (z w : K)
    (zero : value A.det z w = 0) (dy : value A.det.derivative z w = 0)
    (sr : s ≤ r) (dx : s = r → (A.det.eval (Polynomial.C w)).derivative.eval z = 0) :
    Nat.card K ^ (if s = r then 2*p^s-1 else 2*p^s) ≤
      shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) := by
  let q := p^s
  let l := p^r
  have pq : 0 < q := pow_pos hp.pos _
  have pl : 0 < l := pow_pos hp.pos _
  by_cases one : corank (residual A z w) = 1
  swap
  · have pos := positive_corank (residual A z w) (by rw [residual_det,zero])
    have le := block_corank hp hz s r A z w
    rw [min_eq_left sr] at le
    apply le_trans _ le
    apply Nat.pow_le_pow_right Nat.card_pos
    have two := Nat.mul_le_mul_right (p^s) (show 2 ≤ corank (residual A z w) by omega)
    split <;> omega
  rw [pivotal_block _ _ _ _ _ zero one]
  let G := normalize z w A.det
  have g0 : constantCoeff (G.eval 1) = 0 := by rw [show G = _ from rfl,normalize_origin,zero]
  have nil : (p:K)^1 = 0 := by rw [pow_one,hz]
  have nil' : (p:CyclicBlock K q)^1 = 0 := cycle_nil nil
  have hz' : (p:CyclicBlock K q) = 0 := by simpa using nil'
  let _ := cycle_finite hp nil s
  let _ := cycle_finite hp nil' r
  let F := rectangle (charp_X hp hz s) (charp_X hp hz' r) pq pl
  have y0 : F.ρ F.y = 0 := by
    change aug K q l (blockMap (cycleRel (CyclicBlock K q) l) X) = 0
    rw [aug,RingHom.comp_apply,cycleAug_block,constantCoeff_X,map_zero]
  have zg : F.ρ (symbol K q l G) = 0 := by
    change aug K q l _ = _
    rw [symbol_origin,g0]
  obtain ⟨a,b,dec,dax,dby⟩ := symbol_expand (q := q) (l := l) G g0
  have by0 : F.ρ b = 0 := dby.trans (by unfold G; rw [normalize_dy,dy,mul_zero])
  split
  · next eq =>
    have ax0 : F.ρ a = 0 := dax.trans (by unfold G; rw [normalize_dx,dx eq,mul_zero])
    have ql : q = l := by unfold q l; rw [eq]
    rw [show 2*p^s-1 = q+(q-1) by change 2*q-1 = _; omega]
    exact weighted_scalar F 1 (q-1) (q-1) (Or.inl rfl) (by omega)
      (fun i => by omega) (fun i => by omega) _ _ _ zg dec by0 (fun _ => ax0) y0
  · next ne =>
    have ql : 2*q ≤ l := by
      calc
        _ ≤ p*q := Nat.mul_le_mul_right _ hp.two_le
        _ = p^(s+1) := (pow_succ' p s).symm
        _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
    rw [show 2*p^s = q+q by rw [two_mul]]
    exact weighted_scalar F 2 (2*q-1) q (Or.inr rfl) (by omega)
      (fun i => by omega) (fun i => by omega) _ _ _ zg dec by0 (by simp) y0

end Singularity

section Orientation
variable {p : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (S : Tower p) (hp : p.Prime)
    (M : ∀ a, Matrix I I (Symbol2 (S.R a))) (z w : ∀ a, S.R a)
    (cm : ∀ a, (mapSymbol (S.π a)).mapMatrix (M (a+1)) = M a)
    (hz : ∀ a, S.π a (z (a+1)) = z a) (hw : ∀ a, S.π a (w (a+1)) = w a)
    (zero : value (M 1).det (z 1) (w 1) = 0)

theorem unique_contact {K : Type*} [CommRing K] {G : Polynomial (PowerSeries K)}
    {a b : ℕ} (ha : DeterminantContact p G a) (hb : DeterminantContact p G b) :
    a = b := by
  obtain ⟨i,hi,di⟩ := ha.2.1
  obtain ⟨j,hj,dj⟩ := hb.2.1
  exact le_antisymm (hb.2.2 i hi a ha.1 di) (ha.2.2 j hj b hb.1 dj)

include hp cm hz hw zero in
theorem contact_count {e : ℕ}
    (simple : simpleY (normalize (z 1) (w 1) (M 1).det))
    (cap : DeterminantContact p (normalize (z 1) (w 1) (M 1).det) e) :
    shiftBlockCount p p (chart S M z w 2) = p^(S.f*(p+e)) := by
  rw [← chart_det S M z w] at simple cap
  have origin : constantCoeff ((chart S M z w 1).det.eval 1) = 0 := by
    rw [chart_det,normalize_origin,zero]
  obtain ⟨a,ac,_,_,_,counts⟩ := matrix_layers (S.co.drop hp.pos) hp S.hf S.unit
    (chart S M z w) (chart_compat S M z w cm hz hw) origin simple
  have eq := unique_contact ac cap
  simpa [eq] using (counts 0 0).2.2

include hp cm hz hw zero in
/-- The capped order at an equal-index point is the same in the two
permissible orientations, by recovering it from one intrinsic kernel. -/
theorem contact_exchange {e f : ℕ}
    (y : simpleY (normalize (z 1) (w 1) (M 1).det))
    (x : simpleY (normalize (w 1) (z 1) (exchange _ (M 1).det)))
    (e₁ : DeterminantContact p (normalize (z 1) (w 1) (M 1).det) e)
    (e₂ : DeterminantContact p (normalize (w 1) (z 1) (exchange _ (M 1).det)) f) : e = f := by
  let T := fun a => (exchange (S.R a)).mapMatrix (M a)
  have ct (a : ℕ) : (mapSymbol (S.π a)).mapMatrix (T (a+1)) = T a := by
    ext i k : 1
    change mapSymbol (S.π a) (exchange _ (M (a+1) i k)) = exchange _ (M a i k)
    rw [exchange_map,← cm a]
    rfl
  have dt : (T 1).det = exchange _ (M 1).det := by unfold T; rw [← RingHom.map_det]
  have zt : value (T 1).det (w 1) (z 1) = 0 := by rw [dt,exchange_value,zero]
  rw [← dt] at x e₂
  have c₁ := contact_count S hp M z w cm hz hw zero y e₁
  have c₂ := contact_count S hp T w z ct hw hz zt x e₂
  have _ : Finite (S.R 2) := (tower_level (S.co.drop hp.pos) hp S.hf S.unit 1).1
  have eq : shiftBlockCount p p (chart S M z w 2) = shiftBlockCount p p (chart S T w z 2) := by
    simpa only [pow_one,chart,T] using exchange_count hp (S.co.drop hp.pos 2).nil
      1 1 (z 2) (w 2) (M 2)
  rw [c₁,c₂] at eq
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left S.hf (Nat.pow_right_injective hp.two_le eq))

end Orientation

/-- The binomial coefficient valuation used to read the first surviving
power. Pascal's identity simultaneously excludes p from the previous row. -/
theorem choose_valuation {p k : ℕ} (hp : p.Prime) (j : ℕ) (lt : j < p^k) :
    ¬p ∣ (p^k-1).choose j ∧
      (0 < j → ((p^k).choose j).factorization p = k - j.factorization p) := by
  induction j with
  | zero => simp [hp.not_dvd_one]
  | succ j ih =>
    have nz := (ih (by omega)).1
    have e := Nat.add_one_mul_choose_eq (p^k-1) j
    rw [Nat.sub_add_cancel (pow_pos hp.pos _)] at e
    have cn := (Nat.choose_pos (show j+1 ≤ p^k by omega)).ne'
    have v := congrArg (fun n : ℕ => n.factorization p) e
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
      (Nat.choose_pos (by omega : j ≤ p^k-1)).ne',
      Nat.factorization_mul cn (Nat.succ_ne_zero _),_root_.add_apply,_root_.add_apply,
      Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd nz] at v
    change k+0 = ((p^k).choose (j+1)).factorization p + (j+1).factorization p at v
    have small : (j+1).factorization p < k := by
      by_contra! ge
      exact (not_le_of_gt lt) (Nat.le_of_dvd (Nat.succ_pos _)
        ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr ge))
    have hfac : 1 ≤ ((p^k).choose (j+1)).factorization p := by omega
    have dvd : p ∣ (p^k).choose (j+1) := by
      have d := (hp.pow_dvd_iff_le_factorization cn).mpr
        hfac
      simpa using d
    rw [Nat.choose_succ_right _ _ (pow_pos hp.pos _)] at dvd
    refine ⟨fun h => nz ((Nat.dvd_add_iff_left h).mpr dvd),fun _ => ?_⟩
    omega

/-- Among the intermediate coefficients at level k+1, exactly the
multiples of p^k survive division by p and reduction to the residue field. -/
theorem surviving_indices {p k j : ℕ} (hp : p.Prime) (pos : 0 < j) (lt : j < p^(k+1)) :
    p ∣ (p^(k+1)).choose j ∧
      (¬ p^2 ∣ (p^(k+1)).choose j ↔ p^k ∣ j) := by
  have nz := (Nat.choose_pos lt.le).ne'
  have val := (choose_valuation hp j lt).2 pos
  have le : j.factorization p < k+1 := by
    by_contra! ge
    exact (not_le_of_gt lt) (Nat.le_of_dvd pos ((hp.pow_dvd_iff_le_factorization pos.ne').mpr ge))
  have d := (hp.pow_dvd_iff_le_factorization nz).mpr
    (show 1 ≤ ((p^(k+1)).choose j).factorization p by omega)
  refine ⟨by simpa using d,?_⟩
  rw [hp.pow_dvd_iff_le_factorization nz,hp.pow_dvd_iff_le_factorization pos.ne']
  omega

end
end Ducci.Boundary
