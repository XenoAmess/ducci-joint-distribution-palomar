module
public import Thresholds
@[expose] public section
namespace Ducci.UnequalSizes
open Function Polynomial Grid Grid.Orbit LiftRealization
noncomputable section


variable {b : ℕ} {I K : Type} [Field K] {d : I → ℕ}

/-- The degrees, the tame order and the disjointness of the degrees. -/
structure Orders (b : ℕ) (d : I → ℕ) : Prop where
  odd : Nat.Coprime b 2
  prime : ∀ i, (d i).Prime
  divides : ∀ i, 2^(d i)-1 ∣ b
  distinct : Injective d

/-- In a splitting field an m-th root other than 1 exists whenever
m > 1 divides b. Otherwise all b roots would solve a smaller equation. -/
theorem nonidentity [NeZero b] (Z : Roots K b) {m : ℕ} (h : 1 < m) (div : m ∣ b) :
    ∃ x : K, x^m = 1 ∧ x ≠ 1 := by
  classical
  obtain ⟨k,e⟩ := div
  have pos : 0 < k := Nat.pos_of_ne_zero (fun h => (NeZero.ne b) (by simpa [h] using e))
  have lt : k < b := by
    rw [e]
    simpa using Nat.mul_lt_mul_of_pos_right h pos
  by_contra no
  let F := (X^k - Polynomial.C (1 : K) : K[X])
  have inj : Injective Z.val := by
    intro i j eq
    by_contra ne
    exact (Z.separated i j ne).ne_zero (sub_eq_zero.mpr eq)
  apply X_pow_sub_C_ne_zero pos (1 : K)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' F (Finset.univ.image Z.val)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    dsimp only [F]
    rw [eval_sub,eval_X_pow,eval_C,sub_eq_zero]
    by_contra ne
    exact no ⟨_,by rw [← pow_mul,Nat.mul_comm,← e,Z.pow_eq_one],ne⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    dsimp only [F]
    rw [natDegree_X_pow_sub_C]
    exact lt

def square (x : K) := x^2

theorem square_iter (x : K) (j : ℕ) : square^[j] x = x^(2^j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply',ih,pow_succ,pow_mul]; rfl

theorem not_fixed {x : K} (xn : x ≠ 0) (xo : x ≠ 1) : x^2 ≠ x := by
  intro h
  apply xo
  exact mul_left_cancel₀ xn (by rw [← sq,h,mul_one])

theorem root_nz {x : K} {k : ℕ} (h : x^k = 1) (pos : 0 < k) : x ≠ 0 :=
  fun e => by simp [e,zero_pow pos.ne'] at h

structure Choice (K : Type) [Field K] (b : ℕ) (d : I → ℕ) where
  orders : Orders b d
  x : I → K
  root : ∀ i, (x i)^(2^(d i)-1) = 1
  different : ∀ i, x i ≠ 1

theorem unit_order {j : ℕ} (p : j.Prime) : 1 < 2^j-1 := by
  have h : (2:ℕ)^2 ≤ 2^j := Nat.pow_le_pow_right (by decide) p.two_le
  omega

theorem choose [NeZero b] (Z : Roots K b) (o : Orders b d) :
    Nonempty (Choice K b d) := by
  choose x hx hn using fun i => nonidentity Z (unit_order (o.prime i)) (o.divides i)
  exact ⟨o,x,hx,hn⟩

namespace Choice
variable (c : Choice K b d)

theorem xn (i : I) : c.x i ≠ 0 :=
  root_nz (c.root i) (Nat.zero_lt_of_lt (unit_order (c.orders.prime i)))

theorem fixed (i : I) : c.x i ^ (2^d i) = c.x i := by
  calc
    _ = c.x i ^ (2^d i-1+1) := by rw [Nat.sub_add_cancel (Nat.two_pow_pos _)]
    _ = _ := by rw [pow_succ,c.root,one_mul]

theorem period (i : I) : minimalPeriod square (c.x i) = d i := by
  have per : IsPeriodicPt square (d i) (c.x i) := (square_iter _ _).trans (c.fixed i)
  refine ((Nat.dvd_prime (c.orders.prime i)).mp per.minimalPeriod_dvd).resolve_left ?_
  exact fun e => not_fixed (c.xn i) (c.different i) (minimalPeriod_eq_one_iff_isFixedPt.mp e)

abbrev Index (d : I → ℕ) := Σ i, Fin (d i)

def point (q : Index d) : K := c.x q.1 ^ (2^q.2.val)

theorem point_period (q : Index d) : minimalPeriod square (c.point q) = d q.1 := by
  have per : IsPeriodicPt square (d q.1) (c.x q.1) := (square_iter _ _).trans (c.fixed _)
  rw [point,← square_iter,minimalPeriod_apply_iterate
    (mk_mem_periodicPts (c.orders.prime q.1).pos per),c.period]

theorem point_injective : Injective c.point := by
  rintro ⟨i,k⟩ ⟨j,l⟩ eq
  have h : i = j := c.orders.distinct
    ((c.point_period ⟨i,k⟩).symm.trans ((congrArg (minimalPeriod square) eq).trans
      (c.point_period ⟨j,l⟩)))
  subst j
  have lt (u : Fin (d i)) : u.val < minimalPeriod square (c.x i) :=
    by rw [c.period];exact u.isLt
  apply congrArg (Sigma.mk i)
  apply Fin.ext
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (lt k) (lt l)).mp
    (by rw [square_iter,square_iter]; exact eq)

theorem power_of_fixed {x : K} {j : ℕ} (fixed : x^(2^j) = x) (xn : x ≠ 0)
    (div : 2^j - 1 ∣ b) : x^b = 1 := by
  have h : x^(2^j-1) = 1 := by
    apply mul_right_cancel₀ xn
    rw [← pow_succ,Nat.sub_add_cancel (Nat.two_pow_pos _),fixed,one_mul]
  obtain ⟨k,rfl⟩ := div
  rw [pow_mul,h,one_pow]

theorem point_root (q : Index d) : c.point q ^ b = 1 := by
  have hx := power_of_fixed (c.fixed q.1) (c.xn q.1) (c.orders.divides q.1)
  rw [point,← pow_mul,Nat.mul_comm,pow_mul,hx,one_pow]

theorem point_ne (q : Index d) : c.point q ≠ 0 ∧ c.point q ≠ 1 := by
  refine ⟨pow_ne_zero _ (c.xn q.1),fun h => ?_⟩
  have eq : minimalPeriod square (c.point q) = 1 :=
    minimalPeriod_eq_one_iff_isFixedPt.mpr (by rw [h];exact one_pow 2)
  exact (c.orders.prime q.1).ne_one ((c.point_period q).symm.trans eq)

variable [CharP K 2]

theorem plus_iter (x : K) (j : ℕ) : (1+x)^(2^j) = 1+x^(2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul,ih,prime_sum_power Nat.prime_two (CharP.cast_eq_zero K 2),one_pow,pow_mul]

theorem plus_root (q : Index d) : (1+c.point q)^b = 1 := by
  apply power_of_fixed (j := d q.1) _ _ (c.orders.divides q.1)
  · rw [plus_iter,point,← pow_mul,Nat.mul_comm,pow_mul,c.fixed]
  · intro h
    apply (c.point_ne q).2
    apply add_left_cancel (a := (1:K))
    rw [h,one_add_one_eq_two]
    simpa using (CharP.cast_eq_zero K 2).symm

end Choice

namespace Choice

variable (c : Choice K b d) [Fintype I] [CharP K 2]

/-- Inverse Fourier interpolation on the tame roots gives the Chinese
remainder idempotent of the union of precisely the selected orbits. -/
def fourier (e : Fin b) : K :=
  (∑ q : Index d, ((c.point q)⁻¹)^e.val) / (b:K)

theorem fourier_fixed (e : Fin b) : c.fourier e ^ 2 = c.fourier e := by
  change primePower 2 K _ = _
  rw [fourier,map_div₀,map_natCast,Fintype.sum_sigma,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have close : ((c.x i)⁻¹ ^ e.val)^(2^d i) = (c.x i)⁻¹ ^ e.val := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,inv_pow,c.fixed]
  have h := orbit_sum_fixed _ _ close
  simp only [point,inv_pow,← pow_mul] at h ⊢
  simpa only [Nat.mul_comm] using h

def Selects (H : (ZMod 2)[X]) : Prop :=
  ∀ x : K, x^b = 1 →
    ((x ∈ Set.range c.point → (H.map (scalarMap 2 K)).eval x = 1) ∧
     (x ∉ Set.range c.point → (H.map (scalarMap 2 K)).eval x = 0))

theorem crt [NeZero b] : ∃ H : (ZMod 2)[X], c.Selects H := by
  classical
  choose a ha using fun e => fixed_scalar _ (c.fourier_fixed e)
  have nb : (b:K) ≠ 0 := by
    intro h
    have dv := (CharP.cast_eq_zero_iff K 2 b).mp h
    exact Nat.prime_two.not_dvd_one (c.orders.odd ▸ Nat.dvd_gcd dv (dvd_refl 2))
  let H : (ZMod 2)[X] := ∑ e : Fin b, Polynomial.C (a e) * X^e.val
  refine ⟨H,fun x hx => ?_⟩
  have eq : (H.map (scalarMap 2 K)).eval x =
      ∑ q : Index d, if x = c.point q then (1:K) else 0 := by
    simp only [H,Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
      eval_finsetSum,eval_mul,eval_C,eval_X_pow,ha,fourier,div_eq_mul_inv,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    calc
      _ = (∑ e : Fin b, ((c.point q)⁻¹*x)^e.val) * (b:K)⁻¹ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [mul_pow,mul_right_comm]
      _ = _ := by
        rw [grid_sum (c.point_root q) hx (NeZero.pos b)]
        split <;> simp [nb]
  rw [eq]
  constructor
  · rintro ⟨q,rfl⟩
    simp [c.point_injective.eq_iff]
  · intro no
    exact Finset.sum_eq_zero fun q _ => ite_eq_right (fun e => no ⟨q,e.symm⟩)

end Choice

def rule (H : (ZMod 2)[X]) : (ZMod 2)[X] := (1+X)*H^2

section
variable [CharP K 2] {H : (ZMod 2)[X]}

def reduction (K : Type) [Field K] [CharP K 2] (H : (ZMod 2)[X]) :=
  (rule H).map (scalarMap 2 K)

theorem derivative (H : (ZMod 2)[X]) :
    (reduction K H).derivative = (H.map (scalarMap 2 K))^2 := by
  have two : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  simp [reduction,rule,derivative_mul,derivative_pow,two]

theorem evaluation (H : (ZMod 2)[X]) (x : K) :
    (reduction K H).eval x = (1+x)*((H.map (scalarMap 2 K)).eval x)^2 := by
  simp [reduction,rule]

omit [CharP K 2] in
theorem ratio {x : K} (nx : x ≠ 0) (nn : 1+x ≠ 0) :
    x/(1+x) ≠ (x/(1+x))^2 := by
  have e : x/(1+x) ≠ 1 := by
    intro h
    rw [div_eq_iff nn,one_mul] at h
    exact zero_ne_one (add_right_cancel ((zero_add x).trans h))
  exact Ne.symm (not_fixed (div_ne_zero nx nn) e)

namespace Choice.Selects
variable {c : Choice K b d} (sel : c.Selects H)
include sel

theorem on_orbit (q : Index d) :
    (reduction K H).eval (c.point q) = 1+c.point q ∧
    (reduction K H).derivative.eval (c.point q) = 1 := by
  have e := (sel _ (c.point_root q)).1 ⟨q,rfl⟩
  rw [evaluation,e,one_pow,mul_one,derivative,Polynomial.eval_pow,e,one_pow]
  exact ⟨rfl,rfl⟩

theorem exact_zeros [NeZero b] (x y : K) :
    (x^b = 1 ∧ y^b = 1 ∧ value (scalarTime (reduction K H)) x y = 0) ↔
      ∃ q : Index d, c.point q = x ∧ 1+c.point q = y := by
  rw [scalarTime_zero]
  constructor
  · rintro ⟨hx,hy,e⟩
    by_cases mem : x ∈ Set.range c.point
    · obtain ⟨q,rfl⟩ := mem
      exact ⟨q,rfl,(sel.on_orbit q).1.symm.trans e.symm⟩
    · rw [e,evaluation,(sel x hx).2 mem,zero_pow (by decide : 2 ≠ 0),
        mul_zero,zero_pow (NeZero.ne b)] at hy
      exact (zero_ne_one hy).elim
  · rintro ⟨q,rfl,rfl⟩
    exact ⟨c.point_root q,c.plus_root q,(sel.on_orbit q).1.symm⟩

theorem slope [NeZero b] (q : Index d) :
    let x := c.point q
    let P := reduction K H
    x * P.derivative.eval x / P.eval x ∉ Set.range (scalarMap 2 K) := by
  dsimp only
  rw [(sel.on_orbit q).1,(sel.on_orbit q).2,mul_one,
    ← fixed_iff_prime_field Nat.prime_two (scalarMap 2 K)]
  exact ratio (c.point_ne q).1 (root_nz (c.plus_root q) (NeZero.pos b))

theorem regular [NeZero b] (x y : K) (hx : x^b = 1) (hy : y^b = 1) :
    independentAt 2 (scalarTime (reduction K H)) x y := by
  rw [scalarTime_slope _ _ _ _ (root_nz hy (NeZero.pos b))]
  intro h
  obtain ⟨q,rfl,rfl⟩ := (sel.exact_zeros x y).mp
    ⟨hx,hy,(scalarTime_zero _ _ _).mpr h⟩
  rw [ne_eq,fixed_iff_prime_field Nat.prime_two (scalarMap 2 K)]
  exact sel.slope q

end Choice.Selects
end

section Lift
attribute [local instance] Representatives.instField Representatives.instFinite Representatives.instChar
abbrev Signs := Bool × Bool
abbrev Scalar := Matrix (Fin 1) (Fin 1) (Polynomial (Integral 2))

theorem integral_rule (H : (ZMod 2)[X]) :
    ∃ P : Scalar, (P 0 0).map (integralRed 2) = rule H := by
  have onto : Surjective (integralRed 2) := by
    intro a
    exact ⟨a.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  obtain ⟨p,hp⟩ := Polynomial.map_surjective _ onto (rule H)
  exact ⟨fun _ _ => p,hp⟩

theorem scalar_symbol (P : Scalar) : Signed.returnSymbol P = timeSymbol P := by
  ext i j : 2
  simp [Signed.returnSymbol,timeSymbol,Subsingleton.elim i j]

theorem scalar_residue (T : Tower 2) (H : (ZMod 2)[X]) (P : Scalar)
    (lift : (P 0 0).map (integralRed 2) = rule H) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (T.residue_p_zero Nat.prime_two)
    mapSymbol (T.red.comp (T.incl Nat.prime_two)) (Signed.returnSymbol P).det =
      scalarTime (reduction (T.R 1) H) := by
  intro _ _
  have maps : T.red.comp (T.incl Nat.prime_two) =
      (scalarMap 2 (T.R 1)).comp (integralRed 2) := RingHom.ext (T.red_incl Nat.prime_two)
  rw [scalar_symbol,map_timeSymbol_det,scalarTime_det,maps]
  change scalarTime ((P 0 0).map _) = _
  rw [← Polynomial.map_map,lift]
  rfl

variable [NeZero b]

theorem reps (T : Tower 2) (Z : Roots (T.R 1) b) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (T.residue_p_zero Nat.prime_two)
    ∀ c : Choice (T.R 1) b d, ∃ g : Representatives 2 b b I T.Limit (T.R 1),
      g.red = T.red ∧ g.incl = T.incl Nat.prime_two ∧ g.d = d ∧
      (∀ i, g.red (g.x i) = c.x i) ∧ (∀ i, g.red (g.y i) = 1+c.x i) := by
  intro _ _ c
  let z (i : I) : Choice.Index d := ⟨i,⟨0,(c.orders.prime i).pos⟩⟩
  have zero (i : I) : c.point (z i) = c.x i := by simp [Choice.point,z]
  have left (i : I) : (c.x i)^b = 1 := (zero i) ▸ c.point_root (z i)
  have right (i : I) : (1+c.x i)^b = 1 := (zero i) ▸ c.plus_root (z i)
  choose x xred hx using fun i => root_in_limit T Nat.prime_two c.orders.odd Z _ (left i)
  choose y yred hy using fun i => root_in_limit T Nat.prime_two c.orders.odd Z _ (right i)
  refine ⟨⟨c.orders.odd,c.orders.odd,T.red,T.red_kernel Nat.prime_two,T.p_ne Nat.prime_two,
    T.separated Nat.prime_two,T.incl Nat.prime_two,T.red_incl Nat.prime_two,
    T.approx_incl Nat.prime_two,x,y,hx,hy,d,fun i => (c.orders.prime i).pos,?_,?_,?_⟩,
    rfl,rfl,rfl,xred,yred⟩
  · intro i; rw [xred,c.fixed]
  · intro i; rw [yred,Choice.plus_iter,c.fixed]
  · intro i j k h _
    rw [xred,xred] at h
    have eq := c.point_injective (a₁ := z i) (a₂ := ⟨j,k⟩) ((zero i).trans h)
    exact ⟨congrArg Sigma.fst eq,(congrArg (fun q : Choice.Index d => q.2.val) eq).symm⟩

theorem complete_orbits [CharP K 2] {R : Type} [CommRing R]
    (c : Choice K b d) {H : (ZMod 2)[X]} (sel : c.Selects H)
    (g : Representatives 2 b b I R K) (deg : g.d = d)
    (xred : ∀ i, g.red (g.x i) = c.x i) (yred : ∀ i, g.red (g.y i) = 1+c.x i) :
    Covers g (scalarTime (reduction K H)) := by
  subst d
  constructor
  · intro i
    have ev := (sel.on_orbit ⟨i,⟨0,g.pos i⟩⟩).1
    rw [xred,yred,scalarTime_zero]
    simpa [Choice.point] using ev.symm
  · intro x y hx hy h
    obtain ⟨⟨i,k⟩,rfl,rfl⟩ := (sel.exact_zeros x y).mp ⟨hx,hy,h⟩
    refine ⟨i,k,?_,?_⟩
    · rw [xred];rfl
    · rw [yred,Choice.plus_iter];rfl

variable [Fintype I]

/-- The constructed reduction comes with a splitting tower, the complete
zero grid, actual integral scalar return lifts and all admissible signed
record assignments. Its orbit sizes are precisely the specified d. -/
def Example (b : ℕ) [NeZero b] (d : I → ℕ) : Prop :=
  ∃ T : Tower 2,
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (T.residue_p_zero Nat.prime_two)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain Nat.prime_two
    ∃ (Z : Roots (T.R 1) b) (c : Choice (T.R 1) b d) (H : (ZMod 2)[X]) (P : Scalar)
      (g : Representatives 2 b b I T.Limit (T.R 1)),
      let G := detAt T.co Nat.prime_two (levels (Signed.returnSymbol P)) 1
      c.Selects H ∧ (P 0 0).map (integralRed 2) = rule H ∧
      g.red = T.red ∧ g.incl = T.incl Nat.prime_two ∧ g.d = d ∧
      (∀ i, g.red (g.x i) = c.x i) ∧ (∀ i, g.red (g.y i) = 1+c.x i) ∧
      G = scalarTime (reduction (T.R 1) H) ∧ Covers g G ∧
      (∀ i j, independentAt 2 G (Z.val i) (Z.val j)) ∧
      T.logarithmicTest Nat.prime_two b b G ∧ g.good (Signed.returnSymbol P) ∧
      ∀ r : I → Option (Signs × Option ℕ),
        (∃ B : Strip b (Fin 1) (Integral 2), ∀ i, Family.matchesRecord 2 (r i)
          (fun s => ((g.signed (S := Signs) Prod.fst Prod.snd
            (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)).matrixAt
            (Signed.returnSymbol (P + 2 • Signed.expandLine B)) i s).det)) ↔
        ∀ i, r i = none → 4 < 2^d i

theorem construct (o : Orders b d) : Example b d := by
  obtain ⟨T,⟨Z⟩,_⟩ := Tower.exists_grid Nat.prime_two o.odd o.odd
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (T.residue_p_zero Nat.prime_two)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain Nat.prime_two
  obtain ⟨c⟩ := choose Z o
  obtain ⟨H,sel⟩ := c.crt
  obtain ⟨P,lift⟩ := integral_rule H
  obtain ⟨g,red,incl,deg,xred,yred⟩ := reps T Z c
  have cov := complete_orbits c sel g deg xred yred
  have sr := scalar_residue T H P lift
  have good : g.good (Signed.returnSymbol P) := by
    intro i
    dsimp only
    rw [red,incl,sr,← red]
    exact ⟨cov.1 i,sel.regular _ _ (by rw [← map_pow,g.hx,map_one]) (by rw [← map_pow,g.hy,map_one])⟩
  have det : detAt T.co Nat.prime_two (levels (Signed.returnSymbol P)) 1 =
      scalarTime (reduction (T.R 1) H) := by
    rw [det_levels]
    exact sr
  refine ⟨T,Z,c,H,P,g,sel,lift,red,incl,deg,xred,yred,det,?_,?_,?_,good,?_⟩
  · rw [det]; exact cov
  · intro i j; rw [det]; exact sel.regular _ _ (Z.pow_eq_one i) (Z.pow_eq_one j)
  · rw [det]
    intro x y hx hy h
    exact (T.slope_iff Nat.prime_two _ _).mpr (sel.regular x y hx hy h)
  · intro r
    have realized := g.strip_records (S := Signs) Prod.fst Prod.snd
      (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim) P good (fun _ _ e => e) r
    rw [show Fintype.card Signs = 4 by decide,deg] at realized
    exact realized

end Lift

section Counts
open ViewKind

def degrees21 (i : Bool) : ℕ := if i then 3 else 2
def degrees651 (i : Fin 3) : ℕ := ![2,3,5] i

theorem orders21 : Orders 21 degrees21 := by
  refine ⟨by decide,?_,?_,?_⟩ <;> decide

theorem orders651 : Orders 651 degrees651 := by
  refine ⟨by decide,?_,?_,?_⟩ <;> decide

theorem products :
    21 = ∏ i : Bool, (2^degrees21 i - 1) ∧
    651 = ∏ i : Fin 3, (2^degrees651 i - 1) := by
  simp [degrees21,degrees651,Fin.prod_univ_succ]

theorem separate : Injective (orbitMass degrees21) := by
  decide

theorem collision : ¬Injective (orbitMass degrees651) := by
  intro h
  have eq : ({0,1} : Finset (Fin 3)) = {2} := h (by
    simp [orbitMass,degrees651,Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1}:Finset (Fin 3)))])
  exact (by decide : ({0,1} : Finset (Fin 3)) ≠ {2}) eq

theorem minimum21 {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    determinesLayers degrees21 J M ↔ M first ∧ M second ∧ M total := by
  rw [signed_minimum degrees21 (by decide) base M]
  have no : ¬∀ i, degrees21 i = 2 := by decide
  simp only [no,and_false,or_false,separate,or_true,and_true]

theorem minimum651 {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    determinesLayers degrees651 J M ↔ M first ∧ M second ∧ M total ∧ M common := by
  rw [signed_minimum degrees651 (by decide) base M]
  have no : ¬∀ i, degrees651 i = 2 := by decide
  simp [no,collision]

/-- Full lists use all thresholds. The same minimum applies at every cap
including depth two, since the degree-three orbit is optional. -/
theorem example21 : Example 21 degrees21 ∧
    ∀ M, determinesLayers degrees21 (fun _ => True) M ↔ M first ∧ M second ∧ M total :=
  ⟨construct orders21,minimum21 trivial⟩

theorem example651 : Example 651 degrees651 ∧
    ∀ M, determinesLayers degrees651 (fun _ => True) M ↔
      M first ∧ M second ∧ M total ∧ M common :=
  ⟨construct orders651,minimum651 trivial⟩

end Counts

end
end Ducci.UnequalSizes
