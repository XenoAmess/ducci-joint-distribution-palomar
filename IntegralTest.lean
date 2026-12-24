module

public import GridTheorem
public import SlopeTest
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace Ducci.Grid
noncomputable section
open SlopeTest

/-! Theorem 3.1 on the base coefficient ring. All reductions below come
from one matrix over the inverse limit. The Smith coordinates and the
splitting tower will both be constructed. -/

section Integral
variable {p b t s r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    [NeZero b] [NeZero t] (S : Tower p) (hp : p.Prime)
    (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (A : Matrix I I (Symbol2 (Integral p)))

/-- The list refers to the operator over the complete coefficient ring.
The two changes of coordinates are linear over that ring. -/
def IntegralDiagonal {p : ℕ} {I : Type*} [Fintype I]
    (n d : ℕ) (A : Matrix I I (Symbol2 (Integral p))) (xs : List (Option ℕ)) :=
  ∃ u v : (I → Array2 (Integral p) n d) ≃ₗ[Integral p] (Fin xs.length → Integral p),
    ∀ x i, v (matrixAct A x) i = limitEntry (Integral p) p (xs.get i) * u x i

include hp in
/-- Compatible finite linear diagonalizations, a kernel profile and an
integral linear diagonalization, with no hypothesis on the determinant. -/
theorem integral_diagonal (n d : ℕ) [NeZero n] [NeZero d] :
    ∃ xs : List (Option ℕ),
      GridLinearSmith p n d (levels A) xs ∧
      KernelProfile p 1 (Fintype.card I*n*d)
        (fun a => globalCount n d (levels A a)) xs ∧
      IntegralDiagonal n d A xs := by
  have comp (a : ℕ) (i j : I) :
      mapSymbol (primeDrop p a) (levels A (a+1) i j) = levels A a i j :=
    congrArg (fun M => M i j) (levels_comp A a)
  obtain ⟨xs,len,diag⟩ := matrixAct_linear_smith_tower hp (levels A) comp n d
  have prof : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (levels A a)) xs := by
    refine ⟨len,fun a => ?_⟩
    rw [one_mul]
    exact smith_kernel_card hp.pos (diag.level a).forget
  exact ⟨xs,diag,prof,matrixAct_limit_smith (projection p) (fun a x => x.2 a)
    (fun _ _ h => Subtype.ext (funext h)) (fun x hx => ⟨⟨x,hx⟩,fun _ => rfl⟩) hp A prof⟩

theorem logarithmic_iff_points (G : Symbol2 (S.R 1)) :
    S.logarithmicTest hp b t G ↔ ∀ i j, independentAt p G (z.val i) (w.val j) := by
  constructor
  · intro reg i j zero
    exact (S.slope_iff hp _ _).mp
      (reg _ _ (z.pow_eq_one i) (w.pow_eq_one j) zero)
  · intro point x y xb yt zero
    obtain ⟨i,rfl⟩ := (S.complete z x).mp xb
    obtain ⟨j,rfl⟩ := (S.complete w y).mp yt
    exact (S.slope_iff hp _ _).mpr (point i j zero)

variable [Nonempty I] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)

include hb ht in
theorem logarithmic_iff_two_counts :
    let P := detAt S.co hp (levels A) 1
    let M := (zeroGrid P z w).card
    S.logarithmicTest hp b t P ↔
      globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
      globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1)) := by
  exact (logarithmic_iff_points S hp z w _).trans
    (precision_two S.co hp (levels A) S.hf S.unit hb ht z w (levels_det A))

/-- The three equivalent tests, the unconditional bound, the lower
threshold for positive exponents and the exact contact deficit. -/
def IntegralVerdict (s r : ℕ) (xs : List (Option ℕ)) :=
  let P := detAt S.co hp (levels A) 1
  let Z := zeroGrid P z w
  let q := p^min s r
  let v := p^(min s r-1)
  let h := max s r-min s r
  let N := aboveLevel 0 xs
  let J := xs.count (some (h+1))
  let table := SignedTable S.co hp (levels A) z w s r xs
  let test := N = Z.card*q ∧ J = Z.card*(q-v)
  Z.card*q ≤ N ∧
  (S.logarithmicTest hp b t P ↔ table) ∧ (table ↔ test) ∧
  (N = Z.card*q →
    J ≤ Z.card*(q-v) ∧
    (∀ a, 0 < a → a ≤ h → some a ∉ xs) ∧
    ∃ e : Charts b t → ℕ, (∀ u ∈ Z,
      pointContact p s r P (z.val u.1) (w.val u.2) (e u) ∧ 1 ≤ e u ∧ e u ≤ p ∧
        (e u = 1 ↔ independentAt p P (z.val u.1) (w.val u.2))) ∧
      Z.card*(q-v)-J = v * ∑ u ∈ Z, (e u-1))

include hb ht in
theorem integral_verdict (hs : 0 < s) (hr : 0 < r) {xs : List (Option ℕ)}
    (prof : KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs) :
    IntegralVerdict S hp z w A s r xs := by
  obtain ⟨first,second⟩ := grid_equivalence S.co hp (levels A) S.hf S.unit hb ht z w
    (levels_det A) hs hr prof
  have verdict := grid_test hp S.hf S.unit S.co (levels A) hb ht z w
    (levels_det A) hs hr xs (fun a _ => by simpa only [one_mul] using prof.2 a)
  unfold Verdict at verdict
  dsimp only at verdict
  rw [show min s r-1+1 = min s r by omega] at verdict
  refine ⟨verdict.1,(logarithmic_iff_points S hp z w _).trans first,second,?_⟩
  intro eq
  obtain ⟨le,all,e,contact,diff⟩ := verdict.2.2 eq
  refine ⟨le,?_,e,contact,?_⟩
  · rintro (_|a) pos ha
    · omega
    have step := above_succ a xs
    rw [all a (by omega),all (a+1) ha] at step
    exact List.count_eq_zero.mp (show xs.count (some (a+1)) = 0 by omega)
  · rw [← diff,Nat.add_sub_cancel_left]

end Integral

/-- Theorem 3.1 over the p-adic integers, including the test at precision
two and the exact deficit. The splitting tower is common to all matrix
sizes, symbols and orders, and every Smith list here is realized by actual
integral linear coordinates, whether or not the slopes are independent. -/
theorem integral_test {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        let P := detAt S.co hp (levels A) 1
        let M := (zeroGrid P z w).card
        (S.logarithmicTest hp b t P ↔
          globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
          globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1))) ∧
        ∀ s r, 0 < s → 0 < r → ∃ xs : List (Option ℕ),
          GridLinearSmith p (b*p^s) (t*p^r) (levels A) xs ∧
          KernelProfile p 1 (Fintype.card I*(b*p^s)*(t*p^r))
            (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
          IntegralDiagonal (b*p^s) (t*p^r) A xs ∧
          IntegralVerdict S hp z w A s r xs := by
  obtain ⟨S,⟨z⟩,⟨w⟩⟩ := Tower.exists_grid hp hb ht
  refine ⟨S,z,w,S.complete z,S.complete w,?_⟩
  intro I _ _ _ A
  refine ⟨logarithmic_iff_two_counts S hp z w A hb ht,?_⟩
  intro s r hs hr
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨xs,fin,prof,diag⟩ := integral_diagonal hp A (b*p^s) (t*p^r)
  exact ⟨xs,fin,prof,diag,integral_verdict S hp z w A hb ht hs hr prof⟩

open Matrix

/-! The residual corank bound from the proof of Theorem 3.1. -/

section Residue
variable {K L I : Type*} [CommRing K] [CommRing L] [Fintype I] {q : ℕ}

def residual (A : Matrix I I (Symbol2 K)) (z w : K) : Matrix I I K :=
  Matrix.of (fun i j => value (A i j) z w)

def corank (M : Matrix I I K) := Module.finrank K (LinearMap.ker M.mulVecLin)

/-- A stable subquotient consisting of q copies of the residual operator.
The argument applies to every matrix, with no rank hypothesis. -/
theorem frame_corank [DecidableEq I] [Finite K] [Finite L] (u : Frame K L q) (A : Matrix I I L) :
    Nat.card {x // u.ρ.mapMatrix A *ᵥ x = 0} ^ q ≤ Nat.card {x // A *ᵥ x = 0} := by
  rw [← Frame.leading_card]
  have sub := (kernel_quotient (u.stable A) (Frame.leading (u.ρ.mapMatrix A)) u.project
    u.project_onto (fun _ => rfl)).1
  apply sub.trans
  let embed : (u.stable A).ker → {x // A *ᵥ x = 0} := fun x =>
    ⟨x.val.val.1,congrArg (fun y : u.band (I := I) => y.val.1)
      (show u.stable A x.val = 0 from x.property)⟩
  apply Nat.card_le_card_of_injective embed
  intro x y e
  have fst : x.val.val.1 = y.val.val.1 := congrArg Subtype.val e
  refine Subtype.ext (Subtype.ext (Prod.ext fst ?_))
  funext i j
  apply u.inj
  rw [← x.val.property i j,← y.val.property i j,fst]

theorem residual_det [DecidableEq I] (A : Matrix I I (Symbol2 K)) (z w : K) :
    (residual A z w).det = value A.det z w := by
  let φ := (Polynomial.evalRingHom z).comp (Polynomial.evalRingHom (Polynomial.C w))
  exact (RingHom.map_det φ A).symm

end Residue

section Corank
variable {K I : Type*} [Field K] [Finite K] [Fintype I] {p s r : ℕ}

theorem corank_card (M : Matrix I I K) :
    Nat.card {x // M *ᵥ x = 0} = Nat.card K ^ corank M := by
  let V := LinearMap.ker M.mulVecLin
  let b := Module.Basis.ofVectorSpace K V
  change Nat.card V = Nat.card K ^ Module.finrank K V
  rw [Nat.card_congr b.equivFun.toEquiv,Nat.card_fun,Module.finrank_eq_nat_card_basis b]

theorem positive_corank [DecidableEq I] (M : Matrix I I K) (zero : M.det = 0) :
    1 ≤ corank M := by
  have low := (residue_kernel (fun x hx => isUnit_iff_ne_zero.mpr hx) M zero).1
  rw [corank_card] at low
  by_contra! h
  rw [show corank M = 0 by omega,pow_zero] at low
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at low
  exact (not_lt_of_ge low) Fintype.one_lt_card

theorem ordered_corank [DecidableEq I] (hp : p.Prime) (hz : (p:K) = 0) (sr : s ≤ r)
    (A : Matrix I I (Symbol2 K)) (z w : K) :
    Nat.card K ^ (corank (residual A z w)*p^s) ≤
      shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) := by
  let q := p^s
  let l := p^r
  have pq : 0 < q := pow_pos hp.pos _
  have pl : 0 < l := pow_pos hp.pos _
  have le : q ≤ l := Nat.pow_le_pow_right hp.pos sr
  have nil : (p:K)^1 = 0 := by rw [pow_one,hz]
  have nil' : (p:CyclicBlock K q)^1 = 0 := cycle_nil nil
  have hz' : (p:CyclicBlock K q) = 0 := by simpa using nil'
  let _ := cycle_finite hp nil s
  let _ := cycle_finite hp nil' r
  let T := rectangle (charp_X hp hz s) (charp_X hp hz' r) pq pl
  let F := T.frame (le_refl (q-1)) (by omega)
  let M := (symbol K q l).mapMatrix ((normalize z w).mapMatrix A)
  have eq : F.ρ.mapMatrix M = residual A z w := by
    ext i j : 1
    change aug K q l (symbol K q l (normalize z w (A i j))) = value (A i j) z w
    rw [symbol_origin,normalize_origin]
  rw [pow_mul,← corank_card,← eq]
  exact frame_corank F M

/-- At a residue point of corank c the full local kernel has at least
|K|^(cq) elements. This includes both orders of the two cycles. -/
theorem block_corank [DecidableEq I] (hp : p.Prime) (hz : (p:K) = 0)
    (s r : ℕ) (A : Matrix I I (Symbol2 K)) (z w : K) :
    Nat.card K ^ (corank (residual A z w)*p^min s r) ≤
      shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) := by
  rcases le_total s r with sr|rs
  · rw [min_eq_left sr]
    exact ordered_corank hp hz sr A z w
  · have eq : residual ((exchange K).mapMatrix A) w z = residual A z w := by
      ext i j : 1
      exact exchange_value (A i j) z w
    have nil : (p:K)^1 = 0 := by rw [pow_one,hz]
    rw [min_eq_right rs,exchange_count hp nil,← eq]
    exact ordered_corank hp hz rs ((exchange K).mapMatrix A) w z

end Corank

section Sum
variable {p b t : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    [NeZero b] [NeZero t]

/-- Sum of the local coranks before the two-layer test. Equality in the
coarser bound forces every residue zero to have corank exactly one. -/
theorem grid_corank (S : Tower p) (hp : p.Prime)
    (z : Roots (S.R 1) b) (w : Roots (S.R 1) t)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (s r : ℕ) (A : Matrix I I (Symbol2 (Integral p))) {N : ℕ}
    (first : globalCount (b*p^s) (t*p^r) (levels A 1) = p^N) :
    let P := detAt S.co hp (levels A) 1
    let Z := zeroGrid P z w
    let M := (mapSymbol (scalarIn (S.co.drop hp.pos 1).nil)).mapMatrix (levels A 1)
    let c := fun u : Charts b t => corank (residual M (z.val u.1) (w.val u.2))
    (∑ u ∈ Z, c u) * p^min s r ≤ N ∧
    (N = Z.card*p^min s r → ∀ u ∈ Z, c u = 1) := by
  let _ := S.field.toField
  have _ : Finite (S.R 1) := (tower_level (S.co.drop hp.pos) hp S.hf S.unit 0).1
  have _ : NeZero (p^1) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let P := detAt S.co hp (levels A) 1
  let Z := zeroGrid P z w
  let M := (mapSymbol (scalarIn (S.co.drop hp.pos 1).nil)).mapMatrix (levels A 1)
  let c := fun u : Charts b t => corank (residual M (z.val u.1) (w.val u.2))
  have card : Nat.card (S.R 1) = p^S.f := by simpa using (S.co.drop hp.pos 1).2.2.2.2
  have l (u : Charts b t) : p^(S.f*(c u*p^min s r)) ≤
      shiftBlockCount (p^s) (p^r) (chartMatrix z w M u) := by
    rw [pow_mul,← card]
    exact block_corank hp (S.residue_p_zero hp) s r M (z.val u.1) (w.val u.2)
  have le : p^(S.f*((∑ u : Charts b t, c u)*p^min s r)) ≤ p^(S.f*N) := by
    rw [Nat.mul_comm S.f N,pow_mul p N S.f,← first,
      ← global_count_descent (scalarIn (S.co.drop hp.pos 1).nil) (S.e 1),
      global_count_split z w hp (S.co.drop hp.pos 1).nil s r hb ht,
      Finset.sum_mul,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun u _ => l u)
  have low : (∑ u ∈ Z, c u) * p^min s r ≤ N := by
    have total := Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right hp.one_lt).mp le) S.hf
    exact (Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (Finset.subset_univ Z))).trans total
  refine ⟨low,?_⟩
  intro eq
  have one (u) (hu : u ∈ Z) : 1 ≤ c u := by
    apply positive_corank (residual M (z.val u.1) (w.val u.2))
    rw [residual_det,show M.det = P by unfold M P detAt; rw [← RingHom.map_det]]
    exact (mem_zeroGrid _ _ _ _).mp hu
  have sum : (∑ u ∈ Z, c u) = Z.card + ∑ u ∈ Z, (c u-1) := by
    calc
      _ = ∑ u ∈ Z, (1+(c u-1)) := Finset.sum_congr rfl
        (fun u hu => (Nat.add_sub_of_le (one u hu)).symm)
      _ = _ := by simp [Finset.sum_add_distrib]
  have upper : (∑ u ∈ Z, c u) ≤ Z.card :=
    Nat.le_of_mul_le_mul_right (low.trans eq.le) (pow_pos hp.pos _)
  have vanish : (∑ u ∈ Z, (c u-1)) = 0 := by omega
  intro u hu
  have nz := one u hu
  have v := Finset.sum_eq_zero_iff.mp vanish u hu
  change c u = 1
  omega

end Sum
end
end Ducci.Grid
