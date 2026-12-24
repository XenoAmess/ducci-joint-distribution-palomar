module
public import CyclotomicDepth

@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Function PowerSeries

noncomputable section

variable {p : ℕ} (T : Tower p) (s : ℕ)

/-- Projection from the coefficient limit to one finite ring. -/
def depthProj (a : ℕ) : T.Limit →+* T.R a where
  toFun x := x.1 a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

/-- The degree of the shifted cyclotomic polynomial. -/
abbrev depthWidth (p s : ℕ) := (p-1)*p^s

/-- The shifted cyclotomic polynomial at level s+1, viewed as a power series. -/
def depthRelation : PowerSeries T.Limit :=
  ∑ i ∈ Finset.range p, ((1+X)^(p^s))^i

/-- Divisibility of the series value by successive powers of the parameter.
The divisibility tests below will prove existence and uniqueness. -/
def depthTest (z : PowerSeries T.Limit) (m : Option ℕ) : Prop :=
  let ev := blockMap (depthRelation T s)
  ∀ n : ℕ, ev X ^ n ∣ ev z ↔ n ≤ m.getD n

def depthOrder (z : PowerSeries T.Limit) : Option ℕ := by
  classical
  exact if h : ∃ m, depthTest T s z m then h.choose else none

/-- Ordinary p-adic order of the constant term minus one. -/
def depthOrigin (U : PowerSeries T.Limit) : Option ℕ :=
  scalarDepth (fun i => depthProj T i (constantCoeff U-1))

/-- Remove the twist (1+X)^k and subtract one. -/
def depthTwist {R : Type*} [CommRing R] (U : PowerSeries R) (k : ℕ) : PowerSeries R :=
  let h : IsUnit (1+X : PowerSeries R) := isUnit_iff_constantCoeff.mpr (by simp)
  (↑(h.unit^k)⁻¹ : PowerSeries R)*U-1

/-- An explicit family with prescribed order at the critical boundary. -/
def depthBoundary (M : Option ℕ) : PowerSeries T.Limit :=
  1 + depthRelation T s + M.elim 0 (fun m => X^m)

/-- Reduction of a normalized local matrix. -/
def depthMatrix {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I (Polynomial (PowerSeries T.Limit))) (a : ℕ) :
    Matrix I I (Polynomial (PowerSeries (T.R a))) :=
  (Polynomial.mapRingHom (PowerSeries.map (depthProj T a))).mapMatrix A

/-- Initial and critical lists at a maximizing twist, including both
boundary rules and the divisibility criterion at each finite precision. -/
def depthSeed (k e ρ : ℕ) (U : PowerSeries T.Limit)
    (xs ys : List (Option ℕ)) (M : Option ℕ) : Prop :=
  let F := fun i => PowerSeries.map (depthProj T i) U
  let V := fun i => depthTwist (F i) k
  KernelProfile p T.f (p^ρ) (fun i => blockCount (iterLift p X ρ) (V i)) xs ∧
  (ρ = 0 → xs.Perm [scalarDepth (fun i => constantCoeff (F i)-1)]) ∧
  (constantCoeff (F 2) ≠ 1 → xs.Perm (List.replicate (p^ρ) (some 1))) ∧
  (depthWidth p ρ ≤ e →
    KernelProfile p T.f e (fun i => blockCount (iterLift p X (ρ+1)) (V i)) ys ∧
    (∀ i, ∃ u : (PowerSeries (T.R i))ˣ, PowerSeries.map (depthProj T i) (depthRelation T ρ) ∣
      V i-(u:PowerSeries (T.R i))*X^(M.getD (i*depthWidth p ρ))) ∧
    (constantCoeff (F 2) ≠ 1 →
      ys = balancedEntries e (M.map (·+p^ρ)) ∧
      (depthWidth p ρ < e → M = some (depthWidth p ρ))) ∧
    (constantCoeff (F 2) = 1 → e = depthWidth p ρ → ys = exchangeTail e (p^ρ) xs))


open Ducci.CyclotomicDepth

private theorem proj_eq (a : ℕ) : depthProj T a = T.proj a := rfl

private theorem relation_eq (hp : p.Prime) :
    depthRelation T s = relation T hp s :=
  (relation_geometric T hp s).symm

private theorem test_val (hp : p.Prime) (z : PowerSeries T.Limit) :
    depthTest T s z (valuation T hp s (evaluate T hp s z)) := by
  unfold depthTest
  rw [relation_eq T s hp]
  exact fun n => (valuation_test T hp s (evaluate T hp s z) n).symm

private theorem order_eq (hp : p.Prime) (z : PowerSeries T.Limit) :
    depthOrder T s z = valuation T hp s (evaluate T hp s z) := by
  have h : ∃ m, depthTest T s z m := ⟨_,test_val T s hp z⟩
  rw [depthOrder,dite_eq_left h]
  exact depth_ext (fun n => (h.choose_spec n).symm.trans (test_val T s hp z n))

private theorem boundary_eq (hp : p.Prime) (M : Option ℕ) :
    depthBoundary T s M = boundary T hp s M := by
  rw [depthBoundary,relation_eq T s hp]
  cases M <;> rfl

private theorem seed_eq (hp : p.Prime) (k e ρ : ℕ) (U : PowerSeries T.Limit)
    (xs ys : List (Option ℕ)) (M : Option ℕ) :
    depthSeed T k e ρ U xs ys M =
    TwistSeed hp T.f k e ρ (fun i => PowerSeries.map (depthProj T i) U) xs ys M := by
  simp only [depthSeed,relation_eq T ρ hp,proj_eq,relation_proj]
  rfl

theorem depthUnique (hp : p.Prime) (z : PowerSeries T.Limit) :
    depthTest T s z (depthOrder T s z) ∧
      ∀ m, depthTest T s z m → depthOrder T s z = m := by
  rw [order_eq T s hp]
  exact ⟨test_val T s hp z,fun _ h =>
    depth_ext (fun n => (test_val T s hp z n).symm.trans (h n))⟩

theorem depthCyclotomic (hp : p.Prime) :
    IsDomain (SeriesBlock (depthRelation T s)) ∧
    CharZero (SeriesBlock (depthRelation T s)) ∧
    ∀ n : ℕ, (1+blockMap (depthRelation T s) X)^n = 1 ↔ p^(s+1) ∣ n := by
  rw [relation_eq T s hp]
  exact ⟨domain T hp s,char_zero T hp s,root_primitive T hp s⟩

theorem depthBasis (hp : p.Prime) :
    let ev := blockMap (depthRelation T s)
    Bijective (fun v : Fin (depthWidth p s) → T.Limit =>
      ∑ j, ev (PowerSeries.C (v j)) * (ev X)^j.val) ∧
    ∀ u : ℕ → SeriesBlock (depthRelation T s), (∀ n, ∃ v, u (n+1) = u n + p^n • v) →
      ∃ w, ∀ n, ∃ v, w = u n + p^n • v := by
  rw [relation_eq T s hp]
  exact ⟨power_basis T hp s,complete_digits T hp s⟩

theorem depthPrimitiveEvaluation (hp : p.Prime) {B : Type*} [CommRing B] [IsDomain B]
    (f : T.Limit →+* B) (ξ : B) (h : orderOf ξ = p^(s+1)) (z : PowerSeries T.Limit) :
    ∃ x : B,
      (∀ n : ℕ, (ξ-1)^n ∣ x - ∑ j : Fin n, f (coeff j.val z) * (ξ-1)^j.val) ∧
      (depthOrder T s z = none → x = 0) ∧
      ∀ m, depthOrder T s z = some m → ∃ u, IsUnit u ∧ x = u*(ξ-1)^m := by
  rw [order_eq T s hp]
  obtain ⟨x,hx,ord⟩ := primitive_evaluation T hp s f ξ h z
  refine ⟨x,hx,?_⟩
  cases e : valuation T hp s (evaluate T hp s z) <;> rw [e] at ord <;> simpa using ord

theorem depthPrimitiveOrder (hp : p.Prime) {B : Type*} [CommRing B] [IsDomain B]
    (f : T.Limit →+* B) (ξ : B) (h : orderOf ξ = p^(s+1))
    (sep : ∀ y : B, (∀ n : ℕ, (ξ-1)^n ∣ y) → y = 0)
    (z : PowerSeries T.Limit) (x : B)
    (limit : ∀ n : ℕ, (ξ-1)^n ∣ x - ∑ j : Fin n, f (coeff j.val z) * (ξ-1)^j.val)
    (n : ℕ) :
    (ξ-1)^n ∣ x ↔ n ≤ (depthOrder T s z).getD n := by
  rw [order_eq T s hp]
  exact primitive_order T hp s f ξ h sep z x limit n

theorem depthTangentMatrix (hp : p.Prime) {I : Type*} [Fintype I] [DecidableEq I]
    (odd : p ≠ 2)
    (A : Matrix I I (Polynomial (PowerSeries T.Limit)))
    (zero : constantCoeff ((depthMatrix T A 1).det.eval 1) = 0)
    (simple : constantCoeff ((depthMatrix T A 1).det.derivative.eval 1) ≠ 0)
    (rational : ∃ z : T.R 1, z = z^p ∧
      coeff 1 ((depthMatrix T A 1).det.eval 1) +
        z*constantCoeff ((depthMatrix T A 1).det.derivative.eval 1) = 0) :
    ∃ U : PowerSeries T.Limit, (p:T.Limit) ∣ constantCoeff U-1 ∧ A.det.IsRoot U ∧
      ∀ b : ℕ, 0 < b → ∃ (k e ρ : ℕ) (xs ys : List (Option ℕ)),
        BestTwist p b (PowerSeries.map (depthProj T 1) U) k e ∧ 2 ≤ e ∧ p^ρ ≤ e ∧ e < p^(ρ+1) ∧
        DeterminantContact p (depthMatrix T A 1).det (min p e) ∧
        (ρ = 0 → xs.Perm [depthOrigin T U]) ∧
        (depthOrigin T U = some 1 → xs.Perm (List.replicate (p^ρ) (some 1))) ∧
        (∀ l f, BestTwist p b (PowerSeries.map (depthProj T 1) U) l f →
          f = e ∧ k ≡ l [MOD p^ρ] ∧ (p^ρ < e → k ≡ l [MOD p^(ρ+1)]) ∧
          depthSeed T l e ρ U xs ys
            (depthOrder T ρ (depthTwist U k))) ∧
        (depthWidth p ρ ≤ e → depthOrigin T U = some 1 →
          let m := depthOrder T ρ (depthTwist U k)
          ys = balancedEntries e (m.map (·+p^ρ)) ∧
            (depthWidth p ρ < e → m = some (depthWidth p ρ))) ∧
        ∀ j ≥ b, ∀ a, shiftBlockCount (p^b) (p^j) (depthMatrix T A (a+1)) =
          p^(T.f*truncMass (a+1) (twistEntries p b j e ρ xs ys)) := by
  simp only [order_eq T _ hp,seed_eq T hp]
  exact tangent_matrix T hp odd A zero simple rational

theorem depthCriticalProfile (hp : p.Prime) (odd : p ≠ 2) (U : PowerSeries T.Limit) {k e b : ℕ}
    (best : BestTwist p b (PowerSeries.map (depthProj T 1) U) k e)
    (high : depthWidth p s ≤ e) (lt : e < p^(s+1))
    (c : depthOrigin T U = some 1) (j : ℕ) (bj : b ≤ j) :
    let m := depthOrder T s (depthTwist U k)
    (depthWidth p s < e → m = some (depthWidth p s)) ∧
      KernelProfile p T.f (p^b)
        (fun i => blockCount (iterLift p X b) ((PowerSeries.map (depthProj T i) U)^(p^j)-1))
        (twistEntries p b j e s (List.replicate (p^s) (some 1))
          (balancedEntries e (m.map (·+p^s)))) := by
  simp only [order_eq T s hp]
  exact critical_profile T hp s odd U best high lt c j bj

theorem depthBoundaryExample (hp : p.Prime) (odd : p ≠ 2) (M : Option ℕ)
    (hm : depthWidth p s ≤ M.getD (depthWidth p s)) {b : ℕ} (hb : s < b) :
    let V := depthBoundary T s M
    BestTwist p b (PowerSeries.map (depthProj T 1) V) 0 (depthWidth p s) ∧
      depthOrigin T V = some 1 ∧ depthOrder T s (V-1) = M := by
  simp only [boundary_eq T s hp,order_eq T s hp]
  exact boundary_example T hp s odd M hm hb

theorem depthTernaryExample (S : Tower 3) :
    let V : PowerSeries S.Limit := 4+X^7
    BestTwist 3 2 (PowerSeries.map (depthProj S 1) V) 0 7 ∧
    depthOrigin S V = some 1 ∧
    depthOrder S 1 (V-1) = some 6 ∧
    KernelProfile 3 S.f 9
      (fun i => blockCount (iterLift 3 X 2) ((PowerSeries.map (depthProj S i) V)^9-1))
      [some 2,some 2,some 3,some 3,some 3,some 3,some 3,some 4,some 4] := by
  simp only [order_eq S 1 Nat.prime_three]
  exact ternary_example S

theorem depthTernaryOrdinary :
    let ys := shiftEntries 1 (contactStep 3 7 9 (List.replicate 3 (some 1)))
    ys = [some 2,some 2,some 3,some 3,some 3,some 3,some 4,some 4,some 4] ∧
      truncMass 4 ys = 28 ∧
      truncMass 4 [some 2,some 2,some 3,some 3,some 3,some 3,some 3,some 4,some 4] = 27 := ternary_ordinary

theorem depthBoundarySymbol (hp : p.Prime) (M : Option ℕ) :
    let P : Polynomial T.Limit :=
      1 + (∑ i ∈ Finset.range p, (Polynomial.X^(p^s))^i) +
        M.elim 0 (fun m => (Polynomial.X-1)^m)
    theta 1 P = depthBoundary T s M := by
  simp only [boundary_eq T s hp]
  exact boundary_symbol T hp s M

theorem depthTernarySymbol (S : Tower 3) :
    theta (1:S.Limit) (4+(Polynomial.X-1)^7) = 4+X^7 := ternary_symbol S

theorem depthSymbolRoot {R : Type} [CommRing R] (P : Polynomial R) :
    normalize (1:R) 1 (Polynomial.X - Polynomial.C P) =
      Polynomial.X - Polynomial.C (theta 1 P) := symbol_root P

theorem depthNormalization (hp : p.Prime) (z : PowerSeries T.Limit) :
    depthOrder T s X = some 1 ∧ depthOrder T s p = some (depthWidth p s) ∧
      (depthOrder T s z = none ↔ depthRelation T s ∣ z) := by
  simp only [order_eq T s hp,map_natCast,relation_eq T s hp]
  refine ⟨valuation_parameter T hp s,valuation_prime T hp s,?_⟩
  rw [valuation_infinite,evaluate,blockMap,Ideal.Quotient.eq_zero_iff_dvd]

theorem depthArithmetic (hp : p.Prime) (x y : PowerSeries T.Limit) :
    depthOrder T s (x*y) =
      (depthOrder T s x).bind (fun i => (depthOrder T s y).map (i+·)) ∧
    ∀ n : ℕ, n ≤ (depthOrder T s x).getD n → n ≤ (depthOrder T s y).getD n →
      n ≤ (depthOrder T s (x+y)).getD n := by
  simp only [order_eq T s hp,map_mul,map_add]
  exact ⟨valuation_mul T hp s _ _,valuation_add T hp s _ _⟩

theorem depthFiniteTests (hp : p.Prime) (z : PowerSeries T.Limit) (M : Option ℕ) :
    depthOrder T s z = M ↔
    ∀ a, ∃ u : (PowerSeries (T.R a))ˣ, PowerSeries.map (depthProj T a) (depthRelation T s) ∣
      PowerSeries.map (depthProj T a) z - (u:PowerSeries (T.R a))*X^(M.getD (a*depthWidth p s)) := by
  simp only [order_eq T s hp,relation_eq T s hp,proj_eq,relation_proj,valuation_iff]
  exact (depth_iff T hp s z M).symm

theorem depthBalanced (hp : p.Prime) (z : PowerSeries T.Limit) :
    KernelProfile p T.f (depthWidth p s)
      (fun i => blockCount (PowerSeries.map (depthProj T i) (depthRelation T s))
        (PowerSeries.map (depthProj T i) z))
      (balancedEntries (depthWidth p s) (depthOrder T s z)) := by
  simp only [order_eq T s hp,relation_eq T s hp,proj_eq,relation_proj]
  exact balanced_from_evaluation T hp s z ((valuation_iff T hp s _ _).mp rfl)

theorem depthTwistChoice (hp : p.Prime) (U : PowerSeries T.Limit) (k l : ℕ) (h : k ≡ l [MOD p^(s+1)]) :
    let ev := blockMap (depthRelation T s)
    (1+ev X)^k * (1+ev (depthTwist U k)) = ev U ∧
      ev (depthTwist U k) = ev (depthTwist U l) ∧
      depthOrder T s (depthTwist U k) = depthOrder T s (depthTwist U l) := by
  rw [relation_eq T s hp]
  simp only [order_eq T s hp]
  have hkl := twist_choice T hp s U h
  exact ⟨twist_value T hp s U k,hkl,congrArg (valuation T hp s) hkl⟩

theorem depthOriginTest (hp : p.Prime) (U : PowerSeries T.Limit) :
    (∀ n : ℕ, (p:T.Limit)^n ∣ constantCoeff U-1 ↔ n ≤ (depthOrigin T U).getD n) ∧
    ((p:T.Limit) ∣ constantCoeff U-1 →
      (depthOrigin T U = some 1 ↔ constantCoeff (PowerSeries.map (depthProj T 2) U) ≠ 1)) := ⟨origin_test T hp U,origin_one T hp U⟩

theorem depthBoundaryProfile (hp : p.Prime) (odd : p ≠ 2) (M : Option ℕ)
    (hm : depthWidth p s ≤ M.getD (depthWidth p s)) (b j : ℕ) (hb : s < b) (bj : b ≤ j) :
    KernelProfile p T.f (p^b)
      (fun i => blockCount (iterLift p X b)
        ((PowerSeries.map (depthProj T i) (depthBoundary T s M))^(p^j)-1))
      (twistEntries p b j (depthWidth p s) s (List.replicate (p^s) (some 1))
        (balancedEntries (depthWidth p s) (M.map (·+p^s)))) := by
  obtain ⟨best,c,m⟩ := depthBoundaryExample T s hp odd M hm hb
  have lt : depthWidth p s < p^(s+1) := by
    rw [depthWidth,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp.pos (by decide)) (pow_pos hp.pos s)
  have h := (depthCriticalProfile T s hp odd _ best le_rfl lt c j bj).2
  have tw : depthTwist (depthBoundary T s M) 0 = depthBoundary T s M - 1 := by
    change twistSeries _ 0 = _
    simpa using (twist_sub (depthBoundary T s M) 0).symm
  rwa [tw,m] at h

theorem depthTernaryDiscrepancy (S : Tower 3) :
    let V : PowerSeries S.Limit := 4+X^7
    let ys := shiftEntries 1 (contactStep 3 7 9 (List.replicate 3 (some 1)))
    blockCount (iterLift 3 X 2) ((PowerSeries.map (depthProj S 4) V)^9-1) =
      3^(S.f*27) ∧ 3^(S.f*27) < 3^(S.f*truncMass 4 ys) := by
  obtain ⟨_,_,_,h⟩ := depthTernaryExample S
  obtain ⟨_,wrong,right⟩ := depthTernaryOrdinary
  refine ⟨(h.2 4).trans (by rw [right]),?_⟩
  rw [wrong]
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left (by decide) S.hf)

end
end DucciClaims
