module
public import DiagonalStep
@[expose] public section

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.DiagonalStep PowerSeries Function
variable {p : ℕ} (T : Tower p) (hp : p.Prime)

section
variable {U c : ∀ a, PowerSeries (T.R a)} {b : ∀ a, T.R a}

include hp in
theorem diagonalStep (r : Regular T U) :
    (∀ i, ∃ xs, D T U i xs ∧ ∀ ys, D T U i ys ↔ ys.Perm xs) ∧
    D T U 0 [scalarDepth (fun a => constantCoeff (U a)-1)] ∧
    ∃ (v : ∀ a, PowerSeries (T.R a)) (z : ∀ a, T.R a),
      represents T U v z ∧ (∀ a, coeff 1 (U a) = constantCoeff (v a)) ∧
      ∀ i, (p = 2 → 0 < i) → ∀ xs, D T U i xs →
        Intermediate T U v z i xs ∧
        ∀ ys, D T U (i+1) ys ↔ ys.Perm (increment p i xs) := by
  exact Ducci.DiagonalStep.lemma_2_1 T hp r

include hp in
theorem diagonalPrepare (r : Regular T U) :
    ∃ (v : ∀ a, PowerSeries (T.R a)) (z : ∀ a, T.R a),
      TangentTower p T.f T.π v z ∧ represents T U v z ∧
      (∀ a, coeff 1 (U a) = constantCoeff (v a)) := by
  exact Ducci.DiagonalStep.prepare T hp r

theorem diagonalCountsEq (u : represents T U c b) (i : ℕ) :
    (fun a => blockCount (F T i a) (G T U i a)) = towerCounts p i c b := by
  exact Ducci.DiagonalStep.counts_eq T u i

include hp in
theorem diagonalDetermine {i : ℕ} {xs ys : List (Option ℕ)} (x : D T U i xs) (y : D T U i ys) :
    xs.Perm ys := by
  exact Ducci.DiagonalStep.determine T hp x y

theorem diagonalPermutation {i : ℕ} {xs ys : List (Option ℕ)} (x : D T U i xs)
    (eq : xs.Perm ys) : D T U i ys := by
  exact Ducci.DiagonalStep.permutation T x eq

include hp in
theorem diagonalList (r : Regular T U) (i : ℕ) :
    ∃ xs, D T U i xs ∧ ∀ ys, D T U i ys ↔ ys.Perm xs := by
  exact Ducci.DiagonalStep.diagonal_list T hp r i

include hp in
theorem diagonalInitial (r : Regular T U) :
    D T U 0 [scalarDepth (fun a => constantCoeff (U a)-1)] := by
  exact Ducci.DiagonalStep.initial T hp r

end

theorem diagonalProjectDivided {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (p : ℕ) (x y c b : A) (i : ℕ) :
    f (dividedAt p x y c b i) = dividedAt p (f x) (f y) (f c) (f b) i := by
  exact Ducci.DiagonalStep.project_divided f p x y c b i

section
variable {U c : ∀ a, PowerSeries (T.R a)} {b : ∀ a, T.R a}
    (t : TangentTower p T.f T.π c b)

include t in
theorem diagonalProjectH (i a : ℕ) :
    PowerSeries.map (T.π a) (H T c b i (a+1)) = H T c b i a := by
  exact Ducci.DiagonalStep.project_H T t i a

theorem diagonalProjectF (i a : ℕ) : PowerSeries.map (T.π a) (F T i (a+1)) = F T i a := by
  exact Ducci.DiagonalStep.project_F T i a

include t hp in
theorem diagonalHOrder (i a : ℕ) : InitialOrder (p:T.R a) (p^i) (H T c b i a) := by
  exact Ducci.DiagonalStep.H_order T hp t i a

include hp in
theorem diagonalUpperRelation (u : represents T U c b) (i a : ℕ) :
    G T U (i+1) a = (c a)^(p^(i+1)) * F T (i+1) a + (p:PowerSeries (T.R a))*H T c b i a := by
  exact Ducci.DiagonalStep.upper_relation T hp u i a

include t hp in
theorem diagonalAssociates (u : represents T U c b) (i : ℕ) (hi : p = 2 → 0 < i) (a : ℕ) :
    (∃ v : (PowerSeries (T.R (a+1)))ˣ,
      F T i (a+1) ∣ H T c b i (a+1) - (v:PowerSeries (T.R (a+1))) * G T U i (a+1)) ∧
    (∃ l : (PowerSeries (T.R (a+1)))ˣ,
      H T c b i (a+1) ∣ F T (i+1) (a+1) -
        (l:PowerSeries (T.R (a+1)))*((p:PowerSeries (T.R (a+1)))*F T i (a+1))) := by
  exact Ducci.DiagonalStep.associates T hp t u i hi a

include t hp in
theorem diagonalLowerExchange (u : represents T U c b) (i : ℕ) (hi : p = 2 → 0 < i) (a : ℕ) :
    blockCount (H T c b i a) (F T i a) = blockCount (F T i a) (H T c b i a) ∧
      blockCount (F T i a) (H T c b i a) = blockCount (F T i a) (G T U i a) := by
  exact Ducci.DiagonalStep.lower_exchange T hp t u i hi a

include t hp in
theorem diagonalFirstShift (u : represents T U c b) (i : ℕ) (hi : p = 2 → 0 < i) (a : ℕ) :
    blockCount (H T c b i (a+1)) (F T (i+1) (a+1)) =
      p^(T.f*p^i)*blockCount (H T c b i a) (F T i a) := by
  exact Ducci.DiagonalStep.first_shift T hp t u i hi a

include t hp in
theorem diagonalFinalShift (u : represents T U c b) (i a : ℕ) :
    blockCount (F T (i+1) (a+1)) (G T U (i+1) (a+1)) =
      p^(T.f*p^(i+1))*blockCount (F T (i+1) a) (H T c b i a) := by
  exact Ducci.DiagonalStep.final_shift T hp t u i a

end

theorem diagonalTwoRaises (xs : List (Option ℕ)) :
    raiseEntries (raiseEntries xs) = shiftEntries 2 xs := by
  exact Ducci.DiagonalStep.two_raises xs

theorem diagonalAddUnits (p i : ℕ) (xs : List (Option ℕ)) :
    raiseEntries (List.replicate (p^(i+1)-p^i) (some 0) ++ raiseEntries xs) =
      increment p i xs := by
  exact Ducci.DiagonalStep.add_units p i xs

section
variable {U c : ∀ a, PowerSeries (T.R a)} {b : ∀ a, T.R a}

include hp in
theorem diagonalDoubleExchange (t : TangentTower p T.f T.π c b) (u : represents T U c b)
    (i : ℕ) (hi : p = 2 → 0 < i) {xs : List (Option ℕ)}
    (x : D T U i xs) : Intermediate T U c b i xs := by
  exact Ducci.DiagonalStep.double_exchange T hp t u i hi x

end

include hp in
theorem diagonalExactDepth {k : ℕ} {u : T.Limit} (hu : IsUnit u) :
    scalarDepth (fun a => T.proj a ((p:T.Limit)^k*u)) = some k := by
  exact Ducci.DiagonalStep.exact_depth T hp (k := k) hu

section
variable {A : Type*} [CommRing A]

theorem diagonalFirstH (k : PowerSeries A) :
    middleAt 2 k 1 1 = dividedH 2 X (tangentSeed 2 k 1) k (PowerSeries.C 1) := by
  exact Ducci.DiagonalStep.first_H k

theorem diagonalHConstant (k : PowerSeries A) :
    constantCoeff (middleAt 2 k 1 1) = 4 := by
  exact Ducci.DiagonalStep.H_constant k

theorem diagonalDyadicModFour (h₂ : (2:A) ≠ 0) (h₄ : (4:A) = 0) (k : PowerSeries A) :
    blockMap X (middleAt 2 k 1 1) = 0 ∧
      blockMap X (tangentSeed 2 k 1) ≠ 0 ∧
      ¬ ∃ v : (SeriesBlock (X (R := A)))ˣ,
        blockMap X (middleAt 2 k 1 1) =
          (v:SeriesBlock X) * blockMap X (tangentSeed 2 k 1) := by
  exact Ducci.DiagonalStep.dyadic_mod_four h₂ h₄ k

theorem diagonalPairProduct (u v x y : A) :
    pairValue u v * pairValue x y = pairValue (u*x) (v*x + (u-2*v)*y) := by
  exact Ducci.DiagonalStep.pair_product u v x y

theorem diagonalDyadicMatrix (c : PowerSeries A) (b t : A) (ht : X+2 ∣ c-PowerSeries.C t) :
    (∀ x y : A, blockMap (iterLift 2 X 1) (iterLift 2 (tangentSeed 2 c b) 1) * pairValue x y =
      2 * pairValue (binaryA b*x) (binaryE b t*x + (binaryA b-2*binaryE b t)*y)) ∧
    binaryA b * (binaryA b - 2*binaryE b t) = 4*b*(1+b)*(b-t)*(1+b-t) := by
  exact Ducci.DiagonalStep.dyadic_matrix c b t ht

end

section
variable (S : Tower 2)

theorem diagonalThreeTower {c : S.Limit} (h : S.red c ≠ (S.red c)^2) :
    TangentTower 2 S.f S.π (slopeSeries S c) (fun _ => 1) := by
  exact Ducci.DiagonalStep.three_tower S h

theorem diagonalThreeRepr (c : S.Limit) : represents S (three S c) (slopeSeries S c) (fun _ => 1) := by
  exact Ducci.DiagonalStep.three_repr S c

theorem diagonalThreeException {c : S.Limit} (h : S.red c ≠ (S.red c)^2) :
    D S (three S c) 0 [some 1] ∧ D S (three S c) 1 [some 1,some 4] ∧
      ¬D S (three S c) 1 (increment 2 0 [some 1]) ∧
      blockMap X (middleAt 2 (slopeSeries S c 2) 1 1) = 0 ∧
      blockMap X (tangentSeed 2 (slopeSeries S c 2) 1) ≠ 0 := by
  exact Ducci.DiagonalStep.three_exception S h

end

theorem diagonalThreeExists :
    ∃ (S : Tower 2) (c : S.Limit), S.red c ≠ (S.red c)^2 ∧
      D S (three S c) 0 [some 1] ∧ D S (three S c) 1 [some 1,some 4] ∧
      ¬D S (three S c) 1 (increment 2 0 [some 1]) := by
  exact Ducci.DiagonalStep.three_exists

section
variable {A B : Type*} [CommRing A] [CommRing B] {w a : ℕ}

theorem diagonalHighMap (f : A →+* B) (z : PowerSeries A) :
    PowerSeries.map f (highPart w z) = highPart w (PowerSeries.map f z) := by
  exact Ducci.DiagonalStep.high_map (w := w) f z

theorem diagonalCorrectionAdd (p w : ℕ) (u : (PowerSeries A)ˣ) (v x y : PowerSeries A) :
    correction p w u v (x+y) = correction p w u v x + correction p w u v y := by
  exact Ducci.DiagonalStep.correction_add p w u v x y

theorem diagonalCorrectionSmall (p w : ℕ) (u : (PowerSeries A)ˣ) (v x : PowerSeries A) (n : ℕ) :
    (p:PowerSeries A)^n ∣ (correction p w u v)^[n] x := by
  exact Ducci.DiagonalStep.correction_small p w u v x n

theorem diagonalFiniteSumInverse (p w : ℕ) (u : (PowerSeries A)ˣ) (v y : PowerSeries A) (n : ℕ) :
    let C := correction p w u v
    let z := ∑ j ∈ Finset.range n, C^[j] y
    z - C z = y-C^[n] y := by
  exact Ducci.DiagonalStep.finite_sum_inverse p w u v y n

theorem diagonalHighFactor {h : PowerSeries A} (u : (PowerSeries A)ˣ) (v : PowerSeries A)
    (eq : h = X^w * (u:PowerSeries A) + PowerSeries.C (p:A)*v) (z : PowerSeries A) :
    highPart w (h*z) = (u:PowerSeries A)*(z-correction p w u v z) := by
  exact Ducci.DiagonalStep.high_factor u v eq z

theorem diagonalFiniteInverse (nil : (p:A)^a = 0) {h : PowerSeries A}
    (u : (PowerSeries A)ˣ) (v : PowerSeries A)
    (eq : h = X^w * (u:PowerSeries A) + PowerSeries.C (p:A)*v) (x : PowerSeries A) :
    highPart w (h * ∑ j ∈ Finset.range a,
      (correction p w u v)^[j] ((↑(u⁻¹):PowerSeries A)*x)) = x := by
  exact Ducci.DiagonalStep.finite_inverse nil u v eq x

end

section
variable {w : ℕ} {h : PowerSeries T.Limit}

include hp in
theorem diagonalIntegralDivision (ord : InitialOrder (p:T.Limit) w h) :
    Bijective (fun z => highPart w (h*z)) := by
  exact Ducci.DiagonalStep.integral_division T hp ord

include hp in
theorem diagonalIntegralRemainder (ord : InitialOrder (p:T.Limit) w h) (z : PowerSeries T.Limit) :
    ∃! pair : PowerSeries T.Limit × (Fin w → T.Limit),
      z = h*pair.1 + shortSeries w pair.2 := by
  exact Ducci.DiagonalStep.integral_remainder T hp ord z

include hp in
theorem diagonalShortBasis (ord : InitialOrder (p:T.Limit) w h) :
    Bijective (shortMap w h) := by
  exact Ducci.DiagonalStep.short_basis T hp ord

end

section
variable {A : Type*} [CommRing A]

theorem diagonalGeometricJ (p : ℕ) (g t : A) :
    dividedJ p g t = ∑ j ∈ Finset.range (p-2+1), g^j*t^(p-2-j) := by
  exact Ducci.DiagonalStep.geometric_J p g t

include hp in
theorem diagonalPthDifference (g k f z : A) (eq : g = k*f + p*z) :
    g^p - (k*f)^p = p*z*(g^(p-1)+k*f*dividedJ p g (k*f)) := by
  exact Ducci.DiagonalStep.pth_difference hp g k f z eq

include hp in
theorem diagonalLiftFormula (v z : A) (e : z = p*v) :
    (1+z)^p - 1 = (p:A)*z*(1+z*binTail p z+v*z^(p-2)) := by
  exact Ducci.DiagonalStep.lift_formula hp v z e

include hp in
theorem diagonalMiddleConstant (c : PowerSeries A) (b : A) (i : ℕ) :
    (p:A)*constantCoeff (middleAt p c b i) = (1+p*b)^(p^i)-1 := by
  exact Ducci.DiagonalStep.middle_constant hp c b i

end

section
variable (c : PowerSeries T.Limit) (b : T.Limit)

include hp in
theorem diagonalOrderIff (h : PowerSeries T.Limit) (w : ℕ) :
    InitialOrder (p:T.Limit) w h ↔
      coeff w (PowerSeries.map T.red h) ≠ 0 ∧
        ∀ j < w, coeff j (PowerSeries.map T.red h) = 0 := by
  exact Ducci.DiagonalStep.order_iff T hp h w

include hp in
theorem diagonalIntegralF (i : ℕ) :
    InitialOrder (p:T.Limit) (p^i) (iterLift p X i) := by
  exact Ducci.DiagonalStep.integral_F T hp i

include hp in
theorem diagonalLeadingSymbol (i : ℕ) :
    let γ := T.red (constantCoeff c)
    let Hbar := PowerSeries.map T.red (middleAt p c b (i+1))
    (∀ j < p^i, coeff j Hbar = 0) ∧
    coeff (p^i) Hbar = (γ-γ^p)^(p^i) := by
  exact Ducci.DiagonalStep.leading_symbol T hp c b i

include hp in
theorem diagonalIntegralH (i : ℕ) :
    InitialOrder (p:T.Limit) (p^i) (middleAt p c b (i+1)) ↔
      T.red (constantCoeff c) ≠ T.red (constantCoeff c)^p := by
  exact Ducci.DiagonalStep.integral_H T hp c b i

include hp in
theorem diagonalIntegralBases (slope : T.red (constantCoeff c) ≠ T.red (constantCoeff c)^p)
    (i : ℕ) :
    Bijective (shortMap (p^i) (iterLift p (X (R := T.Limit)) i)) ∧
    Bijective (shortMap (p^i) (middleAt p c b (i+1))) := by
  exact Ducci.DiagonalStep.integral_bases T hp c b slope i

include hp in
theorem diagonalDyadicEven (i : ℕ) (hi : 0 < i) :
    (p:T.Limit) ∣ constantCoeff (middleAt p c b i) := by
  exact Ducci.DiagonalStep.dyadic_even T hp c b i hi

end

section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Entrywise reduction of the coefficients. -/
def diagonalMatrix {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix I I (Polynomial (PowerSeries R))) : Matrix I I (Polynomial (PowerSeries S)) :=
  (Polynomial.mapRingHom (PowerSeries.map f)).mapMatrix A

include hp in
theorem diagonalUnitFactor (P : Polynomial (PowerSeries T.Limit)) (u : PowerSeries T.Limit)
    (hu : P.IsRoot u) (near : T.red (constantCoeff u) = 1)
    (simple : T.red (constantCoeff (P.derivative.eval 1)) ≠ 0) :
    ∃ Q, P = (Polynomial.X - Polynomial.C u)*Q ∧ IsUnit (Q.eval 1) := by
  exact Ducci.DiagonalStep.unit_factor T hp P u hu near simple

include hp in
theorem diagonalMatrixProfile (A : Matrix I I (Polynomial (PowerSeries T.Limit)))
    (zero : constantCoeff ((diagonalMatrix (T.proj 1) A).det.eval 1) = 0)
    (simple : constantCoeff ((diagonalMatrix (T.proj 1) A).det.derivative.eval 1) ≠ 0)
    (outside : ∀ z : T.R 1, z = z^p →
      coeff 1 ((diagonalMatrix (T.proj 1) A).det.eval 1) +
        z*constantCoeff ((diagonalMatrix (T.proj 1) A).det.derivative.eval 1) ≠ 0) :
    ∃ U : PowerSeries T.Limit,
      A.det.IsRoot U ∧
      (∃ Q, A.det = (Polynomial.X - Polynomial.C U)*Q ∧ IsUnit (Q.eval 1)) ∧
      Regular T (fun a => PowerSeries.map (T.proj a) U) ∧
      (∀ s j a, shiftBlockCount (p^s) (p^j) (diagonalMatrix (T.proj (a+1)) A) =
        blockCount (F T s (a+1)) ((PowerSeries.map (T.proj (a+1)) U)^(p^j)-1)) ∧
      (∀ i, ∃ xs, D T (fun a => PowerSeries.map (T.proj a) U) i xs ∧
        ∀ ys, D T (fun a => PowerSeries.map (T.proj a) U) i ys ↔ ys.Perm xs) ∧
      (∀ i, (p = 2 → 0 < i) → ∀ xs, D T (fun a => PowerSeries.map (T.proj a) U) i xs →
        ∀ ys, D T (fun a => PowerSeries.map (T.proj a) U) (i+1) ys ↔
          ys.Perm (increment p i xs)) := by
  exact Ducci.DiagonalStep.matrix_profile T hp A zero simple outside

end

/-- Explicit terminal list for two possibly unequal indices.
The evaluation v is used at two, with X=-2. -/
def diagonalListAt (b v : ∀ i, T.R i) (s j : ℕ) :=
  let k := min s j
  let dep := if p = 2 ∧ 0 < k then signedMaximum b v else originDepth p b
  let mixed := List.replicate (p^s-p^k) (some 0) ++
    shiftEntries (max s j-k) (towerList p k dep)
  if p = 2 then
    match s,j with
    | 0,l+1 => shiftEntries (l+1) [rightDepth b]
    | l+1,0 => List.replicate (2^(l+1)-1) (some 0) ++
        shiftEntries (l+1) [pairDepth b (fun a => b a-v a)]
    | _,_ => mixed
  else mixed

include hp in
theorem diagonalRectangular {U : ∀ a, PowerSeries (T.R a)} (r : Regular T U) :
    ∃ (c : ∀ a, PowerSeries (T.R a)) (b v : ∀ a, T.R a),
      represents T U c b ∧ TangentTower p T.f T.π c b ∧
      (p = 2 → ∀ a, X+2 ∣ c a-PowerSeries.C (v a)) ∧
      ∀ s j, profile T (p^s) (F T s) (G T U j) (diagonalListAt T b v s j) := by
  obtain ⟨c,b,t,eq,all⟩ := Ducci.DiagonalStep.rectangular T hp r
  by_cases h : p = 2
  · subst p
    refine ⟨c,b,t.sample,eq,t,fun _ => t.sample_spec,?_⟩
    intro s j
    have y := all s j
    have de (k : ℕ) : t.localDepth k =
        if 2 = 2 ∧ 0 < k then signedMaximum b t.sample else originDepth 2 b := by
      rw [TangentTower.localDepth]
      split <;> rfl
    cases s <;> cases j <;>
      simp only [diagonalListAt,TangentTower.fullList,TangentTower.mixedList,
        dite_eq_left rfl,TangentTower.leftDepth,de] at y ⊢ <;> exact y
  · refine ⟨c,b,fun _ => 0,eq,t,fun e => (h e).elim,?_⟩
    intro s j
    have y := all s j
    have hn : ¬(p = 2 ∧ 0 < min s j) := fun e => h e.1
    simp only [diagonalListAt,TangentTower.fullList,TangentTower.mixedList,
      TangentTower.localDepth,dite_eq_right h,ite_eq_right h,dite_eq_right hn,
      ite_eq_right hn] at y ⊢
    exact y

section
variable (S : Tower 2)

def diagonalHalf (b v : ∀ a, S.R a) (s : Bool × Bool) (a : ℕ) : S.R a :=
  b a + ((if s.1 then -v a else 0) + (if s.2 then 1 else 0))

def diagonalSignedOrder (b v : ∀ a, S.R a) (s : Bool × Bool) : Option ℕ :=
  scalarDepth (fun i => (↑(2 : ℕ) : S.R i)*diagonalHalf S b v s i)

theorem diagonalThreeProduct {c : S.Limit} (h : S.red c ≠ (S.red c)^2) :
    scalarDepth (fun i => 4*(1-S.proj i c)*(2-S.proj i c)) = some 2 := by
  let t := three_tower S h
  have e (i : ℕ) : t.sample i = S.proj i c :=
    (sample_unique (t i).1.nil (slopeSeries S c i)).unique (t.sample_spec i)
      (by rw [slopeSeries,sub_self]; exact dvd_zero _)
  rw [← Ducci.DiagonalStep.three_product S h]
  unfold originDepth
  congr 1
  funext i
  rw [TangentTower.signProduct,e]
  ring

variable {c : ∀ a, PowerSeries (S.R a)} {b : ∀ a, S.R a}
    (t : TangentTower 2 S.f S.π c b) (v : ∀ a, S.R a)
    (ev : ∀ a, X+2 ∣ c a-PowerSeries.C (v a))

include t ev in
theorem diagonalFirstDigit : v 1 = constantCoeff (c 1) := by
  have eq : v = t.sample := funext fun i =>
    (sample_unique (t i).1.nil (c i)).unique (ev i) (t.sample_spec i)
  subst v
  exact Ducci.DiagonalStep.first_digit S t

include t ev in
theorem diagonalFourDigits :
    Injective (fun s => diagonalHalf S b v s 1) ∧
      ∀ s, diagonalHalf S b v s 1 = b 1 + ((if s.1 then constantCoeff (c 1) else 0) +
        (if s.2 then 1 else 0)) := by
  have eq : v = t.sample := funext fun i =>
    (sample_unique (t i).1.nil (c i)).unique (ev i) (t.sample_spec i)
  subst v
  exact Ducci.DiagonalStep.four_digits S t

include t ev in
theorem diagonalSignOrder (s : Bool × Bool) (a : ℕ) :
    a ≤ (diagonalSignedOrder S b v s).getD a ↔ 2*diagonalHalf S b v s a = 0 := by
  have eq : v = t.sample := funext fun i =>
    (sample_unique (t i).1.nil (c i)).unique (ev i) (t.sample_spec i)
  subst v
  exact Ducci.DiagonalStep.signDepth_test S t s a

include t ev in
theorem diagonalSignedTest (G : ∀ i, Polynomial (PowerSeries (S.R i)))
    (root : ∀ i, (G i).IsRoot (1+tangentSeed 2 (c i) (b i)))
    (simple : ∀ i, IsUnit (constantCoeff ((G (i+1)).derivative.eval 1)))
    (s : Bool × Bool) (a : ℕ) :
    (if s.1 then X+2 else X) ∣ (G (a+1)).eval (if s.2 then -1 else 1) ↔
      a+1 ≤ (diagonalSignedOrder S b v s).getD (a+1) := by
  have eq : v = t.sample := funext fun i =>
    (sample_unique (t i).1.nil (c i)).unique (ev i) (t.sample_spec i)
  subst v
  exact Ducci.DiagonalStep.signed_test S t G root simple s a

include t ev in
theorem diagonalSingleLayer {s : Bool × Bool} (h : diagonalHalf S b v s 1 ≠ 0) : diagonalSignedOrder S b v s = some 1 := by
  have eq : v = t.sample := funext fun i =>
    (sample_unique (t i).1.nil (c i)).unique (ev i) (t.sample_spec i)
  subst v
  exact Ducci.DiagonalStep.single_layer S t h

include t ev in
theorem diagonalSignedSum (L : Finset (Bool × Bool)) (h : L.Nonempty) :
    ∃ s ∈ L, (∀ r ∈ L, r ≠ s → diagonalSignedOrder S b v r = some 1) ∧
      (∀ a, a ≤ (diagonalSignedOrder S b v s).getD a ↔ ∃ r ∈ L, a ≤ (diagonalSignedOrder S b v r).getD a) ∧
      ∀ a : ℕ, 0 < a →
        (∑ r ∈ L, min a ((diagonalSignedOrder S b v r).getD a)) =
          L.card-1 + min a ((diagonalSignedOrder S b v s).getD a) := by
  have eq : v = t.sample := funext fun i =>
    (sample_unique (t i).1.nil (c i)).unique (ev i) (t.sample_spec i)
  subst v
  exact Ducci.DiagonalStep.signed_sum S t L h

end

end
end DucciClaims
