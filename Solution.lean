module
public import Recovery
public import Twist
public import OddContact
public import GridTheorem
public import SlopeTest
@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Function PowerSeries
/-- The determinant extended to the coefficient ring using its scalar map.
The additive coordinates imply that the scalar map factors through ZMod (p^a). -/
noncomputable def gridDet {R : Type*} [CommRing R] {p f a : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (e : R ≃+ (Fin f → ZMod (p^a)))
    (A : Matrix I I (Symbol2 (ZMod (p^a)))) : Symbol2 R :=
  mapSymbol (ZMod.castHom (ringChar.dvd (show ((p^a : ℕ) : R) = 0 by
    have h : (p^a : ℕ) • (1:R) = 0 := by
      apply e.injective
      rw [map_nsmul,map_zero]
      funext i
      simp only [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]
    simpa [nsmul_eq_mul] using h)) R) A.det

/-- N is the cap on the terminal depth. None keeps the full list. -/
def cap (shift : ℕ) (N e : Option ℕ) : Option ℕ :=
  N.elim e (fun k => some (min (shift+k) (e.getD (shift+k))))
/-- Equality up to permutation after truncation at s+r+N. -/
def agree (s r : ℕ) (N : Option ℕ) (xs ys : List (Option ℕ)) : Prop :=
  (xs.map (cap (s+r) N)).Perm (ys.map (cap (s+r) N))
open Ducci.Grid.OddContact
open Ducci.SlopeTest
private theorem cap_eq (s : ℕ) (N : Option ℕ) : cap s N = observe s N := by
  funext e
  cases N <;> rfl
private theorem agree_eq (s r : ℕ) (N : Option ℕ) (xs ys : List (Option ℕ)) :
    agree s r N xs ys = agrees s r N xs ys := by
  simp only [agree,agrees,cap_eq]

theorem cubeSymmetry (a s r : ℕ) (hs : 0 < s) (hr : 0 < r) :
    cubeExponent a s r = cubeExponent a r s :=
  Ducci.cube_symmetry a s r hs hr

theorem observedLists (s r n : ℕ) (xs ys : List (Option ℕ)) :
    (agree s r none xs ys ↔ xs.Perm ys) ∧
    (agree s r (some n) xs ys ↔
      (xs.map fun e => min (s+r+n) (e.getD (s+r+n))).Perm
        (ys.map fun e => min (s+r+n) (e.getD (s+r+n)))) := by
  constructor
  · change (xs.map id).Perm (ys.map id) ↔ xs.Perm ys
    rw [List.map_id,List.map_id]
  · let f := fun e : Option ℕ => min (s+r+n) (e.getD (s+r+n))
    change ((xs.map (some ∘ f)).Perm (ys.map (some ∘ f))) ↔ (xs.map f).Perm (ys.map f)
    rw [← List.map_map, ← List.map_map]
    exact ⟨fun h => by simpa only [List.map_map,Function.comp_def,Option.getD_some] using h.map (fun x => x.getD 0),fun h => h.map some⟩

theorem cancelRows {b t : ℕ} (p s r m : ℕ) (N : Option ℕ) (Z : Finset (Charts b t))
    (d e : Charts b t → Option ℕ) :
    agree s r N (entries p s r m Z d) (entries p s r m Z e) ↔
      (Z.toList.map (fun u => cap 0 N (d u))).Perm
        (Z.toList.map (fun u => cap 0 N (e u))) := by
  simp only [agree_eq,cap_eq]
  exact Ducci.Grid.agrees_iff p s r m N Z d e

theorem representative (p s r : ℕ) :
    orderType p s ≤ 1 ∧ orderType p r ≤ 1 ∧
      (p ≠ 2 → orderType p s = 0 ∧ orderType p r = 0) :=
  ⟨Ducci.Grid.orderType_le p s, Ducci.Grid.orderType_le p r,
    fun h => ⟨Ducci.Grid.odd_type h s,Ducci.Grid.odd_type h r⟩⟩

theorem signedType {R : Type*} [CommRing R] (p s r : ℕ) (P : Symbol2 R) (ζ η : R) :
    signedValueZero p (orderType p s) (orderType p r) P ζ η ↔ signedValueZero p s r P ζ η :=
  Ducci.Grid.signed_type p s r P ζ η

theorem depthType {b t : ℕ} {R : ℕ → Type*} [∀ a, CommRing (R a)] {p : ℕ}
    {Z : Finset (Charts b t)} {G : ∀ a, Symbol2 (R a)}
    {ζ : ∀ a, Fin b → R a} {η : ∀ a, Fin t → R a}
    {d : ℕ → ℕ → Charts b t → Option ℕ} (data : signedData p Z G ζ η d)
    (s r : ℕ) {u : Charts b t} (hu : u ∈ Z) :
    d (orderType p s) (orderType p r) u = d s r u :=
  Ducci.Grid.depth_type data s r hu

theorem fourOrders {b t : ℕ} {R : ℕ → Type*} [∀ a, CommRing (R a)] {p m : ℕ}
    {Z : Finset (Charts b t)} {G G' : ∀ a, Symbol2 (R a)}
    {ζ : ∀ a, Fin b → R a} {η : ∀ a, Fin t → R a}
    {ζ' : ∀ a, Fin b → R a} {η' : ∀ a, Fin t → R a}
    {d e : ℕ → ℕ → Charts b t → Option ℕ}
    {L M : ℕ → ℕ → List (Option ℕ)} {removed : ℕ → ℕ → ℕ}
    (x : signedData p Z G ζ η d) (y : signedData p Z G' ζ' η' e)
    (l : represents p m Z d L removed) (k : represents p m Z e M removed)
    (N : Option ℕ) (s r : ℕ) :
    agree s r N (L s r) (M s r) ↔
    agree (orderType p s) (orderType p r) N
      (L (orderType p s) (orderType p r)) (M (orderType p s) (orderType p r)) := by
  simp only [agree_eq]
  exact Ducci.Grid.four_orders x y l k N s r

theorem integralRecovery {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, ∀ (A B : Matrix I I (Symbol2 (Integral p))),
      let G := gridDet (S.e 1) (levels A 1)
      let G' := gridDet (S.e 1) (levels B 1)
      G = G' → (∀ x y : S.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
      ∀ (L M : ℕ → ℕ → List (Option ℕ)) (removed : ℕ → ℕ → ℕ),
        isListing b t A L removed → isListing b t B M removed →
        ∀ N : Option ℕ,
          (∀ s r : ℕ,
            agree s r N (L s r) (M s r) ↔
            agree (orderType p s) (orderType p r) N
              (L (orderType p s) (orderType p r)) (M (orderType p s) (orderType p r))) ∧
          ((∀ s r, agree s r N (L s r) (M s r)) ↔
            ∀ s ≤ 1, ∀ r ≤ 1, agree s r N (L s r) (M s r)) ∧
          (p ≠ 2 → ((∀ s r, agree s r N (L s r) (M s r)) ↔ agree 0 0 N (L 0 0) (M 0 0))) := by
  obtain ⟨S,h⟩ := Ducci.Grid.integral_recovery (I := I) hp hb ht
  refine ⟨S,?_⟩
  intro A B G G' eq slope L M removed l k N
  have reg : S.logarithmicTest hp b t G := by
    intro x y hx hy hxy
    exact (Ducci.Grid.Tower.slope_iff S hp _ _).mpr (slope x y hx hy hxy)
  have reduce (s r : ℕ) :
      agree s r N (L s r) (M s r) ↔ agree (orderType p s) (orderType p r) N
        (L (orderType p s) (orderType p r)) (M (orderType p s) (orderType p r)) := by
    simp only [agree_eq]
    exact h A B eq reg L M removed l k N s r
  refine ⟨reduce,⟨fun all s _ r _ => all s r,?_⟩,fun odd => ⟨fun all => all 0 0,?_⟩⟩
  · intro tests s r
    exact (reduce s r).mpr (tests _ (Ducci.Grid.orderType_le p s) _ (Ducci.Grid.orderType_le p r))
  · intro test s r
    apply (reduce s r).mpr
    rw [Ducci.Grid.odd_type odd s,Ducci.Grid.odd_type odd r]
    exact test

theorem listingReturn {I : Type*} [Fintype I] [DecidableEq I] {b t : ℕ}
    {p : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (P : Matrix I I (Polynomial (Integral p)))
    (L : ℕ → ℕ → List (Option ℕ))
    (counts : ∀ s r, KernelProfile p 1 (Fintype.card I * (b*p^s))
      (fun a => returnCount (b*p^s) (t*p^r) (spatialLevels P a)) (L s r)) :
    isListing b t (timeSymbol P) L (fun s r => Fintype.card I*(b*p^s)*(t*p^r-1)) :=
  Ducci.Grid.isListing_return hp P L counts

theorem returnRecovery {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, ∀ (A B : Matrix I I (Polynomial (Integral p))),
      let G := gridDet (S.e 1) (levels (timeSymbol A) 1)
      let G' := gridDet (S.e 1) (levels (timeSymbol B) 1)
      G = G' → (∀ x y : S.R 1, x^b = 1 → y^t = 1 → independentAt p G x y) →
      ∀ (L M : ℕ → ℕ → List (Option ℕ)),
        (∀ s r, KernelProfile p 1 (Fintype.card I * (b*p^s))
          (fun a => returnCount (b*p^s) (t*p^r) (spatialLevels A a)) (L s r)) →
        (∀ s r, KernelProfile p 1 (Fintype.card I * (b*p^s))
          (fun a => returnCount (b*p^s) (t*p^r) (spatialLevels B a)) (M s r)) →
        ∀ N : Option ℕ,
          (∀ s r : ℕ,
            agree s r N (L s r) (M s r) ↔
            agree (orderType p s) (orderType p r) N
              (L (orderType p s) (orderType p r)) (M (orderType p s) (orderType p r))) ∧
          ((∀ s r, agree s r N (L s r) (M s r)) ↔
            ∀ s ≤ 1, ∀ r ≤ 1, agree s r N (L s r) (M s r)) ∧
          (p ≠ 2 → ((∀ s r, agree s r N (L s r) (M s r)) ↔ agree 0 0 N (L 0 0) (M 0 0))) := by
  obtain ⟨S,h⟩ := integralRecovery (I := I) hp hb ht
  refine ⟨S,?_⟩
  intro A B G G' eq slope L M l k
  exact h (timeSymbol A) (timeSymbol B) eq slope L M _
    (Ducci.Grid.isListing_return hp A L l) (Ducci.Grid.isListing_return hp B M k)

theorem localLower {p s r : ℕ} (hp : p.Prime) (hs : 0 < s) (sr : s ≤ r)
    {K I : Type*} [CommRing K] [Finite K] [Nontrivial K] [Fintype I] [DecidableEq I]
    (hz : (p:K) = 0) (field : ∀ x : K, x ≠ 0 → IsUnit x)
    (A : Matrix I I (Polynomial (PowerSeries K)))
    (zero : constantCoeff (A.det.eval 1) = 0) :
    Nat.card K ^ (p^s) ≤ shiftBlockCount (p^s) (p^r) A ∧
    (shiftBlockCount (p^s) (p^r) A = Nat.card K ^ (p^s) →
      constantCoeff (A.det.derivative.eval 1) ≠ 0 ∨
      s = r ∧ coeff 1 (A.det.eval 1) ≠ 0) :=
  Ducci.SlopeTest.local_lower hp hs sr hz field A zero

theorem matrixLayers {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) :
    ∃ e, DeterminantContact p (A 1).det e ∧ 1 ≤ e ∧ e ≤ p ∧
      (e = 1 ↔ transverse p (A 1).det) ∧
      ∀ j h, let q := p^(j+1)
             let count := fun a => shiftBlockCount q (p^(j+1+h)) (A a)
             count 1 = p^(d*q) ∧ count (h+1) = p^(d*((h+1)*q)) ∧
             count (h+2) = p^(d*((h+1)*q+e*p^j)) :=
  Ducci.SlopeTest.matrix_layers r hp hd field A comp zero simple

theorem localDeficit {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (j h : ℕ) (xs : List (Option ℕ))
    (profile : ∀ a, 0 < a → shiftBlockCount (p^(j+1)) (p^(j+1+h)) (A a) =
      p^(d*truncMass a xs)) :
    ∃ e, DeterminantContact p (A 1).det e ∧ 1 ≤ e ∧ e ≤ p ∧
      (∀ a ≤ h, aboveLevel a xs = p^(j+1)) ∧
      xs.count (some (h+1)) + (e-1)*p^j = p^(j+1)-p^j ∧
      (xs.count (some (h+1)) = p^(j+1)-p^j ↔ transverse p (A 1).det) :=
  Ducci.SlopeTest.local_deficit r hp hd field A comp zero simple j h xs profile

theorem exchangeCount {K : Type*} [CommRing K] [Finite K] {p a : ℕ} (hp : p.Prime) (nil : (p:K)^a = 0)
    (s r : ℕ) (z w : K) {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (Symbol2 K)) :
    shiftBlockCount (p^s) (p^r) ((normalize z w).mapMatrix A) =
      shiftBlockCount (p^r) (p^s) ((normalize w z).mapMatrix ((exchange K).mapMatrix A)) :=
  Ducci.SlopeTest.exchange_count hp nil s r z w A

theorem symmetricSlope {K : Type*} [CommRing K] {p : ℕ} (field : ∀ x : K, x ≠ 0 → IsUnit x) (hp : p.Prime)
    {G H : Polynomial (PowerSeries K)}
    (dx : coeff 1 (G.eval 1) = constantCoeff (H.derivative.eval 1))
    (dy : coeff 1 (H.eval 1) = constantCoeff (G.derivative.eval 1)) :
    (simpleY G ∧ transverse p G) ↔ (simpleY H ∧ transverse p H) :=
  Ducci.SlopeTest.symmetric_test field hp dx dy

theorem tableCounts {p s r b t : ℕ} (hp : p.Prime) (hs : 0 < s) (hr : 0 < r) (m : ℕ)
    (Z : Finset (Charts b t)) (depth : Charts b t → Option ℕ) :
    aboveLevel 0 (entries p s r m Z depth) = Z.card*p^min s r ∧
    (entries p s r m Z depth).count (some (max s r-min s r+1)) =
      Z.card*(p^min s r - p^(min s r-1)) :=
  Ducci.SlopeTest.table_counts hp hs hr m Z depth

theorem gridDeficit {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p f s r b t : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I]
    {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))} [NeZero b] [NeZero t]
    (co : DigitCoordinates p f π e) (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (hs : 0 < s) (hr : 0 < r)
    (xs : List (Option ℕ))
    (profile : ∀ a, a = 1 ∨ a = max s r-min s r+1 ∨ a = max s r-min s r+2 →
      globalCount (b*p^s) (t*p^r) (A a) = p^truncMass a xs) :
    let P := gridDet (e 1) (A 1)
    let Z := zeroGrid P z w
    let q := p^min s r
    let v := p^(min s r-1)
    let h := max s r-min s r
    let N := aboveLevel 0 xs
    let J := xs.count (some (h+1))
    Z.card*q ≤ N ∧
    ((∀ u ∈ Z, independentAt p P (z.val u.1) (w.val u.2)) ↔
      N = Z.card*q ∧ J = Z.card*(q-v)) ∧
    (N = Z.card*q →
      J ≤ Z.card*(q-v) ∧ (∀ i ≤ h, aboveLevel i xs = N) ∧
      ∃ c : Charts b t → ℕ, (∀ u ∈ Z,
        pointContact p s r P (z.val u.1) (w.val u.2) (c u) ∧ 1 ≤ c u ∧ c u ≤ p ∧
        (c u = 1 ↔ independentAt p P (z.val u.1) (w.val u.2))) ∧
        J + v * ∑ u ∈ Z, (c u-1) = Z.card*(q-v)) := by
  have check := Ducci.SlopeTest.grid_test hp hf field co A hb ht z w comp hs hr xs profile
  unfold Ducci.SlopeTest.Verdict at check
  rw [show min s r-1+1 = min s r by omega] at check
  exact check

theorem gridEquivalence {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p f s r b t : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))} [NeZero b] [NeZero t]
    (co : DigitCoordinates p f π e) (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (hs : 0 < s) (hr : 0 < r) {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (A a)) xs) :
    let P := gridDet (e 1) (A 1)
    let M := (zeroGrid P z w).card
    let k := min s r
    let h := max s r-k
    let reg := ∀ i j, independentAt p P (z.val i) (w.val j)
    let table :=
      ∃ (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t) (depth : Charts b t → Option ℕ),
        Z 1 = z ∧ W 1 = w ∧
        (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
        (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
        (∀ u ∈ zeroGrid P z w, ∀ a : ℕ,
          signedValueZero p s r (gridDet (e (a+1)) (A (a+1))) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
            ↔ a+1 ≤ (depth u).getD (a+1)) ∧
        xs.Perm (entries p s r (Fintype.card I) (zeroGrid P z w) depth)
    let two := aboveLevel 0 xs = M*p^k ∧ xs.count (some (h+1)) = M*(p^k-p^(k-1))
    (reg ↔ table) ∧ (table ↔ two) :=
  Ducci.SlopeTest.grid_equivalence co hp A hf field hb ht z w comp hs hr profile

theorem precisionTwo {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p f b t : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))} [NeZero b] [NeZero t]
    (co : DigitCoordinates p f π e) (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det) :
    let P := gridDet (e 1) (A 1)
    let M := (zeroGrid P z w).card
    (∀ i j, independentAt p P (z.val i) (w.val j)) ↔
    globalCount (b*p) (t*p) (A 1) = p^(M*p) ∧
    globalCount (b*p) (t*p) (A 2) = p^(M*(p+1)) :=
  Ducci.SlopeTest.precision_two co hp A hf field hb ht z w comp

theorem integralTest {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        let P := gridDet (S.e 1) (levels A 1)
        let M := (zeroGrid P z w).card
        let reg := ∀ i j, independentAt p P (z.val i) (w.val j)
        (reg ↔ globalCount (b*p) (t*p) (levels A 1) = p^(M*p) ∧
          globalCount (b*p) (t*p) (levels A 2) = p^(M*(p+1))) ∧
        ∀ s r, 0 < s → 0 < r →
          ∃ xs : List (Option ℕ),
            KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
              (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
            (∃ u v : (I → Array2 (Integral p) (b*p^s) (t*p^r)) ≃ₗ[Integral p]
                (Fin xs.length → Integral p), ∀ x i,
              v (matrixAct A x) i = ((xs.get i).elim 0 (fun k => (p : Integral p)^k)) * u x i) ∧
            let k := min s r
            let h := max s r-k
            let table :=
              ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t) (depth : Charts b t → Option ℕ),
                Z 1 = z ∧ W 1 = w ∧
                (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
                (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
                (∀ u ∈ zeroGrid P z w, ∀ a : ℕ,
                  signedValueZero p s r (gridDet (S.e (a+1)) (levels A (a+1))) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
                    ↔ a+1 ≤ (depth u).getD (a+1)) ∧
                xs.Perm (entries p s r (Fintype.card I) (zeroGrid P z w) depth)
            let two := aboveLevel 0 xs = M*p^k ∧ xs.count (some (h+1)) = M*(p^k-p^(k-1))
            ((reg ↔ table) ∧ (table ↔ two)) ∧
            let Z := zeroGrid P z w
            let q := p^min s r
            let v := p^(min s r-1)
            let N := aboveLevel 0 xs
            let J := xs.count (some (h+1))
            Z.card*q ≤ N ∧
            ((∀ u ∈ Z, independentAt p P (z.val u.1) (w.val u.2)) ↔
              N = Z.card*q ∧ J = Z.card*(q-v)) ∧
            (N = Z.card*q →
              J ≤ Z.card*(q-v) ∧ (∀ i ≤ h, aboveLevel i xs = N) ∧
              ∃ c : Charts b t → ℕ, (∀ u ∈ Z,
                pointContact p s r P (z.val u.1) (w.val u.2) (c u) ∧ 1 ≤ c u ∧ c u ≤ p ∧
                (c u = 1 ↔ independentAt p P (z.val u.1) (w.val u.2))) ∧
                J + v * ∑ u ∈ Z, (c u-1) = Z.card*(q-v)) := by
  obtain ⟨S,⟨z⟩,⟨w⟩⟩ := Ducci.Grid.Tower.exists_grid hp hb ht
  refine ⟨S,z,w,Ducci.Grid.Tower.complete S z,Ducci.Grid.Tower.complete S w,?_⟩
  intro I _ _ _ A P M reg
  have comp := Ducci.Grid.levels_det A
  refine ⟨precisionTwo S.co hp (levels A) S.hf S.unit hb ht z w comp,?_⟩
  intro s r hs hr
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨xs,len,diag⟩ := Ducci.Grid.matrixAct_smith_tower hp (levels A)
    (fun a i j => congrArg (fun M => M i j) (Ducci.Grid.levels_comp A a)) (b*p^s) (t*p^r)
  have K : KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs := by
    refine ⟨len,fun a => ?_⟩
    rw [one_mul]
    exact Ducci.smith_kernel_card hp.pos (diag a)
  obtain ⟨u,v,h⟩ := Ducci.Grid.matrixAct_limit_smith (projection p) (fun a x => x.2 a)
    (fun _ _ h => Subtype.ext (funext h))
    (fun x hx => ⟨⟨x,hx⟩,fun _ => rfl⟩) hp A K
  refine ⟨xs,K,⟨u,v,?_⟩,gridEquivalence S.co hp (levels A) S.hf S.unit hb ht z w comp hs hr K,
    gridDeficit S.co hp (levels A) S.hf S.unit hb ht z w comp hs hr xs
      (fun a _ => by simpa only [one_mul] using K.2 a)⟩
  intro x i
  have entry (e : Option ℕ) : Ducci.Grid.limitEntry (Integral p) p e =
      e.elim 0 (fun k => (p : Integral p)^k) := by cases e <;> rfl
  rw [h x i,entry]

theorem maxTwist {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (s : ℕ) (U : PowerSeries R) :
    ∃ k e, BestTwist p s U k e :=
  Ducci.bestTwist_exists hp s U

theorem twistIndex {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ∃! ρ : ℕ, p^ρ ≤ e ∧ e < p^(ρ+1) :=
  Ducci.twist_index hp he

theorem testContact {R : Type*} [CommRing R] [IsLocalRing R]
    {p s e k : ℕ} {U : PowerSeries R} (a : BestTwist p s U k e)
    (hp : p.Prime) (hz : (p:R) = 0) (hs : 0 < s)
    (G : Polynomial (PowerSeries R)) (root : G.IsRoot U)
    (origin : constantCoeff U = 1) (simple : IsUnit (constantCoeff (G.derivative.eval 1))) :
    DeterminantContact p G (min p e) :=
  Ducci.BestTwist.determinant_contact a hp hz hs G root origin simple

theorem blockProfile {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d w : ℕ} {h z : ∀ i, PowerSeries (R i)}
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (oh : ∀ a, InitialOrder (p:R a) w (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (coz : ∀ a, PowerSeries.map (π a) (z (a+1)) = z a) :
    ∃ xs, KernelProfile p d w (fun a => blockCount (h a) (z a)) xs :=
  Ducci.block_profile_exists r hp hd field oh coh coz

theorem tangentProfile {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d s : ℕ} {U : ∀ i, PowerSeries (R i)}
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (co : ∀ a, PowerSeries.map (π a) (U (a+1)) = U a)
    (origin : constantCoeff (U 1) = 1) (rational : coeff 1 (U 1)^p = coeff 1 (U 1))
    (hs : 0 < s) :
    ∃ k e ρ T S, ∃ (M : Option ℕ)
        (V : ℕ → ∀ i, PowerSeries (R i)) (H : ∀ i, PowerSeries (R i)),
      BestTwist p s (U 1) k e ∧ 2 ≤ e ∧ p^ρ ≤ e ∧ e < p^(ρ+1) ∧
      (∀ l i, (1+X)^l * (1 + V l i) = U i) ∧
      (∀ i, iterLift p X (ρ+1) = H i * iterLift p X ρ) ∧
      (∀ l f, BestTwist p s (U 1) l f → f = e ∧ k ≡ l [MOD p^ρ] ∧
        (p^ρ < e → k ≡ l [MOD p^(ρ+1)]) ∧
        (p^ρ = e → e < p^s → coeff e (V l 1) ≠ coeff e (V l 1)^p) ∧
        KernelProfile p d (p^ρ) (fun i => blockCount (iterLift p X ρ) (V l i)) T ∧
        (ρ = 0 → T.Perm [scalarDepth (fun i => constantCoeff (U i)-1)]) ∧
        (constantCoeff (U 2) ≠ 1 → T.Perm (List.replicate (p^ρ) (some 1))) ∧
        ((p-1)*p^ρ ≤ e →
          KernelProfile p d e (fun i => blockCount (iterLift p X (ρ+1)) (V l i)) S ∧
          KernelProfile p d e (fun i => blockCount (V l i) (iterLift p X (ρ+1))) S ∧
          (∀ i, ∃ u : (PowerSeries (R i))ˣ,
            H i ∣ V l i - (u:PowerSeries (R i))*X^(M.getD (i*((p-1)*p^ρ)))) ∧
          (constantCoeff (U 2) ≠ 1 → S = balancedEntries e (M.map (·+p^ρ)) ∧
            ((p-1)*p^ρ < e → M = some ((p-1)*p^ρ))) ∧
          (constantCoeff (U 2) = 1 → e = (p-1)*p^ρ →
            S = exchangeTail e (p^ρ) T ∧
            exchangeTail (p*p^ρ) e S = contactStep (p^ρ) e (p*p^ρ) T))) ∧
      ∀ j ≥ s, KernelProfile p d (p^s)
        (fun i => blockCount (iterLift p X s) ((U i)^(p^j)-1))
        (twistEntries p s j e ρ T S) := by
  obtain ⟨k,e,ρ,T,S,M,best,two,le,lt,all,profile⟩ :=
    Ducci.rational_tangent_profile r hp hd field odd co origin rational hs
  refine ⟨k,e,ρ,T,S,M,(fun l i => Ducci.twistSeries (U i) l),
    (fun i => Ducci.criticalFactor (R := R i) hp ρ),best,two,le,lt,
    (fun l i => Ducci.twist_spec (U i) l),
    (fun _ => Ducci.criticalFactor_product hp ρ),?_,profile⟩
  intro l f a
  obtain ⟨he,cong,strict,fixed,seed⟩ := all l f a
  subst f
  refine ⟨rfl,cong,strict,fixed,seed.1,seed.2.1,seed.2.2.1,?_⟩
  intro high
  have order := (Ducci.BestTwist.high_order a r hp hd field co
    (Ducci.high_contact_bounds hp odd ρ high).1 lt).2
  obtain ⟨first,depth,shallow,deep⟩ := seed.2.2.2 high
  refine ⟨first,Ducci.TwistSeed.reverse seed r high order,depth,shallow,?_⟩
  intro c eq
  refine ⟨deep c eq,?_⟩
  rw [deep c eq]
  simp [Ducci.exchangeTail,Ducci.contactStep,Ducci.raiseEntries,List.append_assoc]

theorem tangentMatrix {R : ℕ → Type*} [∀ i, CommRing (R i)]
    {π : ∀ i, R (i+1) →+* R i} {p d : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I]
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (rational : ∃ z : R 1, z = z^p ∧
      coeff 1 ((A 1).det.eval 1) + z*constantCoeff ((A 1).det.derivative.eval 1) = 0) :
    ∃ U : ∀ a, PowerSeries (R a),
      (∀ a, PowerSeries.map (π a) (U (a+1)) = U a) ∧
      (∀ a, (p:R a) ∣ constantCoeff (U a)-1) ∧ (∀ a, (A a).det.IsRoot (U a)) ∧
      ∀ s : ℕ, 0 < s → ∃ k e ρ T S, ∃ (M : Option ℕ)
        (V : ℕ → ∀ i, PowerSeries (R i)) (H : ∀ i, PowerSeries (R i)),
      BestTwist p s (U 1) k e ∧ 2 ≤ e ∧ p^ρ ≤ e ∧ e < p^(ρ+1) ∧
      DeterminantContact p (A 1).det (min p e) ∧
      (∀ l i, (1+X)^l * (1 + V l i) = U i) ∧
      (∀ i, iterLift p X (ρ+1) = H i * iterLift p X ρ) ∧
      (∀ l f, BestTwist p s (U 1) l f → f = e ∧ k ≡ l [MOD p^ρ] ∧
        (p^ρ < e → k ≡ l [MOD p^(ρ+1)]) ∧
        (p^ρ = e → e < p^s → coeff e (V l 1) ≠ coeff e (V l 1)^p) ∧
        KernelProfile p d (p^ρ) (fun i => blockCount (iterLift p X ρ) (V l i)) T ∧
        (ρ = 0 → T.Perm [scalarDepth (fun i => constantCoeff (U i)-1)]) ∧
        (constantCoeff (U 2) ≠ 1 → T.Perm (List.replicate (p^ρ) (some 1))) ∧
        ((p-1)*p^ρ ≤ e →
          KernelProfile p d e (fun i => blockCount (iterLift p X (ρ+1)) (V l i)) S ∧
          KernelProfile p d e (fun i => blockCount (V l i) (iterLift p X (ρ+1))) S ∧
          (∀ i, ∃ u : (PowerSeries (R i))ˣ,
            H i ∣ V l i - (u:PowerSeries (R i))*X^(M.getD (i*((p-1)*p^ρ)))) ∧
          (constantCoeff (U 2) ≠ 1 → S = balancedEntries e (M.map (·+p^ρ)) ∧
            ((p-1)*p^ρ < e → M = some ((p-1)*p^ρ))) ∧
          (constantCoeff (U 2) = 1 → e = (p-1)*p^ρ →
            S = exchangeTail e (p^ρ) T ∧
            exchangeTail (p*p^ρ) e S = contactStep (p^ρ) e (p*p^ρ) T))) ∧
        ∀ j ≥ s, ∀ a, shiftBlockCount (p^s) (p^j) (A (a+1)) =
          p^(d*truncMass (a+1) (twistEntries p s j e ρ T S)) := by
  obtain ⟨U,co,near,root,levels⟩ :=
    Ducci.rational_tangent_matrix r hp hd field odd A comp zero simple rational
  refine ⟨U,co,near,root,?_⟩
  intro s hs
  obtain ⟨k,e,ρ,T,S,M,best,two,le,lt,det,all,profile⟩ := levels s hs
  refine ⟨k,e,ρ,T,S,M,(fun l i => Ducci.twistSeries (U i) l),
    (fun i => Ducci.criticalFactor (R := R i) hp ρ),best,two,le,lt,det,
    (fun l i => Ducci.twist_spec (U i) l),
    (fun _ => Ducci.criticalFactor_product hp ρ),?_,profile⟩
  intro l f a
  obtain ⟨he,cong,strict,fixed,seed⟩ := all l f a
  subst f
  refine ⟨rfl,cong,strict,fixed,seed.1,seed.2.1,seed.2.2.1,?_⟩
  intro high
  have order := (Ducci.BestTwist.high_order a r hp hd field co
    (Ducci.high_contact_bounds hp odd ρ high).1 lt).2
  obtain ⟨first,depth,shallow,deep⟩ := seed.2.2.2 high
  refine ⟨first,Ducci.TwistSeed.reverse seed r high order,depth,shallow,?_⟩
  intro c eq
  refine ⟨deep c eq,?_⟩
  rw [deep c eq]
  simp [Ducci.exchangeTail,Ducci.contactStep,Ducci.raiseEntries,List.append_assoc]

theorem affineDigit {p : ℕ} (S : Tower p) (hp : p.Prime)
    (x y v : S.R 1) (nx : IsUnit x) (inv : y*v = 1)
    (fixed : x = x^p) (res : y = 1+x) :
    ∃ k : ℕ, (k:S.R 1) = x*v ∧ x*v ≠ 0 ∧ x*v ≠ 1 :=
  Ducci.Grid.Tower.affine_digit S hp x y v nx inv fixed res

theorem quadraticContact {R : Type*} [CommRing R] [IsDomain R] (x v : R) (k : ℕ)
    (h0 : (1+x)*v = 1) (h1 : (k:R) = x*v) (nz : x*v ≠ 0) (ne : x*v ≠ 1) :
    coeff 2 (contact (branch x v) k) ≠ 0 ∧
    ∀ i < 2, coeff i (contact (branch x v) k) = 0 :=
  Ducci.Grid.OddContact.quadratic x v k h0 h1 nz ne

theorem ternaryDivisor (R : Type*) [CommRing R] :
    contact (branch (1 : R) (-1)) 2 ∣ iterLift 3 X 1 :=
  Ducci.Grid.OddContact.ternary_divisor

theorem ternaryRoots {p : ℕ} (S : Tower p) (hp : p.Prime)
    {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ t = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1) (three : p = 3) :
    ∀ a, x a = 1 ∧ y a = -1 :=
  Ducci.Grid.Tower.ternary_roots S hp hb ht x y cx cy hx hy fixed res three

theorem ternaryProfile {S : Tower 3} (hp : Nat.Prime 3)
    (h : ∀ a, PowerSeries (S.R a))
    (coh : ∀ a, PowerSeries.map (S.π a) (h (a+1)) = h a)
    (top : coeff 2 (h 1) ≠ 0) (small : ∀ i < 2, coeff i (h 1) = 0)
    (div : ∀ a, h a ∣ iterLift 3 X 1)
    (s j : ℕ) (le : s+1 ≤ j) :
    KernelProfile 3 S.f (3^(s+1))
      (fun i => blockCount (iterLift 3 X (s+1)) (((1+X)^2*(1+h i))^(3^j)-1))
      (shiftEntries (j-(s+1)) (contactIterations 3 1 2 1 [some 1,none,none] s)) :=
  Ducci.Grid.OddContact.ternary_profile hp h coh top small div s j le

theorem affineProfile {p : ℕ} (S : Tower p) (hp : p.Prime)
    (odd : p ≠ 2) (x y v : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cv : ∀ a, S.π a (v (a+1)) = v a)
    (nx : IsUnit (x 1)) (inv : ∀ a, y a * v a = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (three : p = 3 → ∀ a, x a = 1 ∧ y a = -1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s j : ℕ) (le : s ≤ j) :
    KernelProfile p S.f (p^s)
      (fun i => blockCount (iterLift p X s) ((branch (x i) (v i))^(p^j)-1))
      (shiftEntries (j-s) (if p = 3 ∧ 0 < s then
        contactIterations p 1 2 1 [some 1,none,none] (s-1)
        else contactIterations p 1 2 0 [c] s)) :=
  Ducci.Grid.Tower.branch_profile S hp odd x y v cx cv nx inv fixed res three c hd s j le

theorem shiftSwap {R : Type*} [CommRing R] {p a : ℕ} [Finite R] (hp : p.Prime) (nil : (p:R)^a = 0) (s r : ℕ) (x y : R) :
    shiftBlockCount (p^s) (p^r) ((normalize x y).mapMatrix (timeSymbol (ducciP R))) =
      shiftBlockCount (p^r) (p^s) ((normalize (-y) (-x)).mapMatrix (timeSymbol (ducciP R))) :=
  Ducci.Grid.OddContact.shift_swap hp nil s r x y

theorem oddContact {p : ℕ} (S : Tower p) (hp : p.Prime) (odd : p ≠ 2)
    {b t : ℕ} [NeZero b] [NeZero t] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ t = 1)
    (fixed : x 1 = x 1 ^ p) (res : y 1 = 1+x 1)
    (c : Option ℕ) (hd : ∀ a : ℕ, y (a+1) = 1+x (a+1) ↔ a+1 ≤ c.getD (a+1))
    (s r a : ℕ) :
    shiftBlockCount (p^s) (p^r) ((normalize (x (a+1)) (y (a+1))).mapMatrix
      (timeSymbol (ducciP (S.R (a+1))))) =
    p^(S.f * truncMass (a+1)
      (shiftEntries (max s r-min s r) (if p = 3 ∧ 0 < min s r then
        contactIterations p 1 2 1 [some 1,none,none] (min s r-1)
        else contactIterations p 1 2 0 [c] (min s r)))) :=
  Ducci.Grid.Tower.odd_contact S hp odd hb ht x y cx cy hx hy fixed res c hd s r a
end DucciClaims
