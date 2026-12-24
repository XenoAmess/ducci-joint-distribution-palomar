module

public import GridTheorem
public import BinaryReturn

@[expose] public section

namespace DucciClaims
open Ducci Ducci.Grid Function

/-- Theorem 1.1, integral Smith form. -/
theorem integralLinearSmith {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        S.logarithmicTest hp b t (detAt S.co hp (levels A) 1) →
        ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t),
          Z 1 = z ∧ W 1 = w ∧
          (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
          (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
          ∀ s r, ∃ depth : Charts b t → Option ℕ,
            let G := detAt S.co hp (levels A)
            let zeros := zeroGrid (G 1) z w
            let xs := entries p s r (Fintype.card I) zeros depth
            (∀ u ∈ zeros, ∀ a : ℕ,
              signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
                ↔ a+1 ≤ (depth u).getD (a+1)) ∧
            KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
              (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
            ∃ u v : (I → Array2 (Integral p) (b*p^s) (t*p^r)) ≃ₗ[Integral p]
                (Fin xs.length → Integral p),
              ∀ x i, v (matrixAct A x) i = limitEntry (Integral p) p (xs.get i) * u x i :=
  Ducci.Grid.integral_smith hp hb ht

/-- Theorem 1.1, compatible linear coordinates. -/
theorem linearMatrixTower {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (A : ∀ a, Matrix I I (ZMod (p^a)))
    (comp : ∀ a i j, primeDrop p a (A (a+1) i j) = A a i j) :
    ∃ es : List (Option ℕ), es.length = Fintype.card I ∧
      LinearDiagonal.Presentation p es (fun a => (A a).mulVec) :=
  Ducci.matrix_linear_smith_tower hp A comp

/-- Theorem 1.1, prescribed list. -/
theorem linearGridProfile {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (compatible : ∀ a i j, mapSymbol (primeDrop p a) (A (a+1) i j) = A a i j)
    [DecidableEq I] {n d : ℕ} [NeZero n] [NeZero d]
    {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * n * d)
      (fun a => globalCount n d (A a)) xs) :
    GridLinearSmith p n d A xs :=
  Ducci.Grid.matrixAct_linear_smith_profile hp A compatible profile

/-- Theorem 1.1, splitting extension. -/
theorem splitRoots {p : ℕ} (hp : p.Prime) {b t : ℕ} [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, Nonempty (Roots (S.R 1) b) ∧ Nonempty (Roots (S.R 1) t) :=
  Ducci.Grid.Tower.exists_grid hp hb ht

/-- Theorem 1.1, exhaustion of residue roots. -/
theorem fullRootList {p : ℕ} (T : Tower p) {b : ℕ} [NeZero b] (z : Roots (T.R 1) b) (x : T.R 1) :
    x^b = 1 ↔ ∃ i, z.val i = x :=
  Ducci.Grid.Tower.complete T z x

/-- Theorem 1.1, one-step lifting. -/
theorem liftOneRoot {b : ℕ} {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f : ℕ}
    {π : ∀ a, R (a+1) →+* R a} (dr : ∀ a, DigitDrop p a f (π a)) (hp : p.Prime)
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    {a : ℕ} (hb : Nat.Coprime b p) (x : R (a+1)) (hx : x^b = 1) :
    ∃ y : R (a+2), π (a+1) y = x ∧ y^b = 1 :=
  Ducci.Grid.lift_root dr hp hf field hb x hx

/-- Theorem 1.1, root lifting. -/
theorem liftRootSystems {b : ℕ} {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f : ℕ}
    {π : ∀ a, R (a+1) →+* R a} (dr : ∀ a, DigitDrop p a f (π a)) (hp : p.Prime)
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (z : Roots (R 1) b) :
    ∃ w : ∀ a, Roots (R a) b, w 1 = z ∧ ∀ a i, π a ((w (a+1)).val i) = (w a).val i :=
  Ducci.Grid.lift_roots dr hp hf field hb z

/-- Theorem 1.1, one-step uniqueness. -/
theorem uniqueRootStep {p b : ℕ} (S : Tower p) (hp : p.Prime) {a : ℕ} [NeZero b] (hb : Nat.Coprime b p)
    {x y : S.R (a+2)} (hx : x^b = 1) (hy : y^b = 1)
    (e : S.π (a+1) x = S.π (a+1) y) : x = y :=
  Ducci.Grid.Tower.root_unique_step S hp hb hx hy e

/-- Theorem 1.1, uniqueness of compatible lifts. -/
theorem uniqueRootLift {p b : ℕ} (S : Tower p) (hp : p.Prime) [NeZero b] (hb : Nat.Coprime b p) (x y : ∀ a, S.R a)
    (cx : ∀ a, S.π a (x (a+1)) = x a) (cy : ∀ a, S.π a (y (a+1)) = y a)
    (hx : ∀ a, x a ^ b = 1) (hy : ∀ a, y a ^ b = 1)
    (e : x 1 = y 1) : x = y :=
  Ducci.Grid.Tower.root_unique S hp hb x y cx cy hx hy e

/-- Theorem 1.1, lifted Frobenius action. -/
theorem liftConjugate {p b : ℕ} (S : Tower p) (hp : p.Prime) [NeZero b] (hb : Nat.Coprime b p)
    (Z : ∀ a, Roots (S.R a) b)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    {i j : Fin b} (e : (Z 1).val i ^ p = (Z 1).val j) (a : ℕ) :
    (Z a).val i ^ p = (Z a).val j :=
  Ducci.Grid.Tower.conjugate S hp hb Z cz e a

/-- Theorem 1.1, signed evaluations. -/
theorem signedFrobenius {p b t : ℕ} (S : Tower p) (hp : p.Prime) [NeZero b] [NeZero t] (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    {a : ℕ} (s r : ℕ) (P : Symbol2 (ZMod (p^(a+1)))) (x y : S.R (a+1))
    (hx : x^b = 1) (hy : y^t = 1) :
    let G := mapSymbol (scalarIn (S.co.drop hp.pos (a+1)).nil) P
    signedValueZero p s r G x y ↔ signedValueZero p s r G (x^p) (y^p) :=
  Ducci.Grid.Tower.signed_frobenius S hp hb ht s r P x y hx hy

/-- Theorem 1.1, Frobenius orbits. -/
theorem orbitDepth {p b t : ℕ} (S : Tower p) (hp : p.Prime) [NeZero b] [NeZero t] (hb : Nat.Coprime b p)
    (ht : Nat.Coprime t p) (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a)))) (s r : ℕ)
    (depth : Charts b t → Option ℕ)
    (test : ∀ u ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1), ∀ a : ℕ,
      signedValueZero p s r (detAt S.co hp A (a+1))
        ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (depth u).getD (a+1))
    {u v : Charts b t} (hu : u ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1))
    (x : (Z 1).val u.1 ^ p = (Z 1).val v.1)
    (y : (W 1).val u.2 ^ p = (W 1).val v.2) :
    v ∈ zeroGrid (detAt S.co hp A 1) (Z 1) (W 1) ∧ depth u = depth v :=
  Ducci.Grid.Tower.depth_conjugate S hp hb ht Z W cz cw A s r depth test hu x y

/-- Theorem 1.1, prime-field fixed points. -/
theorem residueFrobenius {p : ℕ} (T : Tower p) (hp : p.Prime) (x : T.R 1) :
    x = x^p ↔ ∃ a : ZMod p, T.residueScalar hp a = x :=
  Ducci.Grid.Tower.frobenius_fixed T hp x

/-- Theorem 1.1, logarithmic derivatives. -/
theorem towerSlope {p : ℕ} (T : Tower p) (hp : p.Prime) (u v : T.R 1) :
    T.independent hp u v ↔ v ≠ 0 ∧ ∀ c : T.R 1, c = c^p → u + c*v ≠ 0 :=
  Ducci.Grid.Tower.slope_iff T hp u v

/-- Corollary 1.2, integral return. -/
theorem integralReturn {p n d : ℕ} (hp : p.Prime) [NeZero n] [NeZero d]
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I (Polynomial (Integral p)))
    {xs : List (Option ℕ)}
    (grid : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (levels (timeSymbol P) a)) xs) :
    ∃ ys, KernelProfile p 1 (Fintype.card I*n)
        (fun a => returnCount n d (spatialLevels P a)) ys ∧
      xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++ ys) :=
  Ducci.Grid.integral_return hp P grid

/-- Corollary 1.2, kernel recurrence. -/
theorem timeRecurrence {R : Type*} [CommRing R] {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I (Polynomial R)) (x : I → Array2 R n d) :
    matrixAct (timeSymbol P) x = 0 ↔
      ∀ t, (fun j => x j (t+1)) = spatialAct P (fun j => x j t) :=
  Ducci.Grid.timeSymbol_kernel P x

/-- Corollary 1.2, elimination of time. -/
theorem gridReturnCount {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    (n d : ℕ) [NeZero d] (P : Matrix I I (Polynomial R)) :
    globalCount n d (timeSymbol P) = returnCount n d P :=
  Ducci.Grid.return_count n d P

/-- Corollary 1.2, removal of units. -/
theorem returnDeletesUnits {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    [NeZero d] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {xs ys : List (Option ℕ)}
    (x : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (timeSymbol (P a))) xs)
    (y : KernelProfile p 1 (Fintype.card I*n)
      (fun a => returnCount n d (P a)) ys) :
    xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++ ys) :=
  Ducci.Grid.return_deletes_units hp P x y

/-- Corollary 1.2, return profile. -/
theorem returnProfile {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    [NeZero n] [NeZero d] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {xs : List (Option ℕ)}
    (x : KernelProfile p 1 (Fintype.card I*n*d)
      (fun a => globalCount n d (timeSymbol (P a))) xs) :
    KernelProfile p 1 (Fintype.card I*n) (fun a => returnCount n d (P a))
      (returnEntries (Fintype.card I*n) xs) ∧
    xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++
      returnEntries (Fintype.card I*n) xs) :=
  Ducci.Grid.return_profile hp P x

/-- Corollary 1.2, both diagonal models. -/
theorem timeSymbolSmith {n d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    [NeZero n] [NeZero d] (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a)))) {xs ys : List (Option ℕ)}
    (grid : ∀ a, SmithCoordinates p (a+1) xs
      (matrixAct (n := n) (d := d) (timeSymbol (P (a+1)))))
    (ret : ∀ a, SmithCoordinates p (a+1) ys (returnAct (n := n) d (P (a+1)))) :
    xs.Perm (List.replicate (Fintype.card I*n*(d-1)) (some 0) ++ ys) :=
  Ducci.Grid.timeSymbol_smith hp P grid ret

/-- Corollary 1.2, signed return list. -/
theorem globalReturn {I : Type*} [Fintype I] [DecidableEq I] {p b t f : ℕ}
    [NeZero b] [NeZero t] [Nonempty I] {A : ℕ → Type*} [∀ a, CommRing (A a)]
    {π : ∀ a, A (a+1) →+* A a} {e : ∀ a, A a ≃+ (Fin f → ZMod (p^a))}
    (co : DigitCoordinates p f π e) (hp : p.Prime)
    (P : ∀ a, Matrix I I (Polynomial (ZMod (p^a))))
    (hf : 0 < f) (field : ∀ x : A 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (A 1) b) (w : Roots (A 1) t)
    (comp : ∀ a, (Polynomial.mapRingHom (primeDrop p a)).mapMatrix (P (a+1)) = P a)
    (reg : ∀ i j, independentAt p (detAt co hp (fun a => timeSymbol (P a)) 1)
      (z.val i) (w.val j)) :
    ∃ (Z : ∀ a, Roots (A a) b) (W : ∀ a, Roots (A a) t),
      Z 1 = z ∧ W 1 = w ∧
      (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
      (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
      ∀ s r, ∃ depth : Charts b t → Option ℕ,
        let G := detAt co hp (fun a => timeSymbol (P a))
        let zeros := zeroGrid (G 1) z w
        let xs := entries p s r (Fintype.card I) zeros depth
        let width := Fintype.card I * (b*p^s)
        (∀ u ∈ zeros, ∀ a : ℕ,
          signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔
            a+1 ≤ (depth u).getD (a+1)) ∧
        KernelProfile p 1 width (fun a => returnCount (b*p^s) (t*p^r) (P a))
          (returnEntries width xs) ∧
        xs.Perm (List.replicate (width*(t*p^r-1)) (some 0) ++ returnEntries width xs) :=
  Ducci.Grid.global_return_profile co hp P hf field hb ht z w comp reg

/-- Corollary 1.2, scalar time symbol. -/
theorem scalarValue {R : Type*} [CommRing R] (P : Polynomial R) (ζ η : R) :
    value (scalarTime P) ζ η = 0 ↔ η = P.eval ζ :=
  Ducci.Grid.scalarTime_zero P ζ η

/-- Corollary 1.2, logarithmic slope. -/
theorem scalarTimeSlope {K : Type*} [Field K] (P : Polynomial K) (p : ℕ)
    (ζ η : K) (hη : η ≠ 0) :
    independentAt p (scalarTime P) ζ η ↔
      (η = P.eval ζ →
        ζ * P.derivative.eval ζ / P.eval ζ ≠ (ζ * P.derivative.eval ζ / P.eval ζ)^p) :=
  Ducci.Grid.scalarTime_slope P p ζ η hη

/-- Corollary 1.2, exclusion of prime-field slopes. -/
theorem scalarTimeTest {p : ℕ} {K : Type*} [Field K] {b t : ℕ} [NeZero b] [NeZero t]
    (hp : p.Prime) (φ : ZMod p →+* K) (z : Roots K b) (w : Roots K t)
    (P : Polynomial K) :
    (∀ i j, independentAt p (scalarTime P) (z.val i) (w.val j)) ↔
      ∀ ζ : K, ζ^b = 1 → (P.eval ζ)^t = 1 →
        ζ * P.derivative.eval ζ / P.eval ζ ∉ Set.range φ :=
  Ducci.Grid.scalarTime_test hp φ z w P

/-- Corollary 1.2, Ducci specialization. -/
theorem ducciReturnCount (m n d : ℕ) [NeZero d] :
    globalCount n d (timeSymbol (ducciP (ZMod m))) = fixedCount m n d :=
  Ducci.Grid.ducci_fixed_count m n d

/-- Theorem 5.1, cubic exception. -/
theorem binaryDepth {R : ℕ → Type*} [∀ a, CommRing (R a)] {b t f : ℕ}
    {π : ∀ a, R (a+1) →+* R a} (dr : ∀ a, DigitDrop 2 a f (π a)) (hf : 0 < f)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t)
    (cz : ∀ a i, π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a i, π a ((W (a+1)).val i) = (W a).val i)
    (hb : Odd b) (ht : Odd t) (u : Charts b t) [NeZero b] [NeZero t]
    (he : (W 1).val u.2 = 1 + (Z 1).val u.1)
    {s r : ℕ} {z : Option ℕ}
    (test : ∀ a : ℕ, signedValueZero 2 s r (BinaryReturn.symbol (R (a+1)))
      ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ z.getD (a+1)) :
    (z = none ↔ 0 < r ∧ (Z 1).val u.1 ^ 2 + (Z 1).val u.1 + 1 = 0) ∧
      (z = none ∨ z = some 1) :=
  Ducci.BinaryReturn.depth_iff dr hf field Z W cz cw hb ht u he test

/-- Theorem 5.1, size of the zero grid. -/
theorem binaryGridSize {K : Type*} [Field K] {b t : ℕ}
    (z : Roots K b) (w : Roots K t) [NeZero b] [NeZero t] (h2 : (2:K) = 0) : (zeroGrid (BinaryReturn.symbol K) z w).card = BinaryReturn.M b t :=
  Ducci.BinaryReturn.grid_card z w h2

/-- Theorem 5.1, number of infinite entries. -/
theorem binaryInfiniteCount {K : Type*} [Field K] {b t : ℕ}
    (z : Roots K b) (w : Roots K t) [NeZero b] [NeZero t] (h2 : (2:K) = 0) (r : ℕ) (depth : Charts b t → Option ℕ)
    (h : ∀ u ∈ zeroGrid (BinaryReturn.symbol K) z w,
      depth u = none ↔ 0 < r ∧ z.val u.1 ^ 2 + z.val u.1 + 1 = 0) :
    ((zeroGrid (BinaryReturn.symbol K) z w).filter fun u => depth u = none).card = BinaryReturn.E b t r :=
  Ducci.BinaryReturn.exceptional_card z w h2 r depth h

/-- Theorem 5.1, all finite precisions. -/
theorem binaryReturn {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    let s := n.factorization 2
    let r := d.factorization 2
    let b := n / 2^s
    let t := d / 2^r
    (BinaryReturn.entries b t s r).length = n ∧
    LinearDiagonal.Presentation 2 (BinaryReturn.entries b t s r)
      (fun a (x : Word (2^a) n) => step^[d] x - x) ∧
    ∀ a, fixedCount (2^a) n d = 2 ^ BinaryReturn.exponent a b t s r :=
  Ducci.BinaryReturn.binary_return hn hd

/-- Theorem 5.1, integral return map. -/
theorem integralBinaryReturn {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    let s := n.factorization 2
    let r := d.factorization 2
    let b := n / 2^s
    let t := d / 2^r
    let xs := BinaryReturn.entries b t s r
    xs.length = n ∧
    (∃ u v : (ZMod n → Integral 2) ≃ₗ[Integral 2] (Fin xs.length → Integral 2),
      ∀ x i, v ((fun (x : ZMod n → Integral 2) i => x i + x (i+1))^[d] x - x) i = limitEntry (Integral 2) 2 (xs.get i) * u x i) ∧
    ∀ a, fixedCount (2^a) n d = 2 ^ BinaryReturn.exponent a b t s r :=
  Ducci.BinaryReturn.integral_binary_return hn hd

end DucciClaims
