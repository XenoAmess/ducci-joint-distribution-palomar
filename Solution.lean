module

public import Ducci
public import Totals
public import Support
public import Splitting
public import Uniform
public import Slope
public import Critical
public import SmallTable
public import GridTower
public import LiftRealization
public import Diagonal

@[expose] public section

namespace DucciClaims
open Ducci Function PowerSeries

/-- At least one signed determinant vanishes. Spatial signs use X = 0 and X = -2. -/
def signedTest {S : Type*} [CommRing S] (p s r : ℕ) (G : Polynomial (PowerSeries S)) : Prop :=
  if p = 2 then
    match s,r with
    | 0,0 => X ∣ G.eval 1
    | 0,_+1 => X ∣ G.eval 1 ∨ X ∣ G.eval (-1)
    | _+1,0 => X ∣ G.eval 1 ∨ X+2 ∣ G.eval 1
    | _+1,_+1 => (X ∣ G.eval 1 ∨ X ∣ G.eval (-1)) ∨
      (X+2 ∣ G.eval 1 ∨ X+2 ∣ G.eval (-1))
  else X ∣ G.eval 1

open Ducci.Grid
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


/-! Proposition 7.1 -/
theorem primeKernel (p a n h : ℕ) [NeZero n] (hp : p.Prime) :
    kernelCount (p^a) n h = p^tailExponent p a n h :=
  Ducci.kernel_prime_closed hp a n h
theorem evenStabilization {p a n b s : ℕ} [NeZero n] (hn : Even n)
    (hp : p.Prime) (len : n = b*p^s) (hb : ¬p ∣ b) (ha : 0 < a) (h : ℕ) :
    let H := if s = 0 then 1 else (1+a*(p-1))*p^(s-1)
    (kernelCount (p^a) n h < kernelCount (p^a) n (h+1) ↔ h < H) ∧
    (H ≤ h → kernelCount (p^a) n h = p^(a*p^s)) :=
  ⟨Ducci.kernel_even_growth hn hp len hb ha, Ducci.kernel_even_saturated hn hp len hb a⟩
theorem oddStabilization {p n : ℕ} [NeZero n] (hn : Odd n) (hp : p.Prime) (a h : ℕ) :
    let H := if p = 2 then a else 0
    (kernelCount (p^a) n h < kernelCount (p^a) n (h+1) ↔ h < H) ∧
    (H ≤ h → kernelCount (p^a) n h = p^H) :=
  ⟨Ducci.kernel_odd_growth hn hp a h, Ducci.kernel_odd_saturated hn hp a⟩

/-! Propositions 7.1 and 8.1 -/
theorem primeProducts (m n h d : ℕ) [NeZero m] [NeZero n] :
    kernelCount m n h = (∏ p ∈ m.primeFactors, p^tailExponent p (m.factorization p) n h) ∧
    fixedCount m n d = ∏ p ∈ m.primeFactors, fixedCount (p^m.factorization p) n d :=
  ⟨Ducci.kernel_full m n h, Ducci.fixed_prime_factors m n d⟩

/-! Proposition 8.1 -/
theorem jointProduct (m n h d : ℕ) [NeZero m] [NeZero n] :
    jointCount m n h d =
      (kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1))) * exactCount m n d :=
  Ducci.count_diff_all m n h d
theorem divisorRecursion (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    fixedCount m n d = (∑ i ∈ d.divisors, exactCount m n i) ∧
    exactCount m n d = fixedCount m n d - ∑ i ∈ d.divisors.erase d, exactCount m n i :=
  ⟨Ducci.fixed_divisor_sum m n d hd, Ducci.exact_from_fixed m n d hd⟩
theorem cycleCount (m n d : ℕ) [NeZero m] [NeZero n] (_hd : 0 < d) :
    exactCount m n d = d * Nat.card (Set.range
      (fun x : {x : Word m n // ExactPeriod x d} => periodicOrbit step x.val)) :=
  Ducci.exact_cycle_count m n d

/-! Theorem 8.2 -/
theorem dyadicFactors (a s h d : ℕ) (hd : 0 < d) :
    kernelCount (2^a) (3*2^s) h = tailCount a s h ∧
    fixedCount (2^a) (3*2^s) d = (if 3 ∣ d then 2^cubeExponent a s (d.factorization 2) else 1) ∧
    exactCount (2^a) (3*2^s) d = columnCount a s d :=
  ⟨Ducci.tailCount_eq a s h, Ducci.F_full a s hd, Ducci.columnCount_eq a s d⟩
theorem dyadicCell (a s h d : ℕ) :
    jointCount (2^a) (3*2^s) h d =
      (tailCount a s h - (if h = 0 then 0 else tailCount a s (h-1))) * columnCount a s d :=
  Ducci.joint_closed a s h d
theorem dyadicSupport (a s h d : ℕ) (ha : 0 < a) :
    0 < jointCount (2^a) (3*2^s) h d ↔ h ≤ lastHeight a s ∧
      (d = 1 ∨ ∃ r ≤ lastLayer a s, d = 3*2^r) :=
  Ducci.joint_support ha s h d
theorem dyadicTotal (a s : ℕ) (ha : 0 < a) :
    (∑ h ∈ Finset.range (lastHeight a s+1),
      (jointCount (2^a) (3*2^s) h 1 +
        ∑ r ∈ Finset.range (lastLayer a s+1), jointCount (2^a) (3*2^s) h (3*2^r))) =
      Nat.card (Word (2^a) (3*2^s)) :=
  Ducci.joint_total a s ha

/-! Proposition 8.1, inversion and totals -/
theorem moebiusInversion :
    ∃! μ : ℕ → ℤ, μ 0 = 0 ∧
      (∀ d : ℕ, 0 < d → ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0) ∧
      (∀ (m n d : ℕ) [NeZero m] [NeZero n], 0 < d →
        (exactCount m n d : ℤ) = ∑ e ∈ d.divisors, μ (d/e) * (fixedCount m n e : ℤ)) :=
  ⟨Ducci.divisorMoebius,
    ⟨Ducci.divisorMoebius_zero, Ducci.divisorMoebius_sum, Ducci.exact_from_moebius⟩,
    fun μ h => Ducci.divisorMoebius_unique μ h.1 h.2.1⟩
theorem factorTotals (m n : ℕ) [NeZero m] [NeZero n] :
    (∑ h ∈ Finset.range (fullHeight m n + 1),
      (kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1)))) = tailMass m n ∧
    (∑ d ∈ Finset.Icc 1 (m^n), exactCount m n d) = m^n / tailMass m n ∧
    tailMass m n * Nat.card (periodicPts (@step m n)) = m^n :=
  ⟨Ducci.entry_total_all m n, Ducci.exact_total_all m n, Ducci.tailMass_mul_periodic m n⟩
theorem jointTotal (m n : ℕ) [NeZero m] [NeZero n] :
    (∑ h ∈ Finset.range (fullHeight m n + 1), ∑ d ∈ Finset.Icc 1 (m^n),
      jointCount m n h d) = m^n :=
  Ducci.joint_total_all m n

/-! Corollary 8.3, numerical criteria -/
theorem heightCriterion (m n h : ℕ) [NeZero m] [NeZero n] :
    (kernelCount m n h < kernelCount m n (h+1) ↔ h < fullHeight m n) ∧
    (fullHeight m n ≤ h → kernelCount m n h = tailMass m n) ∧
    (0 < kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1)) ↔ h ≤ fullHeight m n) :=
  ⟨Ducci.kernel_growth h, Ducci.kernel_saturated_all m n h, Ducci.height_support h⟩
theorem periodCriterion (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (∃ x : Word m n, ExactPeriod x d) ↔
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d :=
  Ducci.period_prime_test hd
theorem cellCriterion (m n h d : ℕ) [NeZero m] [NeZero n] :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧ 0 < d ∧
      ∀ q : ℕ, q.Prime → q ∣ d → fixedCount m n (d/q) < fixedCount m n d :=
  Ducci.joint_prime_support m n h d

/-! Proposition 8.1, starts and primes -/
theorem uniquePair (m n : ℕ) [NeZero m] [NeZero n] (x : Word m n) :
    (∃! pair : ℕ × ℕ, HasPair x pair.1 pair.2) ∧
    (∀ h d, HasPair x h d → h ≤ fullHeight m n ∧ d ∈ Finset.Icc 1 (m^n)) :=
  ⟨Ducci.hasPair_existsUnique m n x, fun _ _ hx => Ducci.hasPair_bounds hx⟩
theorem jointFromPrimeReturns (μ : ℕ → ℤ) (hz : μ 0 = 0)
    (hs : ∀ d : ℕ, 0 < d → ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0)
    (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (jointCount m n h d : ℤ) =
      (↑((∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n h) -
        (if h = 0 then 0 else
          ∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n (h-1))) : ℤ) *
      ∑ e ∈ d.divisors, μ (d/e) *
        (↑(∏ p ∈ m.primeFactors, fixedCount (p ^ m.factorization p) n e) : ℤ) := by
  rw [Ducci.divisorMoebius_unique μ hz hs]
  exact Ducci.joint_from_prime_power_returns m n h d hd

/-! Proposition 8.1, independence and example -/
theorem uniformIndependence (m n h d : ℕ) [NeZero m] [NeZero n] :
    (∑ e ∈ Finset.Icc 1 (m^n), uniformJoint m n h e) =
      (↑(kernelCount m n h - (if h = 0 then 0 else kernelCount m n (h-1))) : ℚ) / ↑(tailMass m n) ∧
    (∑ i ∈ Finset.range (fullHeight m n + 1), uniformJoint m n i d) =
      (exactCount m n d : ℚ) * ↑(tailMass m n) / ↑(m^n) ∧
    uniformJoint m n h d = (∑ e ∈ Finset.Icc 1 (m^n), uniformJoint m n h e) *
      (∑ i ∈ Finset.range (fullHeight m n + 1), uniformJoint m n i d) :=
  ⟨Ducci.uniform_entry m n h, Ducci.uniform_period m n d, Ducci.uniform_independent m n h d⟩
theorem coprimePeriods {u v n d e : ℕ} (hc : Nat.Coprime u v) {x : Word (u*v) n}
    (hd : ExactPeriod (wordCRT hc n x).1 d) (he : ExactPeriod (wordCRT hc n x).2 e) :
    ExactPeriod x (Nat.lcm d e) :=
  Ducci.exactPeriod_crt hc hd he
theorem mixedExample :
    exactCount 12 3 6 = 426 ∧ exactCount 3 3 6 = 24 ∧ exactCount 4 3 6 = 12 ∧
    exactCount 3 3 6 * exactCount 4 3 6 = 288 ∧ jointCount 12 3 1 6 = 426 ∧
    ∃ x : Word 12 3, ExactPeriod x 6 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).1 2 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).2 3 := by
  obtain ⟨a,b,c,d⟩ := Ducci.mod_twelve_exact_six
  exact ⟨a,b,c,d,Ducci.mod_twelve_joint_six.2,Ducci.mod_twelve_mixed_pair⟩

/-! Corollary 8.3, from orbit factors to least common multiples -/
theorem orbitGrowth (o : SupportOrbit) (r : ℕ) :
    o.mass r < o.mass (r+1) ↔ r < o.cutoff :=
  Ducci.SupportOrbit.growth o r
theorem orbitCriterion {ι : Type*} (s : Finset ι) (O : ι → SupportOrbit)
    (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d)
    (counts : ∀ t : ℕ, t ∣ d → fixedCount m n t = ∏ i ∈ s, (O i).weight t) :
    0 < jointCount m n h d ↔ h ≤ fullHeight m n ∧
      ∃ f : ι → ℕ, (∀ i ∈ s, f i = 1 ∨ ∃ j ≤ (O i).cutoff, f i = (O i).base * (O i).p^j) ∧
        s.lcm f = d :=
  Ducci.joint_orbit_support (s := s) (O := O) h hd counts

/-! Theorem 1.1, local blocks -/
theorem unitBlock {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (n d : ℕ) (A : Matrix I I (Polynomial (PowerSeries R)))
    (unit : IsUnit (constantCoeff (A.det.eval 1))) : shiftBlockCount n d A = 1 :=
  Ducci.shift_block_unit n d A unit
theorem signedLocalKernel {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
    (hp : p.Prime) (hd : 0 < d) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a)))
    (co : ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j))
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) {I : Type*} [Fintype I] [DecidableEq I]
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (outside : ∀ z : R 1, z = z^p →
      coeff 1 ((A 1).det.eval 1) + z * constantCoeff ((A 1).det.derivative.eval 1) ≠ 0) :
    ∀ s r, ∃ z : Option ℕ,
      (∀ a : ℕ, signedTest p s r (A (a+1)).det ↔ a+1 ≤ z.getD (a+1)) ∧
      (∀ a, shiftBlockCount (p^s) (p^r) (A (a+1)) =
        p^(d*((∑ i ∈ Finset.range (min s r), (p-1)*p^i*min (a+1) (s+r+1-2*(i+1))) +
          min (a+1) ((z.map fun n => n+(s+r)).getD (a+1))))) := by
  intro s r
  obtain ⟨z, signs, counts⟩ := Ducci.signed_matrix_profile (π := π) (e := e)
    co hp hd field A comp zero simple outside s r
  have pad (a k : ℕ) (xs : List (Option ℕ)) :
      truncMass a (List.replicate k (some 0) ++ xs) = truncMass a xs := by
    simp [truncMass, List.sum_replicate]
  refine ⟨z, ?_, fun a => ?_⟩
  · intro a
    cases s <;> cases r <;> exact signs a
  rw [counts, Ducci.localEntries, pad, Ducci.tower_mass_closed]

/-! Corollary 1.2, time coordinate and recovery -/
theorem timeBijection {V : Type*} (d : ℕ) [NeZero d] (P : V → V) :
    ∃ e : {u : ZMod d → V // ∀ i, u (i+1) = P (u i)} ≃ {v : V // IsPeriodicPt P d v},
      ∀ u, (e u).val = u.val 0 :=
  ⟨Ducci.cyclicEquiv d P, fun _ => rfl⟩
theorem recoverExponents (xs ys : List (Option ℕ))
    (h : ∀ a, truncMass a xs = truncMass a ys) :
    (xs.filter (· != some 0)).Perm (ys.filter (· != some 0)) ∧
    (xs.length = ys.length → xs.Perm ys) :=
  ⟨Ducci.truncMass_perm h, fun len => Ducci.recover_with_rank len h⟩

/-! Theorem 1.1, the global two-shift action over a split residue grid -/
theorem gridProfile {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f b t : ℕ}
    (hp : p.Prime) (hf : 0 < f) (π : ∀ a, R (a+1) →+* R a)
    (e : ∀ a, R a ≃+ (Fin f → ZMod (p^a)))
    (co : ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j))
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (reg : ∀ i j, independentAt p (gridDet (e 1) (A 1)) (z.val i) (w.val j)) :
    ∃ (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t),
      Z 1 = z ∧ W 1 = w ∧
      (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
      (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
      ∀ s r, ∃ depth : Charts b t → Option ℕ,
        (∀ u ∈ zeroGrid (gridDet (e 1) (A 1)) z w, ∀ a : ℕ,
          signedValueZero p s r (gridDet (e (a+1)) (A (a+1)))
            ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (depth u).getD (a+1)) ∧
        let xs := entries p s r (Fintype.card I) (zeroGrid (gridDet (e 1) (A 1)) z w) depth
        xs.length = Fintype.card I * (b*p^s) * (t*p^r) ∧
        (∀ a, globalCount (b*p^s) (t*p^r) (A a) = p^truncMass a xs) ∧
        (∀ ys, (∀ a, SmithCoordinates p (a+1) ys
          (matrixAct (n := b*p^s) (d := t*p^r) (A (a+1)))) → xs.Perm ys) := by
  have coords : Ducci.DigitCoordinates p f π e := co
  obtain ⟨Z,W,hZ,hW,cZ,cW,h⟩ :=
    Ducci.Grid.global_kernel_profile coords hp A hf field hb ht z w comp reg
  refine ⟨Z,W,hZ,hW,cZ,cW,?_⟩
  intro s r
  obtain ⟨depth,signs,profile⟩ := h s r
  have _ : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨depth,signs,profile.1,?_,?_⟩
  · intro a
    have ecount := profile.2 a
    rw [one_mul] at ecount
    exact ecount
  · intro ys diag
    exact Ducci.Grid.identifies_smith hp A profile diag

/-! Theorem 3.2, finite algorithm and list operations -/
theorem finiteAlgorithm {R : ℕ → Type*} [∀ a, CommRing (R a)] {p d : ℕ}
    (hp : p.Prime) (π : ∀ a, R (a+1) →+* R a) (e : ∀ a, R a ≃+ (Fin d → ZMod (p^a)))
    (co : ∀ a x j, e a (π a x) j = primeDrop p a (e (a+1) x j))
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) {a w : ℕ} (h z : PowerSeries (R a))
    (ord : InitialOrder (p:R a) w h) :
    (∃ m n, KernelTrace p π a w h z m n) ∧
    (∀ m n, KernelTrace p π a w h z m n →
      blockCount h z = p^(d*m) ∧ n ≤ a+w ∧ m ≤ a*w) := by
  have coords : Ducci.DigitCoordinates p d π e := co
  have drops := coords.drop hp.pos
  obtain ⟨m,n,tr,_⟩ := Ducci.kernel_algorithm drops hp field ord z
  exact ⟨⟨m,n,tr⟩, fun _ _ trace => Ducci.KernelTrace.sound trace drops hp.pos ord⟩
theorem contactRecurrence {p d a b q : ℕ} (ab : a ≤ b) (bq : b ≤ q)
    (xs : List (Option ℕ)) (len : xs.length = a) (M N : ℕ → ℕ)
    (profile : ∀ i, N i = p^(d*truncMass i xs))
    (zero : M 0 = 1) (one : M 1 = p^(d*q))
    (recurrence : ∀ i, M (i+2) = p^(d*(q+b))*N i) :
    (contactStep a b q xs).length = q ∧ ∀ i, M i = p^(d*truncMass i (contactStep a b q xs)) :=
  Ducci.KernelProfile.contact (xs := xs) (N := N) (M := M) (d := d) (p := p)
    ab bq ⟨len,profile⟩ zero one recurrence
theorem contactReverse (a b u v : ℕ) (xs : List (Option ℕ)) :
    exchangeTail v u (contactStep a b u xs) = contactStep b u v (exchangeTail b a xs) :=
  Ducci.contact_reverse a b u v xs

/-! Theorem 5.3, divisibility tests for exceptional depths -/
theorem exceptionalDepth {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (hp : 0 < p) (hn : (p:R) ≠ 0) {x y E : R} (hxy : (p:R) ∣ 1+x-y)
    (hf : ∀ j : ℕ, (p:R)^j ∣ 1+x^p-y^p ↔ (p:R)^j ∣ 1+x-y)
    (he : (1+x)^p = 1+x^p + (p:R)*E) (i : ℕ) :
    (p:R)^(i+1) ∣ 1+x-y ↔ (p:R)^i ∣ E :=
  Ducci.exceptional_depth hp hn hxy hf he i
theorem depthChain {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (hp : 2 ≤ p) (hn : (p:R) ≠ 0) (x y : ℕ → R)
    (hf : ∀ i j : ℕ, (p:R)^j ∣ y i ↔ (p:R)^j ∣ x i)
    (he : ∀ i : ℕ, y i = (x i)^p + (p:R)*x (i+1)) (i j : ℕ) :
    (p:R)^j ∣ x i ↔ ∀ k < j, (p:R) ∣ x (i+k) :=
  Ducci.delta_chain hp hn x y hf he i j

/-! Theorem 4.4, observation of orbit records -/
theorem signedObservations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w →
      readLayers w J M x y → readLayers w J (fun _ => True) x y) ↔
    IsEmpty ι ∨ M .first ∧ M .second ∧
      (M .total ∨ ((∀ j, J j → j = 0) ∧ ∀ i, w i = 2)) ∧
      (M .common ∨ Function.Injective (orbitMass w)) := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact iff_of_true (Ducci.signed_empty w J M) (.inl h)
  | inr h =>
    exact (Ducci.signed_minimum w hw base M).trans
      (or_iff_right (fun e : IsEmpty ι => e.false (Classical.choice h))).symm
theorem signedRecovery {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    {J : ℕ → Prop} (base : J 0) :
    (∀ x y : SignedLayers ι, x.valid w → y.valid w → readLayers w J (fun _ => True) x y →
      x.A = y.A ∧ x.B = y.B ∧ ∀ j, J j → x.live j = y.live j) ↔ Function.Injective (orbitMass w) :=
  Ducci.signed_identifies w base
theorem oddObservations {ι : Type*} (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    {J : ℕ → Prop} (base : J 0) (M : ViewKind → Prop) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) → (∀ j k, j ≤ k → y k ⊆ y j) →
      (∀ k, M k → ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) →
      ∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) ↔ IsEmpty ι ∨ ∃ k, M k :=
  Ducci.odd_minimum w hw base M
theorem oddRecovery {ι : Type*} (w : ι → ℕ) {J : ℕ → Prop} (base : J 0) :
    (∀ x y : ℕ → Finset ι, (∀ j k, j ≤ k → x k ⊆ x j) → (∀ j k, j ≤ k → y k ⊆ y j) →
      (∀ j, J j → orbitMass w (x j) = orbitMass w (y j)) → ∀ j, J j → x j = y j) ↔
    Function.Injective (orbitMass w) :=
  Ducci.odd_identifies w base

/-! Corollary 4.6, joint record frequencies given a digit map -/
theorem liftFrequencies {ι V S : Type*} [Fintype ι] [Fintype S]
    [AddCommGroup V] [Finite V] {K : ι → Type*}
    [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, Fintype (K i)] {m : ℕ}
    (F : V →+ ((i : ι) → K i)) (onto : Function.Surjective F)
    (a : (Fin (m+1) → V) → Fin (m+1) → ((i : ι) → K i))
    (past : ∀ x y j, (∀ k : Fin (m+1), k < j → x k = y k) → a x j = a y j)
    (f : ∀ i, S → K i) (inj : ∀ i, Function.Injective (f i)) (r : ι → LiftChoice S m) :
    Nat.card {x : Fin (m+1) → V //
      ∀ i, liftEvent (f i) (r i) (fun j => F (x j) i + a x j i)} =
      Nat.card F.ker ^ (m+1) * ∏ i, liftMultiplicity (Fintype.card (K i)) (Fintype.card S) (r i) ∧
    Nat.card (Fin (m+1) → V) = Nat.card F.ker ^ (m+1) * ∏ i, Fintype.card (K i) ^ (m+1) :=
  Ducci.lift_joint_card F onto a past f inj r

/-! Theorem 4.7, digit maps -/
theorem fullWeight {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Finite V]
    {K : ι → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Finite (K i)]
    (p : ℕ) (w : ι → ℕ) (hw : ∀ i, 0 < w i) (size : ∀ i, Nat.card (K i) = p ^ w i)
    (F : V →+ ((i : ι) → K i)) (b : ∀ i, K i)
    (S : V → Finset ι) (hit : ∀ x i, i ∈ S x ↔ F x i = b i) :
    Nat.card {x // orbitMass w (S x) = orbitMass w Finset.univ} *
      p ^ orbitMass w Finset.univ = Nat.card V ↔ Function.Surjective F :=
  Ducci.full_weight_test p w hw size F b S hit
theorem digitBudget {V W : Type*} [Finite V] [AddCommGroup V] [AddCommGroup W]
    {p t d : ℕ} (hp : 1 < p) (source : Nat.card V = p^t) (target : Nat.card W = p^d)
    (F : V →+ W) (onto : Function.Surjective F) :
    d ≤ t ∧ (d = t → Function.Bijective F) :=
  Ducci.digit_budget hp source target F onto
theorem digitIsometry {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Finite V] [Finite W] {n : ℕ} (F : V →+ W) (bij : Function.Bijective F)
    (a : (Fin n → V) → Fin n → W)
    (past : ∀ x y j, (∀ i : Fin n, i < j → x i = y i) → a x j = a y j) :
    let T := fun (x : Fin n → V) j => F (x j) + a x j
    Function.Bijective T ∧ ∀ x y t, (∀ j : Fin n, j.val < t → T x j = T y j) ↔
      (∀ j : Fin n, j.val < t → x j = y j) :=
  Ducci.translated_isometry F bij a past

end DucciClaims

namespace DucciClaims
open Ducci.Uniform Polynomial
/-! Theorem 5.3 on the explicitly specified finite rows of Theorem 5.2. -/
theorem uniformRows {F K O : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [DecidableEq K] [CommRing O] [IsDomain O] [CharZero O]
    {p : ℕ} [CharP K p] (hp : p.Prime) (large : 5 ≤ p)
    (ι : F →+* K) (size : Fintype.card F = p)
    (A : Unramified p K O) (splitE : (E K p).roots.card = (E K p).natDegree) :
    ∃ B : ℕ → F[X], (B 2).natDegree = p - 5 - rho F p ∧
      (∃ m, ∀ j ≥ m, B j = 1) ∧ ∀ j, 2 ≤ j →
        let S := A.level j
        let L := spaceOrder S
        let T := timeOrder S
        (B j).map ι = simplePoly S ∧
        (B j).Monic ∧ Squarefree (B j) ∧ B (j+1) ∣ B j ∧ 0 < L ∧ 0 < T ∧
        (∀ n d, 0 < n → 0 < d →
          A.U j n d = (jointGcd (B j) n d).natDegree ∧ A.U j n d ≤ (B j).natDegree ∧
          (A.U j n d = (B j).natDegree ↔ L ∣ n ∧ T ∣ d)) ∧
        A.U j (spaceOrder (A.level 2)) (timeOrder (A.level 2)) = (B j).natDegree ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → A.U j (n+k) d = A.U j n d) ↔ L ∣ k) ∧
        (∀ k, (∀ n d : ℕ, 0 < n → 0 < d → A.U j n (d+k) = A.U j n d) ↔ T ∣ k) :=
  Ducci.Uniform.uniform hp large ι size A splitE
theorem exceptionalRoots {K O : Type*} [Field K] [Fintype K] [CommRing O]
    [IsDomain O] [CharZero O] {p : ℕ} [CharP K p] (A : Unramified p K O)
    (hp : p.Prime) (large : 5 ≤ p) (x : K) (hx : x ≠ 0) (hy : 1+x ≠ 0) :
    ((p:O)^2 ∣ A.delta x ↔ (E K p).eval x = 0) ∧
    (A.delta x = 0 ↔ x^2+x+1 = 0) :=
  ⟨Ducci.Uniform.Unramified.second A hp x,
    Ducci.Uniform.Unramified.cube_iff A large (hp.odd_of_ne_two (by omega)) hx hy⟩
theorem nextPolynomial {K O : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CommRing O] [IsDomain O] [CharZero O] {p : ℕ} [CharP K p]
    (A : Unramified p K O) (hp : p.Prime) (i : ℕ) (H : O[X]) (hm : H.Monic)
    (h1 : H ≠ 1) (lifted : H.map A.red = simplePoly (A.level (i+1))) :
    ∃ q : O[X], Unramified.numerator O p i H = Polynomial.C ((p:O)^i) * q ∧
      ∀ b : K[X], b ∣ simplePoly (A.level (i+2)) ↔
        b ∣ simplePoly (A.level (i+1)) ∧ b ∣ q.map A.red :=
  Ducci.Uniform.Unramified.next_polynomial A hp i H hm h1 lifted
end DucciClaims

namespace DucciClaims
open Ducci.Grid
/-! The prime-field test in Theorem 1.1 and Corollary 1.2. -/
variable {p : ℕ} {K : Type*} [Field K] (F : Type*) [Field F] [Fintype F] [Algebra F K]
theorem primePair (hp : p.Prime) (card : Fintype.card F = p) (x y : K) :
    (y ≠ 0 ∧ ∀ c : K, c = c^p → x + c*y ≠ 0) ↔ LinearIndependent F ![x, y] :=
  Ducci.Grid.prime_pair F hp card x y
theorem slopeCondition (hp : p.Prime) (card : Fintype.card F = p)
    (P : Symbol2 K) (ζ η : K) :
    independentAt p P ζ η ↔ (value P ζ η = 0 → LinearIndependent F
      ![ζ * (P.eval (Polynomial.C η)).derivative.eval ζ, η * value P.derivative ζ η]) :=
  Ducci.Grid.independentAt_iff F hp card P ζ η
theorem scalarSlope (hp : p.Prime) (card : Fintype.card F = p)
    (P : Polynomial K) (ζ : K) (unit : P.eval ζ ≠ 0) :
    independentAt p (Polynomial.X - Polynomial.C P) ζ (P.eval ζ) ↔
      ζ * P.derivative.eval ζ / P.eval ζ ∉ Set.range (algebraMap F K) :=
  Ducci.Grid.scalar_slope F hp card P ζ unit
end DucciClaims

namespace DucciClaims
open PowerSeries Ducci
/-! Theorem 3.2 for compatible power series and the finite truncation algorithm. -/
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
  {p d e ρ : ℕ} {h : ∀ i, PowerSeries (R i)}
theorem criticalContact (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (high : (p-1)*p^ρ ≤ e) (low : e < p^(ρ+1))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (top : coeff e (h 1) ≠ 0) (small : ∀ i < e, coeff i (h 1) = 0)
    (first : constantCoeff (h 2) ≠ 0) :
    ∃ (M : Option ℕ) (G : ∀ a, PowerSeries (R a)),
      (∀ a, iterLift p X (ρ+1) = G a * iterLift p X ρ) ∧
      (∀ a, ∃ u : (PowerSeries (R a))ˣ,
        G a ∣ h a - (u:PowerSeries (R a))*X^(M.getD (a*((p-1)*p^ρ)))) ∧
      ((p-1)*p^ρ < e → M = some ((p-1)*p^ρ)) ∧
      ∀ n j k : ℕ, ρ+1+n ≤ j → KernelProfile p d (p^(ρ+1+n))
        (fun i => blockCount (iterLift p X (ρ+1+n)) (((1+X)^k*(1+h i))^(p^j)-1))
        (shiftEntries (j-(ρ+1+n)+ρ) (contactIterations p (p^ρ) e 1
          (exchangeTail (p*p^ρ) e (balancedEntries e (M.map (·+p^ρ)))) n)) := by
  obtain ⟨M,depth,above,all⟩ := Ducci.critical_endpoint r hp hd field odd high low coh top small first
  exact ⟨M,fun a => Ducci.criticalFactor (R := R a) hp ρ,
    fun _ => Ducci.criticalFactor_product hp ρ,depth,above,all⟩
theorem ordinaryContact (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (le : p^ρ ≤ e) (low : e < (p-1)*p^ρ)
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (top : coeff e (h 1) ≠ 0) (small : ∀ i < e, coeff i (h 1) = 0)
    (eq : p^ρ = e → coeff e (h 1) ≠ coeff e (h 1)^p) {xs : List (Option ℕ)}
    (x : KernelProfile p d (p^ρ) (fun i => blockCount (iterLift p X ρ) (h i)) xs)
    (n j k : ℕ) (bound : ρ+n ≤ j) :
    KernelProfile p d (p^(ρ+n))
      (fun i => blockCount (iterLift p X (ρ+n)) (((1+X)^k*(1+h i))^(p^j)-1))
      (shiftEntries (j-(ρ+n)+ρ) (contactIterations p (p^ρ) e 0 xs n)) :=
  Ducci.ordinary_endpoint r hp hd field odd le low coh top small eq x n k bound
theorem finitePrefixes {a w : ℕ} (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (ha : 0 < a)
    {g : PowerSeries (R a)} (oh : InitialOrder (p:R a) w g) (z : PowerSeries (R a)) :
    ∃ m n, KernelTrace p π a w (seriesPrefix (a*w+1) g) (seriesPrefix (a*w) z) m n ∧
      blockCount g z = p^(d*m) ∧ n ≤ a+w ∧ m ≤ a*w :=
  Ducci.kernel_algorithm_prefix r hp field ha oh z
end DucciClaims

namespace DucciClaims
open Ducci
theorem tableOne :
    smallTable (jointCount 4 6) =
      [[1,15,48,192,256], [3,45,144,576,768], [4,60,192,768,1024],
       [8,120,384,1536,2048], [16,240,768,3072,4096]] ∧
    (∀ h d, 0 < jointCount 4 6 h d ↔ h ≤ 3 ∧ (d = 1 ∨ d = 3 ∨ d = 6 ∨ d = 12)) :=
  ⟨Ducci.table_one, Ducci.table_one_support⟩
theorem tableFactors :
    [kernelCount 4 6 0, kernelCount 4 6 1, kernelCount 4 6 2, kernelCount 4 6 3] = [1,4,8,16] ∧
    [fixedCount 4 6 3, fixedCount 4 6 6, fixedCount 4 6 12] = [16,64,256] ∧
    fixedCount 8 3 6 = 64 ∧ fixedCount 8 6 3 = 16 :=
  Ducci.table_one_factors
end DucciClaims

namespace DucciClaims
open Ducci Ducci.Grid
/-! Theorem 1.1 with the extension, roots and diagonal presentations as outputs. -/
theorem matrixSmith {I : Type*} [Fintype I] [DecidableEq I] {p n d : ℕ}
    (hp : p.Prime) [NeZero n] [NeZero d] (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    (compatible : ∀ a i j, mapSymbol (primeDrop p a) (A (a+1) i j) = A a i j)
    {xs : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * n * d) (fun a => globalCount n d (A a)) xs) :
    ∀ a, SmithCoordinates p a xs (matrixAct (n := n) (d := d) (A a)) :=
  Ducci.Grid.matrixAct_smith_profile hp A compatible profile
theorem integralSmith {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ (S : Tower p) (z : Roots (S.R 1) b) (w : Roots (S.R 1) t),
      (∀ x : S.R 1, x^b = 1 ↔ ∃ i, z.val i = x) ∧
      (∀ y : S.R 1, y^t = 1 ↔ ∃ j, w.val j = y) ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (A : Matrix I I (Symbol2 (Integral p))),
        let G := fun a => gridDet (S.e a) (levels A a)
        (∀ x y : S.R 1, x^b = 1 → y^t = 1 → independentAt p (G 1) x y) →
        ∃ (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t),
          Z 1 = z ∧ W 1 = w ∧
          (∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) ∧
          (∀ a i, S.π a ((W (a+1)).val i) = (W a).val i) ∧
          ∀ s r, ∃ depth : Charts b t → Option ℕ,
            let zeros := zeroGrid (G 1) z w
            let xs := entries p s r (Fintype.card I) zeros depth
            (∀ u ∈ zeros, ∀ a : ℕ,
              signedValueZero p s r (G (a+1)) ((Z (a+1)).val u.1) ((W (a+1)).val u.2)
                ↔ a+1 ≤ (depth u).getD (a+1)) ∧
            KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
              (fun a => globalCount (b*p^s) (t*p^r) (levels A a)) xs ∧
            ∀ a, SmithCoordinates p a xs (matrixAct (n := b*p^s) (d := t*p^r) (levels A a)) := by
  obtain ⟨S,z,w,cz,cw,grid⟩ := Ducci.Grid.integral_grid hp hb ht
  refine ⟨S,z,w,cz,cw,?_⟩
  intro I _ _ _ A G reg
  have slope : S.logarithmicTest hp b t (detAt S.co hp (levels A) 1) := by
    intro x y hx hy h
    exact (Ducci.Grid.Tower.slope_iff S hp _ _).mpr (reg x y hx hy h)
  obtain ⟨Z,W,hZ,hW,cZ,cW,profile⟩ := grid A slope
  refine ⟨Z,W,hZ,hW,cZ,cW,?_⟩
  intro s r
  obtain ⟨depth,signs,kernel⟩ := profile s r
  have _ : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨depth,signs,kernel,
    Ducci.Grid.matrixAct_smith_profile hp (levels A) (fun a i j =>
      congrArg (fun M => M i j) (Ducci.Grid.levels_comp A a)) kernel⟩
end DucciClaims

namespace DucciClaims
open Ducci Ducci.LiftRealization
/-- A missing record excludes deep signs. A recorded sign specifies the exact value. -/
def recordSpec (p : ℕ) {S T : Type*} [CommRing T] (r : Option (S × Option ℕ)) (D : S → T) :=
  match r with
  | none => ∀ s, ¬ (p : T)^2 ∣ D s
  | some (a,d) => D a = d.elim 0 (fun n => (p : T)^(2+n)) ∧ ∀ s, s ≠ a → ¬ (p : T)^2 ∣ D s
variable {p m : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] (f : Family p S N V W K R) [∀ i, IsDomain (R i)]
theorem realizeRecords [Fintype S] [Nonempty S] [∀ i, Fintype (K i)]
    (nz : ∀ i, (p : R i) ≠ 0) (res : ∀ i, Function.Surjective (f.red i))
    (sur : Function.Surjective f.F) (complete : CompleteDigits p W)
    (sep : ∀ i (z : R i), (∀ n : ℕ, (p : R i)^n ∣ z) → z = 0)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s)))
    (r : I → Option (S × Option ℕ)) :
    (∃ w, ∀ i, recordSpec p (r i) (f.value 1 w i)) ↔
      ∀ i, r i = none → Fintype.card S < Fintype.card (K i) := by
  rw [← Ducci.LiftRealization.Family.realize f nz res sur complete sep d start inj r]
  apply exists_congr
  intro w
  apply forall_congr'
  intro i
  rcases r i with _ | ⟨a, _ | n⟩ <;> rfl
theorem determinantLaw (nz : ∀ i, (p : R i) ≠ 0) (hz : ∀ v : V, p • v = 0)
    (lift : V → W) (hl : ∀ v, f.reduce (lift v) = v)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V]
    [∀ i, Fintype (K i)] (sur : Function.Surjective f.F)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s)))
    (r : I → LiftChoice S m) :
    Nat.card {x : Fin (m+1) → V // ∀ i, f.observed (assemble p lift x) i (r i)} =
      Nat.card f.F.ker ^ (m+1) *
        ∏ i, liftMultiplicity (Fintype.card (K i)) (Fintype.card S) (r i) ∧
    Nat.card (Fin (m+1) → V) =
      Nat.card f.F.ker ^ (m+1) * ∏ i, Fintype.card (K i) ^ (m+1) :=
  Ducci.LiftRealization.Family.determinant_law f nz hz lift hl sur d start inj r
theorem determinantTest (nz : ∀ i, (p : R i) ≠ 0) (hz : ∀ v : V, p • v = 0)
    (lift : V → W) (hl : ∀ v, f.reduce (lift v) = v)
    [Fintype I] [Finite V] [∀ i, Finite (K i)]
    (m : ℕ) (a : I → S) (d : ∀ i, R i) (start : ∀ i, (f.A i (a i)).det = p*d i)
    (w : I → ℕ) (size : ∀ i, Nat.card (K i) = p ^ w i) :
    Nat.card {x : Fin (m+1) → V //
        ∀ i, (p : R i)^2 ∣ f.value 1 (assemble p lift x) i (a i)} *
      p ^ (∑ i, w i) = Nat.card (Fin (m+1) → V) ↔ Function.Surjective f.F :=
  Ducci.LiftRealization.Family.determinant_test f nz hz lift hl m a d start w size
theorem dividedBijection (nz : ∀ i, (p : R i) ≠ 0) (bij : Function.Bijective f.F)
    (ker : ∀ z, f.reduce z = 0 → ∃ c, z = p • c)
    (complete : CompleteDigits p W)
    (separated : ∀ z : W, (∀ n : ℕ, ∃ u, z = p^n • u) → z = 0)
    (sep : ∀ i (z : R i), (∀ n : ℕ, (p : R i)^n ∣ z) → z = 0)
    (a : I → S) (start : ∀ i, (p : R i) ∣ (f.A i (a i)).det) :
    ∃ D : W ≃ (∀ i, R i),
      (∀ w i, f.value 1 w i (a i) = p * D w i) ∧
      ∀ n : ℕ, ∀ w v, (∀ i, (p : R i)^n ∣ D w i - D v i) ↔
        ∃ u, w = v + p^n • u :=
  Ducci.LiftRealization.Family.divided_bijection f nz bij ker complete separated sep a start
theorem minimumCoordinates {E T : Type*} [DecidableEq E] [AddCommGroup T]
    [Fact p.Prime] [Fintype E] [Finite T] {D : ℕ} (F : Matrix N N (E → ZMod p) →+ T)
    (sur : Function.Surjective F) (size : Nat.card T = p^D) :
    ∃ U : Finset (N × N × E), U.card = D ∧ Function.Bijective (fun x : U → ZMod p =>
      F (Matrix.of fun i j e => if h : (i,j,e) ∈ U then x ⟨(i,j,e),h⟩ else 0)) :=
  Ducci.LiftRealization.minimum_coordinates F sur size
end DucciClaims
