module

public import JointFactors

@[expose] public section

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.OrbitSupport Function Finset

open JointFactors

/-! Divisor inversion in the integers. The divisor sums characterize the
arithmetic Möbius function uniquely when extended by zero at zero. -/

theorem indexDrops {d e : ℕ} (he : e ∈ d.divisors.erase d) : e < d := by
  obtain ⟨hne, h⟩ := mem_erase.mp he
  obtain ⟨hdiv, hd⟩ := Nat.mem_divisors.mp h
  exact lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdiv) hne

noncomputable def factorMoebius (d : ℕ) : ℤ :=
  if d = 0 then 0 else
    (if d = 1 then 1 else 0) - ∑ e : ↥(d.divisors.erase d), factorMoebius e.val
termination_by d
decreasing_by exact indexDrops e.property

theorem originalMoebius : factorMoebius = Ducci.divisorMoebius := by
  funext d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rw [factorMoebius, Ducci.divisorMoebius]
    by_cases hz : d = 0
    · rw [ite_eq_left hz, ite_eq_left hz]
    rw [ite_eq_right hz, ite_eq_right hz]
    congr 1
    exact sum_congr rfl (fun e _ => ih e.val (indexDrops e.property))

/-- Proposition 8.1, joint counts from the two return lists. -/
theorem jointFromSmithLists (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (jointCount m n h d : ℤ) =
      (↑((∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n h) -
        (if h = 0 then 0 else
          ∏ p ∈ m.primeFactors, p ^ tailExponent p (m.factorization p) n (h-1))) : ℤ) *
      ∑ e ∈ d.divisors, factorMoebius (d/e) *
        (↑(∏ p ∈ m.primeFactors, factors p (m.factorization p) n e) : ℤ) := by
  rw [originalMoebius]
  exact Ducci.joint_from_smith_lists m n h d hd

section ReturnLists
variable {n p b d : ℕ}

/-- Section 6, compatible diagonalization at the base orders. -/
theorem factorsShortSmith [NeZero b] (hp : p.Prime) (t : ℕ) :
    LinearDiagonal.Presentation p (shortDiagonal p b t)
      (fun a (x : Word (p^a) b) => step^[t] x - x) :=
  Ducci.JointFactors.short_spec hp t

/-- Section 6, positive part of the base Smith list. -/
theorem factorsBase [NeZero b] (hp : p.Prime) (t : ℕ) :
    OddReturn.IsBase p b t (base p b t) :=
  Ducci.JointFactors.base_spec hp t

/-- Section 6, base after removing prime powers. -/
theorem factorsShortBase (hp : p.Prime) (hn : 0 < n) (d : ℕ) :
    let b := n / p^n.factorization p
    let t := d / p^d.factorization p
    OddReturn.IsBase p b t (base p b t) :=
  Ducci.JointFactors.short_base hp hn d

/-- Section 6, independence from the chosen base presentation. -/
theorem factorsPermutation (hp : p.Prime) (odd : p ≠ 2) (hn : 0 < n)
    {C : List (Option ℕ)}
    (hc : OddReturn.IsBase p (n / p^n.factorization p) (d / p^d.factorization p) C) :
    let s := n.factorization p
    let r := d.factorization p
    let b := n / p^s
    let t := d / p^r
    (smithRows p n d).Perm
      (OddReturn.entries p b t s r (OddReturn.M hp b t) (OddReturn.R hp b t) C) :=
  Ducci.JointFactors.odd_rows_perm hp odd hn hc

/-- Section 6, integral coordinates and the kernel profile. -/
theorem integralRows (hp : p.Prime) (hn : 0 < n) (hd : 0 < d) :
    let xs := smithRows p n d
    KernelProfile p 1 n (fun a => fixedCount (p^a) n d) xs ∧
    ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
      ∀ x i, v (BinaryReturn.integralStep^[d] x - x) i =
        limitEntry (Integral p) p (xs.get i) * u x i :=
  Ducci.JointFactors.integral_rows hp hn hd

/-- Section 6, linear coordinates compatible with reduction. -/
theorem compatibleRows [NeZero n] (hp : p.Prime) (hd : 0 < d) :
    LinearDiagonal.Presentation p (smithRows p n d)
      (fun a (x : Word (p^a) n) => step^[d] x - x) :=
  Ducci.JointFactors.compatible_rows hp hd

/-- Section 6, product of truncated prime powers. -/
theorem factorsMass (p a : ℕ) (xs : List (Option ℕ)) :
    (xs.map fun v => p ^ min a (v.getD a)).prod = p ^ truncMass a xs :=
  Ducci.JointFactors.product_mass p a xs

/-- Section 6, fixed counts over a prime power. -/
theorem factorsPrimeReturns (hp : p.Prime) (hn : 0 < n) (hd : 0 < d) (a : ℕ) :
    fixedCount (p^a) n d = factors p a n d :=
  Ducci.JointFactors.prime_returns hp hn hd a

/-- Section 6, both products at an arbitrary modulus. -/
theorem factorsGlobalCounts (m n h d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    fixedCount m n d = ∏ p ∈ m.primeFactors, factors p (m.factorization p) n d ∧
    kernelCount m n h = ∏ p ∈ m.primeFactors, p^tailExponent p (m.factorization p) n h :=
  Ducci.JointFactors.global_counts m n h d hd

/-- Section 6, the initial pair of the zero word. -/
theorem factorsOrigin (m n : ℕ) : HasPair (0 : Word m n) 0 1 :=
  Ducci.JointFactors.origin m n

end ReturnLists
section Orbits
variable {m n p a B : ℕ}

/-- Section 6, existence of simultaneous splitting systems. -/
theorem factorsSetup [NeZero m] [NeZero n] (h : p ∈ m.primeFactors) :
    Nonempty (Setup p (m.factorization p) n (bound m n)) :=
  Ducci.OrbitSupport.setup_exists h

def factorTables (m n : ℕ) [NeZero m] [NeZero n] : Tables m n :=
  fun q => Classical.choice (factorsSetup q.property)

section Parameters
open OddReturn
variable (F : Setup p a n B)

/-- Section 6, coprimality of the translated order. -/
theorem factorsCoprime (u : F.Pt) : Nat.Coprime (orderOf (F.Y u)) p :=
  Ducci.OrbitSupport.Setup.base_coprime F u

/-- Section 6, positivity of a finite depth. -/
theorem factorsDepth (u : F.Pt) (k : ℕ) (eq : depth F.S F.Z F.W u.val = some k) : 0 < k :=
  Ducci.OrbitSupport.Setup.depth_pos F u k eq

def factorParam (u : F.Pt) : SupportOrbit := by
  classical
  exact {
    p := p
    prime := F.hp
    a := a
    precision := F.ha
    s := F.s
    size := 1
    nonempty := by decide
    base := orderOf (F.Y u)
    primeTo := factorsCoprime F u
    depth := if p = 2 then some 1 else depth F.S F.Z F.W u.val
    positive := by
      intro k hk
      split at hk
      · exact (Option.some.inj hk) ▸ Nat.one_pos
      · exact factorsDepth F u k hk
    binaryDepth := fun e => ite_eq_left e
    cubic := decide (p = 2 ∧ F.X u ^ 2 + F.X u + 1 = 0)
    cubicPrime := fun h => (of_decide_eq_true h).1
    rational := decide (p ≠ 2 ∧ F.X u = F.X u ^ p)
    rationalOdd := fun h => (of_decide_eq_true h).1 }

def factorData (q : F.Orbits) : SupportOrbit :=
  { factorParam F q.out with
    size := Nat.card {u // F.orbit u = q}
    nonempty := Nat.card_pos_iff.mpr ⟨⟨⟨q.out, q.out_eq⟩⟩, inferInstance⟩ }

end Parameters

variable (T : Tables m n)

def factorRecord (i : Tables.Index T) : SupportOrbit := factorData (T i.1) i.2

end Orbits
/-- Section 6, equality of the Smith and orbit products. -/
theorem factorsOrbitProduct (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (∏ p ∈ m.primeFactors, factors p (m.factorization p) n d) =
      ∏ i, (factorRecord (factorTables m n) i).weight d :=
  Ducci.JointFactors.orbit_product m n d hd

section Doubling
variable {b t : ℕ}

/-- Section 6, the contribution of each binary root. -/
theorem factorsBinaryMass (s r : ℕ) (c : Option ℕ) (hc : c = none ∨ c = some 1) :
    truncMass 1 (localEntries 2 s r c) = 2 ^ min s r :=
  Ducci.JointFactors.binary_root_mass s r c hc

/-- Section 6, fixed counts over the binary field. -/
theorem factorsBinaryField (hb : Odd b) (ht : Odd t) (s r : ℕ) :
    fixedCount 2 (b*2^s) (t*2^r) = 2 ^ (BinaryReturn.M b t * 2^min s r) :=
  Ducci.JointFactors.binary_field hb ht s r

/-- Section 6, odd part and power of two. -/
theorem factorsBinaryParts (n : ℕ) (hn : 0 < n) : ∃ b s, Odd b ∧ n = b * 2^s :=
  Ducci.JointFactors.binary_parts n hn

/-- Section 6, doubling both length and time. -/
theorem doubleBoth (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    fixedCount 2 (2*n) (2*d) = fixedCount 2 n d ^ 2 :=
  Ducci.JointFactors.double_both n d hn hd

/-- Section 6, doubling the length at odd time. -/
theorem doubleOdd (n d : ℕ) (hn : 0 < n) (hd : Odd d) :
    fixedCount 2 (2*n) d = fixedCount 2 n d :=
  Ducci.JointFactors.double_odd n d hn hd

/-- Section 6, odd least periods after doubling. -/
theorem doubleOddExact (n d : ℕ) (hn : 0 < n) (hd : Odd d) :
    exactCount 2 (2*n) d = exactCount 2 n d :=
  Ducci.JointFactors.double_odd_exact n d hn hd

/-- Section 6, least periods after doubling at every positive time. -/
theorem doubleExact (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (exactCount 2 (2*n) d : ℤ) = ∑ e ∈ d.divisors, factorMoebius (d/e) *
      (↑(if Odd e then fixedCount 2 n e else fixedCount 2 n (e/2)^2) : ℤ) := by
  rw [originalMoebius]
  exact Ducci.JointFactors.double_exact n d hn hd

end Doubling
/-- Proposition 7.1, one-based indexing of the individual entries. -/
theorem individualIndex (p a s h : ℕ) :
    individualLength p a s h = individualEntries p a s h :=
  Ducci.JointFactors.individual_index p a s h

/-- Proposition 7.1, partition into logarithmic intervals. -/
theorem splitTailGroups {p : ℕ} (hp : p.Prime) (s h : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (min (h-1) (p^s-1)), f i) =
    ∑ j ∈ range s, ∑ i ∈ range (groupWidth p j h), f (p^j-1+i) :=
  Ducci.JointFactors.split_groups hp s h f

/-- Proposition 7.1, residue representatives after truncation. -/
theorem clippedResidue {W u i : ℕ} (hW : i < W) (hu : i < u) (k : ℕ) :
    ((range (min (k*W) u)).filter fun j => j % W = i).card =
      min k (1+(u-1-i)/W) :=
  Ducci.JointFactors.clipped_residue hW hu k

/-- Proposition 7.1, residue representatives in the interval. -/
theorem tailResidueCount {W u i : ℕ} (hW : i < W) (hu : i < u) :
    ((range u).filter fun j => j % W = i).card = 1+(u-1-i)/W :=
  Ducci.JointFactors.residue_count hW hu

/-- Proposition 7.1, floor quotient interpreted as a residue count. -/
theorem tailResidueTerm {p s j h i : ℕ} (hp : p.Prime) (hj : j+1 ≤ s)
    (hi : i < groupWidth p j h) :
    let w := p^j
    let W := (p-1)*w
    let ν := w+i
    let l := Nat.log p ν
    s-l + (h-1-ν)/((p-1)*p^l) = s-(j+1) +
      ((range (h-w)).filter fun k => k % W = i).card :=
  Ducci.JointFactors.residue_term hp hj hi

/-- Proposition 7.1, sum of all clipped residue counts. -/
theorem tailResidueTotal {W : ℕ} (hw : 0 < W) (u k : ℕ) :
    (∑ i ∈ range (min W u),
      ((range (min (k*W) u)).filter fun j => j % W = i).card) = min (k*W) u :=
  Ducci.JointFactors.residue_total hw u k

/-- Proposition 7.1, grouped contribution at every precision. -/
theorem groupedFloor {p : ℕ} (hp : p.Prime) (a s h : ℕ) :
    individualEntries p a s h = a + ∑ j ∈ range s, groupValue p a s h j :=
  Ducci.JointFactors.grouped_floor hp a s h

/-- Proposition 7.1, width of all lower groups and the initial term. -/
theorem lowerWidth {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (s : ℕ) :
    1 + ∑ j ∈ range s, groupWidth p j h = min h (p^s) :=
  Ducci.JointFactors.lower_width hp hh s

/-- Proposition 7.1, increment of the grouped formula. -/
theorem groupedIncrement {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (a s : ℕ) :
    individualEntries p (a+1) (s+1) h = individualEntries p a s h + min h (p^s) +
      min (((p-1)*p^s)*(a+1)) (h-p^s) :=
  Ducci.JointFactors.grouped_increment hp hh a s

/-- Proposition 7.1, individual entries give the tail exponent. -/
theorem floorTail {p n h : ℕ} (hp : p.Prime) (even : Even n) (hh : 0 < h) (a : ℕ) :
    tailExponent p a n h = individualEntries p a (n.factorization p) h :=
  Ducci.JointFactors.floor_tail hp even hh a

/-- Proposition 7.1, kernel count for every even length. -/
theorem floorKernel {p n h : ℕ} [NeZero n] (hp : p.Prime) (even : Even n)
    (hh : 0 < h) (a : ℕ) :
    kernelCount (p^a) n h = p ^ individualEntries p a (n.factorization p) h :=
  Ducci.JointFactors.floor_kernel hp even hh a

/-- Proposition 8.1, value at zero. -/
theorem factorsMoebiusZero : factorMoebius 0 = 0 := by
  rw [originalMoebius]
  exact Ducci.divisorMoebius_zero

/-- Proposition 8.1, value at one. -/
theorem factorsMoebiusOne : factorMoebius 1 = 1 := by
  rw [originalMoebius]
  exact Ducci.divisorMoebius_one

/-- Proposition 8.1, divisor sums. -/
theorem factorsMoebiusSum (d : ℕ) (hd : 0 < d) :
    ∑ e ∈ d.divisors, factorMoebius e = if d = 1 then 1 else 0 := by
  rw [originalMoebius]
  exact Ducci.divisorMoebius_sum d hd

/-- Proposition 8.1, uniqueness from divisor sums. -/
theorem factorsMoebiusUnique (μ : ℕ → ℤ) (hz : μ 0 = 0)
    (hs : ∀ d : ℕ, 0 < d → ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0) :
    μ = factorMoebius := by
  rw [originalMoebius]
  exact Ducci.divisorMoebius_unique μ hz hs

/-- Proposition 8.1, integer inversion at positive periods. -/
theorem factorsExact (m n d : ℕ) [NeZero m] [NeZero n] (hd : 0 < d) :
    (exactCount m n d : ℤ) =
      ∑ e ∈ d.divisors, factorMoebius (d/e) * (fixedCount m n e : ℤ) := by
  rw [originalMoebius]
  exact Ducci.exact_from_moebius m n d hd

/-- Proposition 8.1, partial sums of the height contributions. -/
theorem factorsPartial (m n h : ℕ) [NeZero m] [NeZero n] :
    ∑ i ∈ range (h+1), entryCount m n i = kernelCount m n h :=
  Ducci.entry_partial_sum m n h

/-- Proposition 8.1, stationary kernel count at every modulus. -/
theorem factorsSaturated (m n h : ℕ) [NeZero m] [NeZero n] (hh : saturationTime m n ≤ h) :
    kernelCount m n h = tailMass m n :=
  Ducci.kernel_saturated_all m n h hh

/-- Proposition 8.1, total of the height contributions. -/
theorem factorsHeightTotal (m n : ℕ) [NeZero m] [NeZero n] :
    ∑ h ∈ range (saturationTime m n + 1), entryCount m n h = tailMass m n :=
  Ducci.entry_total_all m n

/-- Proposition 8.1, vanishing above the last height. -/
theorem factorsPastHeight (m n h : ℕ) [NeZero m] [NeZero n]
    (hh : saturationTime m n < h) : entryCount m n h = 0 :=
  Ducci.entry_above_saturation m n h hh

/-- Proposition 8.1, vanishing outside the period interval. -/
theorem factorsPastPeriod (m n d : ℕ) [NeZero m] [NeZero n] (hd : d ∉ Icc 1 (m^n)) :
    exactCount m n d = 0 :=
  Ducci.exact_outside m n d hd

/-- Proposition 8.1, partition of periodic points. -/
theorem factorsPeriodic (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (periodicPts (@step m n)) = ∑ d ∈ Icc 1 (m^n), exactCount m n d :=
  Ducci.periodic_card m n

/-- Proposition 8.1, periodic points times the stationary kernel size. -/
theorem factorsPeriodicMass (m n : ℕ) [NeZero m] [NeZero n] :
    tailMass m n * Nat.card (periodicPts (@step m n)) = m^n :=
  Ducci.tailMass_mul_periodic m n

/-- Proposition 8.1, sum of the exact period counts. -/
theorem factorsPeriodTotal (m n : ℕ) [NeZero m] [NeZero n] :
    ∑ d ∈ Icc 1 (m^n), exactCount m n d = m^n / tailMass m n :=
  Ducci.exact_total_all m n

/-- Proposition 8.1, total over all heights and periods. -/
theorem factorsJointTotal (m n : ℕ) [NeZero m] [NeZero n] :
    (∑ h ∈ range (saturationTime m n + 1), ∑ d ∈ Icc 1 (m^n), jointCount m n h d) = m^n :=
  Ducci.joint_total_all m n

/-- Proposition 8.1, unique pair for each labelled word. -/
theorem factorsUniquePair (m n : ℕ) [NeZero m] [NeZero n] (x : Word m n) :
    ∃! pair : ℕ × ℕ, HasPair x pair.1 pair.2 :=
  Ducci.hasPair_existsUnique m n x

/-- Proposition 8.1, the full range of possible pairs. -/
theorem factorsPairBounds {m n h d : ℕ} [NeZero m] [NeZero n] {x : Word m n}
    (hx : HasPair x h d) : h ≤ saturationTime m n ∧ d ∈ Icc 1 (m^n) :=
  Ducci.hasPair_bounds hx

/-- Proposition 8.1, distribution of the preperiod. -/
theorem factorsEntryProbability (m n h : ℕ) [NeZero m] [NeZero n] :
    ∑ d ∈ Icc 1 (m^n), uniformJoint m n h d = (entryCount m n h : ℚ) / ↑(tailMass m n) :=
  Ducci.uniform_entry m n h

/-- Proposition 8.1, distribution of the period. -/
theorem factorsPeriodProbability (m n d : ℕ) [NeZero m] [NeZero n] :
    ∑ h ∈ range (saturationTime m n + 1), uniformJoint m n h d =
      (exactCount m n d : ℚ) * ↑(tailMass m n) / ↑(m^n) :=
  Ducci.uniform_period m n d

/-- Proposition 8.1, independence for a uniform start. -/
theorem factorsIndependence (m n h d : ℕ) [NeZero m] [NeZero n] :
    uniformJoint m n h d =
      (∑ e ∈ Icc 1 (m^n), uniformJoint m n h e) *
      (∑ i ∈ range (saturationTime m n + 1), uniformJoint m n i d) :=
  Ducci.uniform_independent m n h d

/-- Proposition 8.1, divisibility and number of cycles. -/
theorem factorsCycles (m n d : ℕ) (hd : 0 < d) :
    d ∣ exactCount m n d ∧
      Nat.card (Set.range (fun x : {x : Word m n // ExactPeriod x d} =>
        periodicOrbit step x.val)) = exactCount m n d / d :=
  Ducci.JointFactors.cycle_formula m n d hd

/-- Proposition 8.1, number of starts with prescribed component periods. -/
theorem factorsMixedProduct {b c : ℕ} (hc : Nat.Coprime b c) (n d e : ℕ) :
    mixedCount hc n d e = exactCount b n d * exactCount c n e :=
  Ducci.JointFactors.mixed_product hc n d e

/-- Example after Proposition 8.1, fixed counts modulo three. -/
theorem tripleModuloThree :
    fixedCount 3 3 1 = 1 ∧ fixedCount 3 3 2 = 3 ∧ fixedCount 3 3 3 = 1 ∧
    fixedCount 3 3 6 = 27 :=
  Ducci.ternary_triple_returns

/-- Example after Proposition 8.1, fixed counts modulo four. -/
theorem tripleModuloFour :
    fixedCount 4 3 1 = 1 ∧ fixedCount 4 3 2 = 1 ∧ fixedCount 4 3 3 = 4 ∧
    fixedCount 4 3 6 = 16 :=
  Ducci.mod_four_triple_returns

/-- Example after Proposition 8.1, fixed counts modulo twelve. -/
theorem tripleModuloTwelve :
    fixedCount 12 3 1 = 1 ∧ fixedCount 12 3 2 = 3 ∧ fixedCount 12 3 3 = 4 ∧
    fixedCount 12 3 6 = 432 :=
  Ducci.mod_twelve_triple_returns

/-- Example after Proposition 8.1, the exact count and the product of exact counts. -/
theorem tripleExactSix :
    exactCount 12 3 6 = 426 ∧ exactCount 3 3 6 = 24 ∧ exactCount 4 3 6 = 12 ∧
    exactCount 3 3 6 * exactCount 4 3 6 = 288 :=
  Ducci.mod_twelve_exact_six

/-- Example after Proposition 8.1, height one and period six. -/
theorem tripleJointSix :
    kernelCount 12 3 1 = 2 ∧ jointCount 12 3 1 6 = 426 :=
  Ducci.mod_twelve_joint_six

/-- Example after Proposition 8.1, least common multiple of the two component periods. -/
theorem factorsCrtPeriod {m₁ m₂ n d e : ℕ} (hc : Nat.Coprime m₁ m₂)
    {x : Word (m₁*m₂) n} (hd : ExactPeriod (wordCRT hc n x).1 d)
    (he : ExactPeriod (wordCRT hc n x).2 e) : ExactPeriod x (Nat.lcm d e) :=
  Ducci.exactPeriod_crt hc hd he

/-- Example after Proposition 8.1, existence of a mixed pair of periods two and three. -/
theorem tripleMixedPair :
    ∃ x : Word 12 3, ExactPeriod x 6 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).1 2 ∧
      ExactPeriod (wordCRT (by decide : Nat.Coprime 3 4) 3 x).2 3 :=
  Ducci.mod_twelve_mixed_pair

/-- Example after Proposition 8.1, six mixed starts and a deficit of 138. -/
theorem tripleMixedCounts :
    mixedCount (by decide : Nat.Coprime 3 4) 3 2 3 = 6 ∧
    exactCount 12 3 6 - mixedCount (by decide : Nat.Coprime 3 4) 3 6 6 = 138 :=
  Ducci.JointFactors.mod_twelve_pairs

section Cost
open CellCost CellCost.Expr

/-- Theorem 8.2, evaluation of the two tail factors. -/
theorem costTail (v : Inputs) (i : ℕ) :
    eval v i (tail h) = tailCount v.a v.s v.h ∧
    eval v i (tail (sub h one)) = tailCount v.a v.s (v.h-1) :=
  Ducci.CellCost.Expr.eval_tail v i

/-- Theorem 8.2, evaluation of the two binary exponents. -/
theorem costExponent (v : Inputs) (i : ℕ) :
    eval v i (exponent r) = cubeExponent v.a v.s v.r ∧
    eval v i (exponent (sub r one)) = cubeExponent v.a v.s (v.r-1) :=
  Ducci.CellCost.Expr.eval_exponent v i

/-- Theorem 8.2, evaluation of the column factor. -/
theorem costColumn (v : Inputs) (i : ℕ) (odd : Odd v.t) :
    eval v i column = columnCount v.a v.s (v.t*2^v.r) :=
  Ducci.CellCost.Expr.eval_column v i odd

/-- Theorem 8.2, evaluation on labelled words. -/
theorem costCell (v : Inputs) (odd : Odd v.t) :
    eval v 0 cell = jointCount (2^v.a) (3*2^v.s) v.h (v.t*2^v.r) :=
  Ducci.CellCost.Expr.eval_cell v odd

/-- Theorem 8.2, integer operation count for the expression. -/
theorem costOperations (v : Inputs) :
    work v 0 cell ≤ 100 * (v.s + 1) :=
  Ducci.CellCost.Expr.work_cell v

/-- Theorem 8.2, the stated work bound with the odd part and valuation supplied. -/
theorem linearCell (a s h d : ℕ) (hd : 0 < d) :
    let r := d.factorization 2
    let v : Inputs := ⟨a,s,h,d/2^r,r⟩
    Expr.eval v 0 Expr.cell = jointCount (2^a) (3*2^s) h d ∧
    Expr.work v 0 Expr.cell ≤ 100 * (s+1) :=
  Ducci.CellCost.linear_cell a s h d hd

end Cost
end
end DucciClaims
