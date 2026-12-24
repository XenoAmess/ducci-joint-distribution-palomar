module
public import LocalAlgebra
@[expose] public section

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.LocalAlgebra PowerSeries Function
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem localShiftParameters (q l : ℕ) (z w : A) :
    localX q l z = localC A q l z * (1+x A q l) ∧
    localY q l w = localC A q l w * (1+y A q l) := by
  exact Ducci.LocalAlgebra.shift_parameters q l z w

theorem localAugC (q l : ℕ) (c : A) : aug A q l (localC A q l c) = c := by
  exact Ducci.LocalAlgebra.aug_C q l c

theorem localAugX (q l : ℕ) : aug A q l (x A q l) = 0 := by
  exact Ducci.LocalAlgebra.aug_x (A := A) q l

theorem localAugY (q l : ℕ) : aug A q l (y A q l) = 0 := by
  exact Ducci.LocalAlgebra.aug_y (A := A) q l

theorem localAugUnit (q l : ℕ) (z : Block A q l) : IsUnit z ↔ IsUnit (aug A q l z) := by
  exact Ducci.LocalAlgebra.aug_unit q l z

theorem localAugDecomposition (q : ℕ) (z : CyclicBlock A q) :
    ∃ v, z = intoX A q (cycleAug A q z) + coord A q * v := by
  exact Ducci.LocalAlgebra.aug_decomposition q z

theorem localDecomposition (q l : ℕ) (z : Block A q l) :
    ∃ u v, z = localC A q l (aug A q l z) + (u*x A q l + v*y A q l) := by
  exact Ducci.LocalAlgebra.decomposition q l z

section
variable (T : Tower p) (hp : p.Prime)

include hp in
theorem localResidueSurj (q l : ℕ) : Surjective (T.red.comp (aug T.Limit q l)) := by
  exact Ducci.LocalAlgebra.residue_surj T hp q l

include hp in
theorem localUnitIff (q l : ℕ) (z : Block T.Limit q l) :
    IsUnit z ↔ T.red.comp (aug T.Limit q l) z ≠ 0 := by
  exact Ducci.LocalAlgebra.unit_iff T hp q l z

include hp in
theorem localBlockLocal (q l : ℕ) : IsLocalRing (Block T.Limit q l) := by
  exact Ducci.LocalAlgebra.block_local T hp q l

include hp in
theorem localResidueKernel (q l : ℕ) :
    (T.red.comp (aug T.Limit q l)).ker =
      Ideal.span {(p:Block T.Limit q l),x T.Limit q l,y T.Limit q l} := by
  exact Ducci.LocalAlgebra.residue_kernel T hp q l

include hp in
theorem localMaximalIdeal (q l : ℕ) :
    ∃ h : IsLocalRing (Block T.Limit q l),
      letI := h
      IsLocalRing.maximalIdeal (Block T.Limit q l) =
        Ideal.span {(p:Block T.Limit q l),x T.Limit q l,y T.Limit q l} := by
  exact ⟨block_local T hp q l,maximal_ideal T hp q l⟩

end

theorem localCoordPower (hp : p.Prime) (s : ℕ) :
    (p:CyclicBlock A (p^s)) ∣ coord A (p^s) ^ (p^s) := by
  exact Ducci.LocalAlgebra.coord_power (A := A) hp s

theorem localPowBound {b c : A} {i : ℕ} (h : b ∣ c^i) (a n : ℕ) (hn : i*a ≤ n) :
    b^a ∣ c^n := by
  exact Ducci.LocalAlgebra.pow_bound h a n hn

theorem localTopologicalNilpotence (hp : p.Prime) (s r a : ℕ) :
    (∀ n, p^s*a ≤ n → (p:Block A (p^s) (p^r))^a ∣ x A (p^s) (p^r)^n) ∧
    (∀ n, p^r*a ≤ n → (p:Block A (p^s) (p^r))^a ∣ y A (p^s) (p^r)^n) := by
  exact Ducci.LocalAlgebra.topological_nilpotence (A := A) hp s r a

theorem localEvaluatePrefix (hp : p.Prime) (s a : ℕ) (f : PowerSeries A) :
    (p:CyclicBlock A (p^s))^a ∣ blockMap (cycleRel A (p^s)) f -
      ∑ j : Fin (p^s*a), intoX A (p^s) (coeff j.val f) * coord A (p^s)^j.val := by
  exact Ducci.LocalAlgebra.evaluate_prefix hp s a f

theorem localMapCycleMk (f : A →+* B) (q : ℕ) (z : PowerSeries A) :
    mapCycle f q (blockMap (cycleRel A q) z) =
      blockMap (cycleRel B q) (PowerSeries.map f z) := by
  exact Ducci.LocalAlgebra.mapCycle_mk f q z

theorem localMapCycleShort (f : A →+* B) (q : ℕ) (v : Fin q → A) :
    mapCycle f q (shortMap q (cycleRel A q) v) =
      shortMap q (cycleRel B q) (fun j => f (v j)) := by
  exact Ducci.LocalAlgebra.mapCycle_short f q v

theorem localMapCycleOnto {f : A →+* B} (h : Surjective f) (q : ℕ) :
    Surjective (mapCycle f q) := by
  exact Ducci.LocalAlgebra.mapCycle_onto h q

section
variable (L : Levels p A) (hp : p.Prime) (s : ℕ)

theorem localSeriesExt (u v : PowerSeries A)
    (h : ∀ a, PowerSeries.map (L.proj a) u = PowerSeries.map (L.proj a) v) : u = v := by
  exact Ducci.LocalAlgebra.Levels.series_ext L u v h

theorem localSeriesComp (z : PowerSeries A) (a : ℕ) :
    PowerSeries.map (L.down a) (PowerSeries.map (L.proj (a+1)) z) =
      PowerSeries.map (L.proj a) z := by
  exact Ducci.LocalAlgebra.Levels.series_comp L z a

theorem localSeriesComplete (z : ∀ a, PowerSeries (L.R a))
    (co : ∀ a, PowerSeries.map (L.down a) (z (a+1)) = z a) :
    ∃ w, ∀ a, PowerSeries.map (L.proj a) w = z a := by
  exact Ducci.LocalAlgebra.Levels.series_complete L z co

include hp in
theorem localFiniteBasis (a : ℕ) :
    Bijective (shortMap (p^s) (cycleRel (L.R a) (p^s))) := by
  exact Ducci.LocalAlgebra.Levels.finite_basis L hp s a

include L hp in
theorem localDivision (z : PowerSeries A) :
    ∃ v, highPart (p^s) (cycleRel A (p^s)*v) = highPart (p^s) z := by
  exact Ducci.LocalAlgebra.Levels.division L hp s z

include L hp in
theorem localBasis : Bijective (shortMap (p^s) (cycleRel A (p^s))) := by
  exact Ducci.LocalAlgebra.Levels.basis L hp s

include L hp in
theorem localCycleLevels :
    ∃ V : Levels p (CyclicBlock A (p^s)),
      ∀ a, ∃ e : V.R a ≃+* CyclicBlock (L.R a) (p^s),
        ∀ z, e (V.proj a z) = mapCycle (L.proj a) (p^s) z := by
  exact ⟨L.cycle hp s,fun _ => ⟨RingEquiv.refl _,fun _ => rfl⟩⟩

end

theorem localPairKer {D : Type} [CommRing D] (f : A →+* B) (g : B →+* D)
    (u v : A) (sur : Surjective f) (hf : ∀ z, f z = 0 ↔ u ∣ z)
    (hg : ∀ z, g z = 0 ↔ f v ∣ z) (z : A) :
    g (f z) = 0 ↔ z ∈ Ideal.span {u,v} := by
  exact Ducci.LocalAlgebra.pair_ker f g u v sur hf hg z

section
open Polynomial
local notation "Z" => Polynomial.X

theorem localShiftedMonic [Nontrivial A] {q : ℕ} (hq : q ≠ 0) :
    (shifted A q).Monic ∧ (shifted A q).degree = q := by
  exact Ducci.LocalAlgebra.shifted_monic (A := A) hq

theorem localPolyLow {q : ℕ} (v : Fin q → A) :
    poly A q (MonicExtension.low v) = shortMap q (cycleRel A q) v := by
  exact Ducci.LocalAlgebra.poly_low v

theorem localPolyOnto {q : ℕ} (basis : Bijective (shortMap q (cycleRel A q))) :
    Surjective (poly A q) := by
  exact Ducci.LocalAlgebra.poly_onto basis

theorem localPolyKer [Nontrivial A] {q : ℕ} (hq : q ≠ 0)
    (basis : Bijective (shortMap q (cycleRel A q))) (P : Polynomial A) :
    poly A q P = 0 ↔ shifted A q ∣ P := by
  exact Ducci.LocalAlgebra.poly_ker hq basis P

theorem localTwoPolyKernel [Nontrivial A] {q l : ℕ} (hq : q ≠ 0) (hl : l ≠ 0)
    (b : Bijective (shortMap q (cycleRel A q)))
    (c : Bijective (shortMap l (cycleRel (CyclicBlock A q) l))) :
    Surjective (twoPoly A q l) ∧ ∀ P, twoPoly A q l P = 0 ↔
      P ∈ Ideal.span {Polynomial.C (shifted A q),shifted (Polynomial A) l} := by
  exact Ducci.LocalAlgebra.twoPoly_kernel hq hl b c

theorem localShiftedChar (hp : p.Prime) (hz : (p:A) = 0) (s : ℕ) :
    shifted A (p^s) = Z^(p^s) := by
  exact Ducci.LocalAlgebra.shifted_char hp hz s

theorem localPresentation [Nontrivial A] {q l : ℕ} (hq : q ≠ 0) (hl : l ≠ 0)
    (b : Bijective (shortMap q (cycleRel A q)))
    (c : Bijective (shortMap l (cycleRel (CyclicBlock A q) l))) :
    Nonempty ((Symbol2 A ⧸ Ideal.span {Polynomial.C (shifted A q),shifted (Polynomial A) l}) ≃+*
      Block A q l) := by
  exact ⟨presentation hq hl b c⟩

theorem localTruncated (hp : p.Prime) [Nontrivial A] (hz : (p:A) = 0) (s r : ℕ) :
    Nonempty ((Symbol2 A ⧸ Ideal.span {Polynomial.C ((Z : Polynomial A)^(p^s)),Z^(p^r)}) ≃+*
      Block A (p^s) (p^r)) := by
  exact ⟨truncated hp hz s r⟩

end

section
variable (T : Tower p) (hp : p.Prime) (s r : ℕ)

include hp in
theorem localIntegralPresentation :
    Nonempty ((Symbol2 T.Limit ⧸ Ideal.span {Polynomial.C (shifted T.Limit (p^s)),
      shifted (Polynomial T.Limit) (p^r)}) ≃+* Block T.Limit (p^s) (p^r)) := by
  exact ⟨integral_presentation T hp s r⟩

include hp in
theorem localFullLevels :
    ∃ V : Levels p (Block T.Limit (p^s) (p^r)),
      ∀ a, ∃ e : V.R a ≃+* Block (T.R a) (p^s) (p^r),
        ∀ z, e (V.proj a z) = mapCycle (mapCycle (T.proj a) (p^s)) (p^r) z := by
  exact ⟨fullLevels T hp s r,fun _ => ⟨RingEquiv.refl _,fun _ => rfl⟩⟩

include hp in
theorem localReduction (a : ℕ) :
    Nonempty (ModBy (Block T.Limit (p^s) (p^r)) ((p:Block T.Limit (p^s) (p^r))^a) ≃+*
      Block (T.R a) (p^s) (p^r)) := by
  exact ⟨reduction T hp s r a⟩

include hp in
theorem localReductionModPrime :
    Nonempty (ModBy (Block T.Limit (p^s) (p^r)) p ≃+*
      (Symbol2 (T.R 1) ⧸ Ideal.span {Polynomial.C ((Polynomial.X : Polynomial (T.R 1))^(p^s)),Polynomial.X^(p^r)})) := by
  exact ⟨reduction_mod_prime T hp s r⟩

end

section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem localMatrixUnit (M : Matrix I I A) (h : IsUnit M.det) : IsUnit M := by
  exact Ducci.LocalAlgebra.matrix_unit M h

theorem localCramerElimination (M : Matrix I I A) (i : I) (v : I → A)
    (h : IsUnit (M.cramer v i)) :
    ∃ L R : (Matrix I I A)ˣ, (L : Matrix I I A) * M * R = diag i M.det := by
  exact Ducci.LocalAlgebra.cramer_elimination M i v h

theorem localSimpleElimination [IsLocalRing A] (φ : Polynomial B →+* A)
    (M : Matrix I I (Polynomial B)) (h : IsUnit (φ M.det.derivative)) :
    ∃ i j : I, IsUnit ((φ.mapMatrix M).adjugate i j) ∧
      ∃ L R : (Matrix I I A)ˣ, (L : Matrix I I A) * φ.mapMatrix M * R = diag i (φ M.det) := by
  exact Ducci.LocalAlgebra.simple_elimination φ M h

end

theorem localLinearFactor [Nontrivial A] {l : ℕ} (hl : l ≠ 0)
    (basis : Bijective (shortMap l (cycleRel A l)))
    (u : A) {C : Type} [CommRing C] (g : CyclicBlock A l →+* C)
    (onto : Surjective g)
    (ker : ∀ z, g z = 0 ↔ cycleRoot A l - intoX A l u ∣ z) :
    Surjective (g.comp (intoX A l)) ∧
      ∀ a, g (intoX A l a) = 0 ↔ u^l-1 ∣ a := by
  exact Ducci.LocalAlgebra.linear_factor hl basis u g onto ker

theorem localBlockEvalUnit (q l : ℕ) (P : Polynomial (PowerSeries A)) :
    IsUnit (blockEval A q l P) ↔ IsUnit (constantCoeff (P.eval 1)) := by
  exact Ducci.LocalAlgebra.blockEval_unit q l P

theorem localBlockEvalFactor (q l : ℕ) (P Q : Polynomial (PowerSeries A)) (U : PowerSeries A)
    (eq : P = (Polynomial.X - Polynomial.C U)*Q) (unit : IsUnit (Q.eval 1))
    (z : Block A q l) :
    blockEval A q l P ∣ z ↔
      cycleRoot (CyclicBlock A q) l - intoY A q l (blockMap (cycleRel A q) U) ∣ z := by
  exact Ducci.LocalAlgebra.blockEval_factor q l P Q U eq unit z

theorem localModProjOnto (a : A) : Surjective (modProj a) := by
  exact Ducci.LocalAlgebra.modProj_onto a

theorem localModProjKer (a z : A) : modProj a z = 0 ↔ a ∣ z := by
  exact Ducci.LocalAlgebra.modProj_ker a z

theorem localScalarQuotient [Nontrivial A] {q l : ℕ} (hl : l ≠ 0)
    (basis : Bijective (shortMap l (cycleRel (CyclicBlock A q) l)))
    (P Q : Polynomial (PowerSeries A)) (U : PowerSeries A)
    (eq : P = (Polynomial.X - Polynomial.C U)*Q) (unit : IsUnit (Q.eval 1)) :
    ∃ e : TwoRelations q l U ≃+* ModBy (Block A q l) (blockEval A q l P),
      ∀ z, e (twoProj q l U z) =
        modProj (A := Block A q l) (blockEval A q l P)
          (intoY A q l (blockMap (cycleRel A q) z)) := by
  exact ⟨scalar_quotient hl basis P Q U eq unit,
    scalar_quotient_mk hl basis P Q U eq unit⟩

section
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem localDiagonalCokernel (M : Matrix I I A) (φ : A →+* B)
    (onto : Surjective φ) (d : A) (ker : ∀ a, φ a = 0 ↔ d ∣ a)
    (i : I) (L R : (Matrix I I A)ˣ)
    (eq : (L : Matrix I I A)*M*R = diag i d) : Presents M φ := by
  exact Ducci.LocalAlgebra.diagonal_cokernel M φ onto d ker i L R eq

theorem localEliminateTime [Nontrivial A] {q l : ℕ} (hl : l ≠ 0)
    (basis : Bijective (shortMap l (cycleRel (CyclicBlock A q) l)))
    (M : Matrix I I (Polynomial (PowerSeries A))) (Q : Polynomial (PowerSeries A))
    (U : PowerSeries A) (eq : M.det = (Polynomial.X - Polynomial.C U)*Q)
    (unit : IsUnit (Q.eval 1)) (i : I) (L R : (Matrix I I (Block A q l))ˣ)
    (elim : (L : Matrix I I (Block A q l)) * (blockEval A q l).mapMatrix M * R =
      diag i (blockEval A q l M.det)) : BlockCokernel M q l U := by
  exact Ducci.LocalAlgebra.eliminate_time hl basis M Q U eq unit i L R elim

theorem localMatrixUnitMap (φ : B →+* A) (M : Matrix I I B) (h : IsUnit (φ M.det)) :
    IsUnit (φ.mapMatrix M) := by
  exact Ducci.LocalAlgebra.matrix_unit_map φ M h

variable (T : Tower p) (hp : p.Prime)
    (M : Matrix I I (Polynomial (PowerSeries T.Limit)))

include hp in
theorem localOutside (nonzero : T.red (constantCoeff (M.det.eval 1)) ≠ 0) (s r : ℕ) :
    IsUnit ((blockEval T.Limit (p^s) (p^r)).mapMatrix M) := by
  exact Ducci.LocalAlgebra.outside T hp M nonzero s r

include hp in
theorem localBranch (zero : T.red (constantCoeff (M.det.eval 1)) = 0)
    (simple : T.red (constantCoeff (M.det.derivative.eval 1)) ≠ 0) :
    ∃ U, T.red (constantCoeff U) = 1 ∧ M.det.IsRoot U ∧
      (∃ Q, M.det = (Polynomial.X - Polynomial.C U)*Q ∧ IsUnit (Q.eval 1)) ∧
      ∀ V, T.red (constantCoeff V) = 1 → M.det.IsRoot V → V = U := by
  exact Ducci.LocalAlgebra.branch T hp M zero simple

include hp in
theorem localMatrixBlock (zero : T.red (constantCoeff (M.det.eval 1)) = 0)
    (simple : T.red (constantCoeff (M.det.derivative.eval 1)) ≠ 0) :
    ∃ U, T.red (constantCoeff U) = 1 ∧ M.det.IsRoot U ∧
      ∀ s r : ℕ, let φ := blockEval T.Limit (p^s) (p^r)
      (∃ i j : I, IsUnit ((φ.mapMatrix M).adjugate i j) ∧
        ∃ L R : (Matrix I I (Block T.Limit (p^s) (p^r)))ˣ,
          (L : Matrix I I (Block T.Limit (p^s) (p^r))) * φ.mapMatrix M * R = diag i (φ M.det)) ∧
        BlockCokernel M (p^s) (p^r) U := by
  exact Ducci.LocalAlgebra.matrix_block T hp M zero simple

end

theorem localIntegralRoots (T : Tower p) (hp : p.Prime) {b : ℕ} (hb : Nat.Coprime b p)
    (z : Roots (T.R 1) b) :
    ∃ w : Roots T.Limit b, ∀ i, T.red (w.val i) = z.val i := by
  exact Ducci.LocalAlgebra.integral_roots T hp hb z

end
end DucciClaims
