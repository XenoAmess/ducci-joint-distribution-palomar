module

public import LiftTable

@[expose] public section

namespace DucciClaims
open Ducci Ducci.LiftRealization Ducci.LiftTable Function
theorem ltColumnsExact : positions.map col = vectors :=
  Ducci.LiftTable.columns_exact
theorem ltAllPositions : positions.Nodup ∧ ∀ i : Pos, i ∈ positions :=
  Ducci.LiftTable.all_positions
theorem ltChecksum :
    ((List.sublistsLen 4 vectors).filter good).length = 81 :=
  Ducci.LiftTable.checksum
theorem ltSumsIff (l : List Pos) (v : Output) :
    v ∈ sums (l.map col) ↔
    ∃ t : List Pos, t.Sublist l ∧ t ≠ [] ∧ digit (t.map basis).sum = v :=
  Ducci.LiftTable.sums_iff l v
theorem ltReadSum {l : List Pos} (nd : l.Nodup) (p : Pos) :
    get (l.map basis).sum p = if p ∈ l then (1:Bit) else 0 :=
  Ducci.LiftTable.read_sum nd p
theorem ltPlaceAt {U : Finset Pos} (v : U → Bit) (p : Pos) :
    get (place U v) p = if h : p ∈ U then v ⟨p,h⟩ else 0 :=
  Ducci.LiftTable.place_at v p
theorem ltFromSupport {l : List Pos} (nd : l.Nodup) (v : l.toFinset → Bit) :
    ∃ t : List Pos, t.Sublist l ∧ (t.map basis).sum = place l.toFinset v :=
  Ducci.LiftTable.from_support nd v
theorem ltGoodIff {l : List Pos} (nd : l.Nodup) :
    good (l.map col) = true ↔ Injective (columns digit l.toFinset) :=
  Ducci.LiftTable.good_iff nd
theorem ltFullIff {l : List Pos} (nd : l.Nodup) (len : l.length = 4) :
    good (l.map col) = true ↔ Surjective (columns digit l.toFinset) :=
  Ducci.LiftTable.full_iff nd len
theorem ltMapFour (l : List Pos) (k : ℕ) :
    (l.sublistsLen k).map (List.map col) = (l.map col).sublistsLen k :=
  Ducci.LiftTable.map_four l k
theorem ltRestore {l t : List Pos} (nd : l.Nodup) (sub : t.Sublist l) :
    l.filter (fun x => decide (x ∈ t.toFinset)) = t :=
  Ducci.LiftTable.restore nd sub
theorem ltAcceptedLength : accepted.length = 81 :=
  Ducci.LiftTable.accepted_length
theorem ltSetsExact :
    Nat.card {U : Finset Pos // U.card = 4 ∧ Surjective (columns digit U)} = 81 :=
  Ducci.LiftTable.sets_exact
section Residue
variable {K : Type*} [Field K] [CharP K 2]
theorem ltDoubleZero (z : K) : z + z = 0 :=
  Ducci.LiftTable.double_zero z
theorem ltNegative (z : K) : -z = z :=
  Ducci.LiftTable.negative z
theorem ltCube {x : K} (eq : x^3 = 1) (ne : x ≠ 1) :
    x^2 = 1+x ∧ x+x^2 = 1 ∧ x ≠ 0 :=
  Ducci.LiftTable.cube eq ne
omit [CharP K 2] in
theorem ltDeterminant (x y : K) : (block x y).det = (y-(1+x))*(y-(x+x^2)) :=
  Ducci.LiftTable.determinant x y
theorem ltResidueGrid (x y : K) (hx : x^3 = 1) (hy : y^3 = 1) :
    (block x y).det = 0 ↔ x ≠ 1 ∧ (y = x^2 ∨ y = 1) :=
  Ducci.LiftTable.residue_grid x y hx hy
theorem ltSlopes {x : K} (hx : x^3 = 1) (ne : x ≠ 1) :
    let P := (1+Polynomial.X : Polynomial K)
    let Q := (Polynomial.X+Polynomial.X^2 : Polynomial K)
    P.eval x = x^2 ∧ Q.eval x = 1 ∧ x^2 ≠ 1 ∧
    x * P.derivative.eval x / P.eval x = x/(1+x) ∧
    x * Q.derivative.eval x / Q.eval x = x ∧
    x/(1+x) ∉ Set.range (scalarMap 2 K) ∧ x ∉ Set.range (scalarMap 2 K) :=
  Ducci.LiftTable.slopes hx ne
theorem ltAtRootAdd (x : K) (u v : Digit) : atRoot x (u+v) = atRoot x u + atRoot x v :=
  Ducci.LiftTable.atRoot_add x u v
theorem ltLineRaw {x : K} (h : x^2 = 1+x) (v : Fin 3 → Bit) :
    lineEval (scalarMap 2 K) x v = atRoot x (raw v) :=
  Ducci.LiftTable.line_raw h v
theorem ltLineRotated {x : K} (h : x^2 = 1+x) (v : Fin 3 → Bit) :
    x * lineEval (scalarMap 2 K) x v = atRoot x (rotated v) :=
  Ducci.LiftTable.line_rotated h v
theorem ltMatrixDigit {x : K} (hx : x^3 = 1) (ne : x ≠ 1) (B : Input) :
    (variation x (x^2) B,variation x 1 B) =
      (atRoot x (digit B).1,atRoot x (digit B).2) :=
  Ducci.LiftTable.matrix_digit hx ne B
theorem ltRootBijective (size : Nat.card K = 4)
    {x : K} (hx : x^3 = 1) (ne : x ≠ 1) : Bijective (atRoot x) :=
  Ducci.LiftTable.root_bijective size hx ne
theorem ltMatrixSets (size : Nat.card K = 4)
    {x : K} (hx : x^3 = 1) (ne : x ≠ 1) :
    Nat.card {U : Finset Pos // U.card = 4 ∧
      Surjective (fun v : U → Bit =>
        (variation x (x^2) (place U v),variation x 1 (place U v)))} = 81 :=
  Ducci.LiftTable.matrix_sets size hx ne
end Residue
theorem ltDigitOnto : Surjective digit :=
  Ducci.LiftTable.digit_onto
theorem ltInputSize : Nat.card Input = 4096 :=
  Ducci.LiftTable.input_size
theorem ltDigitFibres (z : Output) : Nat.card {B // digit B = z} = 256 :=
  Ducci.LiftTable.digit_fibres z
theorem ltEqualFibres {K : Type*} [Field K] [CharP K 2] (size : Nat.card K = 4)
    {x : K} (hx : x^3 = 1) (ne : x ≠ 1) (y : K × K) :
    Nat.card {B : Input // (variation x (x^2) B,variation x 1 B) = y} = 256 :=
  Ducci.LiftTable.equal_fibres size hx ne y
theorem ltDigitEvent (U : Finset Pos) (fixed : Output) :
    Nat.card {v // columns digit U v = fixed} * 16 = 2^U.card ↔
      Surjective (columns digit U) :=
  Ducci.LiftTable.digit_event U fixed
theorem ltSizes :
    Nat.card (Strip 3 (Fin 1) (ZMod (2^3))) = 512 ∧
    Nat.card (Strip 7 (Fin 1) (ZMod (2^2))) = 16384 ∧
    Nat.card (Strip 4 (Fin 1) (ZMod (3^2))) = 6561 ∧
    Nat.card Input = 4096 ∧ Nat.card (Pos → Option Bit) = 3^12 ∧
    Nat.card (Finset.powersetCard 4 (Finset.univ : Finset Pos)) = 495 ∧
    4*(512+16384+6561+4096) = 110212 ∧
    512*2*(3+6)+16384*2*(7+14)+6561*2*(4+12)+4096*2*(6+12) = 1054752 :=
  Ducci.LiftTable.sizes
theorem ltChoicesIff (m Q : ℕ) (sg : List Sign) (r : Rec m) :
    r ∈ choices m Q sg ↔
      (r = none ∨ ∃ a ∈ sg, ∃ j, r = some (a,j)) ∧ 0 < liftMultiplicity Q sg.length r :=
  Ducci.LiftTable.choices_iff m Q sg r
theorem ltDistinctChoices (m Q : ℕ) (sg : List Sign) (nd : sg.Nodup) :
    (choices m Q sg).Nodup :=
  Ducci.LiftTable.distinct_choices m Q sg nd
theorem ltLiftRows :
    rowTotals 2 4 4 2 (oneRow 2 4 signs) = (512,12,12) ∧
    rowTotals 3 8 4 2 (twoRow 1 8) = (16384,81,45) ∧
    rowTotals 2 9 1 9 (oneRow 1 9 [(false,false)]) = (6561,3,3) ∧
    rowTotals 2 4 4 256 (twoRow 0 4) = (4096,16,10) :=
  Ducci.LiftTable.lift_rows
theorem ltEqualPairs :
    (twoRow 0 4).length = 16 ∧
    (twoRow 0 4).all (fun rs => decide
      (256 * (rs.map (liftMultiplicity 4 4)).prod = 256)) ∧
    Nat.choose 10 2 = 45 :=
  Ducci.LiftTable.equal_pairs
section MatrixLaw
variable {K C : Type} [Field K] [CharP K 2] [CommRing C] {R : Bool → Type}
  [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
  {f : Family 2 Sign (Fin 2) Input (Strip 3 (Fin 2) C) (fun _ : Bool => K) R}
  {x : K} (size : Nat.card K = 4) (hx : x^3 = 1) (ne : x ≠ 1)
  (eval : ∀ B, (f.F B false,f.F B true) = (variation x (x^2) B,variation x 1 B))

include size hx ne eval
omit [∀ i, IsDomain (R i)] in
theorem ltActualFull : Surjective f.F :=
  Ducci.LiftTable.actual_full size hx ne eval
omit [∀ i, IsDomain (R i)] in
theorem ltActualSets :
    Nat.card {U : Finset Pos // U.card = 4 ∧ Surjective (columns f.F U)} = 81 :=
  Ducci.LiftTable.actual_sets size hx ne eval
variable [Fintype K] (P : Family.Sampling f)
theorem ltSignCount (r : Bool → Sign) :
    Nat.card {v : Fin 1 → Input // P.outcome v
      (fun i => (some (r i,0) : LiftChoice Sign 0))} = 256 :=
  Ducci.LiftTable.sign_count size hx ne eval P r
variable (φ : C →+* Bit) (red : f.reduce = coeffReduce φ)

section FreeDigits
variable {p : ℕ} [NeZero p]
  {g : Family p Sign (Fin 2) (Strip 3 (Fin 2) (ZMod p)) (Strip 3 (Fin 2) C) (fun _ : Bool => K) R}
  (Q : Family.Sampling g) (ψ : C →+* ZMod p) (compat : g.reduce = coeffReduce ψ)

/-- Restricted sampling written out from the fixed part and the free coefficient digits. -/
noncomputable def ltFrequency (m : ℕ) (fixed : Strip 3 (Fin 2) C) (U : Finset Pos)
    (E : (Bool → Rec m) → Prop) :=
  Nat.card {v : Fin (m+1) → U → ZMod p //
    ∃ r, (∀ i, (g.restrict ψ compat U fixed).observed
      (assemble p (fun a : U → ZMod p => fun j => ((a j).val : C)) v) i (r i)) ∧ E r}

def ltSameLaw (m : ℕ) (fixed : Strip 3 (Fin 2) C) (U : Finset Pos) :=
  ∀ E : (Sign → ℕ → ℕ) → Prop,
    ltFrequency ψ compat m fixed U (E ∘ Family.table (fun _ => 2) admitsSign) *
      Nat.card (Fin (m+1) → Strip 3 (Fin 2) (ZMod p)) =
    Q.frequency (m := m) (E ∘ Family.table (fun _ => 2) admitsSign) * Nat.card (Fin (m+1) → U → ZMod p)
end FreeDigits
theorem ltTestLaw (m : ℕ) (fixed : Strip 3 (Fin 2) C) (U : Finset Pos) :
    (ltSameLaw P φ red m fixed U ↔ Surjective (columns f.F U)) ∧
    (ltFrequency φ red m fixed U
        (fun r => ∀ i, Family.selected (false,false) (r i)) * 16 =
        Nat.card (Fin (m+1) → U → Bit) ↔ ltSameLaw P φ red m fixed U) :=
  Ducci.LiftTable.test_law size hx ne eval P φ red m fixed U
theorem ltLawSets (m : ℕ) (fixed : Strip 3 (Fin 2) C) :
    Nat.card {U : Finset Pos // U.card = 4 ∧ ltSameLaw P φ red m fixed U} = 81 :=
  Ducci.LiftTable.law_sets size hx ne eval P φ red m fixed
end MatrixLaw

section MatrixReductions
variable {K C : Type} [Field K] [CharP K 2] [CommRing C] {R : Bool → Type}
  [∀ i, CommRing (R i)]
  {f : Family 2 Sign (Fin 2) Input (Strip 3 (Fin 2) C) (fun _ : Bool => K) R}
  {x : K}

/-- Reduction of the displayed matrix and of its variable part at each of the two roots. -/
def ltReduces (f : Family 2 Sign (Fin 2) Input (Strip 3 (Fin 2) C) (fun _ : Bool => K) R)
    (x : K) :=
  (∀ i, (f.red i).mapMatrix (f.A i (false,false)) = block x (if i then 1 else x^2)) ∧
    ∀ i W, (f.red i).mapMatrix (f.B i (false,false) W) =
      -((f.reduce W).map (lineEval (scalarMap 2 K) x))
theorem ltExtract (h : ltReduces f x) (B : Input) :
    (f.F B false,f.F B true) = (variation x (x^2) B,variation x 1 B) :=
  by
    obtain ⟨W,rfl⟩ := f.onto B
    have e (i : Bool) := (f.linear i (false,false) W).symm
    rw [e false,e true,h.1 false,h.1 true,h.2 false W,h.2 true W]
    rfl
variable [∀ i, IsDomain (R i)] [Fintype K]
theorem ltMatrixLaw (size : Nat.card K = 4) (hx : x^3 = 1) (ne : x ≠ 1)
    (h : ltReduces f x) (P : Family.Sampling f) (φ : C →+* Bit) (red : f.reduce = coeffReduce φ)
    (m : ℕ) (fixed : Strip 3 (Fin 2) C) :
    Surjective f.F ∧
    Nat.card {U : Finset Pos // U.card = 4 ∧ Surjective (columns f.F U)} = 81 ∧
    (∀ r : Bool → Sign, Nat.card {v : Fin 1 → Input // P.outcome v
      (fun i => (some (r i,0) : LiftChoice Sign 0))} = 256) ∧
    (∀ U : Finset Pos,
      (ltSameLaw P φ red m fixed U ↔ Surjective (columns f.F U)) ∧
      (ltFrequency φ red m fixed U (fun r => ∀ i, Family.selected (false,false) (r i)) * 16 =
        Nat.card (Fin (m+1) → U → Bit) ↔ ltSameLaw P φ red m fixed U)) ∧
    Nat.card {U : Finset Pos // U.card = 4 ∧ ltSameLaw P φ red m fixed U} = 81 :=
  ⟨ltActualFull size hx ne (ltExtract h),ltActualSets size hx ne (ltExtract h),
    ltSignCount size hx ne (ltExtract h) P,ltTestLaw size hx ne (ltExtract h) P φ red m fixed,
    ltLawSets size hx ne (ltExtract h) P φ red m fixed⟩
end MatrixReductions
end DucciClaims
