module
public import LiftRealization
@[expose] public section
namespace Ducci.LiftTable
open LiftRealization Function

abbrev Bit := ZMod 2
abbrev Digit := Bit × Bit
abbrev Output := Digit × Digit
abbrev Pos := Position (Fin 2) (Fin 3)
abbrev Input := Strip 3 (Fin 2) Bit

def raw (v : Fin 3 → Bit) : Digit := (v 0 + v 2, v 1 + v 2)
def rotated (v : Fin 3 → Bit) : Digit := (v 1 + v 2, v 0 + v 1)

def digit : Input →+ Output where
  toFun B := (rotated (B 0 0) + raw (B 1 0), rotated (B 1 1) + raw (B 1 0))
  map_zero' := by simp [rotated,raw]
  map_add' B C := by
    ext <;> simp [rotated,raw] <;> ring

def positions : List Pos := [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),
  (1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2)]

def basis (x : Pos) : Input := Matrix.of fun i j e => if (i,j,e) = x then 1 else 0

def col (x : Pos) := digit (basis x)

def vectors : List Output :=
  [((0,1),(0,0)),((1,1),(0,0)),((1,0),(0,0)),0,0,0,
   ((1,0),(1,0)),((0,1),(0,1)),((1,1),(1,1)),((0,0),(0,1)),((0,0),(1,1)),((0,0),(1,0))]

theorem columns_exact : positions.map col = vectors := by decide

theorem all_positions : positions.Nodup ∧ ∀ i : Pos, i ∈ positions := by decide

/-- The nonempty subset sums of a given list of binary columns. -/
def sums : List Output → List Output
  | [] => []
  | x :: l => x :: (sums l ++ (sums l).map (x + ·))

def good (l : List Output) := !(sums l).contains 0

set_option maxRecDepth 2400 in
set_option maxHeartbeats 2000000 in
theorem checksum :
    ((List.sublistsLen 4 vectors).filter good).length = 81 := by decide


theorem sums_iff (l : List Pos) (v : Output) :
    v ∈ sums (l.map col) ↔
    ∃ t : List Pos, t.Sublist l ∧ t ≠ [] ∧ digit (t.map basis).sum = v := by
  induction l generalizing v with
  | nil => simp [sums]
  | cons x l ih =>
    rw [List.map_cons,sums,List.mem_cons,List.mem_append,List.mem_map]
    constructor
    · rintro (rfl|h|⟨a,ha,rfl⟩)
      · exact ⟨[x],by simp,by simp,by simp [col]⟩
      · obtain ⟨t,sub,ne,ev⟩ := (ih _).mp h
        exact ⟨t,sub.cons x,ne,ev⟩
      · obtain ⟨t,sub,_,ev⟩ := (ih _).mp ha
        exact ⟨x::t,sub.cons_cons x,by simp,by simp [ev,col]⟩
    · rintro ⟨t,sub,ne,rfl⟩
      rcases List.sublist_cons_iff.mp sub with h|⟨u,rfl,hu⟩
      · exact Or.inr (Or.inl ((ih _).mpr ⟨t,h,ne,rfl⟩))
      by_cases h : u = []
      · subst u; left; simp [col]
      · right; right
        exact ⟨_,(ih _).mpr ⟨u,hu,h,rfl⟩,by simp [col]⟩

def get (B : Input) (p : Pos) := B p.1 p.2.1 p.2.2

theorem read_sum {l : List Pos} (nd : l.Nodup) (p : Pos) :
    get (l.map basis).sum p = if p ∈ l then (1:Bit) else 0 := by
  induction l with
  | nil => simp [get]
  | cons x l ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    change get (basis x) p + get (l.map basis).sum p = _
    rw [ih tail]
    by_cases e : p = x
    · subst x; simp [get,basis,absent]
    · simp [get,basis,e]

theorem place_at {U : Finset Pos} (v : U → Bit) (p : Pos) :
    get (place U v) p = if h : p ∈ U then v ⟨p,h⟩ else 0 := by
  rcases p with ⟨i,j,e⟩
  rfl

theorem from_support {l : List Pos} (nd : l.Nodup) (v : l.toFinset → Bit) :
    ∃ t : List Pos, t.Sublist l ∧ (t.map basis).sum = place l.toFinset v := by
  let B := place l.toFinset v
  let t := l.filter fun p => decide (get B p = 1)
  refine ⟨t,List.filter_sublist,?_⟩
  ext i j e
  let p := (i,j,e)
  change get (t.map basis).sum p = get B p
  rw [read_sum (nd.filter _)]
  by_cases h : p ∈ l
  · have bit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases bit (get B p) with he | he <;> simp [h,he]
  · have he : get B p = 0 := by simp [B,place_at,h]
    simp [h,he]

theorem good_iff {l : List Pos} (nd : l.Nodup) :
    good (l.map col) = true ↔ Injective (columns digit l.toFinset) := by
  rw [good,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,sums_iff,
    injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    obtain ⟨t,sub,eq⟩ := from_support nd v
    have empty : t = [] := by
      by_contra ne
      exact h ⟨t,sub,ne,eq.symm ▸ hv⟩
    subst t
    have he : place l.toFinset v = 0 := by simpa using eq.symm
    funext p
    have result := congrArg (fun B => get B p.val) he
    rw [place_at,dite_eq_left p.property] at result
    exact result
  · rintro inj ⟨t,sub,ne,eq⟩
    let v : l.toFinset → Bit := fun p => if p.val ∈ t then 1 else 0
    have he : place l.toFinset v = (t.map basis).sum := by
      ext i j e
      let p := (i,j,e)
      change get (place l.toFinset v) p = get (t.map basis).sum p
      rw [place_at,read_sum (nd.sublist sub)]
      split
      · rfl
      · next h =>
        exact (ite_eq_right (fun mem => h (List.mem_toFinset.mpr (sub.subset mem)))).symm
    have ker : columns digit l.toFinset v = 0 := by
      change digit (place _ v) = _
      rw [he,eq]
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil t ne
    have val := congrFun (inj v ker) ⟨p,List.mem_toFinset.mpr (sub.subset hp)⟩
    simp [v,hp] at val

theorem full_iff {l : List Pos} (nd : l.Nodup) (len : l.length = 4) :
    good (l.map col) = true ↔ Surjective (columns digit l.toFinset) := by
  have size : Nat.card (l.toFinset → Bit) = Nat.card Output := by
    rw [coordinate_count,List.toFinset_card_of_nodup nd,len]
    simp [Output,Digit,Bit]
  rw [good_iff nd]
  exact ⟨fun inj => ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj,size⟩).2,
    fun sur => ((Nat.bijective_iff_surjective_and_card _).mpr ⟨sur,size⟩).1⟩

theorem map_four (l : List Pos) (k : ℕ) :
    (l.sublistsLen k).map (List.map col) = (l.map col).sublistsLen k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp
    | succ j => rfl
  | cons x l ih =>
    cases k with
    | zero => simp
    | succ j =>
      rw [List.map_cons,List.sublistsLen_succ_cons,List.sublistsLen_succ_cons,List.map_append,
        ih,← ih j]
      simp [Function.comp_def]

theorem restore {l t : List Pos} (nd : l.Nodup) (sub : t.Sublist l) :
    l.filter (fun x => decide (x ∈ t.toFinset)) = t := by
  induction l generalizing t with
  | nil => simp [List.sublist_nil.mp sub]
  | cons x l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.sublist_cons_iff.mp sub with h|⟨u,rfl,hu⟩
    · have ab : x ∉ t := fun ht => fresh (h.subset ht)
      rw [List.filter_cons,ih tail h]
      simp [ab]
    · have eq : l.filter (fun p => decide (p ∈ (x::u).toFinset)) =
          l.filter (fun p => decide (p ∈ u.toFinset)) := by
        apply List.filter_congr
        intro p hp
        have ne : p ≠ x := fun e => fresh (e ▸ hp)
        simp [ne]
      rw [List.filter_cons,eq,ih tail hu]
      simp

def accepted : List (List Pos) :=
  (positions.sublistsLen 4).filter (good ∘ List.map col)

theorem accepted_length : accepted.length = 81 := by
  rw [← List.length_map (f := List.map col),accepted,← List.filter_map,
    map_four,columns_exact,checksum]

theorem sets_exact :
    Nat.card {U : Finset Pos // U.card = 4 ∧ Surjective (columns digit U)} = 81 := by
  classical
  have nd := all_positions.1
  let f : {l // l ∈ accepted} → {U : Finset Pos // U.card = 4 ∧ Surjective (columns digit U)} :=
    fun l => ⟨l.val.toFinset,by
      obtain ⟨hl,hg⟩ := List.mem_filter.mp l.property
      obtain ⟨sub,len⟩ := List.mem_sublistsLen.mp hl
      exact ⟨(List.toFinset_card_of_nodup (nd.sublist sub)).trans len,
        (full_iff (nd.sublist sub) len).mp hg⟩⟩
  have bij : Bijective f := by
    constructor
    · intro u v e
      have su := (List.mem_sublistsLen.mp (List.mem_filter.mp u.property).1).1
      have sv := (List.mem_sublistsLen.mp (List.mem_filter.mp v.property).1).1
      have h : u.val.toFinset = v.val.toFinset := congrArg Subtype.val e
      apply Subtype.ext
      rw [← restore nd su,h,restore nd sv]
    · rintro ⟨U,len,sur⟩
      let l := positions.filter (fun x => decide (x ∈ U))
      have sl : l.Sublist positions := List.filter_sublist
      have e : l.toFinset = U := by ext x; simp [l,all_positions.2 x]
      have le : l.length = 4 := by rw [← List.toFinset_card_of_nodup (nd.sublist sl),e,len]
      refine ⟨⟨l,List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨sl,le⟩,?_⟩⟩,Subtype.ext e⟩
      exact (full_iff (nd.sublist sl) le).mpr (e.symm ▸ sur)
  have uniq : accepted.Nodup := (List.nodup_sublistsLen 4 nd).filter _
  have e : {l // l ∈ accepted} ≃ ↥accepted.toFinset :=
    Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_congr e,
    Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup uniq,accepted_length]

section Residue
variable {K : Type*} [Field K] [CharP K 2]

def pointMatrix (x : K) : Matrix (Fin 2) (Fin 2) K := !![1+x,1;0,x+x^2]

def block (x y : K) := y • (1 : Matrix (Fin 2) (Fin 2) K) - pointMatrix x

theorem double_zero (z : K) : z + z = 0 := by
  rw [← two_mul,show (2:K) = 0 by simpa using CharP.cast_eq_zero K 2,zero_mul]

theorem negative (z : K) : -z = z := neg_eq_of_add_eq_zero_left (double_zero z)

theorem cube {x : K} (eq : x^3 = 1) (ne : x ≠ 1) :
    x^2 = 1+x ∧ x+x^2 = 1 ∧ x ≠ 0 := by
  have root : x^2 = 1+x := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    calc
      x^2*(x-1) = x^3 - x^2 := by ring
      _ = -(1+x)*(x-1) := by rw [eq]; ring
      _ = _ := by rw [negative]
  exact ⟨root,by rw [root,add_comm 1,← add_assoc,double_zero,zero_add],fun h => by simp [h] at eq⟩

omit [CharP K 2] in
theorem determinant (x y : K) : (block x y).det = (y-(1+x))*(y-(x+x^2)) := by
  simp [block,pointMatrix,Matrix.det_fin_two]

theorem residue_grid (x y : K) (hx : x^3 = 1) (hy : y^3 = 1) :
    (block x y).det = 0 ↔ x ≠ 1 ∧ (y = x^2 ∨ y = 1) := by
  rw [determinant,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  by_cases e : x = 1
  · have n : y ≠ 0 := fun h => by simp [h] at hy
    simp [e,double_zero,n]
  · obtain ⟨a,b,_⟩ := cube hx e
    rw [b,← a]
    exact (and_iff_right e).symm

theorem slopes {x : K} (hx : x^3 = 1) (ne : x ≠ 1) :
    let P := (1+Polynomial.X : Polynomial K)
    let Q := (Polynomial.X+Polynomial.X^2 : Polynomial K)
    P.eval x = x^2 ∧ Q.eval x = 1 ∧ x^2 ≠ 1 ∧
    x * P.derivative.eval x / P.eval x = x/(1+x) ∧
    x * Q.derivative.eval x / Q.eval x = x ∧
    x/(1+x) ∉ Set.range (scalarMap 2 K) ∧ x ∉ Set.range (scalarMap 2 K) := by
  obtain ⟨a,b,n⟩ := cube hx ne
  have outside (z : K) (nz : z ≠ 0) (no : z ≠ 1) :
      z ∉ Set.range (scalarMap 2 K) := by
    rintro ⟨u,rfl⟩
    have fixed := LiftRealization.scalar_fixed (L := K) u
    exact no (mul_left_cancel₀ nz (by rw [← sq,fixed,mul_one]))
  have den : 1+x ≠ 0 := a ▸ pow_ne_zero 2 n
  have d : x^2 ≠ 1 := by
    rw [a]
    exact fun e => n (add_left_cancel (e.trans (add_zero 1).symm))
  have t : x/(1+x) ≠ 1 := by
    rw [ne_eq,div_eq_iff den,one_mul]
    exact fun e => zero_ne_one (add_right_cancel ((zero_add x).trans e))
  have two : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  dsimp only
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,
    Polynomial.eval_X_pow,Polynomial.derivative_add,Polynomial.derivative_one,
    Polynomial.derivative_X,Polynomial.derivative_pow,Nat.cast_ofNat,two,map_zero,
    zero_mul,add_zero,zero_add,mul_one,b,div_one]
  exact ⟨a.symm,trivial,d,trivial,trivial,outside _ (div_ne_zero n den) t,outside _ n ne⟩

def atRoot (x : K) (v : Digit) : K :=
  scalarMap 2 K v.1 + scalarMap 2 K v.2 * x

theorem atRoot_add (x : K) (u v : Digit) : atRoot x (u+v) = atRoot x u + atRoot x v := by
  simp [atRoot,add_mul]
  ring

theorem line_raw {x : K} (h : x^2 = 1+x) (v : Fin 3 → Bit) :
    lineEval (scalarMap 2 K) x v = atRoot x (raw v) := by
  simp [lineEval,Fin.sum_univ_three,atRoot,raw,h]
  ring

theorem line_rotated {x : K} (h : x^2 = 1+x) (v : Fin 3 → Bit) :
    x * lineEval (scalarMap 2 K) x v = atRoot x (rotated v) := by
  rw [line_raw h]
  simp only [atRoot,raw,rotated,map_add]
  let a := scalarMap 2 K (v 0)
  let b := scalarMap 2 K (v 1)
  let c := scalarMap 2 K (v 2)
  calc
    _ = (b+c) * x^2 + (a+c)*x := by dsimp [a,b,c]; ring
    _ = (b+c) + (a+b)*x + (c+c)*x := by rw [h]; ring
    _ = _ := by rw [double_zero,zero_mul,add_zero]

def variation (x y : K) (B : Input) :=
  jac (block x y) (-(B.map (lineEval (scalarMap 2 K) x)))

/-- Both components are the actual determinant digit of the displayed
matrix polynomial, in the basis 1,x at a nontrivial cube root. -/
theorem matrix_digit {x : K} (hx : x^3 = 1) (ne : x ≠ 1) (B : Input) :
    (variation x (x^2) B,variation x 1 B) =
      (atRoot x (digit B).1,atRoot x (digit B).2) := by
  obtain ⟨a,b,_⟩ := cube hx ne
  have r : x^2-1 = x := by rw [a,add_sub_cancel_left]
  have s : 1-(1+x) = x := by rw [sub_add_eq_sub_sub,sub_self,zero_sub,negative]
  simp [variation,jac,Fin.sum_univ_two,Matrix.mul_apply,Matrix.adjugate_fin_two,block,
    pointMatrix,negative,b,r,s,show x^2-(1+x) = 0 from sub_eq_zero.mpr a]
  change _ = atRoot x (rotated (B 0 0) + raw (B 1 0)) ∧ _ = atRoot x (rotated (B 1 1) + raw (B 1 0))
  rw [atRoot_add,atRoot_add,← line_rotated a,← line_rotated a,← line_raw a]
  constructor <;> ring

theorem root_bijective (size : Nat.card K = 4)
    {x : K} (hx : x^3 = 1) (ne : x ≠ 1) : Bijective (atRoot x) := by
  have inj : Injective (scalarMap 2 K) := ZMod.castHom_injective K
  let φ := scalarMap 2 K
  have outside := (slopes hx ne).2.2.2.2.2.2
  have bit : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
  have unique (a b : Bit) (h : atRoot x (a,b) = 0) : a = 0 ∧ b = 0 := by
    rcases bit b with rfl|rfl
    · simp only [atRoot,map_zero,zero_mul,add_zero] at h
      exact ⟨(map_eq_zero_iff _ inj).mp h,rfl⟩
    · simp only [atRoot,map_one,one_mul] at h
      exact (outside ⟨a,by rw [add_eq_zero_iff_eq_neg.mp h,negative]⟩).elim
  have _ : Finite K := (Nat.card_pos_iff.mp (show 0 < Nat.card K by rw [size]; decide)).2
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_,by
    rw [size];simp [Digit,Bit]⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  obtain ⟨e,f⟩ := unique (a-c) (b-d) (by
    simp only [atRoot] at eq ⊢
    rw [show φ (a-c) + φ (b-d)*x = φ a + φ b*x - (φ c + φ d*x)
      by rw [map_sub,map_sub];ring]
    exact sub_eq_zero.mpr eq)
  exact Prod.ext (sub_eq_zero.mp e) (sub_eq_zero.mp f)

theorem matrix_sets (size : Nat.card K = 4)
    {x : K} (hx : x^3 = 1) (ne : x ≠ 1) :
    Nat.card {U : Finset Pos // U.card = 4 ∧
      Surjective (fun v : U → Bit =>
        (variation x (x^2) (place U v),variation x 1 (place U v)))} = 81 := by
  let E := Equiv.ofBijective _ (root_bijective size hx ne)
  let e := Equiv.prodCongr E E
  have same (U : Finset Pos) :
      Surjective (fun v : U → Bit =>
        (variation x (x^2) (place U v),variation x 1 (place U v))) ↔
      Surjective (columns digit U) := by
    have h : (fun v : U → Bit =>
        (variation x (x^2) (place U v),variation x 1 (place U v))) =
        e ∘ (columns digit U) := funext fun _ => matrix_digit hx ne _
    rw [h]
    exact ⟨fun onto y => by
        obtain ⟨u,hu⟩ := onto (e y)
        exact ⟨u,e.injective hu⟩,
      fun onto => e.surjective.comp onto⟩
  simp only [same]
  exact sets_exact

end Residue

theorem digit_onto : Surjective digit := by
  obtain ⟨⟨U,_,s⟩⟩ := (Nat.card_pos_iff.mp (sets_exact.symm ▸ (by decide : 0 < 81))).1
  intro z
  obtain ⟨v,hv⟩ := s z
  exact ⟨place U v,hv⟩

theorem input_size : Nat.card Input = 4096 := by
  change Nat.card (Fin 2 → Fin 2 → Fin 3 → ZMod 2) = 4096
  simp

theorem digit_fibres (z : Output) : Nat.card {B // digit B = z} = 256 := by
  have h := (digit_single_event digit z).mpr digit_onto
  rw [input_size,show Nat.card Output = 16 by simp [Output,Digit,Bit]] at h
  omega

/-- Each of the 16 prescribed pairs of first cancellations occurs 256
times. The chosen targets may include either fixed affine offset. -/
theorem equal_fibres {K : Type*} [Field K] [CharP K 2] (size : Nat.card K = 4)
    {x : K} (hx : x^3 = 1) (ne : x ≠ 1) (y : K × K) :
    Nat.card {B : Input // (variation x (x^2) B,variation x 1 B) = y} = 256 := by
  let E := Equiv.ofBijective _ (root_bijective size hx ne)
  let e := Equiv.prodCongr E E
  have eq (B : Input) : (variation x (x^2) B,variation x 1 B) = y ↔ digit B = e.symm y := by
    rw [matrix_digit hx ne]
    exact e.eq_symm_apply.symm
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),digit_fibres]

theorem digit_event (U : Finset Pos) (fixed : Output) :
    Nat.card {v // columns digit U v = fixed} * 16 = 2^U.card ↔
      Surjective (columns digit U) := by
  have h := digit_single_event (columns digit U) fixed
  rw [coordinate_count,show Nat.card Output = 16 by simp [Output,Digit,Bit]] at h
  exact h

/-- Input cardinalities, total numbers of four-order tests and total
numbers of entries in the original return matrices. -/
theorem sizes :
    Nat.card (Strip 3 (Fin 1) (ZMod (2^3))) = 512 ∧
    Nat.card (Strip 7 (Fin 1) (ZMod (2^2))) = 16384 ∧
    Nat.card (Strip 4 (Fin 1) (ZMod (3^2))) = 6561 ∧
    Nat.card Input = 4096 ∧ Nat.card (Pos → Option Bit) = 3^12 ∧
    Nat.card (Finset.powersetCard 4 (Finset.univ : Finset Pos)) = 495 ∧
    4*(512+16384+6561+4096) = 110212 ∧
    512*2*(3+6)+16384*2*(7+14)+6561*2*(4+12)+4096*2*(6+12) = 1054752 := by
  rw [input_size]
  simp [Strip,Matrix,Pos,Position,Bit]
  decide

abbrev Sign := Bool × Bool
abbrev Rec (m : ℕ) := LiftChoice Sign m

def signs : List Sign := [(false,false),(true,false),(false,true),(true,true)]

def choices (m Q : ℕ) (sg : List Sign) : List (Rec m) :=
  (none :: ((sg ×ˢ List.finRange (m+1)).map some)).filter
    fun r => decide (0 < liftMultiplicity Q sg.length r)

theorem choices_iff (m Q : ℕ) (sg : List Sign) (r : Rec m) :
    r ∈ choices m Q sg ↔
      (r = none ∨ ∃ a ∈ sg, ∃ j, r = some (a,j)) ∧ 0 < liftMultiplicity Q sg.length r := by
  rcases r with _|⟨a,j⟩ <;> simp [choices]

theorem distinct_choices (m Q : ℕ) (sg : List Sign) (nd : sg.Nodup) :
    (choices m Q sg).Nodup := by
  refine List.Nodup.filter _ (List.nodup_cons.mpr ⟨by simp,?_⟩)
  exact (nd.product (List.nodup_finRange _)).map (fun _ _ e => Option.some.inj e)

def oneRow (m Q : ℕ) (sg : List Sign) := (choices m Q sg).map (fun r => [r])
def twoRow (m Q : ℕ) :=
  ((choices m Q signs) ×ˢ (choices m Q signs)).map fun p => [p.1,p.2]

def depth {m : ℕ} (o : Sign) (r : Rec m) : ℕ :=
  match r with
  | none => 1
  | some (a,j) =>
    if (a.1 = true → o.1 = true) ∧ (a.2 = true → o.2 = true) then j.val+2 else 1

/-- The varying rows in each list, sorted for each of the four observations.
Repeated entries retain their common orbit multiplicity. -/
def tails {m : ℕ} (w : ℕ) (rs : List (Rec m)) (o : Sign) :=
  let ds := rs.map (depth o)
  let sorted := match ds with
    | [a,b] => [min a b,max a b]
    | _ => ds
  sorted.flatMap (List.replicate w)

def frame {m : ℕ} (w : ℕ) (rs : List (Rec m)) := signs.map (tails w rs)

def rowTotals {m : ℕ} (w Q e free : ℕ) (records : List (List (Rec m))) :=
  let total := (records.map fun rs =>
    free^(m+1) * (rs.map (liftMultiplicity Q e)).prod).sum
  (total,records.dedup.length,(records.map (frame w)).dedup.length)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1000000 in
theorem lift_rows :
    rowTotals 2 4 4 2 (oneRow 2 4 signs) = (512,12,12) ∧
    rowTotals 3 8 4 2 (twoRow 1 8) = (16384,81,45) ∧
    rowTotals 2 9 1 9 (oneRow 1 9 [(false,false)]) = (6561,3,3) ∧
    rowTotals 2 4 4 256 (twoRow 0 4) = (4096,16,10) := by decide

theorem equal_pairs :
    (twoRow 0 4).length = 16 ∧
    (twoRow 0 4).all (fun rs => decide
      (256 * (rs.map (liftMultiplicity 4 4)).prod = 256)) ∧
    Nat.choose 10 2 = 45 := by decide

section MatrixLaw
variable {K C : Type} [Field K] [CharP K 2] [CommRing C] {R : Bool → Type}
  [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
  {f : Family 2 Sign (Fin 2) Input (Strip 3 (Fin 2) C) (fun _ : Bool => K) R}
  {x : K} (size : Nat.card K = 4) (hx : x^3 = 1) (ne : x ≠ 1)
  (eval : ∀ B, (f.F B false,f.F B true) = (variation x (x^2) B,variation x 1 B))

include size hx ne eval

omit [∀ i, IsDomain (R i)] in
theorem actual_full : Surjective f.F := by
  let E := Equiv.ofBijective _ (root_bijective size hx ne)
  let e := Equiv.prodCongr E E
  intro y
  obtain ⟨d,h⟩ := e.surjective (y false,y true)
  obtain ⟨B,rfl⟩ := digit_onto d
  have eq := ((eval B).trans (matrix_digit hx ne B)).trans h
  exact ⟨B,funext fun i => by cases i; exact congrArg Prod.fst eq;exact congrArg Prod.snd eq⟩

omit [∀ i, IsDomain (R i)] in
theorem actual_sets :
    Nat.card {U : Finset Pos // U.card = 4 ∧ Surjective (columns f.F U)} = 81 := by
  have h (U : Finset Pos) : Surjective (columns f.F U) ↔
      Surjective (fun v : U → Bit =>
        (variation x (x^2) (place U v),variation x 1 (place U v))) := by
    constructor
    · intro sur y
      obtain ⟨v,hv⟩ := sur (fun i => if i then y.2 else y.1)
      refine ⟨v,(eval _).symm.trans (Prod.ext ?_ ?_)⟩
      · exact congrFun hv false
      · exact congrFun hv true
    · intro sur y
      obtain ⟨v,hv⟩ := sur (y false,y true)
      have eq := (eval _).trans hv
      exact ⟨v,funext fun i => by cases i;exact congrArg Prod.fst eq;exact congrArg Prod.snd eq⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun U => and_congr_right fun _ => h U)]
  exact matrix_sets size hx ne

variable [Fintype K] (P : Family.Sampling f)

theorem sign_count (r : Bool → Sign) :
    Nat.card {v : Fin 1 → Input // P.outcome v
      (fun i => (some (r i,0) : LiftChoice Sign 0))} = 256 := by
  have sur := actual_full size hx ne eval
  obtain ⟨freq,total⟩ := f.determinant_law P.nz P.hz P.lift P.section_lift sur P.d P.start P.inj
    (fun i => (some (r i,0) : LiftChoice Sign 0))
  have card : Fintype.card K = 4 := (Nat.card_eq_fintype_card.symm.trans size)
  unfold Family.Sampling.outcome
  rw [freq]
  simp [liftMultiplicity]
  rw [Nat.card_fun,input_size,Nat.card_eq_fintype_card (α := Fin 1)] at total
  simp [card] at total
  omega

def admitsSign (o a : Sign) : Prop := (a.1 = true → o.1 = true) ∧ (a.2 = true → o.2 = true)

variable (φ : C →+* Bit) (red : f.reduce = coeffReduce φ)

def sameLaw (m : ℕ) (fixed : Strip 3 (Fin 2) C) (U : Finset Pos) :=
  ∀ E : (Sign → ℕ → ℕ) → Prop,
    (P.restricted φ red U fixed).frequency (m := m) (E ∘ Family.table (fun _ => 2) admitsSign) *
      Nat.card (Fin (m+1) → Input) =
    P.frequency (m := m) (E ∘ Family.table (fun _ => 2) admitsSign) * Nat.card (Fin (m+1) → U → Bit)

theorem test_law (m : ℕ) (fixed : Strip 3 (Fin 2) C) (U : Finset Pos) :
    (sameLaw P φ red m fixed U ↔ Surjective (columns f.F U)) ∧
    ((P.restricted φ red U fixed).frequency (m := m)
        (fun r => ∀ i, Family.selected (false,false) (r i)) * 16 =
        Nat.card (Fin (m+1) → U → Bit) ↔ sameLaw P φ red m fixed U) := by
  have both := Family.coordinates P φ red (actual_full size hx ne eval) U fixed m
    (fun _ => 2) (fun _ => by decide) (fun _ => size) admitsSign (false,false) (false,false)
    (fun s => by rcases s with ⟨a,b⟩;cases a <;> cases b <;> simp [admitsSign])
  simp only [Fintype.sum_bool,show 2^(2+2) = 16 by decide] at both
  exact ⟨both.1,both.2.trans both.1.symm⟩

theorem law_sets (m : ℕ) (fixed : Strip 3 (Fin 2) C) :
    Nat.card {U : Finset Pos // U.card = 4 ∧ sameLaw P φ red m fixed U} = 81 := by
  have h (U : Finset Pos) := (test_law size hx ne eval P φ red m fixed U).1
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun U => and_congr_right fun _ => h U)]
  exact actual_sets size hx ne eval

end MatrixLaw

end Ducci.LiftTable
