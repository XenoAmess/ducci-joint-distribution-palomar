module
public import LiftParameters
public import SampledTables
public import SharpPrecision
public import LinearDiagonal
@[expose] public section
namespace Ducci.LiftLists
open Grid Grid.Orbit Grid.Orbit.Precision LiftRealization LiftTable LiftParameters Function
noncomputable section
attribute [local instance] Representatives.instField Representatives.instFinite Representatives.instChar

variable {p b t w m : ℕ} {I S N : Type} [Fintype I] [Fintype N] [DecidableEq N]

def order (e : Bool) : ℕ := if e then 1 else 0
def allow (u v : S → Bool) (o : Sign) (a : S) :=
  allowed (order o.1) (order o.2) (u a) (v a)

def label (u v : S → Bool) (r : LiftChoice S m) : Rec m :=
  r.map fun q => ((u q.1,v q.1),q.2)

theorem label_pos (u v : S → Bool) (o : Sign) (r : LiftChoice S m) :
    0 < depth o (label u v r) := by
  rcases r with _|⟨a,j⟩
  · exact Nat.one_pos
  · simp only [label,Option.map_some,depth];split <;> omega

theorem label_ge (u v : S → Bool) (o : Sign) (r : LiftChoice S m) (n : ℕ) :
    n+1 < depth o (label u v r) ↔ ∃ a k, r = some (a,k) ∧ allow u v o a ∧ n ≤ k.val := by
  have ep (e : Bool) : 0 < order e ↔ e = true := by cases e <;> decide
  rcases r with _|⟨a,j⟩
  · simp [label,depth]
  · simp [label,depth,allow,allowed,ep]
    split <;> simp_all

theorem copies (n w a : ℕ) :
    aboveLevel n ((List.replicate w a).map some) = if n < a then w else 0 := by
  simp [aboveLevel,List.map_replicate,mul_ite]

def Layout (w : ℕ) (u v : S → Bool) (encode : (I → LiftChoice S m) → List (Rec m)) :=
  ∀ r o, let xs := tails w (encode r) o
    xs.Pairwise (· ≤ ·) ∧ xs.length = Fintype.card I * w ∧
    aboveLevel 0 (xs.map some) = Fintype.card I * w ∧
    ∀ n, aboveLevel (n+1) (xs.map some) = Family.table (fun _ => w) (allow u v) r o n

theorem solo (u v : S → Bool) :
    Layout w u v (fun r : Unit → LiftChoice S m => [label u v (r ())]) := by
  classical
  intro r o
  simp only [tails,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.pairwise_replicate,le_refl,or_true,List.length_replicate,copies,label_pos,
    ite_true,Fintype.card_unit,Nat.one_mul,true_and]
  intro n
  rw [Family.table,Finset.sum_filter];simp [label_ge]

theorem sorted_two {a b : ℕ} :
    (List.replicate w (min a b) ++ List.replicate w (max a b)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (.inr le_rfl),
    List.pairwise_replicate.mpr (.inr le_rfl),?_⟩
  intro x hx y hy
  rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
  exact min_le_max

theorem pair_layout : Layout w Prod.fst Prod.snd (pairCode (m := m)) := by
  classical
  intro r o
  let a := depth o (r false)
  let b := depth o (r true)
  have id (v : Rec m) : label Prod.fst Prod.snd v = v := by
    rcases v with _|⟨s,j⟩ <;> rfl
  have pos (i : Bool) : 0 < depth o (r i) := by
    simpa only [id] using label_pos Prod.fst Prod.snd o (r i)
  have p : 0 < min a b := lt_min (pos false) (pos true)
  have q : 0 < max a b := lt_of_lt_of_le p min_le_max
  have e : tails w (pairCode r) o =
      List.replicate w (min a b) ++ List.replicate w (max a b) := by
    simp [pairCode,tails,a,b]
  dsimp only
  rw [e]
  refine ⟨sorted_two,by simp [two_mul],?_,?_⟩
  · rw [List.map_append,above_append,copies,copies,ite_eq_left p,ite_eq_left q];simp [two_mul]
  · intro n
    rw [List.map_append,above_append,copies,copies,Family.table,Finset.sum_filter,Fintype.sum_bool]
    have ge (i : Bool) := label_ge Prod.fst Prod.snd o (r i) n
    simp only [id] at ge
    simp only [← ge]
    dsimp only [a,b]
    rcases le_total (depth o (r false)) (depth o (r true)) with h|h
    · rw [min_eq_left h,max_eq_right h,Nat.add_comm]
    · rw [min_eq_right h,max_eq_left h]

theorem single_layout : Layout w Prod.fst Prod.snd (firstCode (m := m)) := by
  have eq : firstCode (m := m) = fun r => [label Prod.fst Prod.snd (r ())] := by
    funext r
    simp only [firstCode,label]
    rcases r () with _|⟨s,j⟩ <;> rfl
  rw [eq]; exact solo _ _

theorem third_layout : Layout w plain plain (thirdCode (m := m)) := solo _ _

variable {u v : S → Bool} {encode : (I → LiftChoice S m) → List (Rec m)}

theorem above_zero (r : I → LiftChoice S m) (o : Sign) (n : ℕ) (gt : m < n) :
    Family.table (fun _ => w) (allow u v) r o n = 0 := by
  classical
  have no (i : I) : ¬ ∃ s k, r i = some (s,k) ∧ allow u v o s ∧ n ≤ k.val :=
    fun ⟨_,k,_,_,e⟩ => by omega
  simp [Family.table,no]

theorem tails_iff (layout : Layout w u v encode) (r q : I → LiftChoice S m) (o : Sign) :
    tails w (encode r) o = tails w (encode q) o ↔ ∀ n : ℕ, n ≤ m →
      Family.table (fun _ => w) (allow u v) r o n =
      Family.table (fun _ => w) (allow u v) q o n := by
  obtain ⟨sr,lr,pr,ar⟩ := layout r o
  obtain ⟨sq,lq,pq,aq⟩ := layout q o
  constructor
  · intro e n _;rw [← ar,← aq,e]
  · intro h
    apply List.Perm.eq_of_pairwise' sr sq
    have H := (recovers_height none (xs := (tails w (encode r) o).map some)
      (ys := (tails w (encode q) o).map some)
      (by rw [List.length_map,List.length_map,lr,lq]) (pr.trans pq.symm)).mpr
      (fun n _ => by
        rw [ar,aq]
        rcases le_or_gt n m with le|gt
        · exact h n le
        · rw [above_zero _ _ _ gt,above_zero _ _ _ gt])
    simpa [List.map_map,comp_def,observe] using H.map (fun x => x.getD 0)

def full (m : ℕ) (o : Sign) (xs : List (Option ℕ)) : Multiset (Option ℕ) :=
  ↑(xs.map (observe (order o.1 + order o.2) (some (m+2))))

def pad (p b t dim : ℕ) (o : Sign) :=
  List.replicate (dim * (b*p^(order o.1)) * (t*p^(order o.2)-1)) (some 0)

/-- A list for the return operator together with its grid extension and
the thresholds of its terminal rows at all visible depths. -/
def Readout (p dim w : ℕ) (u v : S → Bool) (Z : Finset (Charts b t)) (o : Sign)
    (r : I → LiftChoice S m) (xs : List (Option ℕ)) :=
  ∃ e : Charts b t → Option ℕ, (∀ a ∈ Z, 1 ≤ (e a).getD 1) ∧
    (entries p (order o.1) (order o.2) dim Z e).Perm (pad p b t dim o ++ xs) ∧
    ∀ n : ℕ, n ≤ m → aboveLevel (order o.1 + order o.2 + 1 + n) xs =
      Family.table (fun _ => w) (allow u v) r o n

theorem readout_iff {dim : ℕ} {Z : Finset (Charts b t)} {o : Sign} {r q : I → LiftChoice S m}
    {xs ys : List (Option ℕ)} (layout : Layout w u v encode)
    (x : Readout p dim w u v Z o r xs) (y : Readout p dim w u v Z o q ys) :
    full m o xs = full m o ys ↔ tails w (encode r) o = tails w (encode q) o := by
  obtain ⟨e,he,pe,ax⟩ := x
  obtain ⟨f,hf,pf,ay⟩ := y
  let s := order o.1
  let t' := order o.2
  have pas : full m o xs = full m o ys ↔
      agrees s t' (some (m+2)) (entries p s t' dim Z e) (entries p s t' dim Z f) := by
    rw [full,full,Multiset.coe_eq_coe,agrees]
    have h := pe.map (observe (s+t') (some (m+2)))
    have k := pf.map (observe (s+t') (some (m+2)))
    rw [List.map_append] at h k
    exact ⟨fun z => h.trans ((z.append_left _).trans k.symm),
      fun z => (List.perm_append_left_iff _).mp (h.symm.trans (z.trans k))⟩
  have pass {as : List (Option ℕ)} {f : Charts b t → Option ℕ}
      (h : (entries p s t' dim Z f).Perm (pad p b t dim o ++ as)) (n : ℕ) :
      aboveLevel n (entries p s t' dim Z f) = aboveLevel n as := by
    have a : aboveLevel n (entries p s t' dim Z f) = aboveLevel n (pad p b t dim o ++ as) :=
      (h.map _).sum_eq
    rw [a,above_append,pad,above_units,zero_add]
  rw [pas,height_iff _ _ _ _ _ Z _ _ he hf,tails_iff layout]
  simp only [Option.getD_some,pass pe,pass pf]
  exact ⟨fun h n le => by rw [← ax n le,← ay n le];exact h n (by omega),
    fun h n lt => by rw [ax n (by omega),ay n (by omega)];exact h n (by omega)⟩

theorem tuple_iff {dim : ℕ} {Z : Finset (Charts b t)} {r q : I → LiftChoice S m}
    {xs ys : Sign → List (Option ℕ)} (layout : Layout w u v encode)
    (x : ∀ o, Readout p dim w u v Z o r (xs o)) (y : ∀ o, Readout p dim w u v Z o q (ys o)) :
    (fun o => full m o (xs o)) = (fun o => full m o (ys o)) ↔
      frame w (encode r) = frame w (encode q) := by
  rw [frame,frame,List.map_inj_left,funext_iff]
  have all : ∀ o, o ∈ signs := by decide
  exact forall_congr' fun o =>
    (readout_iff layout (x o) (y o)).trans ⟨fun h _ => h,fun h => h (all o)⟩

variable [Fact p.Prime] [NeZero b] [NeZero t] [Nonempty N]
    {hu : ∀ a, p ≠ 2 → u a = false} {hv : ∀ a, p ≠ 2 → v a = false}

abbrev Coeff (p b : ℕ) (N : Type) := Strip b N (Integral p)
abbrev Sample (p b m : ℕ) (N : Type) := Fin (m+1) → Strip b N (ZMod p)

def lifted (P : Base p N) (B : Coeff p b N) := P + p • Signed.expandLine B
def reduced (hp : p.Prime) (T : Tower p) (P : Base p N) :=
  detAt T.co hp (levels (Signed.returnSymbol P)) 1

omit [NeZero b] [Nonempty N] [Fact p.Prime] in
theorem unchanged (hp : p.Prime) (T : Tower p) (P : Base p N) (B : Coeff p b N) :
    reduced hp T (lifted P B) = reduced hp T P := by
  have eq : spatialLevels (lifted P B) 1 = spatialLevels P 1 := by
    simpa [lifted] using spatial_perturb P (Signed.expandLine B) 1
  rw [reduced,reduced,detAt,detAt,return_level eq]

theorem read_exists (hp : p.Prime) (T : Tower p)
    (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (P : Base p N) (test : T.logarithmicTest hp b t (reduced hp T P))
    (all : allSigns p u v) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain hp
    ∀ g : Representatives p b t I T.Limit (T.R 1),
      g.red = T.red → g.incl = T.incl hp → g.d = (fun _ => w) → Covers g (reduced hp T P) →
      ∀ _A : ((g.signed u v hu hv).strip P).Sampling,
      ∀ B : Coeff p b N, ∀ r : I → LiftChoice S m, ∀ (_ : ∀ i, ((g.signed u v hu hv).strip P).observed B i (r i)),
      ∀ o : Sign, ∃ xs, ReturnProfile b t (order o.1) (order o.2)
          (lifted P B) xs ∧
        Readout p (Fintype.card N) w u v (zeroGrid (reduced hp T P) Z W) o r xs := by
  classical
  intro _ _ _ _ g red incl deg cov A B r obs o
  let s := order o.1
  let t' := order o.2
  let Q := lifted P B
  have eq : reduced hp T Q = reduced hp T P := unchanged _ _ _ _
  have ok : T.logarithmicTest hp b t (reduced hp T Q) := by rw [eq];exact test
  have cv : Covers g (reduced hp T Q) := by rw [eq];exact cov
  obtain ⟨e,he,pr⟩ := profile_exists hp T g.hb g.ht Z W (Signed.returnSymbol Q) ok s t'
  obtain ⟨xs,prof,perm⟩ := return_remove_units hp s t' Q pr
  unfold reduced at eq
  rw [eq] at he perm
  refine ⟨xs,prof,e,he,perm,fun n le => ?_⟩
  let z := g.signed u v hu hv
  have h := observed_height hp T (Signed.returnSymbol Q) Z W s t' n xs
    (Fintype.card N * (b*p^s) * (t*p^t'-1)) (return_add_units hp s t' Q prof)
    ok u v hu hv all g red incl cv
  have k := (z.strip P).actual_table A.nz A.d A.start A.inj (fun _ => w) (allow u v)
    B r obs o n le
  have val (i : I) (a : S) :
      (z.matrixAt (Signed.returnSymbol Q) i a).det = (z.strip P).value 1 B i a :=
    z.strip_value P B i a
  refine h.trans (Eq.trans ?_ k.symm)
  simp only [z] at val
  simp only [deg,val]
  rfl

section Diagonal
variable {K L : Type} [CommRing K] [CommRing L] {n d : ℕ}

def flatten (n : ℕ) : (N → ZMod n → K) ≃ ((N × ZMod n) → K) where
  toFun x i := x i.1 i.2
  invFun x i j := x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq N] [Nonempty N] in
theorem spatial_add (P : Matrix N N (Polynomial K)) (x y : N → ZMod n → K) :
    spatialAct P (x+y) = spatialAct P x + spatialAct P y := by
  funext i j
  simp only [spatialAct,Polynomial.sum_def,Finset.sum_apply,Pi.add_apply,mul_add,
    Finset.sum_add_distrib]

omit [Nonempty N] in
theorem spatial_reduce (φ : K →+* L) (P : Matrix N N (Polynomial K)) (x : N → ZMod n → K) :
    (fun i j => φ (spatialAct P x i j)) =
      spatialAct ((Polynomial.mapRingHom φ).mapMatrix P) (fun i j => φ (x i j)) := by
  funext i j
  simp only [spatialAct,Finset.sum_apply,map_sum,RingHom.mapMatrix_apply,Matrix.map_apply,
    Polynomial.coe_mapRingHom]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.sum_eq_of_subset _ _ (Polynomial.support_map_subset φ (P i k))]
  · simp only [Polynomial.sum_def,Finset.sum_apply,map_sum,Polynomial.coeff_map,map_mul]
  · intro l;funext a;simp

def flatReturn (n d : ℕ) (P : Matrix N N (Polynomial K)) :
    ((N × ZMod n) → K) →+ ((N × ZMod n) → K) :=
  AddMonoidHom.mk' (fun x => flatten n (returnAct d P ((flatten n).symm x))) (by
    intro x y
    have e (x y : N → ZMod n → K) :
        (spatialAct P)^[d] (x+y) = (spatialAct P)^[d] x + (spatialAct P)^[d] y := by
      induction d with
      | zero => rfl
      | succ d ih => simp only [Function.iterate_succ_apply',ih,spatial_add]
    change flatten n ((spatialAct P)^[d] ((flatten n).symm x + (flatten n).symm y) -
      ((flatten n).symm x + (flatten n).symm y)) = _
    rw [e,add_sub_add_comm]
    rfl)

omit [Nonempty N] in
theorem flat_reduce (φ : K →+* L) (P : Matrix N N (Polynomial K)) (x : (N × ZMod n) → K)
    (i : N × ZMod n) :
    φ (flatReturn n d P x i) =
      flatReturn n d ((Polynomial.mapRingHom φ).mapMatrix P) (fun k => φ (x k)) i := by
  let f (z : N → ZMod n → K) := fun j k => φ (z j k)
  have h : Semiconj f (spatialAct P) (spatialAct ((Polynomial.mapRingHom φ).mapMatrix P)) :=
    fun z => spatial_reduce φ P z
  change φ (((spatialAct P)^[d] ((flatten n).symm x)) i.1 i.2 - x i) = _
  rw [map_sub]
  exact congrArg (fun z : N → ZMod n → L => z i.1 i.2 - φ (x i))
    (h.iterate_right d ((flatten n).symm x))

def Smith (n d : ℕ) (P : Base p N) (xs : List (Option ℕ)) :=
  LinearSmithTower (V := fun a => N → ZMod n → ZMod (p^a)) p
    (fun a x i j => primeDrop p a (x i j)) xs (fun a => returnAct d (spatialLevels P a))

omit [Nonempty N] [Fact p.Prime] in
theorem smith_iff (hp : p.Prime) [NeZero n] (P : Base p N) (xs : List (Option ℕ)) :
    Smith n d P xs ↔ KernelProfile p 1 (Fintype.card N*n)
      (fun a => returnCount n d (spatialLevels P a)) xs := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have one (ys) (diag : Smith n d P ys) : KernelProfile p 1 (Fintype.card N*n)
      (fun a => returnCount n d (spatialLevels P a)) ys :=
    return_smith_profile hp (spatialLevels P) (fun a => (LinearSmithTower.level diag (a+1)).forget)
  refine ⟨one _,fun prof => ?_⟩
  have comp (a : ℕ) x i : primeDrop p a (flatReturn n d (spatialLevels P (a+1)) x i) =
      flatReturn n d (spatialLevels P a) (fun j => primeDrop p a (x j)) i := by
    rw [flat_reduce,spatialLevels_comp]
  obtain ⟨ys,_,s,t,cs,ct,h⟩ := additive_linear_smith_tower hp
    (fun a => flatReturn n d (spatialLevels P a)) comp
  let F (a : ℕ) := LinearDiagonal.linearize (m := p^a)
    (flatten (N := N) (K := ZMod (p^a)) n) (fun _ _ => rfl)
  have diag : Smith n d P ys :=
    ⟨fun a => (F a).trans (s a),fun a => (F a).trans (t a),
     fun a x i => cs a (F (a+1) x) i,fun a x i => ct a (F (a+1) x) i,
     fun a x i => h a (F a x) i⟩
  exact LinearSmithTower.reorder diag (KernelProfile.unique hp.two_le one_pos (one ys diag) prof)

end Diagonal

section Digits
variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R)
    (A : f.Sampling)

omit [Fintype I] [Nonempty N] [NeZero b] [Fact p.Prime] [∀ i, IsDomain (R i)] in
theorem observed_congr (B C : Coeff p b N) (i : I) (r : LiftChoice S m) :
    f.observed (B + p^(m+1) • C) i r ↔ f.observed B i r := by
  have div (a : S) (n : ℕ) (le : n ≤ m+2) :
      (p : R i)^n ∣ f.value 1 (B + p^(m+1) • C) i a ↔ (p : R i)^n ∣ f.value 1 B i a := by
    obtain ⟨q,h,_⟩ := f.variation one_pos B C (m+1) i a
    rw [h,dvd_add_left ((pow_dvd_pow _ (by omega : n ≤ 1 + (m+1))).trans (dvd_mul_right _ _))]
  rcases r with _|⟨a,k⟩
  · simp only [Family.observed,div _ 2 (by omega)]
  · simp only [Family.observed,div _ 2 (by omega)]
    exact and_congr_right fun _ => forall_congr' fun n => forall_congr' fun le =>
      iff_congr (div a _ (by omega)) Iff.rfl

omit [Fintype I] [Nonempty N] [NeZero b] [∀ i, IsDomain (R i)] in
theorem sections (red : f.reduce = coeffReduce (integralRed p)) (m : ℕ) (B : Coeff p b N) :
    ∃! x : Sample p b m N, ∃ C, B = assemble p A.lift x + p^(m+1) • C := by
  have hp := (Fact.out : p.Prime)
  let _ : IsDomain (Integral p) := (Tower.prime hp).domain hp
  refine digit_representatives f.reduce ?_ A.hz ?_ A.lift A.section_lift _ _
  · intro M h
    rw [red] at h
    choose z hz using fun i j k => Family.reduction_kernel hp (M i j k)
      (congrFun (congrFun (congrFun h i) j) k)
    refine ⟨Matrix.of z,?_⟩
    ext i j : 1
    funext k
    change M i j k = p • z i j k
    rw [nsmul_eq_mul,hz]
  · intro M D e
    ext i j : 1
    funext k
    have h : p • M i j k = p • D i j k := congrFun (congrFun (congrFun e i) j) k
    rw [nsmul_eq_mul,nsmul_eq_mul] at h
    have nz : (p : Integral p) ≠ 0 := (Tower.prime hp).p_ne hp
    exact mul_left_cancel₀ nz h

omit [Fintype I] [Nonempty N] [NeZero b] [∀ i, IsDomain (R i)] in
theorem attainable (red : f.reduce = coeffReduce (integralRed p)) (r : I → LiftChoice S m) :
    (∃ B, ∀ i, f.observed B i (r i)) ↔ ∃ x, A.outcome x r := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨x,⟨C,rfl⟩,_⟩ := sections f A red m B
    exact ⟨x,fun i => (observed_congr _ _ _ _ _).mp (h i)⟩
  · exact fun ⟨x,h⟩ => ⟨assemble p A.lift x,h⟩

end Digits

abbrev Tuple := Sign → Multiset (Option ℕ)

/-- At each of the four orders, all entries of the original return
matrix are retained, including units. The cap is s+r+(m+2). -/
def Presents (b t m : ℕ) (P : Base p N) (T : Tuple) :=
  ∃ xs : Sign → List (Option ℕ),
    (∀ o, Smith (b*p^(order o.1)) (t*p^(order o.2)) P (xs o)) ∧
    T = fun o => full m o (xs o)

omit [Fact p.Prime] [Nonempty N] [NeZero t] in
theorem presents_unique (hp : p.Prime) (P : Base p N) {T U : Tuple}
    (x : Presents b t m P T) (y : Presents b t m P U) : T = U := by
  obtain ⟨xs,hx,rfl⟩ := x
  obtain ⟨ys,hy,rfl⟩ := y
  let _ : NeZero p := ⟨hp.ne_zero⟩
  funext o
  have eq := KernelProfile.unique hp.two_le one_pos
    ((smith_iff hp P _).mp (hx o)) ((smith_iff hp P _).mp (hy o))
  exact Multiset.coe_eq_coe.mpr (eq.map _)

theorem same_card {X Y Z : Type} (f : X → Y) (g : X → Z)
    (same : ∀ a b, f a = f b ↔ g a = g b) :
    Nat.card (Set.range f) = Nat.card (Set.range g) := by
  let F : Set.range f → Set.range g :=
    fun a => ⟨g a.property.choose,_,rfl⟩
  have bi : Bijective F := by
    constructor
    · intro a b h
      have e := (same _ _).mpr (show g a.property.choose = g b.property.choose
        from congrArg Subtype.val h)
      exact Subtype.ext (a.property.choose_spec.symm.trans (e.trans b.property.choose_spec))
    · rintro ⟨_,x,rfl⟩
      let a : Set.range f := ⟨_,x,rfl⟩
      exact ⟨a,Subtype.ext ((same _ x).mp a.property.choose_spec)⟩
  exact Nat.card_congr (Equiv.ofBijective _ bi)

def image (b t m : ℕ) (P : Base p N) (z : Tuple) :=
  ∃ B : Coeff p b N, Presents b t m (lifted P B) z

def Match (b t w : ℕ) (P : Base p N)
    (f : Coeff p b N → I → LiftChoice S m → Prop)
    (encode : (I → LiftChoice S m) → List (Rec m)) :=
  (∀ B : Coeff p b N, ∃! z, Presents b t m (lifted P B) z) ∧
  ∀ (B C : Coeff p b N) (r q : I → LiftChoice S m) (x y : Tuple),
    (∀ i, f B i (r i)) → (∀ i, f C i (q i)) →
    Presents b t m (lifted P B) x → Presents b t m (lifted P C) y →
    (x = y ↔ frame w (encode r) = frame w (encode q))

theorem match_of_grid (hp : p.Prime) (T : Tower p)
    (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (P : Base p N) (test : T.logarithmicTest hp b t (reduced hp T P))
    (all : allSigns p u v) (layout : Layout w u v encode) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain hp
    ∀ g : Representatives p b t I T.Limit (T.R 1),
      g.red = T.red → g.incl = T.incl hp → g.d = (fun _ => w) → Covers g (reduced hp T P) →
      ∀ _A : ((g.signed u v hu hv).strip P).Sampling,
      Match b t w P ((g.signed u v hu hv).strip P).observed encode := by
  intro _ _ _ _ g red incl deg cov A
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let f := (g.signed u v hu hv).strip P
  have read := read_exists (m := m) hp T Z W P test all g red incl deg cov A
  have lists (B : Coeff p b N) (r : I → LiftChoice S m) (h : ∀ i, f.observed B i (r i)) :
      ∃ (xs : Sign → List (Option ℕ)),
        Presents b t m (lifted P B) (fun o => full m o (xs o)) ∧
        ∀ o, Readout p (Fintype.card N) w u v (zeroGrid (reduced hp T P) Z W) o r (xs o) := by
    choose xs prof data using read B r h
    exact ⟨xs,⟨xs,fun o => (smith_iff hp _ _).mpr (prof o),rfl⟩,data⟩
  constructor
  · intro B
    obtain ⟨r,h,_⟩ := f.orbit_tuple A.nz A.d A.start A.inj m B
    obtain ⟨xs,pr,_⟩ := lists B r h
    exact ⟨_,pr,fun _ e => presents_unique hp _ e pr⟩
  · intro B C r q x y hr hq hx hy
    obtain ⟨xs,pr,dx⟩ := lists B r hr
    obtain ⟨ys,pq,dy⟩ := lists C q hq
    rw [presents_unique hp _ hx pr,presents_unique hp _ hy pq]
    exact tuple_iff layout dx dy

section Count
variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R)
    (A : f.Sampling) [Fintype S]

omit [Nonempty N] [NeZero t] in
theorem count_image (P : Base p N) {records : List (List (Rec m))} {free : ℕ}
    (red : f.reduce = coeffReduce (integralRed p)) (pairing : Match b t w P f.observed encode)
    (chart : Chart (p^w) encode records) (pos : 0 < free)
    (freq : ∀ r : I → LiftChoice S m, Nat.card {v // A.outcome v r} = free^(m+1) * mass (p^w) r) :
    Nat.card {z // image b t m P z} = (records.map (frame w)).dedup.length := by
  choose F hF using fun B => (pairing.1 B).exists
  choose r hr using fun B => (f.orbit_tuple A.nz A.d A.start A.inj m B).exists
  let G := fun B => frame w (encode (r B))
  have same (B C) : F B = F C ↔ G B = G C :=
    pairing.2 B C _ _ _ _ (hr B) (hr C) (hF B) (hF C)
  have ex (z : Tuple) : image b t m P z ↔ z ∈ Set.range F :=
    ⟨fun ⟨B,h⟩ => ⟨B,presents_unique (Fact.out : p.Prime) _ (hF B) h⟩,by rintro ⟨B,rfl⟩;exact ⟨B,hF B⟩⟩
  have seen (q : I → LiftChoice S m) : (∃ B, ∀ i, f.observed B i (q i)) ↔ 0 < mass (p^w) q := by
    rw [attainable f A red,← Nat.mul_pos_iff_of_pos_left (pow_pos pos (m+1)),← freq q,Nat.card_pos_iff]
    exact ⟨fun ⟨x,h⟩ => ⟨⟨⟨x,h⟩⟩,inferInstance⟩,fun ⟨⟨⟨x,h⟩⟩,_⟩ => ⟨x,h⟩⟩
  refine (Nat.card_congr (Equiv.subtypeEquivRight ex)).trans
    ((same_card F G same).trans (card_list _ _ ?_))
  intro l
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨q,rfl,hq⟩ := (chart.2 _).mp ha
    obtain ⟨B,hB⟩ := (seen q).mpr hq
    have e := (f.orbit_tuple A.nz A.d A.start A.inj m B).unique (hr B) hB
    exact ⟨B,by dsimp only [G];rw [e]⟩
  · rintro ⟨B,rfl⟩
    exact ⟨encode (r B),(chart.2 _).mpr ⟨_,rfl,(seen _).mp ⟨B,hr B⟩⟩,rfl⟩

end Count

abbrev Residues (p b m : ℕ) (N : Type) := Strip b N (ZMod (p^(m+1)))

def standard (C : Residues p b m N) : Coeff p b N :=
  Matrix.of fun i j k => (C i j k).val

def truncate (m : ℕ) (B : Coeff p b N) : Residues p b m N :=
  Matrix.of fun i j k => projection p (m+1) (B i j k)

omit [Fintype N] [DecidableEq N] [Nonempty N] [NeZero b] in
theorem representatives (m : ℕ) (B : Coeff p b N) :
    ∃ C, B = standard (truncate m B) + p^(m+1) • C := by
  let hp := (Fact.out : p.Prime)
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let D := standard (truncate m B)
  have div (i j k) : (p : Integral p)^(m+1) ∣ B i j k - D i j k := by
    apply ((Tower.prime hp).proj_kernel hp _ _).mp
    change projection p (m+1) (B i j k - ((projection p (m+1) (B i j k)).val : Integral p)) = 0
    rw [map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  choose C hC using div
  refine ⟨Matrix.of C,?_⟩
  ext i j : 1
  funext k
  change B i j k = D i j k + p^(m+1) • C i j k
  rw [nsmul_eq_mul,Nat.cast_pow,← hC,add_sub_cancel]

def finiteImage (b t m : ℕ) (P : Base p N) (z : Tuple) :=
  ∃ C : Residues p b m N, Presents b t m (lifted P (standard C)) z

section Truncate
variable {K R : I → Type} [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] (f : Family p S N (Strip b N (ZMod p)) (Coeff p b N) K R)
    (A : f.Sampling)

include A in
omit [Nonempty N] [NeZero b] [NeZero t] [Fintype I] in
theorem bounded (P : Base p N) (pairing : Match b t w P f.observed encode) (z : Tuple) :
    image b t m P z ↔ finiteImage b t m P z := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨D,e⟩ := representatives m B
    obtain ⟨y,hy,_⟩ := pairing.1 (standard (truncate m B))
    obtain ⟨r,hr,_⟩ := f.orbit_tuple A.nz A.d A.start A.inj m (standard (truncate m B))
    have obs (i : I) : f.observed B i (r i) := by
      exact (congrArg (fun M => f.observed M i (r i)) e).mpr
        ((observed_congr _ _ _ _ _).mpr (hr i))
    have same := (pairing.2 B _ r r z y obs hr h hy).mpr rfl
    exact ⟨truncate m B,same.symm ▸ hy⟩
  · exact fun ⟨C,h⟩ => ⟨standard C,h⟩

end Truncate

def Certifies (p b t w : ℕ) [Fact p.Prime] [NeZero b] [NeZero t] (P : Base p N)
    (u v : S → Bool) (hu : ∀ a, p ≠ 2 → u a = false) (hv : ∀ a, p ≠ 2 → v a = false)
    (encode : (I → LiftChoice S m) → List (Rec m)) (count : ℕ) : Prop :=
  Nat.card {z // finiteImage b t m P z} = count ∧
  (∀ z, image b t m P z ↔ finiteImage b t m P z) ∧
  let hp := (Fact.out : p.Prime)
  ∃ T : Tower p,
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain hp
    ∃ g : Representatives p b t I T.Limit (T.R 1), g.red = T.red ∧
      g.incl = T.incl hp ∧ g.d = (fun _ => w) ∧ Covers g (reduced hp T P) ∧
      Match b t w P ((g.signed u v hu hv).strip P).observed encode

variable [Fintype S] [Nonempty S]

theorem certify (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) (hw : 0 < w)
    {free total ordered count : ℕ} (pos : 0 < free) (P : Base p N)
    (inj : Injective fun s => (u s,v s)) (all : allSigns p u v)
    (size : p^(b*Fintype.card N*Fintype.card N) = free * (p^w)^Fintype.card I)
    {records : List (List (Rec m))} (chart : Chart (p^w) encode records)
    (layout : Layout w u v encode)
    (totals : rowTotals w (p^w) (Fintype.card S) free records = (total,ordered,count))
    (build : ∀ (K : Type) [Field K] [CharP K p] (φ : Integral p →+* K),
      Roots K b → Nonempty (Seed p b t w I K (mapSymbol φ (Signed.returnSymbol P).det))) :
    Certifies p b t w P u v hu hv encode count := by
  let hp := (Fact.out : p.Prime)
  obtain ⟨T,⟨Z⟩,⟨W⟩⟩ := Tower.exists_grid hp hb ht
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain hp
  obtain ⟨s⟩ := build _ (T.red.comp (T.incl hp)) Z
  obtain ⟨g,hr,hi,deg,_,_,cover,good⟩ := materialize hp hb ht hw T Z W P s
  obtain ⟨_,_,_,A,freq⟩ := actual_law g P u v hu hv deg good inj free size
  have eq : reduced hp T P =
      mapSymbol (T.red.comp (T.incl hp)) (Signed.returnSymbol P).det := det_levels hp T _ 1
  have cv : Covers g (reduced hp T P) := by rw [eq];exact cover
  have test : T.logarithmicTest hp b t (reduced hp T P) := by
    rw [eq]
    intro x y hx hy e
    exact (T.slope_iff hp _ _).mpr (s.reg _ _ hx hy e)
  have main := match_of_grid hp T Z W P test all layout g hr hi deg cv A
  have finite := bounded _ A P main
  refine ⟨?_,finite,T,g,hr,hi,deg,cv,main⟩
  rw [← Nat.card_congr (Equiv.subtypeEquivRight finite)]
  exact (count_image _ A P rfl main chart pos (freq m)).trans (Prod.mk.inj (Prod.mk.inj totals).2).2

theorem all_binary : allSigns 2 (S := Sign) Prod.fst Prod.snd :=
  fun a b _ => ⟨(a,b),rfl,rfl⟩

theorem all_plain : allSigns 3 plain plain :=
  fun _ _ h => ⟨(),(h (by decide)).1.symm,(h (by decide)).2.symm⟩

theorem first_lists : Certifies 2 3 3 2 firstP Prod.fst Prod.snd binaryX binaryY
    (firstCode (m := 2)) 12 := by
  refine certify (by decide) (by decide) (by decide) (by decide : 0 < 2) _
    (fun _ _ h => h) all_binary (by decide) chart_single single_layout lift_rows.1 ?_
  intro K _ _ φ Z
  rw [first_reduction]
  exact plus_seed (by decide) (by decide) Z exponents3

theorem second_lists : Certifies 2 7 7 3 firstP Prod.fst Prod.snd binaryX binaryY
    (pairCode (m := 1)) 45 := by
  refine certify (by decide) (by decide) (by decide) (by decide : 0 < 2) _
    (fun _ _ h => h) all_binary (by decide) chart_pair pair_layout lift_rows.2.1 ?_
  intro K _ _ φ Z
  rw [first_reduction]
  exact plus_seed (by decide) (by decide) Z exponents7

theorem third_lists : Certifies 3 4 8 2 thirdP plain plain plain3 plain3
    (thirdCode (m := 1)) 3 := by
  refine certify (by decide) (by decide) (by decide) (by decide : 0 < 9) _
    (fun _ _ _ => Subsingleton.elim _ _) all_plain (by decide)
    chart_plain third_layout lift_rows.2.2.1 ?_
  intro K _ _ φ Z
  rw [third_reduction]
  exact third_seed Z

theorem fourth_lists : Certifies 2 3 3 2 fourthP Prod.fst Prod.snd binaryX binaryY
    (pairCode (m := 0)) 10 := by
  refine certify (by decide) (by decide) (by decide) (by decide : 0 < 256) _
    (fun _ _ h => h) all_binary (by decide) chart_pair pair_layout lift_rows.2.2.2 ?_
  intro K _ _ φ Z
  rw [fourth_reduction]
  obtain ⟨s,_⟩ := fourth_seed Z
  exact ⟨s⟩

/-- The last column of the lift table for the original return matrices.
The parameters are b, t, and N-2. The input coefficient rings are
ZMod (p^(N-1)), and each of the four Smith lists uses cap s+r+N. -/
theorem full_lists :
    Nat.card {z // finiteImage 3 3 2 firstP z} = 12 ∧
    Nat.card {z // finiteImage 7 7 1 firstP z} = 45 ∧
    Nat.card {z // finiteImage 4 8 1 thirdP z} = 3 ∧
    Nat.card {z // finiteImage 3 3 0 fourthP z} = 10 :=
  ⟨first_lists.1,second_lists.1,third_lists.1,fourth_lists.1⟩

end
end Ducci.LiftLists
