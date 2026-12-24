module

public import Ducci

@[expose] public section
namespace Ducci

noncomputable section
open PowerSeries Function

namespace Grid

/-! The prime-to-p part of a cycle.  Invertibility uses unit differences of
the lifted roots, so no division by the entire cycle length is required. -/

structure Roots (R : Type*) [CommRing R] (b : ℕ) where
  val : Fin b → R
  pow_eq_one : ∀ i, val i ^ b = 1
  separated : ∀ i j, i ≠ j → IsUnit (val i - val j)

variable {R : Type*} [CommRing R] {b q : ℕ}

def Roots.map {S : Type*} [CommRing S] (f : R →+* S) (z : Roots R b) : Roots S b where
  val i := f (z.val i)
  pow_eq_one i := by rw [← map_pow,z.pow_eq_one,map_one]
  separated i j h := by rw [← map_sub]; exact (z.separated i j h).map f

section Tame
variable [NeZero b] (z : Roots R b)

def tame : (ZMod b → R) →+ (Fin b → R) where
  toFun x j := ∑ i : ZMod b, z.val j ^ i.val * x (-i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]

theorem tame_shift (x : ZMod b → R) (j : Fin b) :
    tame z (fun i => x (i+1)) j = z.val j * tame z x j := by
  have wrap (n : ℕ) : z.val j ^ (n%b) = z.val j ^ n := by
    calc
      _ = z.val j ^ (n%b) * (z.val j ^ b)^(n/b) := by rw [z.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
  have succ (i : ZMod b) : z.val j ^ (i+1).val = z.val j * z.val j ^ i.val := by
    rw [show i+1 = (↑(i.val+1):ZMod b) by simp,ZMod.val_natCast,wrap,pow_succ']
  let f := fun i : ZMod b => z.val j ^ i.val * x (-i+1)
  change (∑ i, f i) = z.val j * ∑ i : ZMod b, z.val j ^ i.val * x (-i)
  rw [← Equiv.sum_comp (Equiv.addRight (1:ZMod b)) f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change z.val j ^ (i+1).val * x (-(i+1)+1) = _
  rw [show -(i+1)+1 = -i by ring,succ,mul_assoc]

theorem tame_scale (x : ZMod b → R) (c : R) (j : Fin b) :
    tame z (fun i => c*x i) j = c * tame z x j := by
  change (∑ i : ZMod b, z.val j ^ i.val * (c*x (-i))) =
    c * ∑ i : ZMod b, z.val j ^ i.val * x (-i)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tame_basis (j : Fin b) (v : R) (s : Finset (Fin b)) :
    ∃ x, tame z x j = v ∧ ∀ k ∈ s, j ≠ k → tame z x k = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    refine ⟨fun i => if i = 0 then v else 0,?_,by simp⟩
    change (∑ i : ZMod b, z.val j ^ i.val * (if -i=0 then v else 0)) = _
    simp
  | @insert k s _ ih =>
    by_cases h : j = k
    · obtain ⟨x,hx,hz⟩ := ih v
      subst k
      exact ⟨x,hx,by simpa using hz⟩
    obtain ⟨u,hu⟩ := (z.separated j k h).exists_right_inv
    obtain ⟨x,hx,hz⟩ := ih (u*v)
    let y := (fun i => x (i+1)) - (fun i => z.val k * x i)
    have action (l : Fin b) : tame z y l = (z.val l - z.val k) * tame z x l := by
      unfold y
      rw [map_sub,Pi.sub_apply,tame_shift,tame_scale,sub_mul]
    refine ⟨y,by rw [action,hx,← mul_assoc,hu,one_mul],?_⟩
    intro l hl ne
    rcases Finset.mem_insert.mp hl with rfl | hl
    · rw [action,sub_self,zero_mul]
    · rw [action,hz l hl ne,mul_zero]

theorem tame_bijective [Finite R] : Bijective (tame z) := by
  rw [Nat.bijective_iff_surjective_and_card]
  refine ⟨?_,by rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,
    Nat.card_eq_fintype_card (α := ZMod b),ZMod.card]⟩
  intro v
  choose x hx hz using fun j => tame_basis z j (v j) Finset.univ
  refine ⟨∑ j, x j,?_⟩
  rw [map_sum]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · exact hx j
  · exact fun k _ h => hz k j (Finset.mem_univ _) h
  · simp

end Tame

section One
variable [NeZero b] [NeZero q]

def slice (h : Nat.Coprime b q) :
    (ZMod (b*q) → R) ≃ (ZMod q → ZMod b → R) where
  toFun x i j := x ((ZMod.chineseRemainder h).symm (j,i))
  invFun y n := y ((ZMod.chineseRemainder h) n).2 ((ZMod.chineseRemainder h) n).1
  left_inv x := by funext n; simp
  right_inv y := by funext i j; simp

variable (z : Roots R b) (h : Nat.Coprime b q)

def splitCycle :
    (ZMod (b*q) → R) →+ (Fin b → CyclicBlock R q) where
  toFun x j := siteMap R q (fun i => tame z (slice h x i) j)
  map_zero' := by
    funext j
    change siteMap R q (fun _ => tame z 0 j) = 0
    rw [map_zero,Pi.zero_apply]
    exact map_zero (siteMap R q)
  map_add' x y := by
    funext j
    change siteMap R q (fun i => tame z (slice h x i + slice h y i) j) =
      siteMap R q (fun i => tame z (slice h x i) j) + siteMap R q (fun i => tame z (slice h y i) j)
    simp only [map_add,Pi.add_apply]
    exact map_add (siteMap R q) (fun i => tame z (slice h x i) j)
      (fun i => tame z (slice h y i) j)

theorem splitCycle_shift (x : ZMod (b*q) → R) (j : Fin b) :
    splitCycle z h (fun i => x (i+1)) j =
    (constantIn (cycleRel R q) (z.val j) * cycleRoot R q) * splitCycle z h x j := by
  have e (i : ZMod q) : slice h (fun l => x (l+1)) i = fun k => slice h x (i+1) (k+1) := by
    funext k
    change x ((ZMod.chineseRemainder h).symm (k,i)+1) =
      x ((ZMod.chineseRemainder h).symm (k+1,i+1))
    rw [show (k+1,i+1) = (k,i)+(1:ZMod b × ZMod q) from rfl,map_add,map_one]
  let y := fun i => tame z (slice h x i) j
  change siteMap R q (fun i => tame z (slice h (fun l => x (l+1)) i) j) =
    _ * siteMap R q y
  simp only [e,tame_shift]
  rw [site_scale (z.val j) (fun i => y (i+1)),site_shift,mul_assoc]

theorem splitCycle_scale (x : ZMod (b*q) → R) (c : R) (j : Fin b) :
    splitCycle z h (fun i => c*x i) j =
    constantIn (cycleRel R q) c * splitCycle z h x j := by
  change siteMap R q (fun i => tame z (fun k => c * slice h x i k) j) =
    _ * siteMap R q (fun i => tame z (slice h x i) j)
  simp only [tame_scale]
  exact site_scale c (fun i => tame z (slice h x i) j)

theorem splitCycle_bijective [Finite R] {p a : ℕ} (nil : (p:R)^a = 0)
    (ord : InitialOrder (p:R) q (cycleRel R q)) :
    Bijective (splitCycle z h) := by
  let e := ((slice (R := R) h).trans (Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (tame_bijective z)))).trans
    ((Equiv.piComm (fun (_ : ZMod q) (_ : Fin b) => R)).trans
      (Equiv.arrowCongr (Equiv.refl _) (Equiv.ofBijective _ (site_bijective nil ord))))
  exact e.bijective

end One

abbrev Array2 (R : Type*) (n d : ℕ) := ZMod d → ZMod n → R
abbrev Block (R : Type*) [CommRing R] (q l : ℕ) := CyclicBlock (CyclicBlock R q) l
abbrev Symbol2 (R : Type*) [CommRing R] := Polynomial (Polynomial R)
abbrev Charts (b t : ℕ) := Fin b × Fin t

section Two
variable {t l : ℕ} [NeZero b] [NeZero q] [NeZero t] [NeZero l]
  (z : Roots R b) (w : Roots R t) (h : Nat.Coprime b q) (k : Nat.Coprime t l)

def intoX (R : Type*) [CommRing R] (q : ℕ) : R →+* CyclicBlock R q :=
  constantIn (cycleRel R q)

def intoY (R : Type*) [CommRing R] (q l : ℕ) : CyclicBlock R q →+* Block R q l :=
  constantIn (cycleRel (CyclicBlock R q) l)

def split :
    Array2 R (b*q) (t*l) →+ (Charts b t → Block R q l) where
  toFun x u := splitCycle (w.map (intoX R q)) k
    (fun i => splitCycle z h (x i) u.1) u.2
  map_zero' := by
    funext u
    change splitCycle (w.map (intoX R q)) k (fun _ => splitCycle z h 0 u.1) u.2 = 0
    rw [map_zero,Pi.zero_apply]
    exact congrFun (map_zero (splitCycle (w.map (intoX R q)) k)) _
  map_add' x y := by
    funext u
    change splitCycle (w.map (intoX R q)) k
      (fun i => splitCycle z h (x i + y i) u.1) u.2 = _
    simp only [map_add,Pi.add_apply]
    exact congrFun (map_add (splitCycle (w.map (intoX R q)) k)
      (fun i => splitCycle z h (x i) u.1) (fun i => splitCycle z h (y i) u.1)) _

theorem split_bijective [Finite R] {p a : ℕ} (hp : p.Prime) (nil : (p:R)^a = 0)
    (s r : ℕ) [NeZero (p^s)] [NeZero (p^r)]
    (h : Nat.Coprime b (p^s)) (k : Nat.Coprime t (p^r)) :
    Bijective (split z w h k) := by
  have _ := cycle_finite hp nil s
  let e := Equiv.ofBijective _ (splitCycle_bijective z h nil
    (show InitialOrder (p:R) (p^s) (cycleRel R (p^s)) from iter_order hp nil s))
  let f := Equiv.ofBijective _ (splitCycle_bijective (w.map (intoX R (p^s))) k
    (cycle_nil nil) (show InitialOrder (p:CyclicBlock R (p^s)) (p^r)
    (cycleRel (CyclicBlock R (p^s)) (p^r)) from iter_order hp (cycle_nil nil) r))
  let g := ((Equiv.arrowCongr (Equiv.refl (ZMod (t*p^r))) e).trans
    (Equiv.piComm (fun _ _ => CyclicBlock R (p^s)))).trans
    ((Equiv.arrowCongr (Equiv.refl (Fin b)) f).trans (Equiv.curry _ _ _).symm)
  exact g.bijective

def localX (q l : ℕ) (x : R) : Block R q l :=
  intoY R q l (intoX R q x * cycleRoot R q)

def localY (q l : ℕ) (y : R) : Block R q l :=
  intoY R q l (intoX R q y) * cycleRoot (CyclicBlock R q) l

def localC (R : Type*) [CommRing R] (q l : ℕ) : R →+* Block R q l :=
  (intoY R q l).comp (intoX R q)

variable (x : Array2 R (b*q) (t*l)) (u : Charts b t)

theorem split_shiftX :
    split z w h k (fun i j => x i (j+1)) u =
      localX q l (z.val u.1) * split z w h k x u := by
  change splitCycle (w.map (intoX R q)) k
    (fun i => splitCycle z h (fun j => x i (j+1)) u.1) u.2 = _
  simp only [splitCycle_shift]
  exact splitCycle_scale (w.map (intoX R q)) k (fun i => splitCycle z h (x i) u.1)
    (intoX R q (z.val u.1) * cycleRoot R q) u.2

theorem split_shiftY :
    split z w h k (fun i => x (i+1)) u =
      localY q l (w.val u.2) * split z w h k x u := by
  exact splitCycle_shift (w.map (intoX R q)) k (fun i => splitCycle z h (x i) u.1) u.2

theorem split_scale (c : R) :
    split z w h k (fun i j => c * x i j) u =
      localC R q l c * split z w h k x u := by
  change splitCycle (w.map (intoX R q)) k
    (fun i => splitCycle z h (fun j => c * x i j) u.1) u.2 = _
  simp only [splitCycle_scale]
  rfl

theorem split_translate (m n : ℕ) :
    split z w h k (fun i j => x (i+n) (j+m)) u =
      localX q l (z.val u.1)^m * (localY q l (w.val u.2)^n * split z w h k x u) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,add_zero,pow_zero,one_mul]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc (localY q l (w.val u.2)),← ih,← split_shiftY]
      simp only [Nat.cast_succ,add_assoc,add_comm (1:ZMod (t*l))]
  | succ m ih =>
    rw [pow_succ',mul_assoc (localX q l (z.val u.1)),← ih,← split_shiftX]
    simp only [Nat.cast_succ,add_assoc,add_comm (1:ZMod (b*q))]

end Two

/-- Polynomial X acts by the spatial forward shift, Y by the time forward shift.
The inner polynomial variable is X, and the outer one is Y. -/
def act {n d : ℕ} (P : Symbol2 R) (x : Array2 R n d) : Array2 R n d :=
  P.sum fun j f => f.sum fun i c => fun t a => c * x (t+j) (a+i)

/-- Substitute X = ζ(1+x) and Y = ηT, keeping T as a polynomial variable. -/
def normalize (ζ η : R) : Symbol2 R →+* Polynomial (PowerSeries R) :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C ζ * (1+X))))
    (Polynomial.C (PowerSeries.C η) * Polynomial.X)

def evalBlock (q l : ℕ) (ζ η : R) : Symbol2 R →+* Block R q l :=
  (timeEval (CyclicBlock R q) l).comp ((spatialEval R q).comp (normalize ζ η))

theorem evalBlock_explicit (q l : ℕ) (ζ η : R) :
    evalBlock q l ζ η =
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (localC R q l) (localX q l ζ)) (localY q l η) := by
  have ec (f : PowerSeries R) :
      timeEval (CyclicBlock R q) l (spatialEval R q (Polynomial.C f)) =
        intoY R q l (blockMap (cycleRel R q) f) := by
    change timeEval (CyclicBlock R q) l ((Polynomial.C f).map _) = _
    rw [Polynomial.map_C,timeEval_C]
    rfl
  apply Polynomial.ringHom_ext
  · intro f
    simp only [evalBlock,normalize,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]
    rw [ec]
    have E : (intoY R q l).comp ((blockMap (cycleRel R q)).comp
        (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C ζ * (1+X)))) =
        Polynomial.eval₂RingHom (localC R q l) (localX q l ζ) := by
      apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
        rfl
      · simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,map_mul]
        rw [← map_mul]
        rfl
    exact DFunLike.congr_fun E f
  · simp only [evalBlock,normalize,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X,map_mul,ec]
    change _ * timeEval (CyclicBlock R q) l (Polynomial.X.map (blockMap (cycleRel R q))) = _
    rw [Polynomial.map_X,timeEval_X]
    rfl

section Action
variable {t l : ℕ} [NeZero b] [NeZero q] [NeZero t] [NeZero l]
  (z : Roots R b) (w : Roots R t) (h : Nat.Coprime b q) (k : Nat.Coprime t l)

theorem split_act (P : Symbol2 R) (x : Array2 R (b*q) (t*l)) (u : Charts b t) :
    split z w h k (act P x) u =
    evalBlock q l (z.val u.1) (w.val u.2) P * split z w h k x u := by
  rw [evalBlock_explicit]
  simp only [act,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum,Polynomial.sum_def,
    map_sum,Finset.sum_apply]
  rw [Finset.sum_mul (a := split z w h k x u)]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_mul (a := localY q l (w.val u.2)^n), Finset.sum_mul (a := split z w h k x u)]
  apply Finset.sum_congr rfl
  intro m _
  rw [split_scale z w h k (fun i j => x (i+n) (j+m)),split_translate]
  rw [mul_assoc _ _ (split z w h k x u),mul_assoc (localC R q l ((P.coeff n).coeff m))]

variable {I : Type*} [Fintype I] [DecidableEq I]

def matrixAct {n d : ℕ} (A : Matrix I I (Symbol2 R)) (x : I → Array2 R n d) :
    I → Array2 R n d := fun i => ∑ j, act (A i j) (x j)

def globalCount (n d : ℕ) (A : Matrix I I (Symbol2 R)) :=
  Nat.card {x : I → Array2 R n d // matrixAct A x = 0}

def chartMatrix (z : Roots R b) (w : Roots R t) (A : Matrix I I (Symbol2 R)) (u : Charts b t) :=
  (normalize (z.val u.1) (w.val u.2)).mapMatrix A

def localMatrix (q l : ℕ) (A : Matrix I I (Polynomial (PowerSeries R))) :=
  (timeEval (CyclicBlock R q) l).mapMatrix ((spatialEval R q).mapMatrix A)

/-- Explicit conjugacy for the matrix, before restricting to its kernel. -/
theorem split_matrix (A : Matrix I I (Symbol2 R)) (x : I → Array2 R (b*q) (t*l))
    (u : Charts b t) :
    (fun i => split z w h k (matrixAct A x i) u) =
    (localMatrix q l (chartMatrix z w A u)).mulVec (fun j => split z w h k (x j) u) := by
  funext i
  simp only [matrixAct,map_sum,Finset.sum_apply,split_act]
  rfl

def kernelEquiv (A : Matrix I I (Symbol2 R)) (bij : Bijective (split z w h k)) :
    {x : I → Array2 R (b*q) (t*l) // matrixAct A x = 0} ≃
      ((u : Charts b t) → {y // (localMatrix q l (chartMatrix z w A u)).mulVec y = 0}) := by
  let e := (Equiv.arrowCongr (Equiv.refl I) (Equiv.ofBijective _ bij)).trans
    (Equiv.piComm (fun _ _ => Block R q l))
  refine (Equiv.subtypeEquiv e ?_).trans Equiv.subtypePiEquivPi
  intro x
  change matrixAct A x = 0 ↔ ∀ u, (localMatrix q l (chartMatrix z w A u)).mulVec
    (fun j => split z w h k (x j) u) = 0
  simp only [← split_matrix]
  constructor
  · intro ex u
    simp [ex]
    rfl
  · intro ex
    funext i
    apply bij.1
    funext u
    rw [Pi.zero_apply,map_zero]
    exact congrFun (ex u) i

theorem global_count_split [Finite R] {p a : ℕ} (hp : p.Prime) (nil : (p:R)^a = 0)
    (s r : ℕ) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (A : Matrix I I (Symbol2 R)) :
    globalCount (b*p^s) (t*p^r) A =
      ∏ u : Charts b t, shiftBlockCount (p^s) (p^r) (chartMatrix z w A u) := by
  let _ : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold globalCount
  rw [Nat.card_congr (kernelEquiv z w (hb.pow_right s) (ht.pow_right r) A
    (split_bijective z w hp nil s r _ _)),Nat.card_pi]
  rfl

end Action

/-! Descent of kernel counts along a finite free coefficient extension.
An additive coordinate system over a prime-power residue ring automatically
intertwines all scalars from the base ring. -/
section Descent
variable {n d m f : ℕ}

def mapSymbol {S : Type*} [CommRing S] (φ : R →+* S) : Symbol2 R →+* Symbol2 S :=
  Polynomial.mapRingHom (Polynomial.mapRingHom φ)

def component (e : R ≃+ (Fin f → ZMod m)) (i : Fin f) :
    Array2 R n d →+ Array2 (ZMod m) n d where
  toFun x t a := e (x t a) i
  map_zero' := by funext t a; simp
  map_add' x y := by funext t a; simp

variable [NeZero m] (φ : ZMod m →+* R) (e : R ≃+ (Fin f → ZMod m))

theorem component_scalar (c : ZMod m) (x : R) (i : Fin f) :
    e (φ c*x) i = c * e x i := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c,map_natCast,← nsmul_eq_mul,map_nsmul]
  rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_zmod_val]

theorem component_act (P : Symbol2 (ZMod m)) (x : Array2 R n d) (i : Fin f) :
    component e i (act (mapSymbol φ P) x) = act P (component e i x) := by
  unfold act mapSymbol
  simp only [Polynomial.coe_mapRingHom]
  rw [Polynomial.sum_eq_of_subset _ _
    (Polynomial.support_map_subset (Polynomial.mapRingHom φ) P)]
  · rw [map_sum,Polynomial.sum_def]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.coeff_map,Polynomial.coe_mapRingHom]
    rw [Polynomial.sum_eq_of_subset _ _ (Polynomial.support_map_subset φ (P.coeff j))]
    · rw [map_sum,Polynomial.sum_def]
      apply Finset.sum_congr rfl
      intro k _
      rw [Polynomial.coeff_map]
      funext a t
      exact component_scalar φ e _ _ i
    · intro k
      funext a t
      simp
  · intro j
    simp

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem component_matrix (A : Matrix I I (Symbol2 (ZMod m))) (x : I → Array2 R n d) (i : Fin f) :
    (fun j => component e i (matrixAct ((mapSymbol φ).mapMatrix A) x j)) =
    matrixAct A (fun j => component e i (x j)) := by
  funext j
  simp only [matrixAct,map_sum,RingHom.mapMatrix_apply,Matrix.map_apply,component_act]

def componentEquiv :
    (I → Array2 R n d) ≃ (Fin f → I → Array2 (ZMod m) n d) where
  toFun x i j := component e i (x j)
  invFun y j a t := e.symm (fun i => y i j a t)
  left_inv x := by
    funext j a t
    exact e.symm_apply_apply _
  right_inv y := by
    funext i j a t
    exact congrFun (e.apply_symm_apply (fun k => y k j a t)) _

include e in
theorem global_count_descent (n d : ℕ) (A : Matrix I I (Symbol2 (ZMod m))) :
    globalCount n d ((mapSymbol φ).mapMatrix A) = (globalCount n d A)^f := by
  let g := componentEquiv (I := I) (n := n) (d := d) e
  let B := (mapSymbol φ).mapMatrix A
  have eq (x : I → Array2 R n d) :
      matrixAct B x = 0 ↔ ∀ i, matrixAct A (g x i) = 0 := by
    rw [← g.injective.eq_iff (a := matrixAct B x),funext_iff]
    apply forall_congr'
    intro i
    change (fun j => component e i (matrixAct B x j)) = (fun j => component e i 0) ↔ _
    rw [map_zero,component_matrix]
    rfl
  unfold globalCount
  rw [Nat.card_congr ((Equiv.subtypeEquiv g eq).trans
    (Equiv.subtypePiEquivPi (p := fun (_ : Fin f) (y : I → Array2 (ZMod m) n d) =>
      matrixAct A y = 0))),Nat.card_pi]
  simp

end Descent

section Naturality
variable {S T : Type*} [CommRing S] [CommRing T]

theorem mapSymbol_comp (f : R →+* S) (g : S →+* T) (P : Symbol2 R) :
    mapSymbol g (mapSymbol f P) = mapSymbol (g.comp f) P := by
  have eq : (Polynomial.mapRingHom g).comp (Polynomial.mapRingHom f) =
      Polynomial.mapRingHom (g.comp f) := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_map]
  simp only [mapSymbol,Polynomial.coe_mapRingHom,Polynomial.map_map,eq]

theorem normalize_map (f : R →+* S) (ζ η : R) (P : Symbol2 R) :
    (normalize ζ η P).map (PowerSeries.map f) =
      normalize (f ζ) (f η) (mapSymbol f P) := by
  have inner : (PowerSeries.map f).comp
      (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C ζ * (1+X))) =
      (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C (f ζ) * (1+X))).comp
        (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom,Polynomial.map_C,map_C]
    · simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
        Polynomial.coe_mapRingHom,Polynomial.map_X,map_mul,map_C,map_add,map_one,map_X]
  have outer : (Polynomial.mapRingHom (PowerSeries.map f)).comp (normalize ζ η) =
      (normalize (f ζ) (f η)).comp (mapSymbol f) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,normalize,Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C,Polynomial.coe_mapRingHom,Polynomial.map_C,mapSymbol]
      exact congrArg Polynomial.C (DFunLike.congr_fun inner c)
    · simp only [RingHom.comp_apply,normalize,Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X,Polynomial.coe_mapRingHom,Polynomial.map_X,mapSymbol,
        Polynomial.map_mul,Polynomial.map_C,map_C]
  exact DFunLike.congr_fun outer P

def scalarIn {p a : ℕ} (nil : (p:R)^a = 0) : ZMod (p^a) →+* R :=
  ZMod.castHom (ringChar.dvd (by rw [Nat.cast_pow,nil] : ((p^a:ℕ):R) = 0)) R

theorem scalarIn_comp {p a : ℕ} (hp : 0 < p) (src : (p:R)^(a+1) = 0) (dst : (p:S)^a = 0)
    (f : R →+* S) :
    f.comp (scalarIn src) = (scalarIn dst).comp (primeDrop p a) := by
  have _ : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne'⟩
  ext1 x
  rw [← ZMod.natCast_zmod_val x,map_natCast,map_natCast]

end Naturality

section Lifting
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f : ℕ}
  {π : ∀ a, R (a+1) →+* R a} (dr : ∀ a, DigitDrop p a f (π a)) (hp : p.Prime)
  (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)

include dr hp hf field

theorem lift_isUnit {a : ℕ} {x : R (a+2)} (h : IsUnit (π (a+1) x)) :
    IsUnit x := by
  obtain ⟨_,loc⟩ := tower_level dr hp hf field a
  rcases tower_locality dr hp.pos field (a+1) x with u | ⟨y,rfl⟩
  · exact u
  · rw [map_mul,map_natCast] at h
    have small : IsNilpotent (p:R (a+1)) := ⟨_, (dr a).2.2.1⟩
    exact False.elim (small.not_isUnit (IsUnit.mul_iff.mp h).1)

theorem lift_root {a : ℕ} (hb : Nat.Coprime b p) (x : R (a+1)) (hx : x^b = 1) :
    ∃ y : R (a+2), π (a+1) y = x ∧ y^b = 1 := by
  obtain ⟨_,loc⟩ := tower_level dr hp hf field a
  obtain ⟨v,hv⟩ := (dr (a+1)).1 x
  have hvu : IsUnit v := by
    apply lift_isUnit dr hp hf field
    rw [hv]
    have bp : b ≠ 0 := by
      intro h
      subst b
      simp [hp.ne_one] at hb
    exact isUnit_of_mul_isUnit_left (y := x^(b-1)) (by
      rw [← pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero bp),hx]
      exact isUnit_one)
  have hu : IsUnit (b:R (a+2)) := by
    have H := (ZMod.isUnit_iff_coprime b (p^(a+2))).mpr (hb.pow_right _)
    simpa only [map_natCast] using H.map (scalarIn (dr (a+1)).2.2.1)
  have hzero : π (a+1) (v^b-1) = 0 := by rw [map_sub,map_pow,hv,hx,map_one,sub_self]
  have nil : IsNilpotent (v^b-1) := by
    rcases tower_locality dr hp.pos field (a+1) (v^b-1) with u | ⟨y,hy⟩
    · exact False.elim ((u.map (π (a+1))).ne_zero hzero)
    · exact ⟨a+2,by rw [hy,mul_pow,(dr (a+1)).2.2.1,zero_mul]⟩
  let G : Polynomial (R (a+2)) := Polynomial.X^b - 1
  have simple : IsUnit (G.derivative.eval v) := by
    simp only [G,Polynomial.derivative_sub,Polynomial.derivative_X_pow,
      Polynomial.derivative_one,sub_zero,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    exact hu.mul (hvu.pow _)
  obtain ⟨y,⟨u,hy⟩,root⟩ := nilpotent_root G nil v (by simp [G]) simple
  refine ⟨y,?_,by simpa [Polynomial.IsRoot,G,sub_eq_zero] using root⟩
  have H := congrArg (π (a+1)) hy
  rwa [map_sub,map_mul,hzero,zero_mul,hv,sub_eq_zero] at H

theorem lift_roots_step {a : ℕ} (hb : Nat.Coprime b p) (z : Roots (R (a+1)) b) :
    ∃ w : Roots (R (a+2)) b, ∀ i, π (a+1) (w.val i) = z.val i := by
  choose y hy hy' using fun i => lift_root dr hp hf field hb (z.val i) (z.pow_eq_one i)
  refine ⟨⟨y,hy',?_⟩,hy⟩
  intro i j ne
  apply lift_isUnit dr hp hf field
  rw [map_sub,hy,hy]
  exact z.separated i j ne

/-- Lift each residue root through every precision, also defining the zero level. -/
theorem lift_roots (hb : Nat.Coprime b p) (z : Roots (R 1) b) :
    ∃ w : ∀ a, Roots (R a) b, w 1 = z ∧ ∀ a i, π a ((w (a+1)).val i) = (w a).val i := by
  choose step hs using fun (a : ℕ) (u : Roots (R (a+1)) b) =>
    lift_roots_step dr hp hf field hb u
  let seq : ∀ a, Roots (R (a+1)) b := Nat.rec z step
  let w : ∀ a, Roots (R a) b := fun a => match a with
    | 0 => z.map (π 0)
    | a+1 => seq a
  refine ⟨w,rfl,?_⟩
  intro a i
  cases a with
  | zero => rfl
  | succ a => exact hs a (seq a) i

end Lifting

/-! Combine all blocks, including those with invertible determinant. -/
section Profile
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f t : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I]

def baseChart {S : Type*} [CommRing S] {a : ℕ} (nil : (p:S)^a = 0)
    (z : Roots S b) (w : Roots S t) (A : Matrix I I (Symbol2 (ZMod (p^a))))
    (u : Charts b t) :=
  chartMatrix z w ((mapSymbol (scalarIn nil)).mapMatrix A) u

def regularAt {S : Type*} [CommRing S] (p : ℕ) (G : Polynomial (PowerSeries S)) : Prop :=
  constantCoeff (G.eval 1) = 0 →
    constantCoeff (G.derivative.eval 1) ≠ 0 ∧
    ∀ c : S, c = c^p → coeff 1 (G.eval 1) + c * constantCoeff (G.derivative.eval 1) ≠ 0

def contribution {S : Type*} [CommRing S] (p s r a : ℕ) (G : Polynomial (PowerSeries S))
    (z : Option ℕ) : ℕ := by
  classical
  exact if constantCoeff (G.eval 1) = 0 then truncMass a (localEntries p s r z) else 0

theorem one_chart_profile (co : DigitCoordinates p f π e) (hp : p.Prime)
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (reg : regularAt p (A 1).det) (s r : ℕ) :
    ∃ z : Option ℕ,
      (constantCoeff ((A 1).det.eval 1) = 0 → ∀ a : ℕ,
        signedZero p s r (A (a+1)).det ↔ a+1 ≤ z.getD (a+1)) ∧
      (∀ a, shiftBlockCount (p^s) (p^r) (A (a+1)) =
        p^(f * contribution p s r (a+1) (A 1).det z)) := by
  by_cases h : constantCoeff ((A 1).det.eval 1) = 0
  · obtain ⟨z,hz,hc⟩ := signed_matrix_profile co hp hf field A comp h
      (reg h).1 (reg h).2 s r
    exact ⟨z,fun _ => hz,fun a => by simpa [contribution,h] using hc a⟩
  · refine ⟨some 0,fun h' => False.elim (h h'),?_⟩
    intro a
    have unit := tower_unit_at_one (co.drop hp.pos) hp.pos field
      (fun j => constantCoeff ((A j).det.eval 1))
      (origin_compat (π := π) (fun j => (A j).det) comp) h a
    rw [shift_block_unit _ _ _ unit]
    simp [contribution,h]

variable (co : DigitCoordinates p f π e) (hp : p.Prime)
  (z : ∀ a, Roots (R a) b) (w : ∀ a, Roots (R a) t)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))

def charts (a : ℕ) (u : Charts b t) :=
  baseChart (co.drop hp.pos a).nil (z a) (w a) (A a) u

theorem charts_compat
    (hz : ∀ a i, π a ((z (a+1)).val i) = (z a).val i)
    (hw : ∀ a i, π a ((w (a+1)).val i) = (w a).val i)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (u : Charts b t) (a : ℕ) :
    (charts co hp z w A (a+1) u).det.map (PowerSeries.map (π a)) =
      (charts co hp z w A a u).det := by
  unfold charts baseChart chartMatrix
  rw [← RingHom.map_det,← RingHom.map_det,← RingHom.map_det,← RingHom.map_det,
    normalize_map,hz,hw,mapSymbol_comp,scalarIn_comp hp.pos _ (co.drop hp.pos a).nil,
    ← mapSymbol_comp,comp]

variable [NeZero b] [NeZero t]

theorem global_profile_lifts
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (hz : ∀ a i, π a ((z (a+1)).val i) = (z a).val i)
    (hw : ∀ a i, π a ((w (a+1)).val i) = (w a).val i)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (reg : ∀ u, regularAt p (charts co hp z w A 1 u).det) (s r : ℕ) :
    ∃ depth : Charts b t → Option ℕ,
      (∀ u, constantCoeff ((charts co hp z w A 1 u).det.eval 1) = 0 →
        ∀ a : ℕ, signedZero p s r (charts co hp z w A (a+1) u).det ↔
          a+1 ≤ (depth u).getD (a+1)) ∧
      (∀ a, globalCount (b*p^s) (t*p^r) (A (a+1)) =
        p^(∑ u : Charts b t, contribution p s r (a+1) (charts co hp z w A 1 u).det (depth u))) := by
  choose depth hd hc using fun u => one_chart_profile co hp hf field
    (fun a => charts co hp z w A a u) (charts_compat co hp z w A hz hw comp u) (reg u) s r
  refine ⟨depth,hd,?_⟩
  intro a
  have _ := (tower_level (co.drop hp.pos) hp hf field a).1
  have _ : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let nil := (co.drop hp.pos (a+1)).nil
  apply (Nat.pow_left_inj hf.ne').mp
  rw [← global_count_descent (scalarIn nil) (e (a+1)),
    global_count_split (z (a+1)) (w (a+1)) hp nil s r hb ht,
    ← pow_mul,Nat.mul_comm _ f,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl (fun u _ => hc u a)

end Profile

/-! Match the residue test and the signed evaluations with the original symbol. -/
section Evaluation
def theta (ζ : R) : Polynomial R →+* PowerSeries R :=
  Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C ζ * (1+X))

def value (P : Symbol2 R) (ζ η : R) := (P.eval (Polynomial.C η)).eval ζ

theorem theta_C (ζ x : R) : theta ζ (Polynomial.C x) = PowerSeries.C x :=
  Polynomial.eval₂_C _ _

theorem theta_X (ζ : R) : theta ζ Polynomial.X = PowerSeries.C ζ * (1+X) :=
  Polynomial.eval₂_X _ _

theorem theta_zero (ζ : R) (P : Polynomial R) :
    constantCoeff (theta ζ P) = P.eval ζ := by
  have eq : constantCoeff.comp (theta ζ) = Polynomial.evalRingHom ζ := by
    apply Polynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,theta_C]
      change _ = Polynomial.eval ζ (Polynomial.C x)
      simp
    · rw [RingHom.comp_apply,theta_X]
      change _ = Polynomial.eval ζ Polynomial.X
      simp
  exact DFunLike.congr_fun eq P

theorem theta_first (ζ : R) (P : Polynomial R) :
    coeff 1 (theta ζ P) = ζ * P.derivative.eval ζ := by
  induction P using Polynomial.induction_on with
  | C c => simp [theta_C]
  | add f g ih jh => rw [map_add,map_add,ih,jh,Polynomial.derivative_add,Polynomial.eval_add,mul_add]
  | monomial n c ih =>
    generalize h : Polynomial.C c * Polynomial.X ^ n = f at ih
    rw [pow_succ,← mul_assoc,h,map_mul,coeff_one_mul,ih,theta_zero,theta_X,
      Polynomial.derivative_mul,Polynomial.derivative_X,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one]
    simp [coeff_C_mul,theta_zero]
    ring

theorem normalize_comp (ζ η : R) (P : Symbol2 R) :
    normalize ζ η P = (P.map (theta ζ)).comp
      (Polynomial.C (PowerSeries.C η) * Polynomial.X) := by
  have eq : normalize ζ η =
      (Polynomial.compRingHom (Polynomial.C (PowerSeries.C η) * Polynomial.X)).comp
        (Polynomial.mapRingHom (theta ζ)) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp only [normalize,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom,Polynomial.map_C]
      change Polynomial.C (theta ζ x) = (Polynomial.C (theta ζ x)).comp _
      rw [Polynomial.C_comp]
    · simp only [normalize,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
        Polynomial.coe_mapRingHom,Polynomial.map_X]
      change _ = Polynomial.X.comp _
      rw [Polynomial.X_comp]
  exact DFunLike.congr_fun eq P

theorem normalize_eval (ζ η δ : R) (P : Symbol2 R) :
    (normalize ζ η P).eval (PowerSeries.C δ) =
      theta ζ (P.eval (Polynomial.C (η*δ))) := by
  rw [normalize_comp,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,← map_mul,← theta_C ζ,Polynomial.eval_map_apply]

theorem normalize_origin (ζ η : R) (P : Symbol2 R) :
    constantCoeff ((normalize ζ η P).eval 1) = value P ζ η := by
  simpa only [map_one,mul_one,value,theta_zero] using
    congrArg constantCoeff (normalize_eval ζ η 1 P)

theorem normalize_dx (ζ η : R) (P : Symbol2 R) :
    coeff 1 ((normalize ζ η P).eval 1) =
      ζ * (P.eval (Polynomial.C η)).derivative.eval ζ := by
  simpa only [map_one,mul_one,theta_first] using congrArg (coeff 1) (normalize_eval ζ η 1 P)

theorem normalize_dy (ζ η : R) (P : Symbol2 R) :
    constantCoeff ((normalize ζ η P).derivative.eval 1) =
      η * value P.derivative ζ η := by
  rw [normalize_comp,Polynomial.derivative_comp,Polynomial.derivative_C_mul,
    Polynomial.derivative_X,mul_one,Polynomial.derivative_map,← normalize_comp,
    Polynomial.eval_mul,Polynomial.eval_C,map_mul,normalize_origin,constantCoeff_C]

theorem theta_negative {a : ℕ} (nil : (2:R)^a = 0) (ζ : R) (P : Polynomial R) :
    X+2 ∣ theta ζ P ↔ P.eval (-ζ) = 0 := by
  have close : X+2 ∣ theta ζ P - PowerSeries.C (P.eval (-ζ)) := by
    have h := map_dvd (theta ζ) (Polynomial.X_sub_C_dvd_sub_C_eval (a := -ζ) (p := P))
    rw [map_sub,map_sub,theta_C,theta_C,theta_X,map_neg] at h
    exact (show X+2 ∣ PowerSeries.C ζ * (1+X) - -PowerSeries.C ζ from
      ⟨PowerSeries.C ζ,by ring⟩).trans h
  exact ⟨fun h => (sample_unique nil _).unique close (by simpa using h),
    fun h => by simpa [h] using close⟩

theorem positive_test (ζ η δ : R) (P : Symbol2 R) :
    X ∣ (normalize ζ η P).eval (PowerSeries.C δ) ↔ value P ζ (η*δ) = 0 := by
  rw [X_dvd_iff,normalize_eval,theta_zero]
  rfl

theorem negative_test {a : ℕ} (nil : (2:R)^a = 0) (ζ η δ : R) (P : Symbol2 R) :
    X+2 ∣ (normalize ζ η P).eval (PowerSeries.C δ) ↔ value P (-ζ) (η*δ) = 0 := by
  rw [normalize_eval,theta_negative nil]
  rfl

def signedValueZero (p s r : ℕ) (P : Symbol2 R) (ζ η : R) : Prop :=
  (value P ζ η = 0) ∨
    (p = 2 ∧ 0 < r ∧ value P ζ (-η) = 0) ∨
    (p = 2 ∧ 0 < s ∧ value P (-ζ) η = 0) ∨
    (p = 2 ∧ 0 < s ∧ 0 < r ∧ value P (-ζ) (-η) = 0)

theorem signed_value_iff {p a : ℕ} (nil : (p:R)^a = 0) (s r : ℕ) (ζ η : R) (P : Symbol2 R) :
    signedZero p s r (normalize ζ η P) ↔ signedValueZero p s r P ζ η := by
  have pp := positive_test ζ η 1 P
  have pn := positive_test ζ η (-1) P
  simp only [map_neg,map_one,mul_neg,mul_one] at pp pn
  by_cases h : p = 2
  · subst p
    have nil' : (2:R)^a = 0 := by simpa using nil
    have np := negative_test nil' ζ η 1 P
    have nn := negative_test nil' ζ η (-1) P
    simp only [map_neg,map_one,mul_neg,mul_one] at np nn
    cases s <;> cases r <;> simp [signedZero,signedValueZero,pp,pn,np,nn,or_assoc]
  · simp [signedZero,signedValueZero,h,pp]

/-- The second logarithmic derivative must be nonzero. Independence over the
prime field is then the absence of a relation with Frobenius-fixed slope. -/
def independentAt (p : ℕ) (P : Symbol2 R) (ζ η : R) : Prop :=
  value P ζ η = 0 →
    η * value P.derivative ζ η ≠ 0 ∧
    ∀ c : R, c = c^p →
      ζ * (P.eval (Polynomial.C η)).derivative.eval ζ + c * (η * value P.derivative ζ η) ≠ 0

theorem regular_normalize (p : ℕ) (P : Symbol2 R) (ζ η : R) :
    regularAt p (normalize ζ η P) ↔ independentAt p P ζ η := by
  simp only [regularAt,normalize_origin,normalize_dy,normalize_dx,independentAt]

end Evaluation

section Theorem
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f t : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I]
  (co : DigitCoordinates p f π e) (hp : p.Prime)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))

def detAt (a : ℕ) := mapSymbol (scalarIn (co.drop hp.pos a).nil) (A a).det

theorem charts_det (z : ∀ a, Roots (R a) b) (w : ∀ a, Roots (R a) t)
    (a : ℕ) (u : Charts b t) :
    (charts co hp z w A a u).det =
      normalize ((z a).val u.1) ((w a).val u.2) (detAt co hp A a) := by
  unfold charts baseChart chartMatrix detAt
  rw [← RingHom.map_det,← RingHom.map_det]

def zeroGrid {S : Type*} [CommRing S] (P : Symbol2 S) (z : Roots S b) (w : Roots S t) :
    Finset (Charts b t) := by
  classical
  exact Finset.univ.filter (fun u => value P (z.val u.1) (w.val u.2) = 0)

theorem mem_zeroGrid {S : Type*} [CommRing S] (P : Symbol2 S) (z : Roots S b)
    (w : Roots S t) (u : Charts b t) :
    u ∈ zeroGrid P z w ↔ value P (z.val u.1) (w.val u.2) = 0 := by
  simp [zeroGrid]

variable [NeZero b] [NeZero t]

/-- Global kernel profile on the original prime-power alphabet. The only root
data are in the residue ring. The theorem produces compatible lifts and tests
the depth by signed determinant evaluations at every positive precision. -/
theorem global_profile
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (reg : ∀ i j, independentAt p (detAt co hp A 1) (z.val i) (w.val j)) :
    ∃ (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t),
      Z 1 = z ∧ W 1 = w ∧
      (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
      (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
      ∀ s r, ∃ depth : Charts b t → Option ℕ,
        (∀ u ∈ zeroGrid (detAt co hp A 1) z w, ∀ a : ℕ,
          signedValueZero p s r (detAt co hp A (a+1))
            ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (depth u).getD (a+1)) ∧
        (∀ a, globalCount (b*p^s) (t*p^r) (A (a+1)) =
          p^(∑ u ∈ zeroGrid (detAt co hp A 1) z w,
            truncMass (a+1) (localEntries p s r (depth u)))) := by
  obtain ⟨Z,hZ,cZ⟩ := lift_roots (co.drop hp.pos) hp hf field hb z
  obtain ⟨W,hW,cW⟩ := lift_roots (co.drop hp.pos) hp hf field ht w
  refine ⟨Z,W,hZ,hW,cZ,cW,?_⟩
  intro s r
  have hreg (u : Charts b t) : regularAt p (charts co hp Z W A 1 u).det := by
    rw [charts_det,hZ,hW,regular_normalize]
    exact reg _ _
  obtain ⟨depth,hd,hc⟩ :=
    global_profile_lifts co hp Z W A hf field hb ht cZ cW comp hreg s r
  refine ⟨depth,?_,?_⟩
  · intro u hu a
    have hz : constantCoeff ((charts co hp Z W A 1 u).det.eval 1) = 0 := by
      rw [charts_det,hZ,hW,normalize_origin]
      exact (mem_zeroGrid _ _ _ _).mp hu
    have hh := hd u hz a
    rw [charts_det,signed_value_iff (co.drop hp.pos (a+1)).nil] at hh
    exact hh
  · intro a
    rw [hc]
    simp only [zeroGrid,Finset.sum_filter,contribution]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [charts_det,hZ,hW,normalize_origin]

end Theorem

/-! The list in Theorem 1.1, with j indexed from zero in the middle row. -/
section Table
variable {p t : ℕ}

def middleRow (p s r count k : ℕ) :=
  (List.range k).flatMap (fun i =>
    List.replicate (count * ((p-1)*p^i)) (some (s+r+1-2*(i+1))))

def entries (p s r m : ℕ) (Z : Finset (Charts b t)) (depth : Charts b t → Option ℕ) :=
  List.replicate (m*(b*p^s)*(t*p^r) - Z.card*p^min s r) (some 0) ++
  middleRow p s r Z.card (min s r) ++
  Z.toList.map (fun u => (depth u).map (fun c => c+(s+r)))

theorem middle_length (hp : 0 < p) (s r c k : ℕ) :
    (middleRow p s r c k).length + c = c*p^k := by
  induction k with
  | zero => simp [middleRow]
  | succ k ih =>
    have step : p^k + (p-1)*p^k = p^(k+1) := by
      rw [pow_succ',Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hp)]
    unfold middleRow at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,List.length_replicate,add_right_comm,ih,
      ← Nat.mul_add,step]

theorem entries_length (hp : 0 < p) (s r : ℕ) {m : ℕ} (hm : 0 < m)
    (Z : Finset (Charts b t)) (depth : Charts b t → Option ℕ) :
    (entries p s r m Z depth).length = m*(b*p^s)*(t*p^r) := by
  have bound : Z.card ≤ b*t := by
    simpa [Charts] using Z.card_le_univ
  have le : Z.card * p^min s r ≤ m * (b*p^s) * (t*p^r) := by
    calc
      _ ≤ b*t * p^(s+r) := Nat.mul_le_mul bound (Nat.pow_le_pow_right hp (by omega))
      _ = 1 * (b*p^s) * (t*p^r) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
  rw [entries,List.length_append,List.length_append,List.length_replicate,
    List.length_map,Finset.length_toList,Nat.add_assoc,middle_length hp,Nat.sub_add_cancel le]

theorem entries_mass (p s r a m : ℕ) (Z : Finset (Charts b t)) (depth : Charts b t → Option ℕ) :
    truncMass a (entries p s r m Z depth) =
      ∑ u ∈ Z, truncMass a (localEntries p s r (depth u)) := by
  have per (u : Charts b t) : truncMass a (localEntries p s r (depth u)) =
      (∑ i ∈ Finset.range (min s r),
        (p-1)*p^i*min a (s+r+1-2*(i+1))) +
      min a (((depth u).map fun n => n+(s+r)).getD a) := by
    rw [← tower_mass_closed]
    simp [localEntries,truncMass,List.sum_replicate]
  have middle : truncMass a (middleRow p s r Z.card (min s r)) =
      Z.card * ∑ i ∈ Finset.range (min s r), (p-1)*p^i*min a (s+r+1-2*(i+1)) := by
    have H := shifted_mass_range a 0 (fun i => Z.card*((p-1)*p^i))
      (fun i => s+r+1-2*(i+1)) (min s r)
    have idShift (xs : List (Option ℕ)) : shiftEntries 0 xs = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases x <;> simp [shiftEntries] at ih ⊢
    rw [idShift] at H
    simpa only [middleRow,Finset.mul_sum,Nat.add_zero,Nat.mul_assoc] using H
  have list (f : Charts b t → ℕ) : (Z.toList.map f).sum = ∑ u ∈ Z, f u := by
    rw [← List.sum_toFinset f Z.nodup_toList,Finset.toList_toFinset]
  simp only [per,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← middle]
  simp [entries,truncMass,List.sum_replicate,list,Function.comp_def]

end Table

section Global
variable {R : ℕ → Type*} [∀ a, CommRing (R a)] {p f t : ℕ}
  {π : ∀ a, R (a+1) →+* R a} {e : ∀ a, R a ≃+ (Fin f → ZMod (p^a))}
  {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  (co : DigitCoordinates p f π e) (hp : p.Prime)
  (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
  [NeZero b] [NeZero t]

theorem global_kernel_profile
    (hf : 0 < f) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (z : Roots (R 1) b) (w : Roots (R 1) t)
    (comp : ∀ a, mapSymbol (primeDrop p a) (A (a+1)).det = (A a).det)
    (reg : ∀ i j, independentAt p (detAt co hp A 1) (z.val i) (w.val j)) :
    ∃ (Z : ∀ a, Roots (R a) b) (W : ∀ a, Roots (R a) t),
      Z 1 = z ∧ W 1 = w ∧
      (∀ a i, π a ((Z (a+1)).val i) = (Z a).val i) ∧
      (∀ a i, π a ((W (a+1)).val i) = (W a).val i) ∧
      ∀ s r, ∃ depth : Charts b t → Option ℕ,
        (∀ u ∈ zeroGrid (detAt co hp A 1) z w, ∀ a : ℕ,
          signedValueZero p s r (detAt co hp A (a+1))
            ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (depth u).getD (a+1)) ∧
        KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
          (fun a => globalCount (b*p^s) (t*p^r) (A a))
          (entries p s r (Fintype.card I) (zeroGrid (detAt co hp A 1) z w) depth) := by
  obtain ⟨Z,W,hZ,hW,cZ,cW,h⟩ := global_profile co hp A hf field hb ht z w comp reg
  refine ⟨Z,W,hZ,hW,cZ,cW,?_⟩
  intro s r
  obtain ⟨depth,hd,hc⟩ := h s r
  refine ⟨depth,hd,entries_length hp.pos s r Fintype.card_pos _ _,?_⟩
  intro a
  cases a with
  | zero =>
    simp only [truncMass,Nat.zero_min,List.map_const',List.sum_replicate,smul_eq_mul,
      mul_zero,pow_zero]
    have _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨⟨0,Subsingleton.elim _ _⟩⟩⟩
  | succ a => simpa only [one_mul,entries_mass] using hc a

end Global

/-- Any diagonal presentation of the given width at all positive precisions
has exactly the list read from the kernel profile, including zero exponents. -/
theorem identifies_smith {I : Type*} [Fintype I] [DecidableEq I]
    {p n d : ℕ} (hp : p.Prime)
    (A : ∀ a, Matrix I I (Symbol2 (ZMod (p^a))))
    {xs ys : List (Option ℕ)}
    (profile : KernelProfile p 1 (Fintype.card I * n * d)
      (fun a => globalCount n d (A a)) xs)
    (diag : ∀ a, SmithCoordinates p (a+1) ys
      (matrixAct (n := n) (d := d) (A (a+1)))) [NeZero n] [NeZero d] :
    xs.Perm ys := by
  obtain ⟨u,_⟩ := diag 0
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have h := Nat.card_congr u
  simp only [Array2,Nat.card_fun,Nat.card_fin] at h
  simp only [Nat.card_eq_fintype_card,ZMod.card,Nat.zero_add,pow_one,← pow_mul] at h
  have len : ys.length = Fintype.card I * n * d := by
    have e := Nat.pow_right_injective hp.two_le h
    rw [← e]
    ring
  apply recover_with_rank (profile.1.trans len.symm)
  intro a
  cases a with
  | zero => simp [truncMass]
  | succ a =>
    apply Nat.pow_right_injective hp.two_le
    have H := profile.2 (a+1)
    rw [one_mul] at H
    exact H.symm.trans (smith_kernel_card hp.pos (diag a))

end Grid
end
end Ducci
