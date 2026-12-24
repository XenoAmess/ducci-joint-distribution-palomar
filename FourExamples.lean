module
public import Recovery
public import BinaryReturn

@[expose] public section
namespace Ducci
namespace FourExamples
open Polynomial Grid Function
noncomputable section

/-! The six inputs in Proposition 4.5 are integer coefficient lists, in ascending
order of degree. Work in a tower containing all seventh roots. The field may be
larger than the cubic extension. Independence of three coordinates suffices to
interpret the integer computations in that tower. -/

section Residue
variable {K : Type*} [Field K]

structure Generator (K : Type*) [CommRing K] where
  u : K
  seven : u ^ 7 = 1
  cubic : u ^ 3 = 1 + u
  nz : u ≠ 0
  ne : u ≠ 1

theorem generator (h : (2 : K) = 0) (z : Roots K 7) : Nonempty (Generator K) := by
  obtain ⟨i, hi⟩ : ∃ i, z.val i ≠ 1 := by
    by_contra! e
    exact (by decide : (0 : Fin 7) ≠ 1)
      (BinaryReturn.root_injective z ((e 0).trans (e 1).symm))
  let x := z.val i
  have hn : x ≠ 0 := BinaryReturn.ne_root_zero z i
  have h7 : x ^ 7 = 1 := z.pow_eq_one i
  have hf : (x-1)*(x^3-(1+x))*(x^3-(1+x^2)) = 0 := by
    calc
      _ = x^7-1-2*(x^6-x^3) := by ring
      _ = 0 := by rw [h,h7]; ring
  rcases mul_eq_zero.mp hf with ha | hb
  · exact ⟨⟨x,h7,sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr hi)),hn,hi⟩⟩
  · have hxx : x * x^6 = 1 := by rw [← pow_succ',h7]
    refine ⟨⟨x^6,by rw [← pow_mul,Nat.mul_comm,pow_mul,h7,one_pow],?_,pow_ne_zero _ hn,?_⟩⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 hn)
      rw [← mul_pow,hxx,one_pow,mul_add,mul_one,show x^3*x^6=x^2*(x*x^6) by ring,
        hxx,mul_one,sub_eq_zero.mp hb]
      calc
        1 = 1 + 2*x^2 := by rw [h]; ring
        _ = _ := by ring
    · intro he
      rw [he,mul_one] at hxx
      exact hi hxx

def Generator.roots (g : Generator K) : Roots K 7 where
  val i := g.u ^ i.val
  pow_eq_one i := by rw [← pow_mul,Nat.mul_comm,pow_mul,g.seven,one_pow]
  separated i j ne := by
    apply isUnit_iff_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro eq
    let x := Units.mk0 g.u g.nz
    have e : x ^ i.val = x ^ j.val := by
      apply Units.ext
      simpa [x] using eq
    have _ : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    have ho : orderOf x = 7 := orderOf_eq_prime (by
      apply Units.ext
      simpa [x] using g.seven) (fun h => g.ne (congrArg Units.val h))
    have ev := pow_inj_mod.mp e
    rw [ho,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at ev
    exact ne (Fin.ext ev)

end Residue

abbrev Triple := ℤ × ℤ × ℤ

def coord {R : Type*} [CommRing R] (x : R) (v : Triple) : R :=
  (v.1:R) + (v.2.1:R)*x + (v.2.2:R)*x^2

theorem independent {K : Type*} [Field K] (h : (2 : K) = 0) (g : Generator K)
    (a b c : ℤ) (e : coord g.u (a,b,c) = 0) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have cast (n : ℤ) : (n : K) = ((n % 2 : ℤ) : K) := by
    calc
      _ = ((n % 2 + 2 * (n / 2) : ℤ) : K) := by rw [Int.emod_add_mul_ediv]
      _ = _ := by simp [h]
  have h1 : 1 + g.u ≠ 0 := g.cubic ▸ pow_ne_zero 3 g.nz
  have h2 : g.u + g.u^2 ≠ 0 := by
    rw [show g.u + g.u^2 = (1 + g.u)*g.u by ring]
    exact mul_ne_zero h1 g.nz
  have h3 : 1 + g.u^2 ≠ 0 := by
    rw [show 1 + g.u^2 = (1+g.u)^2 by rw [add_sq,h]; ring]
    exact pow_ne_zero 2 h1
  have h4 : 1 + g.u + g.u^2 ≠ 0 := by
    intro he
    have hu : g.u^3 = 1 := by
      apply sub_eq_zero.mp
      rw [show g.u^3-1=(g.u-1)*(1+g.u+g.u^2) by ring,he,mul_zero]
    exact g.nz (add_left_cancel (g.cubic.symm.trans (hu.trans (add_zero 1).symm)))
  simp only [coord] at e
  rw [cast a, cast b, cast c] at e
  rcases Int.emod_two_eq_zero_or_one a with ha|ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb|hb <;>
    rcases Int.emod_two_eq_zero_or_one c with hc|hc <;>
    simp [Int.dvd_iff_emod_eq_zero,ha,hb,hc,h1,h2,h3,h4,g.nz] at e ⊢

structure Lift (S : Tower 2) where
  x : ∀ a, S.R a
  comp : ∀ a, S.π a (x (a+1)) = x a
  seven : ∀ a, x a ^ 7 = 1
  residue : Generator (S.R 1)
  reduction : x 1 = residue.u

variable {S : Tower 2}

/-- Linear independence modulo two propagates through the digit drops.
This implication in both directions is needed to distinguish depths one and two. -/
theorem Lift.coord_zero (U : Lift S) (n : ℕ) (a b c : ℤ) :
    coord (U.x n) (a,b,c) = 0 ↔ (2:ℤ)^n ∣ a ∧ (2:ℤ)^n ∣ b ∧ (2:ℤ)^n ∣ c := by
  let D := S.co.drop Nat.prime_two.pos
  have comp (a b c : ℤ) (i : ℕ) :
      S.π i (coord (U.x (i+1)) (a,b,c)) = coord (U.x i) (a,b,c) := by
    simp [coord,U.comp]
  constructor
  · induction n generalizing a b c with
    | zero => simp
    | succ n ih =>
      intro e
      have e1 := zero_below (x := fun i => coord (U.x i) (a,b,c))
        (comp a b c) (Nat.succ_pos n) e
      rw [U.reduction] at e1
      let _ : Field (S.R 1) := S.field.toField
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ :=
        independent (by simpa using S.residue_p_zero Nat.prime_two) U.residue a b c e1
      have e2 : (2:S.R (n+1)) * coord (U.x (n+1)) (a,b,c) = 0 := by
        rw [← e]
        simp only [coord,Int.cast_mul,Int.cast_ofNat]
        ring
      have e3 := ((D n).2.1 _).mp (by simpa using e2 :
        (↑(2:ℕ):S.R (n+1)) * coord (U.x (n+1)) (a,b,c) = 0)
      rw [comp] at e3
      rcases ih a b c e3 with ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
      rw [pow_succ']
      exact ⟨⟨a,(mul_assoc _ _ _).symm⟩,⟨b,(mul_assoc _ _ _).symm⟩,⟨c,(mul_assoc _ _ _).symm⟩⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    have nil : (2:S.R n)^n = 0 := by simpa using (D n).nil
    simp [coord,nil]

/-- The other cubic and the factor T-1 reduce to units. Thus a lift of the
chosen generator obeys the first cubic through precision three. -/
theorem Lift.cubic (U : Lift S) (n : ℕ) (hn : n+1 ≤ 3) :
    U.x (n+1)^3 = 1 + 3*U.x (n+1) + 2*U.x (n+1)^2 := by
  let D := S.co.drop Nat.prime_two.pos
  let v := U.x (n+1)
  have he : (8 : S.R (n+1)) = 0 := by
    have nil : (2:S.R (n+1))^(n+1) = 0 := by simpa using (D (n+1)).nil
    rw [show (8:S.R (n+1))=2^3 by norm_num,
      ← Nat.add_sub_of_le hn,pow_add,nil,zero_mul]
  have h1 : IsUnit (v-1) := tower_unit_at_one D Nat.prime_two.pos S.unit (fun i => U.x i-1)
    (by intro i; simp [U.comp]) (by rw [U.reduction]; exact sub_ne_zero.mpr U.residue.ne) n
  have h2 : IsUnit (v^3+3*v^2+2*v-1) := by
    refine tower_unit_at_one D Nat.prime_two.pos S.unit
      (fun i => U.x i^3 + 3*U.x i^2 + 2*U.x i - 1) (by intro i; simp [U.comp,map_ofNat]) ?_ n
    rw [U.reduction,U.residue.cubic]
    have hp : (2:S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_two
    let u := U.residue.u
    have eq : 1+u+3*u^2+2*u-1 = u*(1+u) := by
      calc
        _ = u*(1+u)+2*(u^2+u) := by ring
        _ = _ := by rw [hp]; ring
    let _ : Field (S.R 1) := S.field.toField
    rw [eq]
    exact mul_ne_zero U.residue.nz (U.residue.cubic ▸ pow_ne_zero 3 U.residue.nz)
  apply sub_eq_zero.mp
  apply h1.mul_left_cancel
  apply h2.mul_right_cancel
  change (v-1)*(v^3-(1+3*v+2*v^2))*(v^3+3*v^2+2*v-1) = _
  calc
    _ = v^7-1-8*(v-1)*(v^4+2*v^3+v^2) := by ring
    _ = _ := by rw [he,show v^7=1 from U.seven _]; ring

def poly (R : Type*) [CommRing R] (cs : List ℤ) : R[X] :=
  cs.foldr (fun (c : ℤ) z => Polynomial.C (c:R) + X*z) 0

section Polynomial
variable {R A : Type*} [CommRing R] [CommRing A]

theorem poly_map (φ : R →+* A) (cs : List ℤ) :
    (poly R cs).map φ = poly A cs := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    simp only [poly,List.foldr_cons] at ih ⊢
    rw [Polynomial.map_add,map_C,map_intCast,Polynomial.map_mul,map_X,ih]

theorem times (u : R) (hu : u^3 = 1+3*u+2*u^2) (v : Triple) (k : ℕ) :
    coord u (timesRoot^[k] v) = u^k * coord u v := by
  have h (x : Triple) : coord u (timesRoot x) = u * coord u x := by
    simp only [coord,timesRoot,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    calc
      _ = u * coord u x + (x.2.2:R) * (1+3*u+2*u^2-u^3) := by unfold coord; ring
      _ = _ := by rw [hu,sub_self]; unfold coord; ring
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply',h,ih,pow_succ',mul_assoc]

theorem signed_eval (u : R) (hu : u^3 = 1+3*u+2*u^2)
    (k : ℕ) (e : ℤ) (cs : List ℤ) :
    coord u (signedValue k e cs) = (poly R cs).eval ((e:R)*u^k) := by
  induction cs with
  | nil => simp [coord,signedValue,poly]
  | cons c cs ih =>
    change coord u (let w := timesRoot^[k] (signedValue k e cs)
      ((c+e*w.1), e*w.2.1, e*w.2.2)) = (Polynomial.C (c:R)+X*poly R cs).eval _
    rw [eval_add,eval_C,eval_mul,eval_X,← ih,mul_assoc,← times _ hu]
    simp only [coord,Int.cast_add,Int.cast_mul]
    ring
end Polynomial

def difference (cs : List ℤ) (k l : ℕ) (e d : ℤ) : Triple :=
  let v := signedValue k e cs
  let w := timesRoot^[l] (1,0,0)
  (v.1-d*w.1, v.2.1-d*w.2.1, v.2.2-d*w.2.2)

def test (v : Triple) (m : ℤ) := m ∣ v.1 ∧ m ∣ v.2.1 ∧ m ∣ v.2.2

theorem Lift.eval_test (U : Lift S) (n : ℕ) (hn : n+1 ≤ 3) (cs : List ℤ)
    (k l : ℕ) (e d : ℤ) :
    value (scalarTime (poly (S.R (n+1)) cs)) ((e:S.R (n+1))*U.x (n+1)^k)
      ((d:S.R (n+1))*U.x (n+1)^l) = 0 ↔
      test (difference cs k l e d) (2^(n+1)) := by
  rw [scalarTime_zero,test,← U.coord_zero]
  let u := U.x (n+1)
  have he : coord u (timesRoot^[l] (1,0,0)) = u^l := by
    rw [times _ (U.cubic n hn)]
    simp [coord,u]
  have h : coord u (difference cs k l e d) =
      (poly (S.R (n+1)) cs).eval ((e:S.R (n+1))*u^k) - (d:S.R (n+1))*u^l := by
    rw [← signed_eval u (U.cubic n hn),← he]
    simp only [difference,coord,Int.cast_sub,Int.cast_mul]
    ring
  rw [h,sub_eq_zero,eq_comm]

theorem test_depth (cs : List ℤ) (k l : ℕ) (e d : ℤ)
    (n : ℕ) (hn : n = 1 ∨ n = 2) :
    test (difference cs k l e d) (2^(n+1)) ↔ n+1 ≤ contactAt8 cs k l e d := by
  let v := difference cs k l e d
  have monotone : test v 8 → test v 4 := fun ⟨a,b,c⟩ =>
    ⟨dvd_trans (by decide : (4:ℤ) ∣ 8) a, dvd_trans (by decide : (4:ℤ) ∣ 8) b,
      dvd_trans (by decide : (4:ℤ) ∣ 8) c⟩
  let _ : Decidable (test v 8) := by unfold test; infer_instance
  let _ : Decidable (test v 4) := by unfold test; infer_instance
  let _ : Decidable (test v 2) := by unfold test; infer_instance
  have eq : contactAt8 cs k l e d =
      (if test v 8 then 3 else if test v 4 then 2 else if test v 2 then 1 else 0) := by
    simp only [contactAt8,test,v,difference,Int.dvd_iff_emod_eq_zero]
  rw [eq]
  rcases hn with rfl|rfl
  · change test v 4 ↔ _
    split_ifs with h8 h4
    · exact iff_of_true (monotone h8) (by decide)
    all_goals simp_all
  · change test v 8 ↔ _
    split_ifs <;> simp_all

def row : Fin 6 → List ℤ := ![[1,1],[1,1,2,2],[-1,-1,2,2],[1,-1,2,2],[1,-1,2],[1,1,2]]

def table : Fin 6 → List ℕ × List ℕ :=
  ![([1,1,1,1],[1,1,1,1]), ([1,1,1,2],[1,1,1,1]), ([1,1,2,1],[1,1,1,1]),
    ([1,2,1,1],[1,1,1,1]), ([2,1,1,1],[1,1,1,2]), ([1,1,2,1],[1,2,1,1])]

/-- Reuse the six integer computations without repeating the arithmetic. -/
theorem checked (i : Fin 6) :
    (signedChecks (row i) 1 3, signedChecks (row i) 6 2) = table i := by
  let A : List (List ℤ) := [[1,1],[1,1,2,2],[-1,-1,2,2],[1,-1,2,2],[1,-1,2],[1,1,2]]
  let B : List (List ℕ × List ℕ) :=
    [([1,1,1,1],[1,1,1,1]), ([1,1,1,2],[1,1,1,1]), ([1,1,2,1],[1,1,1,1]),
     ([1,2,1,1],[1,1,1,1]), ([2,1,1,1],[1,1,1,2]), ([1,1,2,1],[1,2,1,1])]
  have ha : ∀ i : Fin 6, A[i.val]? = some (row i) := by unfold A; decide
  have hb : ∀ i : Fin 6, B[i.val]? = some (table i) := by unfold B; decide
  have aux : A.map (fun cs => (signedChecks cs 1 3, signedChecks cs 6 2)) = B :=
    six_signed_examples
  have he := congrArg (fun L => L[i.val]?) aux
  simpa only [List.getElem?_map,ha,hb,Option.map_some,Option.some.injEq] using he

theorem reduction {R : Type*} [CommRing R] (h : (2:R)=0) (i : Fin 6) :
    poly R (row i) = 1+X := by
  have hX : (2:R[X]) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (Polynomial.C : R →+* R[X]) h
  have hm : -(1:R[X]) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two,hX])
  have e : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  rcases e i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [poly,row,hX,hm]

def admitted (s r : Bool) (n : ℕ) (D : List ℕ) : Prop :=
  n ≤ D[0]?.getD 0 ∨ r = true ∧ n ≤ D[1]?.getD 0 ∨
    s = true ∧ n ≤ D[2]?.getD 0 ∨ s = true ∧ r = true ∧ n ≤ D[3]?.getD 0

@[instance_reducible]
def admittedDecidable (s r : Bool) (n : ℕ) (D : List ℕ) : Decidable (admitted s r n D) :=
  by unfold admitted; infer_instance

attribute [local instance] admittedDecidable

def terminal (s r : Bool) (D : List ℕ) : Option ℕ :=
  some (if admitted s r 2 D then 2 else 1)

theorem Lift.signed (U : Lift S) (n : ℕ) (hn : n = 1 ∨ n = 2)
    (s r : ℕ) (cs : List ℤ) (k l : ℕ) :
    signedValueZero 2 s r (scalarTime (poly (S.R (n+1)) cs)) (U.x (n+1)^k) (U.x (n+1)^l) ↔
      admitted (decide (0 < s)) (decide (0 < r)) (n+1) (signedChecks cs k l) := by
  have ht (e d : ℤ) := (U.eval_test n (by omega) cs k l e d).trans (test_depth cs k l e d n hn)
  have pp := ht 1 1
  have pn := ht 1 (-1)
  have np := ht (-1) 1
  have nn := ht (-1) (-1)
  simp only [Int.cast_one,Int.cast_neg,neg_mul,one_mul] at pp pn np nn
  simp [signedValueZero,pp,pn,np,nn,admitted,signedChecks]

def P (i : Fin 6) : Matrix (Fin 1) (Fin 1) (Polynomial (Integral 2)) :=
  Matrix.of fun _ _ => poly _ (row i)

def A (i : Fin 6) (a : ℕ) := timeSymbol (spatialLevels (P i) a)

theorem det (S : Tower 2) (i : Fin 6) (a : ℕ) :
    detAt S.co Nat.prime_two (A i) a = scalarTime (poly (S.R a) (row i)) := by
  rw [detAt,A,scalarTime_det]
  have hx : spatialLevels (P i) a default default = poly (ZMod (2 ^ a)) (row i) :=
    poly_map (projection 2 a) _
  rw [hx]
  simp [mapSymbol,scalarTime,poly_map]

theorem residue_det (S : Tower 2) (i : Fin 6) :
    detAt S.co Nat.prime_two (A i) 1 = BinaryReturn.symbol (S.R 1) := by
  rw [det,reduction (by simpa using S.residue_p_zero Nat.prime_two)]
  rfl

theorem same_reduction (i : Fin 6) : spatialLevels (P i) 1 = ducciP (ZMod (2 ^ 1)) := by
  ext j k : 1
  change (poly (Integral 2) (row i)).map (projection 2 1) = 1+X
  rw [poly_map,reduction (by decide : (2:ZMod (2^1)) = 0)]

def pairs : List (Charts 7 7) := [(1,3),(2,6),(4,5),(6,2),(5,4),(3,1)]

theorem full {K : Type*} [Field K] (h : (2:K)=0) (g : Generator K)
    (subset : pairs.toFinset ⊆ zeroGrid (BinaryReturn.symbol K) g.roots g.roots) :
    zeroGrid (BinaryReturn.symbol K) g.roots g.roots = pairs.toFinset := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le subset
  have ht : (Finset.univ.erase (0:Fin 7)).card = pairs.toFinset.card := by decide
  rw [← ht]
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro u hu
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro he
    rw [Finset.mem_coe,mem_zeroGrid,BinaryReturn.value_zero,he] at hu
    have hz : g.roots.val 0 = 1 := pow_zero g.u
    rw [hz,one_add_one_eq_two,h] at hu
    exact BinaryReturn.ne_root_zero _ _ hu
  · intro u hu v hv e
    exact BinaryReturn.projection_inj _ _ hu hv (congrArg g.roots.val e)

theorem Lift.power (U : Lift S) (Z : ∀ a, Roots (S.R a) 7)
    (e : ∀ i, (Z 1).val i = U.residue.u ^ i.val)
    (comp : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i) (a : ℕ) (i : Fin 7) :
    (Z a).val i = U.x a ^ i.val := by
  exact congrFun (S.root_unique Nat.prime_two (show Nat.Coprime 7 2 by decide)
    (fun a => (Z a).val i) (fun a => U.x a ^ i.val)
    (fun a => comp a i) (by intro a; rw [map_pow,U.comp])
    (fun a => (Z a).pow_eq_one i)
    (by intro a; rw [← pow_mul,Nat.mul_comm,pow_mul,U.seven,one_pow])
    (by rw [U.reduction,e])) a

def columns (x y : Option ℕ) := [x,x,x,y,y,y]

def frobenius (w : Charts 7 7) : Charts 7 7 := (w.1*2,w.2*2)

theorem rotations : pairs.Nodup ∧
    pairs.map frobenius = [(2,6),(4,5),(1,3),(5,4),(3,1),(6,2)] := by decide

theorem Generator.square {K : Type*} [Field K] (g : Generator K) (i : Fin 7) :
    (g.u ^ i.val)^2 = g.u ^ (i*2 : Fin 7).val := by
  have _ : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  rw [← pow_mul,← pow_mod_orderOf,orderOf_eq_prime g.seven g.ne]
  rfl

/-- Close the two representatives under Frobenius, then use injectivity
of the first projection to exclude any additional zeros. -/
theorem two_orbits {K : Type*} [Field K] (h : (2:K)=0) (g : Generator K)
    (d : Charts 7 7 → Option ℕ)
    (conj : ∀ u v : Charts 7 7, u ∈ zeroGrid (BinaryReturn.symbol K) g.roots g.roots →
      (g.u ^ u.1.val)^2 = g.u ^ v.1.val →
      (g.u ^ u.2.val)^2 = g.u ^ v.2.val →
      v ∈ zeroGrid (BinaryReturn.symbol K) g.roots g.roots ∧ d u = d v) :
    let Z := zeroGrid (BinaryReturn.symbol K) g.roots g.roots
    Z = pairs.toFinset ∧ (Z.toList.map d).Perm (columns (d (1,3)) (d (6,2))) := by
  let Z := zeroGrid (BinaryReturn.symbol K) g.roots g.roots
  have a : ((1,3):Charts 7 7) ∈ Z := by
    rw [mem_zeroGrid,BinaryReturn.value_zero]
    change g.u ^ 3 = 1 + g.u ^ 1
    rw [pow_one,g.cubic]
  have b : ((6,2):Charts 7 7) ∈ Z := by
    rw [mem_zeroGrid,BinaryReturn.value_zero]
    change g.u ^ 2 = 1 + g.u ^ 6
    apply mul_left_cancel₀ g.nz
    rw [mul_add,mul_one,← pow_succ',← pow_succ',g.cubic,g.seven,add_comm]
  have sq (i j : Fin 7) (e : i*2 = j) : (g.u ^ i.val)^2 = g.u ^ j.val :=
    e ▸ g.square i
  obtain ⟨a',e1⟩ := conj (1,3) (2,6) a (sq _ _ (by decide)) (sq _ _ (by decide))
  obtain ⟨a'',e2⟩ := conj (2,6) (4,5) a' (sq _ _ (by decide)) (sq _ _ (by decide))
  obtain ⟨b',e3⟩ := conj (6,2) (5,4) b (sq _ _ (by decide)) (sq _ _ (by decide))
  obtain ⟨b'',e4⟩ := conj (5,4) (3,1) b' (sq _ _ (by decide)) (sq _ _ (by decide))
  have hz : Z = pairs.toFinset := by
    apply full h g
    intro u hu
    simp [pairs] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact a'
    · exact a''
    · exact b
    · exact b'
    · exact b''
  refine ⟨hz,?_⟩
  have hl : Z.toList.Perm pairs := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList Z) rotations.1]
    simp [hz]
  apply (hl.map d).trans
  simp [pairs,columns,← e2,← e1,← e4,← e3]

def signs (i : Fin 6) (s r : Bool) :=
  columns (terminal s r (table i).1) (terminal s r (table i).2)

theorem depth_of_tests (s r : Bool) (x : Option ℕ) (D : List ℕ)
    (lo : 1 ≤ x.getD 1)
    (mid : 2 ≤ x.getD 2 ↔ admitted s r 2 D)
    (top : 3 ≤ x.getD 3 ↔ admitted s r 3 D)
    (bound : ¬admitted s r 3 D) :
    x = terminal s r D := by
  have h := mt top.mp bound
  cases x with
  | none => exact (h (Nat.le_refl _)).elim
  | some a =>
    change ¬ 3 ≤ a at h
    change 2 ≤ a ↔ admitted s r 2 D at mid
    change 1 ≤ a at lo
    clear top
    unfold terminal
    split_ifs with ha
    · exact congrArg some (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge h)) (mid.mpr ha))
    · exact congrArg some (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge (mt mid.mp ha))) lo)

theorem bounds : ∀ (i : Fin 6) (s r : Bool),
    ¬admitted s r 3 (table i).1 ∧ ¬admitted s r 3 (table i).2 := by decide

theorem both_depths (U : Lift S) (i : Fin 6) (s r : ℕ)
    (depth : Charts 7 7 → Option ℕ)
    (hd : ∀ u ∈ pairs.toFinset, ∀ n : ℕ,
      signedValueZero 2 s r (scalarTime (poly (S.R (n+1)) (row i)))
        (U.x (n+1)^u.1.val) (U.x (n+1)^u.2.val) ↔ n+1 ≤ (depth u).getD (n+1))
    (lo : ∀ u ∈ pairs.toFinset, 1 ≤ (depth u).getD 1) :
    columns (depth (1,3)) (depth (6,2)) = signs i (decide (0 < s)) (decide (0 < r)) := by
  have he (u : Charts 7 7) (hu : u ∈ pairs.toFinset) (n : ℕ) (hn : n=1 ∨ n=2) :=
    (hd u hu n).symm.trans (U.signed n hn s r (row i) u.1.val u.2.val)
  have ex (n : ℕ) (hn : n=1 ∨ n=2) : n+1 ≤ (depth (1,3)).getD (n+1) ↔
      admitted (decide (0<s)) (decide (0<r)) (n+1) (table i).1 := by
    rw [← checked]
    exact he (1,3) (by decide) n hn
  have ey (n : ℕ) (hn : n=1 ∨ n=2) : n+1 ≤ (depth (6,2)).getD (n+1) ↔
      admitted (decide (0<s)) (decide (0<r)) (n+1) (table i).2 := by
    rw [← checked]
    exact he (6,2) (by decide) n hn
  apply congrArg₂ columns
  · exact depth_of_tests _ _ _ _ (lo (1,3) (by decide)) (ex 1 (by decide)) (ex 2 (by decide))
      (bounds i _ _).1
  · exact depth_of_tests _ _ _ _ (lo (6,2) (by decide)) (ey 1 (by decide)) (ey 2 (by decide))
      (bounds i _ _).2

def specialRoots (S : Tower 2) (g : Generator (S.R 1)) : Roots (S.R 1) 7 :=
  @Generator.roots _ S.field.toField g

theorem evaluated (S : Tower 2) (g : Generator (S.R 1))
    (i : Fin 6)
    (Z W : ∀ a, Roots (S.R a) 7) (hz : Z 1 = (specialRoots S g)) (hw : W 1 = (specialRoots S g))
    (cz : ∀ a j, S.π a ((Z (a+1)).val j) = (Z a).val j)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
    (s r : ℕ) (d : Charts 7 7 → Option ℕ)
    (hd : ∀ u ∈ zeroGrid (detAt S.co Nat.prime_two (A i) 1)
        (specialRoots S g) (specialRoots S g), ∀ n : ℕ,
      signedValueZero 2 s r (detAt S.co Nat.prime_two (A i) (n+1))
        ((Z (n+1)).val u.1) ((W (n+1)).val u.2) ↔ n+1 ≤ (d u).getD (n+1)) :
    let T := zeroGrid (detAt S.co Nat.prime_two (A i) 1) (specialRoots S g) (specialRoots S g)
    T = pairs.toFinset ∧ (T.toList.map d).Perm (signs i (decide (0<s)) (decide (0<r))) := by
  let _ : Field (S.R 1) := S.field.toField
  have cop : Nat.Coprime 7 2 := by decide
  have h2 : (2:S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_two
  have test : ∀ u ∈ zeroGrid (detAt S.co Nat.prime_two (A i) 1) (Z 1) (W 1), ∀ n : ℕ,
      signedValueZero 2 s r (detAt S.co Nat.prime_two (A i) (n+1))
        ((Z (n+1)).val u.1) ((W (n+1)).val u.2) ↔ n+1 ≤ (d u).getD (n+1) := by
    rw [hz,hw]
    exact hd
  obtain ⟨eq,h⟩ := two_orbits h2 g d (by
    intro u v hu x y
    have hc := S.depth_conjugate Nat.prime_two cop cop Z W cz cw (A i) s r d test
      (u := u) (v := v) (by rwa [hz,hw,residue_det]) (by rw [hz]; exact x) (by rw [hw]; exact y)
    rwa [hz,hw,residue_det] at hc)
  change zeroGrid (BinaryReturn.symbol (S.R 1)) (specialRoots S g) (specialRoots S g) =
    pairs.toFinset at eq
  let U : Lift S := ⟨fun a => (Z a).val 1, fun a => cz a 1, fun a => (Z a).pow_eq_one 1, g,
    by rw [hz]; exact pow_one _⟩
  have lo (u : Charts 7 7) (hu : u ∈ pairs.toFinset) : 1 ≤ (d u).getD 1 := by
    have mt : u ∈ zeroGrid (detAt S.co Nat.prime_two (A i) 1)
        (specialRoots S g) (specialRoots S g) := by
      rwa [residue_det,eq]
    apply (hd u mt 0).mp
    change signedValueZero 2 s r _ ((Z 1).val u.1) ((W 1).val u.2)
    rw [hz,hw]
    rw [mem_zeroGrid] at mt
    exact Or.inl mt
  have both := both_depths U i s r d (by
    intro u hu n
    have he := hd u (by rwa [residue_det,eq]) n
    rw [det,U.power Z (by rw [hz]; intro j; rfl) cz,
      U.power W (by rw [hw]; intro j; rfl) cw] at he
    exact he) lo
  rw [residue_det]
  exact ⟨eq,both ▸ h⟩

/-- The full return profile. Only the six terminal valuations vary with the row. -/
def diagram (i : Fin 6) (s r : ℕ) (xs : List (Option ℕ)) : Prop :=
  KernelProfile 2 1 (7*2^s)
    (fun a => returnCount (7*2^s) (7*2^r) (spatialLevels (P i) a)) xs ∧
  ∃ d : Charts 7 7 → Option ℕ,
    (pairs.toFinset.toList.map d).Perm (signs i (decide (0<s)) (decide (0<r))) ∧
    (entries 2 s r 1 pairs.toFinset d).Perm
      (List.replicate (7*2^s*(7*2^r-1)) (some 0) ++ xs)


/-- Both Frobenius orbits have weight three in the terminal row. -/
def listing (i : Fin 6) (s r : ℕ) :=
  returnEntries (7*2^s)
    (List.replicate (7*2^s*(7*2^r)-6*2^(min s r)) (some 0) ++
      middleRow 2 s r 6 (min s r) ++
      (signs i (decide (0<s)) (decide (0<r))).map (Option.map (· + (s+r))))

theorem listing_perm {i : Fin 6} {s r : ℕ} {d : Charts 7 7 → Option ℕ}
    (h : (pairs.toFinset.toList.map d).Perm (signs i (decide (0<s)) (decide (0<r)))) :
    (returnEntries (7*2^s) (entries 2 s r 1 pairs.toFinset d)).Perm (listing i s r) := by
  have he := h.map (Option.map (· + (s+r)))
  simp only [List.map_map,Function.comp_def] at he
  have e := he.append_left
    (List.replicate (7*2^s*(7*2^r)-6*2^(min s r)) (some 0) ++ middleRow 2 s r 6 (min s r))
  have p := e.filter (· != some 0)
  simp only [listing,returnEntries,entries,one_mul,show pairs.toFinset.card = 6 by decide]
  rw [p.length_eq]
  exact p.append_left _

/-- The six lists give the correct kernel sizes at every precision for
every pair of orders. The splitting data are constructed here. -/
theorem all_orders (i : Fin 6) (s r : ℕ) : diagram i s r (listing i s r) := by
  have cop : Nat.Coprime 7 2 := by decide
  obtain ⟨S,⟨z⟩,_⟩ := Tower.exists_grid Nat.prime_two cop cop
  let _ : Field (S.R 1) := S.field.toField
  obtain ⟨g⟩ := generator (by simpa using S.residue_p_zero Nat.prime_two) z
  let q := specialRoots S g
  obtain ⟨Z,W,hz,hw,cz,cw,profile⟩ :=
    global_return_profile S.co Nat.prime_two (spatialLevels (P i)) S.hf S.unit cop cop q q
      (spatialLevels_comp (P i)) (by
        intro j k
        change independentAt 2 (detAt S.co Nat.prime_two (A i) 1) _ _
        rw [residue_det]
        exact BinaryReturn.regular (BinaryReturn.ne_root_zero q j) (BinaryReturn.ne_root_zero q k))
  obtain ⟨d,hd,hp,he⟩ := profile s r
  obtain ⟨hg,hs⟩ := evaluated S g i Z W hz hw cz cw s r d hd
  rw [hg] at hs
  change zeroGrid (detAt S.co Nat.prime_two (fun a => timeSymbol (spatialLevels (P i) a)) 1)
    q q = pairs.toFinset at hg
  rw [hg] at hp he
  simp only [Fintype.card_fin,one_mul] at hp he
  have p := listing_perm hs
  refine ⟨⟨p.length_eq.symm.trans hp.1,fun a => ?_⟩,d,hs,he.trans (p.append_left _)⟩
  have m : truncMass a (returnEntries (7*2^s) (entries 2 s r 1 pairs.toFinset d)) =
      truncMass a (listing i s r) := (p.map _).sum_eq
  exact (hp.2 a).trans (by rw [m])

theorem recovery_input (i : Fin 6) :
    isListing 7 7 (timeSymbol (P i)) (listing i) (fun s r => 7*2^s*(7*2^r-1)) := by
  have h := isListing_return (b := 7) (t := 7) Nat.prime_two (P i) (listing i) (by
    intro s r
    rw [Fintype.card_fin,one_mul]
    exact (all_orders i s r).1)
  simpa only [Fintype.card_fin,one_mul] using h

theorem compare {i j : Fin 6} {s r : ℕ} {xs ys : List (Option ℕ)}
    (hx : diagram i s r xs) (hy : diagram j s r ys) :
    xs.Perm ys ↔ (signs i (decide (0<s)) (decide (0<r))).Perm
      (signs j (decide (0<s)) (decide (0<r))) := by
  obtain ⟨_,d,hd,hx⟩ := hx
  obtain ⟨_,e,he,hy⟩ := hy
  have hh := agrees_iff 2 s r 1 none pairs.toFinset d e
  have obs (n : ℕ) : observe n none = id := rfl
  simp only [agrees,obs,List.map_id_fun] at hh
  rw [← List.perm_append_left_iff (List.replicate (7*2^s*(7*2^r-1)) (some 0))]
  exact ⟨fun h => hd.symm.trans ((hh.mp (hx.trans (h.trans hy.symm))).trans he),
    fun h => hx.symm.trans ((hh.mpr (hd.trans (h.trans he.symm))).trans hy)⟩

/-- Boolean arguments record spatial and temporal positivity, respectively. -/
def comparison (x y : Bool) : Fin 6 × Fin 6 :=
  if x then (if y then (0,1) else (1,2)) else (if y then (1,3) else (4,5))

set_option maxHeartbeats 800000 in
theorem finite_comparison : ∀ (x y u v : Bool),
    (signs (comparison x y).1 u v).Perm (signs (comparison x y).2 u v) ↔
      (u,v) ≠ (x,y) := by decide


set_option maxHeartbeats 800000 in
/-- Direct comparison of the terminal counts H at depth two. -/
theorem threshold_two : ∀ (x y u v : Bool),
    aboveLevel 1 (signs (comparison x y).1 u v) =
      aboveLevel 1 (signs (comparison x y).2 u v) ↔ (u,v) ≠ (x,y) := by decide

theorem observe_two (N : ℕ) (hN : 2 ≤ N) (i : Fin 6) (u v : Bool) :
    (signs i u v).map (observe 0 (some N)) = signs i u v := by
  have ht (D : List ℕ) : observe 0 (some N) (terminal u v D) = terminal u v D := by
    simp only [observe,terminal,zero_add,Option.getD_some]
    split_ifs
    · rw [min_eq_right hN]
    · rw [min_eq_right (show 1 ≤ N by omega)]
  simp [signs,columns,ht]

theorem compare_truncated {i j : Fin 6} {s r N : ℕ} {xs ys : List (Option ℕ)}
    (hx : diagram i s r xs) (hy : diagram j s r ys) (hN : 2 ≤ N) :
    agrees s r (some N) xs ys ↔ (signs i (decide (0<s)) (decide (0<r))).Perm
      (signs j (decide (0<s)) (decide (0<r))) := by
  obtain ⟨_,d,hd,hx⟩ := hx
  obtain ⟨_,e,he,hy⟩ := hy
  have eq := agrees_iff 2 s r 1 (some N) pairs.toFinset d e
  have d' := hd.map (observe 0 (some N))
  have e' := he.map (observe 0 (some N))
  simp only [observe_two N hN,List.map_map,Function.comp_def] at d' e'
  have a := hx.map (observe (s+r) (some N))
  have b := hy.map (observe (s+r) (some N))
  rw [List.map_append] at a b
  exact ⟨fun h => d'.symm.trans ((eq.mp (a.trans ((h.append_left _).trans b.symm))).trans e'),
    fun h => (List.perm_append_left_iff _).mp
      (a.symm.trans ((eq.mpr (d'.trans (h.trans e'.symm))).trans b))⟩

section Scalar
variable {R L : Type*} [CommRing R] [CommRing L] {n : ℕ}

/-- The polynomial evaluated at the forward shift on scalar words. -/
def spatial (i : Fin 6) : (ZMod n → R) →+ (ZMod n → R) where
  toFun x j := ∑ k ∈ (poly R (row i)).support, (poly R (row i)).coeff k * x (j+k)
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp [mul_add,Finset.sum_add_distrib]

def action (i : Fin 6) (d : ℕ) : (ZMod n → R) →+ (ZMod n → R) where
  toFun x := (spatial i)^[d] x - x
  map_zero' := by
    have e : (spatial i)^[d] (0 : ZMod n → R) = 0 := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ_apply',ih,map_zero]
    rw [e,sub_self]
  map_add' x y := by
    have e : (spatial i)^[d] (x+y) = (spatial i)^[d] x + (spatial i)^[d] y := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ_apply',ih,map_add,iterate_succ_apply',iterate_succ_apply']
    rw [e,add_sub_add_comm]

theorem spatial_reduce (φ : R →+* L) (i : Fin 6) :
    Semiconj (fun x : ZMod n → R => fun j => φ (x j)) (spatial i) (spatial i) := by
  intro x
  funext j
  simp only [spatial,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_mul]
  rw [← poly_map φ (row i)]
  simp only [coeff_map]
  apply Eq.symm
  apply Finset.sum_subset (support_map_subset φ _)
  intro k _ h
  simp only [mem_support_iff,coeff_map,not_not] at h
  rw [h,zero_mul]

theorem action_reduce (φ : R →+* L) (i : Fin 6) (d : ℕ) (x : ZMod n → R) (j : ZMod n) :
    φ (action i d x j) = action i d (fun k => φ (x k)) j := by
  have he := (spatial_reduce (n := n) φ i).iterate_right d x
  change φ ((spatial i)^[d] x j - x j) = (spatial i)^[d] (fun k => φ (x k)) j - φ (x j)
  rw [map_sub]
  exact congrArg (· - φ (x j)) (congrFun he j)

theorem scalar_count (i : Fin 6) (n d a : ℕ) :
    returnCount n d (spatialLevels (P i) a) =
      Nat.card {x : ZMod n → ZMod (2^a) // action i d x = 0} := by
  let e := Equiv.funUnique (Fin 1) (ZMod n → ZMod (2^a))
  have hs : Semiconj e (spatialAct (spatialLevels (P i) a)) (spatial i) := by
    intro x
    change spatialAct (spatialLevels (P i) a) x default = spatial i (x default)
    have h : spatialLevels (P i) a default default = poly (ZMod (2 ^ a)) (row i) :=
      poly_map (projection 2 a) _
    funext j
    rw [spatialAct,Fintype.sum_unique,h,Polynomial.sum_def,Finset.sum_apply]
    rfl
  unfold returnCount
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e
  intro x
  rw [← e.injective.eq_iff]
  change e ((spatialAct (spatialLevels (P i) a))^[d] x) - e x = 0 ↔
    (spatial i)^[d] (e x) - e x = 0
  rw [hs.iterate_right d x]
end Scalar

def integralList (i : Fin 6) (s r : ℕ) (xs : List (Option ℕ)) : Prop :=
  ∃ u v : (ZMod (7*2^s) → Integral 2) ≃ₗ[Integral 2] (Fin xs.length → Integral 2),
    ∀ x j, v (action i (7*2^r) x) j =
      limitEntry (Integral 2) 2 (xs.get j) * u x j

theorem diagram.smith {i : Fin 6} {s r : ℕ} {xs : List (Option ℕ)} (h : diagram i s r xs) :
    LinearDiagonal.Presentation 2 xs
      (fun a (x : ZMod (7*2^s) → ZMod (2^a)) => action i (7*2^r) x) := by
  let n := 7*2^s
  let d := 7*2^r
  obtain ⟨ys,len,diag⟩ := additive_linear_smith_tower Nat.prime_two
    (I := ZMod n) (fun _ => action i d) (fun a => action_reduce (primeDrop 2 a) i d)
  have hy : KernelProfile 2 1 n
      (fun a => returnCount n d (spatialLevels (P i) a)) ys := by
    refine ⟨len.trans (ZMod.card n),?_⟩
    intro a
    dsimp only
    rw [one_mul,scalar_count]
    exact smith_kernel_card Nat.prime_two.pos (diag.level a).forget
  exact diag.reorder (KernelProfile.unique (by decide) (by decide) hy h.1)

theorem diagram.integral {i : Fin 6} {s r : ℕ} {xs : List (Option ℕ)} (h : diagram i s r xs) :
    integralList i s r xs := by
  obtain ⟨u,v,cu,cv,diag⟩ := h.smith
  obtain ⟨U,hu⟩ := BinaryReturn.lift_change u cu
  obtain ⟨V,hv⟩ := BinaryReturn.lift_change v cv
  refine ⟨U,V,fun x j => Subtype.ext (funext fun a => ?_)⟩
  change projection 2 a (V (action i (7*2^r) x) j) =
    projection 2 a (limitEntry (Integral 2) 2 (xs.get j) * U x j)
  rw [hv,map_mul,project_limitEntry,hu,
    show (fun k => projection 2 a (action i (7*2^r) x k)) =
      action i (7*2^r) (fun k => projection 2 a (x k)) from
        funext (action_reduce _ i _ x)]
  exact diag a (fun k => projection 2 a (x k)) j

/-- Proposition 4.5. The two polynomial lifts are fixed before the orders are chosen.
The lists diagonalize the returns over the integral inverse limit and differ
exactly for all order pairs of the specified class. -/
theorem integral_four_classes (x y : Bool) :
    ∃ i j : Fin 6,
      spatialLevels (P i) 1 = ducciP (ZMod (2 ^ 1)) ∧
      spatialLevels (P j) 1 = ducciP (ZMod (2 ^ 1)) ∧
      ∀ s r : ℕ,
        integralList i s r (listing i s r) ∧ integralList j s r (listing j s r) ∧
        ((listing i s r).Perm (listing j s r) ↔ (decide (0<s),decide (0<r)) ≠ (x,y)) ∧
        ∀ N, 2 ≤ N → (agrees s r (some N) (listing i s r) (listing j s r) ↔
          (decide (0<s),decide (0<r)) ≠ (x,y)) := by
  refine ⟨(comparison x y).1,(comparison x y).2,same_reduction _,same_reduction _,?_⟩
  intro s r
  have hx := all_orders (comparison x y).1 s r
  have hy := all_orders (comparison x y).2 s r
  exact ⟨hx.integral,hy.integral,(compare hx hy).trans (finite_comparison x y _ _),
    fun _ hN => (compare_truncated hx hy hN).trans (finite_comparison x y _ _)⟩

end
end FourExamples
end Ducci
