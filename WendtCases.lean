module
public import BaseRecovery

@[expose] public section
namespace Ducci.WendtCases
noncomputable section
open Grid Polynomial Uniform UniformReturn

abbrev Code := List ℤ

def plus : Code → Code → Code
  | [], ys => ys
  | xs, [] => xs
  | a::xs, b::ys => (a+b)::plus xs ys

def times (ys : Code) : Code → Code
  | [] => []
  | a::xs => plus (ys.map (a*·)) (0::times ys xs)

def power (xs : Code) : ℕ → Code
  | 0 => [1]
  | n+1 => times (power xs n) xs

def shift (xs : Code) (n : ℕ) := List.replicate n 0 ++ xs

def spread (n : ℕ) : Code → Code
  | [] => []
  | a::xs => a :: shift (spread n xs) n

def pad (xs : Code) (n : ℕ) := xs ++ List.replicate n 0

section Eval
variable (R : Type) [CommRing R]

def poly : Code → R[X]
  | [] => 0
  | a::xs => Polynomial.C (a:R) + X * poly xs

theorem poly_plus (xs ys : Code) : poly R (plus xs ys) = poly R xs + poly R ys := by
  induction xs generalizing ys with
  | nil => simp [plus,poly]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus,poly]
    | cons b ys => simp only [plus,poly,ih,Int.cast_add,map_add]; ring

theorem poly_scale (a : ℤ) (xs : Code) :
    poly R (xs.map (a*·)) = Polynomial.C (a:R) * poly R xs := by
  induction xs with
  | nil => simp [poly]
  | cons b xs ih =>
    simp only [List.map_cons,poly,ih,Int.cast_mul,map_mul]
    ring

theorem poly_times (xs ys : Code) :
    poly R (times ys xs) = poly R xs * poly R ys := by
  induction xs with
  | nil => simp [poly,times]
  | cons a xs ih =>
    simp only [times,poly_plus,poly_scale,poly,ih,Int.cast_zero,map_zero]
    ring

theorem poly_shift (xs : Code) (n : ℕ) : poly R (shift xs n) = X^n * poly R xs := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    rw [show shift xs (n+1) = 0::shift xs n by simp [shift,List.replicate_succ],
      poly,Int.cast_zero,map_zero,zero_add,ih,pow_succ',mul_assoc]

theorem poly_spread (n : ℕ) (xs : Code) :
    poly R (spread n xs) = (poly R xs).comp (X^(n+1)) := by
  induction xs with
  | nil => simp [poly,spread]
  | cons a xs ih =>
    rw [spread,poly,poly,poly_shift,ih,add_comp,C_comp,mul_comp,X_comp,pow_succ',mul_assoc]

theorem poly_power (xs : Code) (n : ℕ) :
    poly R (power xs n) = (poly R xs)^n := by
  induction n with
  | zero => simp [power,poly]
  | succ n ih => rw [power,poly_times,ih,pow_succ']

theorem poly_pad (xs : Code) (n : ℕ) : poly R (pad xs n) = poly R xs := by
  induction xs with
  | nil =>
    have e := poly_shift R [] n
    simpa [shift,pad,poly] using e
  | cons a xs ih =>
    rw [show pad (a::xs) n = a::pad xs n from rfl,poly,ih,poly]

theorem poly_map {S : Type} [CommRing S] (f : R →+* S) (xs : Code) :
    (poly R xs).map f = poly S xs := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih => simp [poly,ih]

theorem poly_monic [Nontrivial R] (xs : Code) :
    (poly R (xs ++ [1])).Monic ∧ (poly R (xs ++ [1])).natDegree = xs.length := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih =>
    rw [List.cons_append,poly,List.length_cons]
    have mo := monic_X.mul ih.1
    have deg := monic_X.natDegree_mul ih.1
    rw [natDegree_X,ih.2,Nat.add_comm] at deg
    have lt : (Polynomial.C (a:R)).natDegree < (X * poly R (xs ++ [1])).natDegree := by
      rw [deg,natDegree_C]
      omega
    exact ⟨mo.add_of_right (degree_lt_degree lt), (natDegree_add_eq_right_of_natDegree_lt lt).trans deg⟩

theorem poly_bound (xs : Code) (h : xs ≠ []) : (poly R xs).natDegree < xs.length := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [poly,List.length_cons]
    by_cases he : xs = []
    · simp [he,poly]
    have le := natDegree_mul_le (p:=X) (q:=poly R xs)
    have hX : (X:R[X]).natDegree ≤ 1 := natDegree_X_le
    have hc := natDegree_add_le (Polynomial.C (a:R)) (X*poly R xs)
    have := ih he
    rw [natDegree_C] at hc
    omega

theorem poly_mod [CharP R 11] (xs : Code) :
    poly R (xs.map (·%11)) = poly R xs := by
  have eq (x : ℤ) : ((x%11 : ℤ):R) = (x:R) := by
    have h := congrArg (fun a : ℤ => (a:R)) (Int.emod_add_mul_ediv x 11)
    have h11 : (11:R) = 0 := by simpa using CharP.cast_eq_zero R 11
    simpa [h11] using h
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,poly,eq,ih]

theorem certify [CharP R 11] (xs ys : Code) (h : xs.map (·%11) = ys.map (·%11)) :
    poly R xs = poly R ys := by rw [← poly_mod R xs,← poly_mod R ys,h]

end Eval

def divisor : Code := [10,2,2,0,0,1,1,5,0,0,0,10,2,2,0,0,9,9,1,0,0,0,6,10,10,0,0,9,9,1]
def leftCofactor : Code := [1,2,6,5,0,0,3,8,10,5,0,1,2,6,5,0,0,5,6,2,1,0,5,10,8,3,0,0,5,6,2,1]
def rightCofactor : Code := [0,6,2,6,0,0,6,9,2,5,0,0,6,2,6,0,0,10,4,7,1,0,0,8,10,8,0,0,10,4,7,1]
def leftBezout : Code := [1,1,5,0,0,0,3,5,5,0,0,1,1,5,0,0,0,5,1,1,0,0,5,5,3,0,0,0,5,1,1]
def rightBezout : Code := [5,9,5,0,0,5,2,9,6,0,0,5,9,5,0,0,1,7,4,10,0,0,3,1,3,0,0,1,7,4,10]
def sixth : Code := [1,3,7,9,7,3,1]
def other : Code := [10,5,5,3,6,6,8,9,5,7,3,1,10,8,4,6,2,3,5,5,8,6,6,1]
def corr : Code := [0,1,5,15,30,42,42,30,15,5,1]
def quotient : Code := [-9420762349189222244814762,-25269572782486418638896126,-54925181497103138544743910,
  -59311217429233439811695568,-29655608714616719905847784]
def witness : Code := [103628385841081444692962382,-32919856915893729051029760,-22462133671754401705464384,
  17593318578354144165591282,1546687183475747014333632,-6080247665104865574639240,
  1440186114677624531638344,1474018543097387306840898,-925761793730003361882828,
  -174165925637648033100396,349416454241959859028582,-55672220302032256599599,
  -93314375908552864478955,47328899218404668887178,14608307372174802071484,
  -19675728442387055902260,1609778780302495344690,5739049905086854464612,-2334518547779284369293,
  -1081524953212270032425,1085182041179008723284,-1161755165988003334,-344363104952734914631,
  109763641145931127917,74525726888276452252,-58543608274573134585,-5077074719496224127,
  20210522088687396016,-4807475461424042778,-4893119649822169213,3081609353164763333,
  575466454327314348,-1161751303333427933,186246395566130190,309890786426982915,
  -157608988206329900,-48375693277773261,65435606144840969,-5419459986984022,
  -19065460955745003,7778178608974054,3585655771911957,-3609974224710714,7725296308075,
  1144334328243843,-365977311052486,-247262383057045,194809200407610,16662917728447,
  -67178812197408,16047495137535,16242997783579,-10257791801724,-1901333528791,
  3862616047262,-623044924941,-1029121673096,524847391647,160193918463,-217618577462,
  18242217555,63336326102,-25915235119,-11887640154,12008922415,-38528013,-3802661466,
  1220239087,820363794,-648242797,-54678064,223298427,-53566013,-53919264,34145085,
  6281710,-12842475,2084180,3417605,-1747761,-530462,723723,-61386,-210413,
  86346,39413,-39949,168,12640,-4071,-2721,2158,177,-739,176,180,-113,-21,42,
  -6,-12,6,2,-3,1]
def digit : Code := [4,1,5,8,4]
def sixBezout : Code := [3,1,1]
def digitBezout : Code := [5,10,7,5,8]
def corrBezout : Code := [6,6,6,0,7,6,9,6,7]
def frobBezout : Code := [5,2,5,3,1,10,3,4]

/-! Polynomial products and Bézout witnesses in ascending coefficient order.
The long identity for the numerator is checked over ℤ, before any reduction. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem certify_quotient :
    spread 10 corr = pad (plus (times witness sixth) (quotient.map (11*·))) 10 := by
  decide

section Eleven
variable (R : Type) [CommRing R] [CharP R 11]

theorem space_factor :
    (X:R[X])^60-1 = poly R divisor * poly R leftCofactor := by
  have eq := certify R (plus [-1] (shift [1] 60)) (times leftCofactor divisor) (by decide)
  rw [poly_plus,poly_shift,poly_times] at eq
  simpa [poly,sub_eq_add_neg,add_comm] using eq

theorem time_factor :
    (1+(X:R[X]))^60-1 = poly R divisor * poly R rightCofactor := by
  have eq := certify R (plus [-1] (times (power [1,1] 5) (power (plus [1] (shift [1] 11)) 5)))
    (times rightCofactor divisor) (by decide)
  rw [poly_plus,poly_times,poly_power,poly_power,poly_plus,poly_shift,poly_times] at eq
  have e : (1+(X:R[X]))^11 = 1+X^11 := by
    have h : (↑(11:ℕ):R[X]) = 0 := by
      rw [← Polynomial.C_eq_natCast,CharP.cast_eq_zero R 11,Polynomial.C_0]
    rw [prime_sum_power (show Nat.Prime 11 by decide) h,one_pow]
  rw [show 60=11*5+5 from rfl,pow_add,pow_mul,e]
  simpa [poly,sub_eq_add_neg,add_comm] using eq

theorem cofactor_bezout :
    poly R leftBezout * poly R leftCofactor + poly R rightBezout * poly R rightCofactor = 1 := by
  have eq := certify R (plus (times leftCofactor leftBezout) (times rightCofactor rightBezout))
    (pad [1] 61) (by decide)
  rw [poly_plus,poly_times,poly_times,poly_pad] at eq
  simpa [poly] using eq

theorem sixth_factor : poly R divisor = poly R sixth * poly R other := by
  have eq := certify R divisor (times other sixth) (by decide)
  rwa [poly_times] at eq

theorem quotient_mod : poly R quotient = poly R digit := certify R quotient digit (by decide)

theorem digit_bezout :
    poly R sixBezout * poly R sixth + poly R digitBezout * poly R digit = 1 := by
  have eq := certify R (plus (times sixth sixBezout) (times digit digitBezout))
    (pad [1] 8) (by decide)
  rw [poly_plus,poly_times,poly_times,poly_pad] at eq
  simpa [poly] using eq

end Eleven

theorem hp : Nat.Prime 11 := by decide

theorem correction_eq : correction 11 = poly ℤ corr := by
  apply mul_left_cancel₀ (show Polynomial.C ((11:ℕ):ℤ) ≠ 0 by norm_num)
  rw [correction_identity hp]
  simp [corr,poly]
  ring

theorem E_eq (R : Type) [CommRing R] : E R 11 = poly R corr := by
  rw [E,correction_eq,poly_map]

theorem E_factor (R : Type) [CommRing R] [CharP R 11] :
    E R 11 = (X*(1+X))*(X^2+X+1)*poly R sixth := by
  have h := certify R corr (times sixth (times [1,1,1] [0,1,1])) (by decide)
  rw [E_eq,h,poly_times,poly_times]
  simp [poly]
  ring

theorem no_rational (R : Type) [CommRing R] [CharP R 11] :
    poly R corrBezout * E R 11 + poly R frobBezout * (X^11-X) = X*(1+X) := by
  have h := certify R (plus (times corr corrBezout)
    (times (plus [0,-1] (shift [1] 11)) frobBezout)) (pad [0,1,1] 16) (by decide)
  rw [poly_plus,poly_times,poly_times,poly_plus,poly_shift,poly_pad] at h
  rw [E_eq]
  simp [poly] at h
  linear_combination h

theorem sixth_degree (R : Type) [CommRing R] [Nontrivial R] :
    (poly R sixth).Monic ∧ (poly R sixth).natDegree = 6 :=
  poly_monic R [1,3,7,9,7,3]

theorem numerator_eq (R : Type) [CommRing R] [Nontrivial R] :
    Unramified.numerator R 11 1 (poly R sixth) = Polynomial.C (11:R) * poly R quotient := by
  have h := congrArg (poly R) certify_quotient
  rw [poly_spread,poly_pad,poly_plus,poly_times,poly_scale] at h
  norm_num at h
  obtain ⟨mo,deg⟩ := sixth_degree R
  have dvd : poly R sixth ∣ poly R sixth * poly R witness := dvd_mul_right _ _
  rw [Unramified.numerator,E_eq,pow_one,h,add_modByMonic,
    (modByMonic_eq_zero_iff_dvd mo).mpr dvd,zero_add,modByMonic_eq_self_iff mo]
  apply degree_lt_degree
  have le := natDegree_mul_le (p:=Polynomial.C (11:R)) (q:=poly R quotient)
  rw [natDegree_C] at le
  have lt : (poly R quotient).natDegree < 5 := poly_bound R quotient (by decide)
  omega

local instance fieldEleven : Field (ZMod 11) := OddReturn.primeField hp

theorem no_exceptions : rho (ZMod 11) 11 = 0 := by
  rw [rho,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro x h
  obtain ⟨hv,he⟩ := Finset.mem_filter.mp h
  obtain ⟨h0,h1⟩ := (valid_mem x).mp hv
  have hx : x^11=x := by
    change x^(11-1+1) = x
    rw [pow_succ,fermat (ZMod.card 11) h0,one_mul]
  have e := congrArg (eval x) (no_rational (ZMod 11))
  simp [he,hx,h0,h1] at e

theorem gcd_degree : (OddReturn.H hp 60 60).natDegree = 29 := by
  have hd : (poly (ZMod 11) divisor).natDegree = 29 := by
    rw [show divisor = divisor.take 29 ++ [1] by decide]
    exact (poly_monic _ _).2
  rw [← hd]
  apply natDegree_eq_of_degree_eq
  apply degree_eq_degree_of_associated
  unfold OddReturn.H
  rw [space_factor,time_factor]
  apply associated_of_dvd_dvd
  · have eq := cofactor_bezout (ZMod 11)
    have eq' : poly (ZMod 11) divisor = poly _ leftBezout * (poly _ divisor * poly _ leftCofactor)
        + poly _ rightBezout * (poly _ divisor * poly _ rightCofactor) := by
      linear_combination -(poly (ZMod 11) divisor)*eq
    conv_rhs => rw [eq']
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
  · exact EuclideanDomain.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)

theorem sixth_orders :
    poly (ZMod 11) sixth ∣ X^60-1 ∧ poly (ZMod 11) sixth ∣ (1+X)^60-1 := by
  rw [space_factor,time_factor,sixth_factor]
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,dvd_mul_of_dvd_left (dvd_mul_right _ _) _⟩

theorem joint_degree : (jointGcd (poly (ZMod 11) sixth) 60 60).natDegree = 6 := by
  rw [← (sixth_degree (ZMod 11)).2]
  apply natDegree_eq_of_degree_eq
  apply degree_eq_degree_of_associated
  apply associated_of_dvd_dvd
  · exact (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
  · exact EuclideanDomain.dvd_gcd
      (EuclideanDomain.dvd_gcd (dvd_refl _) sixth_orders.1) sixth_orders.2

theorem second_level {K : Type} [Field K] [CharP K 11] [DecidableEq K]
    (ι : ZMod 11 →+* K) {S : Finset K}
    (hs : S = (((E K 11).roots.toFinset.erase 0).erase (-1)).filter (fun x => x^2+x+1 ≠ 0))
    {B : (ZMod 11)[X]} (hm : B.Monic) (hd : B.natDegree = 6)
    (hB : B.map ι = simplePoly S) : B = poly (ZMod 11) sixth := by
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le hm (sixth_degree _).1 ?_
    (by rw [(sixth_degree _).2,hd])
  rw [← map_dvd_map' ι,hB,poly_map,simple_dvd_iff]
  intro x hx
  rw [hs,Finset.mem_filter,Finset.mem_erase,Finset.mem_erase,
    Multiset.mem_toFinset,mem_roots (E_degree K hp).1.ne_zero,IsRoot.def] at hx
  obtain ⟨⟨hx1,h0,hE⟩,hc⟩ := hx
  have h1 : 1+x ≠ 0 := by rwa [ne_eq,add_comm,← eq_neg_iff_add_eq_zero]
  rw [E_factor] at hE
  simpa [mul_eq_zero,h0,h1,hc] using hE

theorem third_level {B : ℕ → (ZMod 11)[X]} (recB : Recurrence 11 B)
    (h2 : B 2 = poly (ZMod 11) sixth) (h3 : (B 3).Monic) : B 3 = 1 := by
  let _ : IsDomain (Integral 11) := (Tower.prime hp).domain hp
  have hne : B 2 ≠ 1 := by
    intro e
    have hd := (sixth_degree (ZMod 11)).2
    rw [← h2,e,natDegree_one] at hd
    contradiction
  obtain ⟨q,hq,h⟩ := recB 2 le_rfl hne (poly (Integral 11) sixth) (sixth_degree _).1
    (by rw [poly_map,h2])
  have h11 : ((11:ℕ):Integral 11) ≠ 0 := (Tower.prime hp).p_ne hp
  have qe : q = poly (Integral 11) quotient := by
    apply mul_left_cancel₀ (show Polynomial.C ((11:ℕ):Integral 11) ≠ 0 from C_ne_zero.mpr h11)
    change Unramified.numerator _ 11 1 _ = Polynomial.C (((11:ℕ):Integral 11)^1) * q at hq
    rw [pow_one] at hq
    rw [← hq,numerator_eq]
    norm_num
  have dvd := (h (B 3)).mp (dvd_refl _)
  rw [h2,qe,poly_map,quotient_mod] at dvd
  apply h3.eq_one_of_isUnit
  apply isUnit_of_dvd_one
  rw [← digit_bezout (ZMod 11)]
  exact dvd_add (dvd_mul_of_dvd_right dvd.1 _) (dvd_mul_of_dvd_right dvd.2 _)

theorem sharp :
    ∃ B : ℕ → (ZMod 11)[X], Recurrence 11 B ∧ B 2 = poly (ZMod 11) sixth ∧ B 3 = 1 ∧
      (∀ n d, 0 < n → 0 < d → U 11 2 n d ≤ 6 ∧ U 11 3 n d = 0) ∧
      U 11 2 60 60 = 6 := by
  obtain ⟨_,T,X,B,_,hs,hd,_,recB,all⟩ := uniform_return hp (by decide)
  let _ := finiteResidue T hp
  let _ := Classical.typeDecidableEq (T.R 1)
  let _ := T.field.toField
  let _ : CharP (T.R 1) 11 := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  obtain ⟨map,mo,_,_,_,_,_,_,u2,_⟩ := all 2 le_rfl
  obtain ⟨_,mo3,_,_,_,_,_,_,u3,_⟩ := all 3 (by decide)
  rw [no_exceptions] at hd
  have h2 := second_level (T.residueScalar hp) hs mo hd map
  have h3 := third_level recB h2 mo3
  refine ⟨B,recB,h2,h3,?_,?_⟩
  · intro n d hn hd'
    have le := (u3 n d hn hd').2.1
    rw [h3,natDegree_one] at le
    exact ⟨(u2 n d hn hd').2.1.trans hd.le,Nat.eq_zero_of_le_zero le⟩
  · rw [(u2 60 60 (by decide) (by decide)).1,h2,joint_degree]

theorem count_identities (xs : OddReturn.Exponents) :
    let ys := xs.filter (· != some 0)
    xs.length = ys.length + xs.count (some 0) ∧
      ys.count none = xs.count none ∧
      ys.length = xs.count none + xs.count (some 1) + finiteAbove 2 xs ∧
      finiteAbove 2 xs = xs.count (some 2) + finiteAbove 3 xs := by
  induction xs with
  | nil => simp [finiteAbove]
  | cons x xs ih =>
    have h (i : ℕ) : finiteAbove i (x::xs) =
        (if i ≤ x.getD 0 then 1 else 0) + finiteAbove i xs := by
      simp [finiteAbove,List.filter_cons]
      split <;> simp [Nat.add_comm]
    simp only [h,List.length_cons,List.count_cons,List.filter_cons]
    cases x with
    | none => simp; omega
    | some j =>
      match j with
      | 0 | 1 | 2 | j+3 => simp; omega

/-- Multiplicities of the actual integral return operator at the singular
Wendt matrix of order 60. An infinite exponent is encoded by none. -/
theorem multiplicities :
    let xs := table 11 60 60
    Actual 11 60 60 xs ∧ xs.count (some 0) = 31 ∧ xs.count (some 1) = 21 ∧
      xs.count (some 2) = 6 ∧ xs.count none = 2 := by
  have actual := table_spec hp (by decide) (show 0 < 60 by decide) (show 0 < 60 by decide)
  have co : Nat.Coprime 60 11 := by decide
  have hb := OddReturn.base_of_smith hp (BinaryReturn.return_smith_of_profile hp actual.1)
  have len := ((OddReturn.odd_smith hp (by decide) co co).2 _ hb).1
  rw [OddReturn.M,gcd_degree] at len
  have inf := BaseRecovery.infinite_count hp (by decide) co co hb
  rw [ite_eq_left (show BaseRecovery.singular 60 60 from ⟨by decide,by decide⟩)] at inf
  obtain ⟨_,_,_,_,all,u2⟩ := sharp
  have u3 := (all 60 60 (by decide) (by decide)).2
  have hz : (60*60:ℕ).factorization 11 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [U,hz,zero_add] at u2 u3
  have := actual.1.1
  obtain ⟨ht,hz',h1,h2⟩ := count_identities (table 11 60 60)
  exact ⟨actual,by omega,by omega,by omega,by omega⟩

open BaseRecovery

def wendt (n : ℕ) : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.of fun i j => (n.choose (indexDistance i.val j.val) : ℤ)

theorem wendt_action {n : ℕ} [NeZero n] (x : ZMod n → ℤ) :
    (wendt n).mulVec x = integerStep^[n] x - x := by
  let δ := fun j l : ZMod n => if l=j then (1:ℤ) else 0
  have expand (k : ℕ) (i : ZMod n) :
      integerStep^[k] x i = ∑ j, integerStep^[k] (δ j) i * x j := by
    induction k generalizing i with
    | zero => simp [δ]
    | succ k ih =>
      simp only [Function.iterate_succ_apply',integerStep,add_mul,Finset.sum_add_distrib]
      rw [ih,ih]
  funext i
  change ∑ j, (wendt n) i j * x j = integerStep^[n] x i - x i
  have hw (j : ZMod n) : (wendt n) i j = integerStep^[n] (δ j) i - δ j i :=
    (wendt_entry i j).symm
  simp only [hw,sub_mul,Finset.sum_sub_distrib,← expand]
  simp [δ]

def pattern (i : ZMod 3) : ℤ := if i=0 then 1 else if i=1 then -1 else 0

theorem singular {n : ℕ} [NeZero n] (hd : 6 ∣ n) : (wendt n).det = 0 := by
  let f := ZMod.castHom (dvd_trans (show 3 ∣ 6 by decide) hd) (ZMod 3)
  let x : ZMod n → ℤ := pattern ∘ f
  have fixed : ∀ i, integerStep^[6] pattern i = pattern i := by decide
  have pull (k : ℕ) (i : ZMod n) : integerStep^[k] x i = integerStep^[k] pattern (f i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply',integerStep,ih,map_add,map_one]
  have period : integerStep^[6] x = x := by
    funext i
    rw [pull,fixed]
    rfl
  have hz : (wendt n).mulVec x = 0 := by
    obtain ⟨k,hk⟩ := hd
    have e : integerStep^[n] x = x := by
      refine (congrArg (fun m => integerStep^[m] x) hk).trans ?_
      rw [Function.iterate_mul,Function.iterate_fixed period]
    rw [wendt_action,e,sub_self]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz (i:=0)
  apply mem_nonZeroDivisors_of_ne_zero
  simp [x,pattern]

theorem singular_sixty : (wendt 60).det = 0 := singular (by decide)

end
end Ducci.WendtCases
