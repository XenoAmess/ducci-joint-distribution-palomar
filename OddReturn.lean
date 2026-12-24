module
public import OddContact
public import BinaryReturn

@[expose] public section
namespace Ducci.OddReturn
noncomputable section

open Grid Polynomial

abbrev Exponents := List (Option ℕ)

def localRat (p s r : ℕ) (c : Option ℕ) : Exponents :=
  shiftEntries (max s r-min s r)
    (if p=3 ∧ 0<min s r then contactIterations p 1 2 1 [some 1,none,none] (min s r-1)
      else contactIterations p 1 2 0 [c] (min s r))

def mass (p s r a : ℕ) (c : Option ℕ) (rational : Prop) : ℕ := by
  classical
  exact if rational then truncMass a (localRat p s r c)
    else truncMass a (localEntries p s r c)

def row (p s r h count : ℕ) : Exponents :=
  (List.range (min s r)).flatMap (fun i =>
    List.replicate (count*p^i) (some (s+r+h-2*(i+1))))

def ordinary (p b s r M R : ℕ) (C : Exponents) : Exponents :=
  List.replicate (b*p^s-M*p^min s r) (some 0) ++
    row p s r 1 ((p-1)*M-R) ++ row p s r 2 R ++ shiftEntries (s+r) C

def exceptional (p t s r : ℕ) : Prop := p=3 ∧ 0<min s r ∧ Even t

def entries (p b t s r M R : ℕ) (C : Exponents) : Exponents :=
  let l := ordinary p b s r M R C
  if p=3 ∧ 0<min s r ∧ Even t then
    none :: none :: ((l.erase (some (s+r))).erase (some (s+r+1)))
  else l

def weight (p total a h k : ℕ) :=
  ∑ i ∈ Finset.range k, p^i * min a (total+h-2*(i+1))

def term (total a : ℕ) (c : Option ℕ) := min a ((c.map fun v => v+total).getD a)

theorem step_mass (a u i p : ℕ) (xs : Exponents) :
    truncMass a (shiftEntries u (contactStep (1*p^i) (2*p^i) (1*p^(i+1)) xs)) =
      ((p-2)*p^i)*min a (1+u) + p^i*min a (2+u) + truncMass a (shiftEntries (u+2) xs) := by
  have eq : shiftEntries u (raiseEntries (raiseEntries xs)) = shiftEntries (u+2) xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp [shiftEntries,raiseEntries,Function.comp_def] at ih ⊢
      · exact ih
      · constructor
        · omega
        · exact ih
  have count : 2*p^i - p^i = p^i := by omega
  simp only [contactStep,one_mul,pow_succ' p i,← Nat.sub_mul,count]
  rw [show ∀ x y, shiftEntries u (x ++ y) = shiftEntries u x ++ shiftEntries u y from
    fun _ _ => List.map_append,eq]
  simp [truncMass,shiftEntries,List.sum_replicate,Nat.add_assoc]

theorem contact_mass (a u p k : ℕ) (c : Option ℕ) :
    truncMass a (shiftEntries u (contactIterations p 1 2 0 [c] k)) =
      (p-2) * weight p (u+2*k) a 1 k + weight p (u+2*k) a 2 k + term (u+2*k) a c := by
  induction k generalizing u with
  | zero => simp [truncMass,shiftEntries,contactIterations,weight,term]
  | succ k ih =>
    rw [contactIterations,zero_add,step_mass,ih,show u+2+2*k=u+2*(k+1) by omega]
    unfold weight
    rw [Finset.sum_range_succ,Finset.sum_range_succ _ k,
      show u+2*(k+1)+1-2*(k+1) = 1+u by omega,
      show u+2*(k+1)+2-2*(k+1) = 2+u by omega]
    ring

theorem exceptional_mass (a u k : ℕ) :
    truncMass a (shiftEntries u (contactIterations 3 1 2 1 [some 1,none,none] k)) +
      min a (u+2*(k+1)) + min a (u+2*(k+1)+1) =
    truncMass a (shiftEntries u (contactIterations 3 1 2 0 [some 1] (k+1))) + 2*a := by
  induction k generalizing u with
  | zero =>
    simp [contactIterations,contactStep,raiseEntries,shiftEntries,truncMass]
    omega
  | succ k ih =>
    conv_rhs => rw [contactIterations,zero_add,step_mass]
    rw [contactIterations,Nat.add_comm 1 k,step_mass]
    have h := ih (u+2)
    rw [show u+2+2*(k+1) = u+2*(k+1+1) by omega] at h
    omega

theorem ordinary_rat (p s r a : ℕ) (c : Option ℕ) (h : ¬(p=3 ∧ 0<min s r)) :
    truncMass a (localRat p s r c) =
      (p-2) * weight p (s+r) a 1 (min s r) + weight p (s+r) a 2 (min s r) +
      term (s+r) a c := by
  rw [localRat,ite_eq_right h,contact_mass,show max s r-min s r+2*min s r = s+r by omega]

theorem extraordinary_rat (s r a : ℕ) (h : 0<min s r) :
    truncMass a (localRat 3 s r (some 1)) + min a (s+r) + min a (s+r+1) =
      (3-2) * weight 3 (s+r) a 1 (min s r) + weight 3 (s+r) a 2 (min s r) +
      term (s+r) a (some 1) + 2*a := by
  have H := exceptional_mass a (max s r-min s r) (min s r-1)
  rw [Nat.sub_add_cancel h,contact_mass,show max s r-min s r+2*min s r = s+r by omega] at H
  rw [localRat,ite_eq_left ⟨rfl,h⟩]
  exact H

theorem nrat_mass (p s r a : ℕ) (c : Option ℕ) :
    truncMass a (localEntries p s r c) =
      (p-1) * weight p (s+r) a 1 (min s r) + term (s+r) a c := by
  have e := tower_mass_closed p s r a c
  simp only [weight,Finset.mul_sum,← Nat.mul_assoc,term]
  rw [← e]
  simp [localEntries,truncMass,List.sum_replicate]

theorem row_mass (p s r a h count : ℕ) :
    truncMass a (row p s r h count) = count * weight p (s+r) a h (min s r) := by
  have H := shifted_mass_range a 0 (fun i => count*p^i) (fun i => s+r+h-2*(i+1)) (min s r)
  rw [shiftEntries_zero] at H
  simpa only [row,weight,Finset.mul_sum,Nat.mul_assoc,Nat.add_zero] using H

theorem ordinary_mass (p b s r a M R : ℕ) (C : Exponents) :
    truncMass a (ordinary p b s r M R C) =
      ((p-1)*M-R)*weight p (s+r) a 1 (min s r) + R*weight p (s+r) a 2 (min s r) +
      truncMass a (shiftEntries (s+r) C) := by
  rw [← row_mass,← row_mass]
  simp [ordinary,truncMass,List.sum_replicate,Nat.add_assoc]

theorem row_length (p s r h count : ℕ) :
    (row p s r h count).length = count * ∑ i ∈ Finset.range (min s r), p^i := by
  unfold row
  generalize min s r = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_replicate,Finset.sum_range_succ,
      Nat.mul_add,ih]

theorem geometric {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (p-1) * (∑ i ∈ Finset.range k, p^i) + 1 = p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.mul_add,add_right_comm,ih,pow_succ',
      Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hp)]

theorem ordinary_length {p b s r M R : ℕ} {C : Exponents} (hp : 2 ≤ p)
    (low : R ≤ M) (high : M ≤ b) (len : C.length = M) :
    (ordinary p b s r M R C).length = b*p^s := by
  have le : R ≤ (p-1)*M := low.trans (Nat.le_mul_of_pos_left _ (by omega))
  have cap := Nat.mul_le_mul high (Nat.pow_le_pow_right (show 0 < p by omega) (min_le_left s r))
  unfold ordinary
  rw [List.length_append,List.length_append,List.length_append,List.length_replicate,
    row_length,row_length,shiftEntries,List.length_map,len,
    Nat.add_assoc (b*p^s-M*p^min s r),← Nat.add_mul,Nat.sub_add_cancel le]
  rw [show (p-1)*M*(∑ i ∈ Finset.range (min s r),p^i) = M*((p-1)*(∑ i ∈ Finset.range (min s r),p^i))
    by ring,Nat.add_assoc,← Nat.mul_succ,Nat.succ_eq_add_one,geometric (by omega : 0<p),Nat.sub_add_cancel cap]

def exceptionCount (p t s r : ℕ) : ℕ :=
  if p=3 ∧ 0<min s r ∧ Even t then 1 else 0

theorem exceptional_entries {p b t s r M R : ℕ} {C : Exponents}
    (has : p=3 → 0<min s r → Even t → 0<R ∧ some 1 ∈ C) :
    let xs := ordinary p b s r M R C
    let ys := entries p b t s r M R C
    ys.length = xs.length ∧ ∀ a, truncMass a ys +
      exceptionCount p t s r * (min a (s+r)+min a (s+r+1)) =
      truncMass a xs + exceptionCount p t s r * (2*a) := by
  dsimp only [entries,exceptionCount]
  split
  · rename_i h
    obtain ⟨hr,hc⟩ := has h.1 h.2.1 h.2.2
    let l := ordinary p b s r M R C
    have lo : some (s+r) ∈ l := by
      have rowMem : some (s+r) ∈ row p s r 2 R := by
        rw [row,List.mem_flatMap]
        exact ⟨0,List.mem_range.mpr h.2.1,by simp [hr.ne']⟩
      simp [l,ordinary,rowMem]
    have hi : some (s+r+1) ∈ l := by
      have mem : some (s+r+1) ∈ shiftEntries (s+r) C := by
        exact List.mem_map.mpr ⟨some 1,hc,by simp [Nat.add_comm]⟩
      simp [l,ordinary,mem]
    have p1 := List.perm_cons_erase lo
    have p2 := List.perm_cons_erase (show some (s+r+1) ∈ l.erase (some (s+r)) by
      have := p1.mem_iff.mp hi
      simpa using this)
    have rearr := p1.trans (List.Perm.cons _ p2)
    constructor
    · exact rearr.length_eq.symm
    · intro a
      have e := (rearr.map (fun c => min a (c.getD a))).sum_eq
      change _ = truncMass a l + _
      unfold truncMass
      rw [e]
      simp only [List.map_cons,List.sum_cons,Option.getD_none,Option.getD_some,min_self]
      unfold l at *
      omega
  · simp

section Gathering
variable {ι : Type*} (Z : Finset ι) (rat : ι → Prop) [DecidablePred rat] (c : ι → Option ℕ)

def baseList (Z : Finset ι) (c : ι → Option ℕ) : Exponents := Z.toList.map c

theorem base_length : (baseList Z c).length = Z.card := by simp [baseList]

theorem base_mass (u a : ℕ) :
    truncMass a (shiftEntries u (baseList Z c)) = ∑ i ∈ Z, term u a (c i) := by
  classical
  rw [← Finset.toList_toFinset Z, List.sum_toFinset _ Z.nodup_toList]
  simp [baseList,shiftEntries,truncMass,term,Function.comp_def]

theorem gather {p b t : ℕ} (hp : 2 ≤ p) (s r a : ℕ)
    (third : p=3 → (Z.filter rat).card = if Even t then 1 else 0)
    (one : p=3 → ∀ i ∈ Z, rat i → c i = some 1) :
    (∑ i ∈ Z, mass p s r a (c i) (rat i)) =
      truncMass a (entries p b t s r Z.card (Z.filter rat).card (baseList Z c)) := by
  let N := Z.filter rat
  let X := weight p (s+r) a 1 (min s r)
  let Y := weight p (s+r) a 2 (min s r)
  let e := if p=3 ∧ 0<min s r then 1 else 0
  let D := min a (s+r) + min a (s+r+1)
  have count : N.card * e = exceptionCount p t s r := by
    unfold exceptionCount e N
    split_ifs with h g g
    · rw [third h.1,ite_eq_left g.2.2]
    · rw [third h.1,ite_eq_right (by exact fun ht => g ⟨h.1,h.2,ht⟩)]
    · exact False.elim (h ⟨g.1,g.2.1⟩)
    · simp
  have per (i : ι) (hi : i ∈ Z) :
      mass p s r a (c i) (rat i) + (if rat i then e*D else 0) + (if rat i then X else 0) =
      (p-1)*X + (if rat i then Y + e*(2*a) else 0) + term (s+r) a (c i) := by
    by_cases h : rat i
    · have step : (p-1)*X = (p-2)*X+X := by
        rw [show p-1=p-2+1 by omega,Nat.succ_mul]
      simp only [mass,ite_eq_left h,step]
      by_cases hh : p=3 ∧ 0<min s r
      · have he : e = 1 := ite_eq_left hh
        rw [he,one hh.1 i hi h]
        have q := extraordinary_rat s r a hh.2
        rw [← hh.1] at q
        unfold X Y D
        omega
      · have he : e = 0 := ite_eq_right hh
        rw [he,ordinary_rat p s r a _ hh]
        unfold X Y
        omega
    · simp [mass,h,nrat_mass,X]
  have agg := Finset.sum_congr rfl per
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at agg
  have has : p=3 → 0<min s r → Even t → 0<N.card ∧ some 1 ∈ baseList Z c := by
    intro h _ ht
    have pos : 0<N.card := by rw [show N.card = 1 from (third h).trans (ite_eq_left ht)]; decide
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
    exact ⟨pos,List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,one h i hi hr⟩⟩
  have adjust := (exceptional_entries (b := b) (M := Z.card) has).2 a
  rw [ordinary_mass,base_mass] at adjust
  have bound : N.card ≤ (p-1)*Z.card :=
    (Finset.card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hmul : ((p-1)*Z.card-N.card)*X + N.card*X = Z.card*((p-1)*X) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel bound]
    ring
  rw [← Nat.mul_assoc N.card e,count,← Nat.mul_assoc N.card e,count] at agg
  change (∑ i ∈ Z, mass p s r a (c i) (rat i)) + exceptionCount p t s r * D + N.card*X =
      Z.card*((p-1)*X) + (N.card*Y+exceptionCount p t s r*(2*a)) +
        ∑ i ∈ Z, term (s+r) a (c i) at agg
  rw [← hmul] at agg
  change _ = truncMass a (entries p b t s r Z.card N.card (baseList Z c))
  unfold X Y D at agg
  omega

end Gathering

section Counting
variable {p b t : ℕ}

abbrev primeField (hp : p.Prime) : Field (ZMod p) :=
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  Field.ofIsUnitOrEqZero (fun x => or_iff_not_imp_right.mpr (Tower.scalar_unit hp x))

def H (hp : p.Prime) (b t : ℕ) : Polynomial (ZMod p) :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := primeField hp
  EuclideanDomain.gcd (X^b-1) ((1+X)^t-1)

def M (hp : p.Prime) (b t : ℕ) : ℕ := (H hp b t).natDegree

def R (hp : p.Prime) (b t : ℕ) : ℕ :=
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := primeField hp
  (EuclideanDomain.gcd (H hp b t) (X^(p-1)-1)).natDegree

def symbol (K : Type) [CommRing K] : Symbol2 K := scalarTime (1+Polynomial.X)
def pairs {K : Type} [CommRing K] (z : Roots K b) (w : Roots K t) :=
  zeroGrid (symbol K) z w

variable {K : Type} [Field K] (z : Roots K b) (w : Roots K t)

theorem pair_iff (u : Charts b t) : u ∈ pairs z w ↔ w.val u.2 = 1+z.val u.1 := by
  rw [pairs,mem_zeroGrid,symbol,scalarTime_zero,eval_add,eval_X,eval_one]

theorem inject (z : Roots K b) : Function.Injective z.val := by
  intro i j e
  by_contra h
  exact (z.separated i j h).ne_zero (sub_eq_zero.mpr e)

theorem proj_inj {u v : Charts b t} (hu : u ∈ pairs z w) (hv : v ∈ pairs z w)
    (h : z.val u.1 = z.val v.1) : u = v := by
  apply Prod.ext (inject z h)
  exact inject w (by rw [(pair_iff _ _ _).mp hu,(pair_iff _ _ _).mp hv,h])

theorem bounded : (pairs z w).card ≤ b := by
  have h : Set.InjOn (fun u : Charts b t => u.1) (pairs z w) := by
    intro u hu v hv he
    exact proj_inj z w hu hv (congrArg z.val he)
  rw [← Finset.card_image_of_injOn h]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin b)

variable [NeZero b] [NeZero t]

theorem count_gcd (hp : p.Prime) (φ : ZMod p →+* K)
    (P : Polynomial (ZMod p)) (dv : P ∣ X^b-1) (Q : K → Prop) [DecidablePred Q]
    (test : ∀ x, P.eval₂ φ x = 0 ↔ x^b = 1 ∧ (1+x)^t = 1 ∧ Q x) :
    ((pairs z w).filter fun u => Q (z.val u.1)).card = P.natDegree := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := primeField hp
  let U := Finset.univ.image z.val
  let F := (X:K[X])^b-1
  have hF : F ≠ 0 := by
    rw [show F = X^b - Polynomial.C (1:K) by simp [F]]
    exact (monic_X_pow_sub_C _ (NeZero.ne b)).ne_zero
  have deg : F.natDegree = U.card := by
    rw [Finset.card_image_of_injective _ (inject z),Finset.card_univ,Fintype.card_fin]
    simpa [F] using (natDegree_X_pow_sub_C (n := b) (1:K))
  have roots : F.roots = U.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ deg.le hF
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simp [F,z.pow_eq_one]
  have hd : P.map φ ∣ F := by
    simpa only [F,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one] using Polynomial.map_dvd φ dv
  have ne := ne_zero_of_dvd_ne_zero hF hd
  have nodup := Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hF hd) (by rw [roots]; exact U.nodup)
  have card : (P.map φ).roots.card = (P.map φ).natDegree := by
    have e : F.roots.card = F.natDegree := by rw [roots,deg]; rfl
    obtain ⟨q,hq⟩ := hd
    rw [hq] at hF e
    rw [roots_mul hF,Multiset.card_add,natDegree_mul ne (right_ne_zero_of_mul hF)] at e
    have := card_roots' q
    have := card_roots' (P.map φ)
    omega
  rw [← natDegree_map φ,← card]
  let V : Finset K := ⟨_,nodup⟩
  have mem (x : K) : x ∈ V ↔ x^b = 1 ∧ (1+x)^t = 1 ∧ Q x := by
    change x ∈ (P.map φ).roots ↔ _
    rw [mem_roots ne,IsRoot,eval_map,test]
  change _ = V.card
  apply Finset.card_bij (fun u _ => z.val u.1)
  · intro u hu
    obtain ⟨h,hq⟩ := Finset.mem_filter.mp hu
    rw [mem,← (pair_iff _ _ _).mp h]
    exact ⟨z.pow_eq_one _,w.pow_eq_one _,hq⟩
  · intro u hu v hv e
    exact proj_inj z w (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 e
  · intro x hx
    obtain ⟨hx,hy,hq⟩ := (mem x).mp hx
    obtain ⟨i,rfl⟩ := z.exhaustive hx
    obtain ⟨j,hj⟩ := w.exhaustive hy
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨(pair_iff _ _ _).mpr hj,hq⟩,rfl⟩

theorem count_M (hp : p.Prime) (φ : ZMod p →+* K) : (pairs z w).card = M hp b t := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := primeField hp
  have h := count_gcd z w hp φ (H hp b t) (EuclideanDomain.gcd_dvd_left _ _)
    (fun _ => True) (by
      intro x
      simp only [H,root_gcd_iff_root_left_right,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,
        eval₂_add,sub_eq_zero,and_true])
  simpa [M] using h

theorem count_R (hp : p.Prime) (φ : ZMod p →+* K) [DecidableEq K] :
    ((pairs z w).filter fun u => z.val u.1 = z.val u.1 ^ p).card = R hp b t := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := primeField hp
  apply count_gcd z w hp φ (EuclideanDomain.gcd (H hp b t) (X^(p-1)-1))
    ((EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _))
    (fun x => x = x^p)
  intro x
  simp only [H,root_gcd_iff_root_left_right,eval₂_sub,eval₂_pow,eval₂_X,eval₂_one,
    eval₂_add,sub_eq_zero,and_assoc]
  refine and_congr_right fun hx => and_congr_right fun _ => ?_
  have nz : x ≠ 0 := by rintro rfl; simp [NeZero.ne b] at hx
  rw [← mul_left_inj' nz,← pow_succ,Nat.sub_add_cancel hp.pos,one_mul,eq_comm]

end Counting

section Third
variable {b t : ℕ} [NeZero b] [NeZero t]

theorem root_ne {K : Type} [CommRing K] [Nontrivial K] (z : Roots K b) (i : Fin b) :
    z.val i ≠ 0 := by
  intro h
  have e := z.pow_eq_one i
  rw [h,zero_pow (NeZero.ne b)] at e
  exact zero_ne_one e

theorem third_pair {K : Type} [Field K] (three : (3:K) = 0)
    (z : Roots K b) (w : Roots K t) (u : Charts b t)
    (hu : u ∈ pairs z w) (fixed : z.val u.1 = z.val u.1 ^ 3) :
    z.val u.1 = 1 ∧ w.val u.2 = -1 ∧ Even t := by
  have eq := (pair_iff z w u).mp hu
  have x : z.val u.1 = 1 := by
    have split : z.val u.1 * (z.val u.1-1) * (1+z.val u.1) = 0 := by
      rw [show ∀ x : K, x*(x-1)*(1+x) = x^3-x from fun x => by ring,← fixed,sub_self]
    rw [← eq] at split
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp split).resolve_right
      (root_ne w _))).resolve_left (root_ne z _))
  have y : w.val u.2 = -1 := by
    rw [eq,x,eq_neg_iff_add_eq_zero,show (1:K)+1+1=3 by ring,three]
  refine ⟨x,y,?_⟩
  rcases Nat.even_or_odd t with h|h
  · exact h
  have r := w.pow_eq_one u.2
  rw [y,h.neg_one_pow] at r
  have bad : (1:K)+1 = 0 := (congrArg (· + (1:K)) r.symm).trans (neg_add_cancel _)
  rw [show (3:K) = 1+1+1 by ring,bad,zero_add] at three
  exact False.elim (one_ne_zero three)

theorem third_count {K : Type} [Field K] [DecidableEq K] (three : (3:K) = 0)
    (z : Roots K b) (w : Roots K t) :
    ((pairs z w).filter fun u => z.val u.1 = z.val u.1 ^ 3).card =
      if Even t then 1 else 0 := by
  split
  · rename_i ht
    obtain ⟨i,hi⟩ := z.exhaustive (one_pow b)
    obtain ⟨j,hj⟩ := w.exhaustive ht.neg_one_pow
    rw [Finset.card_eq_one]
    refine ⟨(i,j),?_⟩
    ext u
    rw [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hu,h⟩
      obtain ⟨x,y,_⟩ := third_pair three z w u hu h
      exact Prod.ext (inject z (x.trans hi.symm)) (inject w (y.trans hj.symm))
    · rintro rfl
      rw [pair_iff]
      simp only [hj,hi,one_pow,and_true]
      rw [eq_comm,eq_neg_iff_add_eq_zero,show (1:K)+1+1=3 by ring,three]
  · rename_i ht
    rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hu,h⟩ := Finset.mem_filter.mp hu
    exact ht (third_pair three z w u hu h).2.2

theorem third_depth (S : Tower 3) (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
    (hb : Nat.Coprime b 3) (ht : Nat.Coprime t 3)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)
    (u : Charts b t) (hu : u ∈ pairs (Z 1) (W 1))
    (fixed : (Z 1).val u.1 = (Z 1).val u.1 ^ 3)
    (c : Option ℕ) (hd : ∀ a : ℕ, (W (a+1)).val u.2 = 1+(Z (a+1)).val u.1 ↔
      a+1 ≤ c.getD (a+1)) : c = some 1 := by
  let _ := S.field.toField
  have three : (3:S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_three
  obtain ⟨hx,hy,even⟩ := third_pair three (Z 1) (W 1) u hu fixed
  have x := S.root_unique Nat.prime_three hb (fun a => (Z a).val u.1) (fun _ => 1)
    (fun a => cz a _) (fun a => map_one _) (fun a => (Z a).pow_eq_one _)
    (fun _ => one_pow _) hx
  have y := S.root_unique Nat.prime_three ht (fun a => (W a).val u.2) (fun _ => -1)
    (fun a => cw a _) (fun a => by rw [map_neg,map_one]) (fun a => (W a).pow_eq_one _)
    (fun _ => even.neg_one_pow) hy
  have nz : (3:S.R 2) ≠ 0 := by
    intro h
    have bad := ((S.co.drop Nat.prime_three.pos 1).2.1 1).mp (by simpa using h)
    exact one_ne_zero ((map_one _).symm.trans bad)
  have low := (hd 0).mp ((pair_iff _ _ _).mp hu)
  have high : ¬(1+1 ≤ c.getD (1+1)) := by
    intro h
    have e := (hd 1).mpr h
    have X : (Z 2).val u.1 = 1 := congrFun x 2
    have Y : (W 2).val u.2 = -1 := congrFun y 2
    rw [X,Y,eq_comm,eq_neg_iff_add_eq_zero,show (1:S.R 2)+1+1=3 by ring] at e
    exact nz e
  cases c <;> simp at low high ⊢
  omega

end Third

section Geometry
variable {p b t : ℕ}

def A (K : Type) [CommRing K] := timeSymbol (ducciP K)

theorem map_A {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) :
    (mapSymbol φ).mapMatrix (A K) = A L := by
  rw [A,map_timeSymbol]
  congr 1
  ext i j : 1
  change ((1+X : K[X]).map φ) = (1+X:L[X])
  simp

theorem det_A (K : Type) [CommRing K] : (A K).det = symbol K := by
  rw [A,scalarTime_det]
  rfl

theorem regular {K : Type} [Field K] (hp : p.Prime) (hzero : (p:K) = 0)
    {x y : K} (hy : y ≠ 0) (hx : y = 1+x → x ≠ x^p) :
    independentAt p (symbol K) x y := by
  rw [symbol,scalarTime_independent]
  simp only [eval_add,eval_X,eval_one,derivative_add,derivative_one,derivative_X,zero_add,mul_one]
  intro h
  refine ⟨hy,?_⟩
  intro c hc e
  apply hx h
  rw [h] at e
  have eq := congrArg (fun z => z^p) e
  have bin := bin_expansion hp x
  rw [hzero,zero_mul,zero_mul,add_zero,sub_eq_iff_eq_add,add_comm (x^p)] at bin
  change x^p = (c*(1+x))^p at eq
  rw [mul_pow,← hc,bin] at eq
  have ne : c ≠ 1 := by
    rintro rfl
    rw [one_mul] at e
    exact one_ne_zero (add_right_cancel (e.symm.trans (zero_add x).symm))
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ne))
  rw [sub_mul,sub_mul,one_mul,one_mul]
  rw [mul_add,mul_one] at e eq
  exact (sub_eq_iff_eq_add.mpr e).trans (sub_eq_iff_eq_add.mpr eq).symm

variable (S : Tower p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def depth (u : Charts b t) :=
  scalarDepth (fun a => (W a).val u.2 - (1 + (Z a).val u.1))

include cz cw in
theorem depth_spec (hp : p.Prime) (u : Charts b t) (a : ℕ) :
    (W a).val u.2 = 1 + (Z a).val u.1 ↔ a ≤ (depth S Z W u).getD a := by
  rw [← sub_eq_zero]
  exact scalarDepth_spec (π := S.π) (x := fun a => (W a).val u.2 - (1 + (Z a).val u.1))
    (by intro a; rw [map_sub,map_add,map_one,cz,cw])
    (precision_zero_eq (S.co.drop hp.pos 0) _) a

def atChart (u : Charts b t) (a : ℕ) :=
  chartMatrix (Z a) (W a) (A (S.R a)) u

theorem chart_det (u : Charts b t) (a : ℕ) :
    (atChart S Z W u a).det =
      Grid.normalize ((Z a).val u.1) ((W a).val u.2) (symbol (S.R a)) := by
  rw [atChart,chartMatrix,← RingHom.map_det,det_A]

include cz cw in
theorem compat (u : Charts b t) (a : ℕ) :
    (atChart S Z W u (a+1)).det.map (PowerSeries.map (S.π a)) =
      (atChart S Z W u a).det := by
  rw [chart_det,chart_det,normalize_map,cz,cw,← det_A,← det_A,RingHom.map_det,map_A]

theorem origin (u : Charts b t) :
    PowerSeries.constantCoeff ((atChart S Z W u 1).det.eval 1) = 0 ↔
      u ∈ pairs (Z 1) (W 1) := by
  rw [chart_det,normalize_origin,pairs,mem_zeroGrid]

variable [NeZero b] [NeZero t]

omit [NeZero b] in
include cz cw in
theorem nonrational (hp : p.Prime) (odd : p ≠ 2) (s r a : ℕ) (u : Charts b t)
    (limit : u ∈ pairs (Z 1) (W 1) → (Z 1).val u.1 ≠ (Z 1).val u.1 ^ p) :
    shiftBlockCount (p^s) (p^r) (atChart S Z W u (a+1)) =
      p^(S.f * (if u ∈ pairs (Z 1) (W 1) then
        truncMass (a+1) (localEntries p s r (depth S Z W u)) else 0)) := by
  classical
  let _ := S.field.toField
  have reg : regularAt p (atChart S Z W u 1).det := by
    rw [chart_det,regular_normalize]
    exact regular hp (S.residue_p_zero hp) (root_ne (W 1) _)
      (fun h => limit ((pair_iff _ _ _).mpr h))
  obtain ⟨d,hd,hc⟩ := one_chart_profile S.co hp S.hf S.unit (atChart S Z W u)
    (compat S Z W cz cw u) reg s r
  rw [hc,contribution]
  by_cases h : u ∈ pairs (Z 1) (W 1)
  · have hz := (origin S Z W u).mpr h
    have e : d = depth S Z W u := by
      apply depth_ext
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [← hd hz k,chart_det,signed_value_iff (S.co.drop hp.pos (k+1)).nil,
          ← depth_spec S Z W cz cw hp]
        simp [signedValueZero,odd,symbol,scalarTime_zero]
    rw [ite_eq_left h,ite_eq_left hz,e]
  · rw [ite_eq_right h,ite_eq_right (mt (origin S Z W u).mp h)]

end Geometry

section Assembly
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def rational (u : Charts b t) := (Z 1).val u.1 = (Z 1).val u.1 ^ p

def localMass (s r a : ℕ) (u : Charts b t) :=
  mass p s r a (depth S Z W u) (rational S Z u)

def base := baseList (pairs (Z 1) (W 1)) (depth S Z W)

include hp odd hb ht cz cw

theorem local_mass (s r a : ℕ) (u : Charts b t) :
    shiftBlockCount (p^s) (p^r) (atChart S Z W u (a+1)) =
    p^(S.f * (if u ∈ pairs (Z 1) (W 1) then localMass S Z W s r (a+1) u else 0)) := by
  by_cases h : u ∈ pairs (Z 1) (W 1)
  · rw [ite_eq_left h]
    by_cases fixed : rational S Z u
    · rw [localMass,mass,ite_eq_left fixed]
      have res : (W 1).val u.2 = 1+(Z 1).val u.1 := by
        rw [pairs,mem_zeroGrid,symbol,scalarTime_zero,eval_add,eval_X,eval_one] at h
        exact h
      unfold atChart chartMatrix A localRat
      exact S.odd_contact hp odd hb ht (fun a => (Z a).val u.1) (fun a => (W a).val u.2)
        (fun a => cz a u.1) (fun a => cw a u.2) (fun a => (Z a).pow_eq_one u.1)
        (fun a => (W a).pow_eq_one u.2) fixed res
        (depth S Z W u)
        (fun a => depth_spec S Z W cz cw hp u (a+1)) s r a
    · rw [localMass,mass,ite_eq_right fixed,nonrational S Z W cz cw hp odd _ _ _ u
        (fun _ => fixed),ite_eq_left h]
  · rw [ite_eq_right h,nonrational S Z W cz cw hp odd _ _ _ u (fun e => False.elim (h e)),
      ite_eq_right h]

theorem fixed_per_root (s r a : ℕ) :
    fixedCount (p^(a+1)) (b*p^s) (t*p^r) =
      p^(∑ u ∈ pairs (Z 1) (W 1), localMass S Z W s r (a+1) u) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have _ := (tower_level (S.co.drop hp.pos) hp S.hf S.unit a).1
  let nil := (S.co.drop hp.pos a).2.2.1
  rw [← ducci_fixed_count]
  change globalCount _ _ (A _) = _
  apply (Nat.pow_left_inj S.hf.ne').mp
  rw [← global_count_descent (scalarIn nil) (S.e _),map_A,
    global_count_split (Z (a+1)) (W (a+1)) hp nil s r hb ht,
    ← pow_mul,Nat.mul_comm _ S.f]
  have eq : (∑ u ∈ pairs (Z 1) (W 1), localMass S Z W s r (a+1) u) =
      ∑ u : Charts b t, if u ∈ pairs (Z 1) (W 1) then localMass S Z W s r (a+1) u else 0 := by
    simp [Finset.sum_ite_mem]
  rw [eq,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl (fun u _ => local_mass S hp odd hb ht Z W cz cw s r a u)

theorem odd_profile (s r : ℕ) :
    KernelProfile p 1 (b*p^s)
      (fun a => fixedCount (p^a) (b*p^s) (t*p^r))
      (entries p b t s r (M hp b t) (R hp b t) (base S Z W)) := by
  classical
  let _ := S.field.toField
  let U := pairs (Z 1) (W 1)
  let rat := rational S Z (t := t)
  let depth' := depth S Z W
  have hm : U.card = M hp b t := count_M _ _ hp (S.residueScalar hp)
  have hr : (U.filter rat).card = R hp b t := count_R _ _ hp (S.residueScalar hp)
  have third : p=3 → (U.filter rat).card = if Even t then 1 else 0 := by
    intro h
    subst p
    exact third_count (by simpa using S.residue_p_zero hp) (Z 1) (W 1)
  have one : p=3 → ∀ u ∈ U, rat u → depth' u = some 1 := by
    intro h u hu fixed
    subst p
    exact third_depth S Z W hb ht cz cw u hu fixed _
      (fun a => depth_spec S Z W cz cw hp u (a+1))
  rw [← hm,← hr]
  constructor
  · have has : p=3 → 0<min s r → Even t → 0<(U.filter rat).card ∧ some 1 ∈ base S Z W := by
      intro h _ ht
      have pos : 0<(U.filter rat).card := by rw [third h,ite_eq_left ht]; decide
      obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
      obtain ⟨hu,hf⟩ := Finset.mem_filter.mp hu
      exact ⟨pos,List.mem_map.mpr ⟨u,Finset.mem_toList.mpr hu,one h u hu hf⟩⟩
    rw [(exceptional_entries has).1]
    exact ordinary_length hp.two_le (Finset.card_filter_le _ _) (bounded _ _) (base_length _ _)
  · intro a
    rw [one_mul]
    cases a with
    | zero =>
      simp only [truncMass,Nat.zero_min,List.map_const',List.sum_replicate,smul_eq_mul,
        mul_zero,pow_zero]
      have _ : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,
        ⟨⟨0,show step^[t*p^r] 0 = _ from Subsingleton.elim _ _⟩⟩⟩
    | succ a =>
      exact (fixed_per_root S hp odd hb ht Z W cz cw s r a).trans
        (congrArg (p^·) (gather U rat depth' (b := b) hp.two_le s r (a+1) third one))
end Assembly

/-- The positive entries of a base Smith list, retaining infinities. -/
def IsBase (p b t : ℕ) (C : Exponents) : Prop :=
  some 0 ∉ C ∧ ∀ a, fixedCount (p^a) b t = p^truncMass a C

theorem base_of_smith {p b t : ℕ} (hp : p.Prime) {xs : Exponents}
    (h : LinearDiagonal.Presentation p xs (fun a (x : Word (p^a) b) => step^[t] x - x)) :
    IsBase p b t (xs.filter (· != some 0)) := by
  refine ⟨by simp,?_⟩
  intro a
  rw [nonunit_mass]
  have eq : Nat.card {x : Word (p^a) b // step^[t] x - x = 0} = fixedCount (p^a) b t :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => sub_eq_zero)
  exact eq.symm.trans (smith_kernel_card hp.pos (h.level a).forget)

theorem IsBase.perm {p b t : ℕ} (hp : p.Prime) {C D : Exponents}
    (h : IsBase p b t C) (g : IsBase p b t D) : C.Perm D := by
  have perm := truncMass_perm (xs := C) (ys := D) (fun a =>
    Nat.pow_right_injective hp.two_le ((h.2 a).symm.trans (g.2 a)))
  have clean (l : Exponents) (no : some 0 ∉ l) : l.filter (· != some 0) = l := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact bne_iff_ne.mpr (fun h => no (h ▸ hx))
  rwa [clean _ h.1,clean _ g.1] at perm

theorem entries_perm {C D : Exponents} (h : C.Perm D) (p b t s r M R : ℕ) :
    (entries p b t s r M R C).Perm (entries p b t s r M R D) := by
  have o : (ordinary p b s r M R C).Perm (ordinary p b s r M R D) :=
    List.Perm.append (List.Perm.refl _) (h.map (Option.map fun v => v+(s+r)))
  dsimp only [entries]
  split
  · exact List.Perm.cons _ (List.Perm.cons _ ((o.erase _).erase _))
  · exact o

theorem base_isBase {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
    (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
    (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j) :
    IsBase p b t (base S Z W) := by
  constructor
  · intro mem
    obtain ⟨u,hu,he⟩ := List.mem_map.mp mem
    have root := Finset.mem_toList.mp hu
    rw [pairs,mem_zeroGrid,symbol,scalarTime_zero,eval_add,eval_X,eval_one] at root
    have low := (depth_spec S Z W cz cw hp u 1).mp root
    rw [he] at low
    exact Nat.not_succ_le_zero _ low
  · intro a
    have h := (odd_profile S hp odd hb ht Z W cz cw 0 0).2 a
    simpa [entries,ordinary,row,shiftEntries_zero,truncMass,List.sum_replicate] using h

/-- One list at the prime-to-p orders determines every return table, without
retaining the labels of the roots. -/
theorem odd_smith {p b t : ℕ} [NeZero b] [NeZero t]
    (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    (∃ C, IsBase p b t C) ∧
    ∀ C, IsBase p b t C → C.length = M hp b t ∧
      ∀ s r,
        let xs := entries p b t s r (M hp b t) (R hp b t) C
        KernelProfile p 1 (b*p^s) (fun a => fixedCount (p^a) (b*p^s) (t*p^r)) xs ∧
        LinearDiagonal.Presentation p xs
          (fun a (x : Word (p^a) (b*p^s)) => step^[t*p^r] x - x) := by
  obtain ⟨S,⟨z⟩,⟨w⟩⟩ := Tower.exists_grid hp hb ht
  obtain ⟨Z,_,cz⟩ := lift_roots (S.co.drop hp.pos) hp S.hf S.unit hb z
  obtain ⟨W,_,cw⟩ := lift_roots (S.co.drop hp.pos) hp S.hf S.unit ht w
  have base0 := base_isBase S hp odd hb ht Z W cz cw
  refine ⟨⟨_,base0⟩,?_⟩
  intro C hc
  have perm := base0.perm hp hc
  constructor
  · let _ := S.field.toField
    rw [← perm.length_eq,base,base_length]
    exact count_M _ _ hp (S.residueScalar hp)
  · intro s r
    have _ : NeZero p := ⟨hp.ne_zero⟩
    have profile := odd_profile S hp odd hb ht Z W cz cw s r
    have eq := entries_perm perm p b t s r (M hp b t) (R hp b t)
    have prof : KernelProfile p 1 (b*p^s)
        (fun a => fixedCount (p^a) (b*p^s) (t*p^r))
        (entries p b t s r (M hp b t) (R hp b t) C) := by
      refine ⟨eq.length_eq.symm.trans profile.1,?_⟩
      intro a
      exact (profile.2 a).trans (congrArg (fun z => p^(1*z))
        (eq.map (fun c : Option ℕ => min a (c.getD a))).sum_eq)
    exact ⟨prof,BinaryReturn.return_smith_of_profile hp prof⟩

/-- Theorem 5.2 at all positive lengths and times.  The same table supplies
linear changes of coordinates over the inverse limit and every kernel count. -/
theorem integral_odd_return {p n d : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (hn : 0 < n) (hd : 0 < d) :
    let s := n.factorization p
    let r := d.factorization p
    let b := n / p^s
    let t := d / p^r
    (∃ C, IsBase p b t C) ∧
    ∀ C, IsBase p b t C →
      let xs := entries p b t s r (M hp b t) (R hp b t) C
      C.length = M hp b t ∧
      KernelProfile p 1 n (fun a => fixedCount (p^a) n d) xs ∧
      ∃ u v : (ZMod n → Integral p) ≃ₗ[Integral p] (Fin xs.length → Integral p),
        ∀ x i, v (BinaryReturn.integralStep^[d] x - x) i =
          limitEntry (Integral p) p (xs.get i) * u x i := by
  let s := n.factorization p
  let r := d.factorization p
  let b := n / p^s
  let t := d / p^r
  have en : b*p^s = n := by rw [Nat.mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have ed : t*p^r = d := by rw [Nat.mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self d p
  have _ : NeZero b := ⟨fun h => hn.ne' (by rw [← en,h,zero_mul])⟩
  have _ : NeZero t := ⟨fun h => hd.ne' (by rw [← ed,h,zero_mul])⟩
  obtain ⟨ex,h⟩ := odd_smith (b := b) (t := t) hp odd
    (Nat.coprime_ordCompl hp hn.ne').symm (Nat.coprime_ordCompl hp hd.ne').symm
  refine ⟨ex,fun C hc => ?_⟩
  obtain ⟨len,prof⟩ := h C hc
  obtain ⟨ker,pres⟩ := prof s r
  rw [en,ed] at ker pres
  exact ⟨len,ker,BinaryReturn.return_limit_smith pres⟩

section Orbits
variable {p b t : ℕ} [NeZero b] [NeZero t] (S : Tower p)
  (hp : p.Prime) (odd : p ≠ 2) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
  (Z : ∀ a, Roots (S.R a) b) (W : ∀ a, Roots (S.R a) t)
  (cz : ∀ a i, S.π a ((Z (a+1)).val i) = (Z a).val i)
  (cw : ∀ a j, S.π a ((W (a+1)).val j) = (W a).val j)

def adjacent (u v : ↥(pairs (Z 1) (W 1))) : Prop :=
  (Z 1).val u.val.1 ^ p = (Z 1).val v.val.1 ∧
  (W 1).val u.val.2 ^ p = (W 1).val v.val.2

abbrev orbitRelation := Relation.EqvGen.setoid (adjacent S Z W)

def orbitMass (s r a : ℕ) : ℕ :=
  let E := orbitRelation S Z W
  let _ := Fintype.ofFinite (Quotient E)
  ∑ q : Quotient E,
    Nat.card {u // Quotient.mk E u = q} * localMass S Z W s r a q.out.val

include hp hb ht cz cw

theorem adjacent_mass (s r a : ℕ) {u v : ↥(pairs (Z 1) (W 1))}
    (h : adjacent S Z W u v) :
    localMass S Z W s r a u.val = localMass S Z W s r a v.val := by
  have rat : rational S Z u.val = rational S Z v.val := by
    let _ := S.field.toField
    let _ : CharP (S.R 1) p := (CharP.charP_iff_prime_eq_zero hp).mpr (S.residue_p_zero hp)
    let f := Uniform.primeFrob (K := S.R 1) hp
    unfold rational
    rw [← h.1]
    exact propext f.injective.eq_iff.symm
  have same : depth S Z W u.val = depth S Z W v.val := by
    apply depth_ext
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [← depth_spec S Z W cz cw hp,← depth_spec S Z W cz cw hp,
        ← S.conjugate hp hb Z cz h.1,← S.conjugate hp ht W cw h.2]
      have H := S.signed_frobenius hp hb ht (a := k) 0 0 (A (ZMod (p^(k+1)))).det
        ((Z (k+1)).val u.val.1) ((W (k+1)).val u.val.2)
        ((Z (k+1)).pow_eq_one _) ((W (k+1)).pow_eq_one _)
      dsimp only at H
      rw [RingHom.map_det,map_A,det_A] at H
      simpa only [signedValueZero,not_lt_zero,false_and,
        and_false,or_false,symbol,scalarTime_zero,eval_add,eval_one,eval_X] using H
  rw [localMass,localMass,same,rat]

include odd in
/-- Each Frobenius orbit contributes its cardinality times the mass at any
one representative. The sum is over the actual shared-root orbits. -/
theorem fixed_per_orbit (s r a : ℕ) :
    fixedCount (p^(a+1)) (b*p^s) (t*p^r) = p^(orbitMass S Z W s r (a+1)) := by
  classical
  let E := orbitRelation S Z W
  let _ := Fintype.ofFinite (Quotient E)
  let f := fun u : ↥(pairs (Z 1) (W 1)) => localMass S Z W s r (a+1) u.val
  have same (u v : ↥(pairs (Z 1) (W 1))) (h : Quotient.mk E u = Quotient.mk E v) :
      f u = f v := by
    have H : Relation.EqvGen (adjacent S Z W) u v := Quotient.exact h
    clear h
    induction H with
    | rel x y he => exact adjacent_mass S hp hb ht Z W cz cw _ _ _ he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  rw [fixed_per_root S hp odd hb ht Z W cz cw,← Finset.sum_coe_sort]
  congr 1
  change (∑ u, f u) = ∑ q : Quotient E, Nat.card {u // Quotient.mk E u = q} * f q.out
  rw [← Fintype.sum_fiberwise (Quotient.mk E) f]
  apply Finset.sum_congr rfl
  intro q _
  rw [Nat.card_eq_fintype_card,← smul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_congr rfl (fun u _ => same _ _ (u.property.trans q.out_eq.symm))

end Orbits
end
end Ducci.OddReturn
