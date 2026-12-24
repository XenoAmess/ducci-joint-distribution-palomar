module
public import Critical
@[expose] public section
namespace Ducci

open PowerSeries

/-! The maximizing twist in Theorem 3.2.
    The variable U is the implicit series before twisting, and
    twistSeries U k is V-1 for the twist with exponent k. -/

section
variable {R S : Type*} [CommRing R] [CommRing S] {p s e k j : ℕ} {U : PowerSeries R}

theorem one_X_unit (R : Type*) [CommRing R] : IsUnit (1+X : PowerSeries R) :=
  isUnit_iff_constantCoeff.mpr (by simp)

noncomputable def twistSeries (U : PowerSeries R) (k : ℕ) : PowerSeries R :=
  (↑((one_X_unit R).unit^k)⁻¹ : PowerSeries R)*U-1

theorem twist_spec (U : PowerSeries R) (k : ℕ) :
    (1+X)^k*(1+twistSeries U k) = U := by
  have inv : (1+X)^k*(↑((one_X_unit R).unit^k)⁻¹ : PowerSeries R) = 1 :=
    ((one_X_unit R).unit^k).mul_inv
  rw [twistSeries,add_sub_cancel,← mul_assoc,inv,one_mul]

theorem twist_sub (U : PowerSeries R) (k : ℕ) :
    U-(1+X)^k = (1+X)^k*twistSeries U k := by
  have eq := twist_spec U k
  rw [mul_add,mul_one] at eq
  exact sub_eq_iff_eq_add'.mpr eq.symm

theorem twist_dvd (U : PowerSeries R) (k : ℕ) (g : PowerSeries R) :
    g ∣ U-(1+X)^k ↔ g ∣ twistSeries U k := by
  rw [twist_sub]
  exact ((one_X_unit R).pow k).dvd_mul_left

theorem twist_origin (U : PowerSeries R) (k : ℕ) :
    constantCoeff (twistSeries U k) = constantCoeff U-1 := by
  simpa using (congrArg constantCoeff (twist_sub U k)).symm

theorem twist_project (π : R →+* S) (U : PowerSeries R) (k : ℕ) :
    PowerSeries.map π (twistSeries U k) = twistSeries (PowerSeries.map π U) k := by
  have eq := congrArg (PowerSeries.map π) (twist_sub U k)
  rw [map_sub,map_mul,map_pow,map_add,map_one,map_X,twist_sub] at eq
  exact ((one_X_unit S).pow k).mul_right_inj.mp eq.symm

theorem twist_congr (U g : PowerSeries R) {a b : ℕ}
    (dv : g ∣ (1+X)^a-(1+X)^b) : g ∣ twistSeries U a-twistSeries U b := by
  apply ((one_X_unit R).pow a).dvd_mul_left.mp
  have eq : (1+X)^a*(twistSeries U a - twistSeries U b) =
      -((1+X)^a-(1+X)^b)*(1+twistSeries U b) := by
    rw [mul_sub,← twist_sub,neg_mul,sub_mul,twist_spec]
    ring
  rw [eq]
  exact dvd_mul_of_dvd_left (dvd_neg.mpr dv) _

theorem power_congr {a b q : ℕ} (eq : a ≡ b [MOD q]) :
    (1+X)^q-1 ∣ (1+X)^a-(1+X (R := R))^b := by
  have aux {m n : ℕ} (le : m ≤ n) (co : m ≡ n [MOD q]) :
      (1+X)^q-1 ∣ (1+X)^n-(1+X (R := R))^m := by
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' le).mp co
    have en : n = m+q*t := by rw [← ht,Nat.add_sub_of_le le]
    rw [en,pow_add,pow_mul,← mul_sub_one]
    rw [← mul_geom_sum ((1+X (R := R))^q) t]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rcases le_total a b with le|le
  · exact dvd_sub_comm.mp (aux le eq)
  · exact aux le eq.symm

theorem twist_modEq (U : PowerSeries R) {a b : ℕ} (co : a ≡ b [MOD p^s]) :
    iterLift p X s ∣ twistSeries U a - twistSeries U b :=
  twist_congr U _ (power_congr co)

theorem charp_X (hp : p.Prime) (hz : (p:R) = 0) (s : ℕ) :
    (1+X)^(p^s)-1 = (X:PowerSeries R)^(p^s) := by
  obtain ⟨v,hv⟩ := iter_monomial (R := R) hp s
  rw [← map_natCast (PowerSeries.C (R := R)),hz,map_zero,zero_mul,add_zero] at hv
  exact hv

theorem charp_power_lead (hp : p.Prime) (hz : (p:R) = 0) (s b : ℕ) :
    X^(p^s) ∣ (1+X (R := R))^(p^s*b)-1 ∧
    coeff (p^s) ((1+X)^(p^s*b)-1 : PowerSeries R) = (b:R) := by
  rw [pow_mul,← mul_geom_sum,charp_X hp hz]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply]
  simp [map_sum]

end
/-! The scalar input gamma lies in the prime field exactly when
    gamma is fixed by Frobenius. -/
section
variable {R : Type*} [CommRing R] {p : ℕ}

theorem prime_cast_fixed (hp : p.Prime) (hz : (p:R) = 0) (j : ℕ) : (j:R)^p = j := by
  induction j with
  | zero => rw [Nat.cast_zero,zero_pow hp.ne_zero]
  | succ j ih => rw [Nat.cast_succ,prime_sum_power hp hz,ih,one_pow]

theorem prime_fixed_digit [Nontrivial R] (hp : p.Prime) (hz : (p:R) = 0)
    (field : ∀ x : R, x ≠ 0 → IsUnit x) {x : R} (fixed : x^p = x) :
    ∃ j < p, x = (j:R) := by
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  let : NoZeroDivisors R := ⟨by
    intro a b h
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr ((field a ha).mul_right_eq_zero.mp h)⟩
  let : IsDomain R := NoZeroDivisors.to_isDomain R
  by_contra fail
  have neq (j : Fin p) : x ≠ (j.val:R) := fun eq => fail ⟨j.val,j.isLt,eq⟩
  let f : Option (Fin p) → R := fun i => i.elim x (fun j => (j.val:R))
  have inj : Function.Injective f := by
    rintro (_|i) (_|j) eq
    · rfl
    · exact (neq j eq).elim
    · exact (neq i eq.symm).elim
    · have co := (CharP.natCast_eq_natCast R p).mp (show (i.val:R) = (j.val:R) from eq)
      unfold Nat.ModEq at co
      rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at co
      exact congrArg some (Fin.ext co)
  let P : Polynomial R := Polynomial.X^p-Polynomial.X
  have deg : P.natDegree = p := by
    unfold P
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp.one_lt),
      Polynomial.natDegree_X_pow]
  have ev (i : Option (Fin p)) : Polynomial.eval (f i) P = 0 := by
    rw [show P = Polynomial.X^p-Polynomial.X from rfl,Polynomial.eval_sub,Polynomial.eval_pow,
      Polynomial.eval_X,sub_eq_zero]
    cases i with
    | none => exact fixed
    | some j => exact prime_cast_fixed hp hz j.val
  have e := P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj ev
    (by rw [deg,Fintype.card_option,Fintype.card_fin]; omega)
  rw [e,Polynomial.natDegree_zero] at deg
  exact hp.ne_zero deg.symm

theorem charp_power_order [Nontrivial R] (hp : p.Prime) (hz : (p:R) = 0)
    {n : ℕ} (hn : n ≠ 0) :
    X^(p^(n.factorization p)) ∣ (1+X (R := R))^n-1 ∧
    coeff (p^(n.factorization p)) ((1+X)^n-1 : PowerSeries R) ≠ 0 := by
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  let t := n.factorization p
  obtain ⟨b,eq⟩ := (hp.pow_dvd_iff_le_factorization hn).mpr (le_refl t)
  have nz : (b:R) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff R p]
    intro dv
    have bad : p^(t+1) ∣ n := by
      rw [pow_succ,eq]
      exact mul_dvd_mul_left _ dv
    have le : t+1 ≤ t := (hp.pow_dvd_iff_le_factorization hn).mp bad
    omega
  obtain ⟨dv,lead⟩ := charp_power_lead hp hz t b
  rw [← eq] at dv lead
  exact ⟨dv,lead.trans_ne nz⟩
end

def BestTwist {R : Type*} [CommRing R] (p s : ℕ) (U : PowerSeries R) (k e : ℕ) :=
  k < p^s ∧ e ≤ p^s ∧ X^e ∣ U-(1+X)^k ∧
    ∀ b < p^s, ∀ n ≤ p^s, X^n ∣ U-(1+X)^b → n ≤ e

section
variable {R : Type*} [CommRing R] {p s k e ρ : ℕ} {U : PowerSeries R}

theorem bestTwist_exists (hp : p.Prime) (s : ℕ) (U : PowerSeries R) :
    ∃ k e, BestTwist p s U k e := by
  classical
  let P := fun n : ℕ => ∃ k < p^s, X^n ∣ U-(1+X)^k
  have start : P 0 := ⟨0,pow_pos hp.pos _,by rw [pow_zero]; exact one_dvd _⟩
  obtain ⟨k,lt,div⟩ := Nat.findGreatest_spec (Nat.zero_le (p^s)) start
  exact ⟨k,_,lt,Nat.findGreatest_le _,div,
    fun b hb n hn dv => Nat.le_findGreatest hn (show P n from ⟨b,hb,dv⟩)⟩

theorem BestTwist.div (best : BestTwist p s U k e) : X^e ∣ twistSeries U k :=
  (twist_dvd U k _).mp best.2.2.1

theorem BestTwist.agree {l f : ℕ} (x : BestTwist p s U k e)
    (y : BestTwist p s U l f) : e = f :=
  le_antisymm (y.2.2.2 k x.1 e x.2.1 x.2.2.1) (x.2.2.2 l y.1 f y.2.1 y.2.2.1)

theorem BestTwist.max (best : BestTwist p s U k e) (hp : p.Prime) (hz : (p:R) = 0)
    (b n : ℕ) (le : n ≤ p^s) (dv : X^n ∣ U-(1+X)^b) : n ≤ e := by
  have co : b % p^s ≡ b [MOD p^s] := Nat.mod_mod _ _
  have rem := power_congr (R := R) co
  rw [charp_X hp hz] at rem
  apply best.2.2.2 _ (Nat.mod_lt b (pow_pos hp.pos s)) _ le
  rw [show U-(1+X)^(b%p^s) = U-(1+X)^b-((1+X)^(b%p^s)-(1+X)^b) by ring]
  exact dvd_sub dv (dvd_trans (pow_dvd_pow _ le) rem)

theorem next_X_dvd {x y : PowerSeries R} (dx : X^e ∣ x) (dy : X^e ∣ y)
    (eq : coeff e x = coeff e y) : X^(e+1) ∣ x-y := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub,sub_eq_zero]
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · exact eq
  · rw [X_pow_dvd_iff.mp dx _ lt,X_pow_dvd_iff.mp dy _ lt]

theorem BestTwist.exact (best : BestTwist p s U k e) (lt : e < p^s) :
    coeff e (twistSeries U k) ≠ 0 := by
  intro zero
  have dv : X^(e+1) ∣ twistSeries U k := by
    simpa using next_X_dvd best.div (dvd_zero _) (by rw [zero,map_zero])
  have le := best.2.2.2 k best.1 (e+1) lt ((twist_dvd U k _).mpr dv)
  omega

theorem BestTwist.at_least_two [Nontrivial R] (best : BestTwist p s U k e)
    (hp : p.Prime) (hz : (p:R) = 0) (field : ∀ x : R, x ≠ 0 → IsUnit x)
    (hs : 0 < s) (origin : constantCoeff U = 1) (fixed : coeff 1 U ^ p = coeff 1 U) : 2 ≤ e := by
  obtain ⟨b,_,hb⟩ := prime_fixed_digit hp hz field fixed
  have dv : X^1 ∣ U-1 := by simp [X_dvd_iff,origin]
  obtain ⟨db,cb⟩ := charp_power_lead hp hz 0 b
  rw [pow_zero,one_mul] at db cb
  have lead : coeff 1 (U-1) = coeff 1 ((1+X)^b-1 : PowerSeries R) := by
    simpa [map_sub,hb] using cb.symm
  have two := next_X_dvd dv db lead
  rw [sub_sub_sub_cancel_right] at two
  exact best.max hp hz _ _ (hp.two_le.trans (Nat.le_self_pow hs.ne' p)) two

theorem BestTwist.nonrational [Nontrivial R] (best : BestTwist p s U k e)
    (hp : p.Prime) (hz : (p:R) = 0) (field : ∀ x : R, x ≠ 0 → IsUnit x)
    (eq : e = p^ρ) (lt : e < p^s) :
    coeff e (twistSeries U k) ≠ coeff e (twistSeries U k)^p := by
  subst e
  intro fixed
  obtain ⟨b,_,hb⟩ := prime_fixed_digit hp hz field fixed.symm
  obtain ⟨db,cb⟩ := charp_power_lead hp hz ρ b
  have improve := next_X_dvd best.div db (hb.trans cb.symm)
  have dv : X^(p^ρ+1) ∣ U-(1+X)^(k+p^ρ*b) := by
    rw [pow_add (1+X),show U-(1+X)^k*(1+X)^(p^ρ*b) =
      (1+X)^k*(twistSeries U k-((1+X)^(p^ρ*b)-1)) by
        rw [mul_sub,← twist_sub]; ring]
    exact dvd_mul_of_dvd_right improve _
  have bound := best.max hp hz _ _ lt dv
  omega
end

/-! Exact order of the difference of two powers, and consequences
    for all maximizing exponents. -/
section
variable {R : Type*} [CommRing R] [Nontrivial R] {p s k l e ρ : ℕ} {U : PowerSeries R}

theorem charp_power_congr (hp : p.Prime) (hz : (p:R) = 0)
    (dv : X^e ∣ (1+X)^k-(1+X (R := R))^l)
    (bound : ∀ t, e ≤ p^t → ρ ≤ t) : k ≡ l [MOD p^ρ] := by
  have aux {a b : ℕ} (lt : a < b) (db : X^e ∣ (1+X)^b-(1+X (R := R))^a) :
      a ≡ b [MOD p^ρ] := by
    have ex : (1+X)^b-(1+X (R := R))^a = (1+X)^a*((1+X)^(b-a)-1) := by
      rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le lt.le]
    rw [ex,((one_X_unit R).pow a).dvd_mul_left] at db
    have nz := (Nat.sub_pos_of_lt lt).ne'
    apply (Nat.modEq_iff_dvd' lt.le).mpr
    apply (hp.pow_dvd_iff_le_factorization nz).mpr
    apply bound
    exact le_of_not_gt (fun smaller =>
      (charp_power_order hp hz nz).2 (X_pow_dvd_iff.mp db _ smaller))
  rcases lt_trichotomy k l with lt|eq|gt
  · exact aux lt (dvd_sub_comm.mp dv)
  · rw [eq]
  · exact (aux gt dv).symm

theorem BestTwist.congr (x : BestTwist p s U k e) (y : BestTwist p s U l e)
    (hp : p.Prime) (hz : (p:R) = 0) (le : p^ρ ≤ e) : k ≡ l [MOD p^ρ] := by
  have dv := dvd_sub y.2.2.1 x.2.2.1
  rw [sub_sub_sub_cancel_left] at dv
  exact charp_power_congr hp hz dv (fun _ h => (Nat.pow_le_pow_iff_right hp.one_lt).mp (le.trans h))

theorem BestTwist.congr_succ (x : BestTwist p s U k e) (y : BestTwist p s U l e)
    (hp : p.Prime) (hz : (p:R) = 0) (lt : p^ρ < e) : k ≡ l [MOD p^(ρ+1)] := by
  have dv := dvd_sub y.2.2.1 x.2.2.1
  rw [sub_sub_sub_cancel_left] at dv
  apply charp_power_congr hp hz dv
  intro t h
  exact Nat.lt_of_not_ge (fun he => lt.not_ge (h.trans (Nat.pow_le_pow_right hp.pos he)))
end

theorem twist_index {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ∃! ρ : ℕ, p^ρ ≤ e ∧ e < p^(ρ+1) := by
  let P := fun i : ℕ => p^i ≤ e
  let ρ := Nat.findGreatest P e
  have low : P ρ := Nat.findGreatest_spec (Nat.zero_le e) (by unfold P; rw [pow_zero]; exact he)
  have lt : ρ < e := (Nat.lt_pow_self hp.one_lt).trans_le low
  have high : e < p^(ρ+1) := lt_of_not_ge (Nat.findGreatest_is_greatest
    (P := P) (Nat.lt_succ_self ρ) lt)
  refine ⟨ρ,⟨low,high⟩,?_⟩
  intro i hi
  apply le_antisymm
  · exact Nat.le_findGreatest ((Nat.lt_pow_self hp.one_lt).trans_le hi.1).le hi.1
  · exact Nat.le_of_not_gt (fun h => hi.2.not_ge ((Nat.pow_le_pow_right hp.pos h).trans low))

section
variable {R : Type*} [CommRing R] {p s k l e n : ℕ} {U : PowerSeries R}

theorem twist_block_congr (U : PowerSeries R) (co : k ≡ l [MOD p^s]) :
    blockCount (iterLift p X s) (twistSeries U k) =
      blockCount (iterLift p X s) (twistSeries U l) :=
  block_associate 1 (by simpa using twist_modEq U co)

theorem twist_critical_congr (hp : p.Prime) (U : PowerSeries R) (co : k ≡ l [MOD p^(s+1)]) :
    criticalFactor hp s ∣ twistSeries U k - twistSeries U l := by
  have dv := twist_modEq U co
  rw [criticalFactor_product hp s] at dv
  exact dvd_trans (dvd_mul_right _ _) dv

theorem PowerAt.change {h z w : PowerSeries R} (x : PowerAt h z n) (dv : h ∣ z-w) :
    PowerAt h w n := by
  obtain ⟨u,hu⟩ := x
  refine ⟨u,?_⟩
  rw [show w-(u:PowerSeries R)*X^n =
      z-(u:PowerSeries R)*X^n-(z-w) by ring]
  exact dvd_sub hu dv
end

theorem twist_depth_congr {R : ℕ → Type*} [∀ i, CommRing (R i)] {p ρ k l : ℕ}
    (hp : p.Prime) (U : ∀ i, PowerSeries (R i)) (co : k ≡ l [MOD p^(ρ+1)]) (M : Option ℕ) :
    SeriesDepth ((p-1)*p^ρ) (fun a => criticalFactor (R := R a) hp ρ)
      (fun a => twistSeries (U a) k) M ↔
    SeriesDepth ((p-1)*p^ρ) (fun a => criticalFactor (R := R a) hp ρ)
      (fun a => twistSeries (U a) l) M :=
  ⟨fun x a => (x a).change (twist_critical_congr hp (U a) co),
    fun x a => (x a).change (twist_critical_congr hp (U a) co.symm)⟩

/-! Existence of an initial kernel profile. Choose the short
    remainder compatibly across the tower. A nonzero coefficient at
    some precision bounds the number of content divisions before
    exchange strictly decreases the width. -/
section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d w : ℕ} {h z : ∀ i, PowerSeries (R i)}

theorem short_tower_compatible (x : ∀ i, Fin w → R i)
    (co : ∀ a j, π a (x (a+1) j) = x a j) (a : ℕ) :
    PowerSeries.map (π a) (shortSeries w (x (a+1))) = shortSeries w (x a) := by
  apply PowerSeries.ext
  intro i
  rw [coeff_map]
  simp only [shortSeries,LinearMap.coe_mk,AddHom.coe_mk,coeff_mk]
  split <;> simp [co]

theorem short_tower_remainder (r : ∀ i, DigitDrop p i d (π i))
    (oh : ∀ a, InitialOrder (p:R a) w (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (coz : ∀ a, PowerSeries.map (π a) (z (a+1)) = z a) :
    ∃ x : ∀ i, Fin w → R i, (∀ a j, π a (x (a+1) j) = x a j) ∧
      ∀ a, blockCount (h a) (z a) = blockCount (h a) (shortSeries w (x a)) := by
  choose x hx using fun a => (short_bijective (r a).nil (oh a)).2 (blockMap (h a) (z a))
  refine ⟨x,?_,?_⟩
  · intro a j
    have eq := congrArg (blockReduction (π a) (h (a+1))) (hx (a+1))
    rw [blockReduction_short,blockReduction_mk,coh,coz,← hx a] at eq
    exact congrFun ((short_bijective (r a).nil (oh a)).1 eq) j
  · intro a
    apply block_associate 1
    rw [Units.val_one,one_mul,← cut_eq]
    exact (hx a).symm

theorem residue_dvd_tower (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (x : ∀ a, R a) (comp : ∀ a, π a (x (a+1)) = x a) (zero : x 1 = 0) (a : ℕ) :
    (p:R a) ∣ x a := by
  cases a with
  | zero => rw [precision_zero_eq (r 0) (x 0)]; exact dvd_zero _
  | succ i => exact tower_dvd_at_one r hp hd field x comp zero i

theorem short_tower_nonzero (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (oh : ∀ a, InitialOrder (p:R a) w (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (prior : ∀ v < w, ∀ t : ∀ a, PowerSeries (R a),
      (∀ a, InitialOrder (p:R a) v (t a)) →
      (∀ a, PowerSeries.map (π a) (t (a+1)) = t a) →
      ∃ xs, KernelProfile p d v (fun a => blockCount (t a) (h a)) xs)
    (n : ℕ) (x : ∀ i, Fin w → R i) (co : ∀ a j, π a (x (a+1) j) = x a j)
    (nz : ∃ j, x n j ≠ 0) :
    ∃ xs, KernelProfile p d w (fun a => blockCount (h a) (shortSeries w (x a))) xs := by
  induction n generalizing x with
  | zero =>
    obtain ⟨j,hj⟩ := nz
    exact (hj (precision_zero_eq (r 0) _)).elim
  | succ n ih =>
    by_cases ex : ∃ i, i < w ∧ coeff i (shortSeries w (x 1)) ≠ 0
    · classical
      obtain ⟨lt,top⟩ := Nat.find_spec ex
      have small (i : ℕ) (hi : i < Nat.find ex) : coeff i (shortSeries w (x 1)) = 0 :=
        of_not_not (fun ne => Nat.find_min ex hi ⟨hi.trans lt,ne⟩)
      have ct := short_tower_compatible x co
      have ot := contact_residue_order (h := fun a => shortSeries w (x a))
        (e := Nat.find ex) r hp hd field ct top small
      obtain ⟨xs,u⟩ := prior _ lt _ ot ct
      have y := u.pad lt.le
      refine ⟨_,y.1,?_⟩
      intro a
      exact (block_exchange (r a).nil (oh a) (ot a)).trans (y.2 a)
    · have zero (j : Fin w) : x 1 j = 0 := by
        by_contra ne
        exact ex ⟨j.val,j.isLt,by rwa [low_short]⟩
      have div (j : Fin w) := (divided_coordinate r (fun i => x i j) (fun i => co i j)
        (residue_dvd_tower r hp hd field _ (fun i => co i j) (zero j))).exists
      choose y cy dy using div
      let t := fun a (j : Fin w) => y j a
      have nez : ∃ j, t n j ≠ 0 := by
        obtain ⟨j,hj⟩ := nz
        refine ⟨j,?_⟩
        rw [dy j (n+1),Ne,(r n).2.1,cy] at hj
        exact hj
      obtain ⟨xs,u⟩ := ih t (fun a j => cy j a) nez
      refine ⟨raiseEntries xs,u.bump (blockCount_zero_precision (r 0) _ _) ?_⟩
      intro a
      have eq : x (a+1) = (p:R (a+1)) • t (a+1) := funext (fun j => dy j _)
      rw [eq,map_smul,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,(r a).lift hp.pos (oh _),
        coh,short_tower_compatible t (fun i j => cy j i)]

theorem block_profile_exists (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (oh : ∀ a, InitialOrder (p:R a) w (h a))
    (coh : ∀ a, PowerSeries.map (π a) (h (a+1)) = h a)
    (coz : ∀ a, PowerSeries.map (π a) (z (a+1)) = z a) :
    ∃ xs, KernelProfile p d w (fun a => blockCount (h a) (z a)) xs := by
  induction w using Nat.strong_induction_on generalizing h z with
  | ind w ih =>
    obtain ⟨x,co,eq⟩ := short_tower_remainder r oh coh coz
    simp only [eq]
    by_cases ex : ∃ n j, x n j ≠ 0
    · obtain ⟨n,nz⟩ := ex
      exact short_tower_nonzero r hp hd field oh coh
        (fun v lt t ot ct => ih v lt ot ct coh) n x co nz
    · have zero (a : ℕ) : x a = 0 :=
        funext (fun j => of_not_not (fun ne => ex ⟨a,j,ne⟩))
      refine ⟨List.replicate w none,List.length_replicate,?_⟩
      intro a
      dsimp only
      rw [zero,map_zero,block_vanish (r a).nil _ _ (oh _) (dvd_zero _),(r a).2.2.2.2]
      simp [truncMass,List.sum_replicate,← pow_mul]
      congr 1
      ring
end

/-! Initial lists and their independence of the maximizing exponent.
    The list T is D(f_rho,V-1). The list S is D(V-1,f_(rho+1))
    when the reversed step is needed. In its profile we count the
    exchanged quotient so the dependence on V is explicit. -/

def TwistSeed {R : ℕ → Type*} [∀ i, CommRing (R i)] {p : ℕ} (hp : p.Prime)
    (d k e ρ : ℕ) (U : ∀ i, PowerSeries (R i))
    (T S : List (Option ℕ)) (M : Option ℕ) :=
  KernelProfile p d (p^ρ) (fun i => blockCount (iterLift p X ρ) (twistSeries (U i) k)) T ∧
  (ρ = 0 → T.Perm [scalarDepth (fun i => constantCoeff (U i)-1)]) ∧
  (constantCoeff (U 2) ≠ 1 → T.Perm (List.replicate (p^ρ) (some 1))) ∧
  ((p-1)*p^ρ ≤ e →
    KernelProfile p d e (fun i => blockCount (iterLift p X (ρ+1)) (twistSeries (U i) k)) S ∧
    SeriesDepth ((p-1)*p^ρ) (fun i => criticalFactor (R := R i) hp ρ)
      (fun i => twistSeries (U i) k) M ∧
    (constantCoeff (U 2) ≠ 1 →
      S = balancedEntries e (M.map (·+p^ρ)) ∧
      ((p-1)*p^ρ < e → M = some ((p-1)*p^ρ))) ∧
    (constantCoeff (U 2) = 1 → e = (p-1)*p^ρ → S = exchangeTail e (p^ρ) T))

def twistEntries (p s j e ρ : ℕ) (T S : List (Option ℕ)) :=
  shiftEntries (j-s+ρ) (if (p-1)*p^ρ ≤ e then
    contactIterations p (p^ρ) e 1 (exchangeTail (p*p^ρ) e S) (s-(ρ+1))
  else contactIterations p (p^ρ) e 0 T (s-ρ))

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d s k l e ρ : ℕ} {U : ∀ i, PowerSeries (R i)} {hp : p.Prime}
variable {T S : List (Option ℕ)} {M : Option ℕ}

theorem TwistSeed.change [Nontrivial (R 1)] (x : TwistSeed hp d k e ρ U T S M)
    (odd : p ≠ 2) (hz : (p:R 1) = 0)
    (a : BestTwist p s (U 1) k e) (b : BestTwist p s (U 1) l e) (le : p^ρ ≤ e) :
    TwistSeed hp d l e ρ U T S M := by
  obtain ⟨tx,rank,shallow,high⟩ := x
  have co := a.congr b hp hz le
  refine ⟨⟨tx.1,fun i => (twist_block_congr (U i) co).symm.trans (tx.2 i)⟩,rank,shallow,?_⟩
  intro h
  obtain ⟨sx,depth,one,deep⟩ := high h
  have step := a.congr_succ b hp hz (high_contact_bounds hp odd ρ h).1
  exact ⟨⟨sx.1,fun i => (twist_block_congr (U i) step).symm.trans (sx.2 i)⟩,
    (twist_depth_congr hp U step M).mp depth,one,deep⟩

theorem twist_compatible (co : ∀ a, PowerSeries.map (π a) (U (a+1)) = U a) (k a : ℕ) :
    PowerSeries.map (π a) (twistSeries (U (a+1)) k) = twistSeries (U a) k := by
  rw [twist_project,co]

theorem BestTwist.order_bound (a : BestTwist p s (U 1) k e)
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (co : ∀ a, PowerSeries.map (π a) (U (a+1)) = U a)
    (le : p^ρ ≤ e) (i : ℕ) : OrderAtLeast p (p^ρ) (twistSeries (U i) k) := by
  intro j hj
  apply residue_dvd_tower r hp hd field (fun a => coeff j (twistSeries (U a) k)) _
    (X_pow_dvd_iff.mp a.div _ (hj.trans_le le))
  intro t
  rw [← coeff_map,twist_compatible co]

theorem BestTwist.high_order (a : BestTwist p s (U 1) k e)
    (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x)
    (co : ∀ a, PowerSeries.map (π a) (U (a+1)) = U a)
    (lt : p^ρ < e) (next : e < p^(ρ+1)) :
    ρ < s ∧ ∀ i, InitialOrder (p:R i) e (twistSeries (U i) k) := by
  have rs : ρ < s := Nat.lt_of_not_ge fun h =>
    lt.not_ge (a.2.1.trans (Nat.pow_le_pow_right hp.pos h))
  have es := next.trans_le (Nat.pow_le_pow_right hp.pos rs)
  exact ⟨rs,contact_residue_order (h := fun i => twistSeries (U i) k) r hp hd field
    (twist_compatible co k) (a.exact es) (X_pow_dvd_iff.mp a.div)⟩

theorem TwistSeed.reverse (x : TwistSeed hp d k e ρ U T S M)
    (r : ∀ i, DigitDrop p i d (π i))
    (high : (p-1)*p^ρ ≤ e) (oh : ∀ i, InitialOrder (p:R i) e (twistSeries (U i) k)) :
    KernelProfile p d e (fun i => blockCount (twistSeries (U i) k) (iterLift p X (ρ+1))) S := by
  have y := (x.2.2.2 high).1
  exact ⟨y.1,fun i => (block_exchange (r i).nil (oh i)
    (iter_order hp (r i).nil (ρ+1))).trans (y.2 i)⟩
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d s k e ρ : ℕ} {U : ∀ i, PowerSeries (R i)}

theorem twist_seed_exists (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (co : ∀ a, PowerSeries.map (π a) (U (a+1)) = U a)
    (a : BestTwist p s (U 1) k e) (le : p^ρ ≤ e) (next : e < p^(ρ+1)) :
    ∃ T S M, TwistSeed hp d k e ρ U T S M := by
  let h := fun i => twistSeries (U i) k
  have coh : ∀ i, PowerSeries.map (π i) (h (i+1)) = h i := twist_compatible co k
  have base (i : ℕ) : OrderAtLeast p (p^ρ) (h i) := a.order_bound r hp hd field co le i
  have dv (i : ℕ) : (p:R i) ∣ constantCoeff (h i) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact base i 0 (pow_pos hp.pos _)
  have first : constantCoeff (h 2) = 0 ↔ constantCoeff (U 2) = 1 := by
    rw [show h 2 = twistSeries (U 2) k from rfl,twist_origin,sub_eq_zero]
  obtain ⟨T,tx⟩ := block_profile_exists (h := fun i => iterLift p (X (R := R i)) ρ)
    (z := h) r hp hd field (fun i => iter_order hp (r i).nil ρ)
    (fun i => by rw [project_lift,map_X]) coh
  have rank (eq : ρ = 0) : T.Perm [scalarDepth (fun i => constantCoeff (U i)-1)] := by
    subst ρ
    have perm := tx.unique hp.two_le hd (contact_rank_one r hp field coh)
    simpa only [h,twist_origin] using perm
  have one (ne : constantCoeff (U 2) ≠ 1) : T.Perm (List.replicate (p^ρ) (some 1)) :=
    tx.unique hp.two_le hd (contact_start_shallow r hp hd field ρ base coh (mt first.mp ne))
  by_cases high : (p-1)*p^ρ ≤ e
  · have lt := (high_contact_bounds hp odd ρ high).1
    have he := (pow_pos hp.pos ρ).trans lt
    have oh : ∀ i, InitialOrder (p:R i) e (h i) :=
      (a.high_order r hp hd field co lt next).2
    have swap {S : List (Option ℕ)}
        (y : KernelProfile p d e (fun i => blockCount (h i) (iterLift p X (ρ+1))) S) :
        KernelProfile p d e (fun i => blockCount (iterLift p X (ρ+1)) (h i)) S :=
      ⟨y.1,fun i => (block_exchange (r i).nil (iter_order hp (r i).nil (ρ+1))
        (oh i)).trans (y.2 i)⟩
    obtain ⟨shallow,deep⟩ := contact_constant_cases r hp hd field coh dv
    by_cases deep0 : constantCoeff (U 2) = 1
    · have hw := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos ρ)
      obtain ⟨M,depth⟩ := seriesDepth_exists r hp hd field hw
        (fun i => criticalFactor_ramified (R := R i) hp ρ)
        (fun i => criticalFactor_project hp ρ (π i) (r i).nil) coh
      by_cases eq : e = (p-1)*p^ρ
      · have y := reversed_contact_profile r hp odd (pow_pos hp.pos ρ) lt.le eq.le oh
          (fun i => iter_order hp (r i).nil ρ) (fun i => Or.inl (deep (first.mpr deep0) i)) coh
          (fun i => by rw [project_lift,map_X]) tx
        have sx : KernelProfile p d e (fun i => blockCount (h i) (iterLift p X (ρ+1)))
            (exchangeTail e (p^ρ) T) := by
          simp only [iterLift_step]
          exact y
        exact ⟨T,_,M,tx,rank,one,fun _ => ⟨swap sx,depth,fun ne => (ne deep0).elim,
          fun _ _ => rfl⟩⟩
      · obtain ⟨S,sx⟩ := block_profile_exists (h := h)
          (z := fun i => iterLift p (X (R := R i)) (ρ+1)) r hp hd field oh coh
          (fun i => by rw [project_lift,map_X])
        exact ⟨T,S,M,tx,rank,one,fun _ => ⟨swap sx,depth,fun ne => (ne deep0).elim,
          fun _ same => (eq same).elim⟩⟩
    · have rh (i : ℕ) : RamifiedRelation p e (h i) := by
        obtain ⟨b,u,eq⟩ := shallow (mt first.mp deep0) i
        exact (oh i).ramified he u eq
      obtain ⟨M,depth,above,sx⟩ := critical_seed r hp hd field odd ρ high rh coh
      exact ⟨T,_,M,tx,rank,one,fun _ => ⟨swap sx,depth,fun _ => ⟨rfl,above⟩,
        fun eq => (deep0 eq).elim⟩⟩
  · exact ⟨T,[],none,tx,rank,one,fun h => (high h).elim⟩
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d s j k e ρ : ℕ} {U : ∀ i, PowerSeries (R i)}
variable {T S : List (Option ℕ)} {M : Option ℕ}

theorem TwistSeed.endpoint (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (co : ∀ a, PowerSeries.map (π a) (U (a+1)) = U a)
    (a : BestTwist p s (U 1) k e) (le : p^ρ ≤ e) (next : e < p^(ρ+1))
    (x : TwistSeed hp d k e ρ U T S M) (sj : s ≤ j) :
    KernelProfile p d (p^s) (fun i => blockCount (iterLift p X s) ((U i)^(p^j)-1))
      (twistEntries p s j e ρ T S) := by
  let h := fun i => twistSeries (U i) k
  have coh : ∀ i, PowerSeries.map (π i) (h (i+1)) = h i := twist_compatible co k
  have rs := (Nat.pow_le_pow_iff_right hp.one_lt).mp (le.trans a.2.1)
  have base := a.order_bound r hp hd field co le
  have finish {ys : List (Option ℕ)} (y : KernelProfile p d (p^s)
      (fun i => blockCount (iterLift p X s) (iterLift p (h i) (s-ρ))) ys) :
      KernelProfile p d (p^s) (fun i => blockCount (iterLift p X s) ((U i)^(p^j)-1))
        (shiftEntries (j-s+ρ) ys) := by
    have res := contact_endpoint r hp odd rs sj k base coh y
    simpa only [h,twist_spec] using res
  unfold twistEntries
  apply finish
  split
  · next high =>
    obtain ⟨lt,oh⟩ := a.high_order r hp hd field co (high_contact_bounds hp odd ρ high).1 next
    have y := high_contact_tower r hp odd high next oh coh (x.reverse r high oh) (s-(ρ+1))
    rw [Nat.add_sub_of_le lt,show s-(ρ+1)+1 = s-ρ by omega] at y
    exact y
  · next low =>
    rcases rs.eq_or_lt with eq|lt
    · subst s
      simpa only [Nat.sub_self,iterLift_zero,contactIterations] using x.1
    · have es := next.trans_le (Nat.pow_le_pow_right hp.pos lt)
      have oh := contact_residue_order (h := h) r hp hd field coh (a.exact es)
        (X_pow_dvd_iff.mp a.div)
      have same (eq : p^ρ = e) : ∀ i, ∃ v D : PowerSeries (R i),
          h i = v*iterLift p X ρ+(p:PowerSeries (R i))*D ∧
          IsUnit (atOrigin p v - (atOrigin p v)^p) := by
        let _ := (tower_level r hp hd field 0).2
        have hz : (p:R 1) = 0 := by simpa using (r 0).2.2.1
        subst e
        exact equal_contact_ratio r hp field oh coh (a.nonrational hp hz field rfl es)
      have y := low_contact_tower r hp odd le (lt_of_not_ge low) oh coh same x.1 (s-ρ)
      rw [Nat.add_sub_of_le rs] at y
      exact y

/-- Local form of Theorem 3.2 from the untwisted compatible input.
    The same T, S and M work for all maximizing exponents and all
    return levels j at least s, at every finite precision. -/
theorem rational_tangent_profile (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (co : ∀ a, PowerSeries.map (π a) (U (a+1)) = U a)
    (origin : constantCoeff (U 1) = 1) (rational : coeff 1 (U 1)^p = coeff 1 (U 1))
    (hs : 0 < s) :
    ∃ k e ρ T S M, BestTwist p s (U 1) k e ∧ 2 ≤ e ∧ p^ρ ≤ e ∧ e < p^(ρ+1) ∧
      (∀ l f, BestTwist p s (U 1) l f → f = e ∧ k ≡ l [MOD p^ρ] ∧
        (p^ρ < e → k ≡ l [MOD p^(ρ+1)]) ∧
        (p^ρ = e → e < p^s →
          coeff e (twistSeries (U 1) l) ≠ coeff e (twistSeries (U 1) l)^p) ∧
        TwistSeed hp d l e ρ U T S M) ∧
      ∀ j ≥ s, KernelProfile p d (p^s)
        (fun i => blockCount (iterLift p X s) ((U i)^(p^j)-1))
        (twistEntries p s j e ρ T S) := by
  let _ := (tower_level r hp hd field 0).2
  have hz : (p:R 1) = 0 := by simpa using (r 0).2.2.1
  obtain ⟨k,e,a⟩ := bestTwist_exists hp s (U 1)
  have two := a.at_least_two hp hz field hs origin rational
  obtain ⟨ρ,⟨le,next⟩,_⟩ := twist_index hp (show 0 < e by omega)
  obtain ⟨T,S,M,x⟩ := twist_seed_exists r hp hd field odd co a le next
  refine ⟨k,e,ρ,T,S,M,a,two,le,next,?_,fun _ => TwistSeed.endpoint r hp hd field odd co a le next x⟩
  intro l f b
  have eq := b.agree a
  subst f
  exact ⟨rfl,a.congr b hp hz le,a.congr_succ b hp hz,
    fun he => b.nonrational hp hz field he.symm,x.change odd hz a b le⟩
end

/-! The residue contact in (3.1) and the actual normalized matrix
    block. All hypotheses on the determinant at the zero are tested
    at precision one. -/

def DeterminantContact {R : Type*} [CommRing R] (p : ℕ)
    (G : Polynomial (PowerSeries R)) (e : ℕ) :=
  e ≤ p ∧ (∃ a < p, X^e ∣ G.eval ((1+X)^a)) ∧
    ∀ a < p, ∀ j ≤ p, X^j ∣ G.eval ((1+X)^a) → j ≤ e

section
variable {R : Type*} [CommRing R] [IsLocalRing R] {p s e k : ℕ} {U : PowerSeries R}

theorem BestTwist.determinant_contact (a : BestTwist p s U k e)
    (hp : p.Prime) (hz : (p:R) = 0) (hs : 0 < s)
    (G : Polynomial (PowerSeries R)) (root : G.IsRoot U)
    (origin : constantCoeff U = 1) (simple : IsUnit (constantCoeff (G.derivative.eval 1))) :
    DeterminantContact p G (min p e) := by
  have dv (i j : ℕ) : X^j ∣ G.eval ((1+X)^i) ↔ X^j ∣ U-(1+X)^i := by
    have iff := simple_precision G (x := 1) (t := X) (u := U) (v := (1+X)^i)
      (by simp [isUnit_iff_constantCoeff]) (isUnit_iff_constantCoeff.mpr simple)
      (by simp [X_dvd_iff,origin]) (by simp [X_dvd_iff]) (X^j)
    rw [show G.eval U = 0 from root,zero_sub,dvd_neg] at iff
    exact iff
  refine ⟨min_le_left _ _,⟨k%p,Nat.mod_lt _ hp.pos,(dv _ _).mpr ?_⟩,?_⟩
  · have congr := power_congr (R := R) (show k%p ≡ k [MOD p] from Nat.mod_mod _ _)
    have eq : (1+X)^p-1 = (X:PowerSeries R)^p := by simpa using charp_X hp hz 1
    rw [eq] at congr
    have diff := dvd_sub (dvd_trans (pow_dvd_pow _ (min_le_right p e)) a.2.2.1)
      (dvd_trans (pow_dvd_pow _ (min_le_left p e)) congr)
    simpa only [sub_sub_sub_cancel_right] using diff
  · intro b hb j hj hj'
    have le := Nat.le_self_pow hs.ne' p
    exact le_min hj (a.2.2.2 b (hb.trans_le le) j (hj.trans le) ((dv _ _).mp hj'))
end

section
variable {R : ℕ → Type*} [∀ i, CommRing (R i)] {π : ∀ i, R (i+1) →+* R i}
variable {p d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- Normalized matrices in the coordinates X=zeta(1+x), Y=eta*T.
    The rationality test is the equation for the logarithmic slope.
    No implicit root, maximizing exponent or input profile is required. -/
theorem rational_tangent_matrix (r : ∀ i, DigitDrop p i d (π i)) (hp : p.Prime)
    (hd : 0 < d) (field : ∀ x : R 1, x ≠ 0 → IsUnit x) (odd : p ≠ 2)
    (A : ∀ a, Matrix I I (Polynomial (PowerSeries (R a))))
    (comp : ∀ a, (A (a+1)).det.map (PowerSeries.map (π a)) = (A a).det)
    (zero : constantCoeff ((A 1).det.eval 1) = 0)
    (simple : constantCoeff ((A 1).det.derivative.eval 1) ≠ 0)
    (rational : ∃ z : R 1, z = z^p ∧
      coeff 1 ((A 1).det.eval 1) + z*constantCoeff ((A 1).det.derivative.eval 1) = 0) :
    ∃ U : ∀ a, PowerSeries (R a),
      (∀ a, PowerSeries.map (π a) (U (a+1)) = U a) ∧
      (∀ a, (p:R a) ∣ constantCoeff (U a)-1) ∧ (∀ a, (A a).det.IsRoot (U a)) ∧
      ∀ s : ℕ, 0 < s → ∃ k e ρ T S M,
        BestTwist p s (U 1) k e ∧ 2 ≤ e ∧ p^ρ ≤ e ∧ e < p^(ρ+1) ∧
        DeterminantContact p (A 1).det (min p e) ∧
        (∀ l f, BestTwist p s (U 1) l f → f = e ∧ k ≡ l [MOD p^ρ] ∧
          (p^ρ < e → k ≡ l [MOD p^(ρ+1)]) ∧
          (p^ρ = e → e < p^s →
            coeff e (twistSeries (U 1) l) ≠ coeff e (twistSeries (U 1) l)^p) ∧
          TwistSeed hp d l e ρ U T S M) ∧
        ∀ j ≥ s, ∀ a, shiftBlockCount (p^s) (p^j) (A (a+1)) =
          p^(d*truncMass (a+1) (twistEntries p s j e ρ T S)) := by
  let G := fun a => (A a).det
  have c0 := origin_compat G (π := π) comp
  have cd := origin_compat (fun a => (G a).derivative) (π := π)
    (fun a => by rw [← Polynomial.derivative_map,show (G (a+1)).map _ = _ from comp a])
  have dv := tower_dvd_at_one r hp hd field (fun a => constantCoeff ((G a).eval 1)) c0 zero
  have unit := tower_unit_at_one r hp.pos field
    (fun a => constantCoeff ((G a).derivative.eval 1)) cd simple
  obtain ⟨U,co,near,root⟩ := implicit_family r hp hd field G comp dv unit
  have hz : (p:R 1) = 0 := by simpa using (r 0).2.2.1
  have origin : constantCoeff (U 1) = 1 := by
    simpa [hz,sub_eq_zero] using near 1
  have fixed : coeff 1 (U 1)^p = coeff 1 (U 1) := by
    obtain ⟨z,hz,eq⟩ := rational
    have same : coeff 1 (U 1) = z := (unit 0).mul_left_inj.mp
      (add_left_cancel ((first_order_root _ _ (root 1) origin).trans eq.symm))
    rw [same,← hz]
  refine ⟨U,co,near,root,?_⟩
  intro s hs
  obtain ⟨k,e,ρ,T,S,M,a,two,le,next,all,profile⟩ :=
    rational_tangent_profile r hp hd field odd co origin fixed hs
  let _ := (tower_level r hp hd field 0).2
  refine ⟨k,e,ρ,T,S,M,a,two,le,next,
    a.determinant_contact hp hz hs _ (root 1) origin (unit 0),all,?_⟩
  intro j sj i
  obtain ⟨fin,loc⟩ := tower_level r hp hd field i
  have nil := (r i).2.2.1
  have small : ¬IsUnit (1-constantCoeff (U (i+1))) := by
    obtain ⟨v,hv⟩ := near (i+1)
    have hn : IsNilpotent (constantCoeff (U (i+1))-1) :=
      ⟨i+1,by rw [hv,mul_pow,nil,zero_mul]⟩
    simpa only [neg_sub] using hn.neg.not_isUnit
  rw [shift_block_count hp nil s j _ _ (root (i+1)) small (unit i)]
  exact (profile j sj).2 (i+1)
end

end Ducci
