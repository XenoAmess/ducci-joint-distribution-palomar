module
public import OrbitSupport

/-!
The length-fifteen example after Corollary 8.3. All calculations take
place in a splitting field in characteristic two. The proof uses the
fifteen roots themselves and does not require the field to be minimal.
-/
@[expose] public section

namespace Ducci.SupportCases

noncomputable section
open Grid Finset OrbitSupport

section Field
variable {K : Type} [Field K]

theorem translate_twice (h2 : (2:K) = 0) (x : K) : 1 + (1 + x) = x := by
  rw [← add_assoc, one_add_one_eq_two, h2, zero_add]

theorem translate (h2 : (2:K) = 0) {x : K} (hx : x^15 = 1) (hne : x ≠ 1) :
    (1+x)^15 = 1 ∧ 1+x ≠ 1 := by
  have nz : 1+x ≠ 0 := by
    intro h
    exact hne ((translate_twice h2 x).symm.trans (by rw [h, add_zero]))
  have frob (k : ℕ) : (1+x)^(2^k) = 1+x^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih, prime_sum_power Nat.prime_two (by simpa using h2),
        one_pow, pow_mul]
  constructor
  · apply mul_right_cancel₀ nz
    rw [← pow_succ]
    change (1+x)^(2^4) = _
    rw [frob, one_mul]
    change 1 + x^(15+1) = _
    rw [pow_succ, hx, one_mul]
  · intro h
    have e := add_left_cancel (h.trans (add_zero (1:K)).symm)
    simp [e] at hx

theorem cubic_translate (h2 : (2:K) = 0) (x : K) :
    orderOf x = 3 ↔ orderOf (1+x) = 3 := by
  have forward (y : K) (h : orderOf y = 3) : orderOf (1+y) = 3 := by
    have ne : y - 1 ≠ 0 := sub_ne_zero.mpr fun q => by simp [q] at h
    have eq : y^3 = 1 := h ▸ pow_orderOf_eq_one y
    have prod : (y-1)*(y^2+y+1) = 0 := by
      rw [show (y-1)*(y^2+y+1) = y^3-1 by ring, eq, sub_self]
    exact (BinaryReturn.primitive_pair h2 y ((mul_eq_zero.mp prod).resolve_left ne)).2
  exact ⟨forward x, fun h => by simpa only [translate_twice h2] using forward _ h⟩

theorem primitive (z : Roots K 15) : ∃ x : K, orderOf x = 15 := by
  classical
  let R (n : ℕ) := ((Polynomial.X^n - Polynomial.C (1:K)).roots).toFinset
  have bound (n : ℕ) : (R n).card ≤ n := by
    apply (Multiset.toFinset_card_le _).trans
    exact (Polynomial.card_roots' _).trans_eq (Polynomial.natDegree_X_pow_sub_C _)
  have hits (x : K) (n : ℕ) (hn : n ≠ 0) (hx : x^n = 1) : x ∈ R n := by
    unfold R
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.monic_X_pow_sub_C (1:K) hn).ne_zero,
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C, hx, sub_self]
  by_contra no
  have sub : univ.image z.val ⊆ R 3 ∪ R 5 := by
    intro x h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    have dv := orderOf_dvd_of_pow_eq_one (z.pow_eq_one i)
    have small : ∀ k ∈ Nat.divisors 15, k ≠ 15 → k ∣ 3 ∨ k ∣ 5 := by decide
    rcases small _ (Nat.mem_divisors.mpr ⟨dv, by decide⟩) (fun h => no ⟨_, h⟩) with h|h
    · exact mem_union_left _ (hits _ 3 (by decide) (orderOf_dvd_iff_pow_eq_one.mp h))
    · exact mem_union_right _ (hits _ 5 (by decide) (orderOf_dvd_iff_pow_eq_one.mp h))
  have contra := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (bound 3) (bound 5)))
  rw [card_image_of_injective _ (OddReturn.inject z), card_univ, Fintype.card_fin] at contra
  exact (by decide : ¬15 ≤ 3+5) contra

theorem root_orders (z : Roots K 15) (e : ℕ) :
    (∃ x : K, x^15 = 1 ∧ x ≠ 1 ∧ orderOf x = e) ↔ e ∈ ({3,5,15} : Finset ℕ) := by
  constructor
  · rintro ⟨x, hx, ne, rfl⟩
    have m : ∀ k ∈ Nat.divisors 15, k ≠ 1 → k ∈ ({3,5,15} : Finset ℕ) := by decide
    exact m _ (Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one hx, by decide⟩)
      (mt orderOf_eq_one_iff.mp ne)
  · intro h
    obtain ⟨x,hx⟩ := primitive z
    have small : ∀ k ∈ ({3,5,15} : Finset ℕ),
        k ∣ 15 ∧ k ≠ 1 ∧ 15/k ≠ 0 ∧ 15 / Nat.gcd 15 (15/k) = k := by decide
    obtain ⟨dv,ne,nz,eq⟩ := small e h
    have ord : orderOf (x^(15/e)) = e := by rw [orderOf_pow' _ nz, hx, eq]
    exact ⟨_, orderOf_dvd_iff_pow_eq_one.mp (ord.symm ▸ dv),
      fun u => ne (ord.symm.trans (orderOf_eq_one_iff.mpr u)), ord⟩

theorem fourteen (h2 : (2:K) = 0) (z w : Roots K 15) :
    (zeroGrid (BinaryReturn.symbol K) z w).card = 14 := by
  obtain ⟨i,hi⟩ := z.exhaustive (one_pow 15)
  have sz : (univ.erase i).card = 14 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [← sz]
  apply card_bij (fun u _ => u.1)
  · intro u hu
    rw [mem_zeroGrid, BinaryReturn.value_zero] at hu
    refine mem_erase.mpr ⟨fun h => ?_, mem_univ _⟩
    rw [h, hi, one_add_one_eq_two, h2] at hu
    exact OddReturn.root_ne w _ hu
  · intro u hu v hv h
    rw [mem_zeroGrid, BinaryReturn.value_zero] at hu hv
    exact Prod.ext h (OddReturn.inject w (by rw [hu, hv, h]))
  · intro j hj
    have ne : z.val j ≠ 1 := fun e => (mem_erase.mp hj).1 (OddReturn.inject z (e.trans hi.symm))
    obtain ⟨k,hk⟩ := w.exhaustive (translate h2 (z.pow_eq_one j) ne).1
    refine ⟨(j,k), ?_, rfl⟩
    rw [mem_zeroGrid, BinaryReturn.value_zero]
    exact hk

theorem two_cubic (h2 : (2:K) = 0) (z w : Roots K 15) :
    Nat.card {u : Charts 15 15 // u ∈ zeroGrid (BinaryReturn.symbol K) z w ∧
      (z.val u.1)^2 + z.val u.1 + 1 = 0} = 2 := by
  classical
  let Q (u : Charts 15 15) := (z.val u.1)^2 + z.val u.1 + 1 = 0
  let v (u : Charts 15 15) : Option ℕ := if Q u then none else some 1
  have hv (u : Charts 15 15) : v u = none ↔ Q u := by simp [v]
  have e := BinaryReturn.exceptional_card z w h2 1 v (fun u _ => by simp [hv, Q])
  have eq := Nat.card_congr (Equiv.subtypeEquivRight
    (p := fun u => u ∈ zeroGrid (BinaryReturn.symbol K) z w ∧ Q u)
    (q := fun u => u ∈ (zeroGrid (BinaryReturn.symbol K) z w).filter fun u => v u = none)
    (fun u => by rw [mem_filter, hv]))
  exact eq.trans (Nat.card_eq_fintype_card.trans (by rw [Fintype.card_coe, e]; decide))

end Field

theorem shared : BinaryReturn.M 15 15 = 14 := by
  obtain ⟨S,⟨z⟩,⟨w⟩⟩ := Tower.exists_grid Nat.prime_two
    (by decide : Nat.Coprime 15 2) (by decide : Nat.Coprime 15 2)
  let _ := S.field.toField
  have h2 : (2:S.R 1) = 0 := by simpa using S.residue_p_zero Nat.prime_two
  rw [← BinaryReturn.grid_card z w h2, fourteen h2]

theorem fixed : fixedCount 8 15 15 = 2^14 ∧ fixedCount 8 15 30 = 2^30 := by
  have odd : Odd 15 := by decide
  have h (r : ℕ) := (BinaryReturn.binary_smith odd odd 0 r).2.2 3
  have t := h 0
  have u := h 1
  rw [BinaryReturn.exponent, shared] at t u
  exact ⟨t.trans (by decide), u.trans (by decide)⟩

theorem smith :
    LinearDiagonal.Presentation 2
      ([some 0] ++ List.replicate 12 (some 2) ++ [none,none])
      (fun a (x : Word (2^a) 15) => step^[30] x - x) := by
  have odd : Odd 15 := by decide
  have h := (BinaryReturn.binary_smith odd odd 0 1).2.1
  rw [BinaryReturn.entries, shared] at h
  exact h

section Orbits

variable {a B : ℕ} (F : Setup 2 a 15 B)

theorem odd_length : F.s = 0 ∧ F.b = 15 := by
  have v : (15:ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have s := F.spatial_valuation.symm.trans v
  exact ⟨s, by simpa [s] using F.bn.symm⟩

theorem base_orders (e : ℕ) :
    (∃ o : F.Orbits, (F.data o).base = e) ↔ e ∈ ({3,5,15} : Finset ℕ) := by
  let _ := F.S.field.toField
  have h2 : (2:F.S.R 1) = 0 := by simpa using F.S.residue_p_zero Nat.prime_two
  have neg : (-1:F.S.R 1) = 1 := by rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2]
  have b := (odd_length F).2
  let z : Roots (F.S.R 1) 15 := Eq.mp (congrArg (Roots (F.S.R 1)) b) (F.Z 1)
  rw [← root_orders z e]
  constructor
  · rintro ⟨o, rfl⟩
    let u : F.Pt := o.out
    have eq : F.orbit u = o := o.out_eq
    have h := (F.data_spec u).1
    rw [eq] at h
    have hx : F.X u ^ 15 = 1 :=
      (congrArg (fun n : ℕ => F.X u ^ n) b.symm).trans ((F.Z 1).pow_eq_one _)
    have ne : F.X u ≠ 1 := by
      intro q
      have t := F.relation u
      rw [q,one_add_one_eq_two,h2] at t
      exact OddReturn.root_ne (F.W 1) _ t
    exact ⟨_, (translate h2 hx ne).1, (translate h2 hx ne).2, h.symm⟩
  · rintro ⟨x, hx, ne, rfl⟩
    have h := translate h2 hx ne
    obtain ⟨u,hu⟩ := F.spatial_roots.2
      ⟨1+x, by rw [b]; exact h.1, by rw [neg]; exact h.2⟩
    have hu' : F.X u = 1+x := congrArg Subtype.val hu
    exact ⟨F.orbit u, (F.data_spec u).1.trans (by rw [hu', translate_twice h2])⟩

theorem cutoff (ha : a = 3) (o : F.Orbits) :
    (F.data o).cutoff = if (F.data o).base = 3 then 1 else 2 := by
  let _ := F.S.field.toField
  have h2 : (2:F.S.R 1) = 0 := by simpa using F.S.residue_p_zero Nat.prime_two
  let u : F.Pt := o.out
  have eq : F.orbit u = o := o.out_eq
  have h := F.data_spec u
  dsimp only at h
  rw [eq] at h
  have cb : (F.data o).cubic = true ↔ (F.data o).base = 3 := by
    rw [h.2.2.1, h.1, and_iff_right rfl, cubic_translate h2]
  rw [SupportOrbit.cutoff, show (F.data o).s = 0 from (odd_length F).1,
    show (F.data o).p = 2 from rfl, show (F.data o).a = 3 from ha]
  simp [cb]

end Orbits

theorem factors : (8:ℕ).primeFactors = {2} :=
  Nat.primeFactors_prime_pow (by decide : (3:ℕ) ≠ 0) Nat.prime_two

theorem precision : (8:ℕ).factorization 2 = 3 := by
  rw [show (8:ℕ) = 2^3 by rfl, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]

def values : Finset ℕ := {1,3,5,6,10,15,20,30,60}

theorem orbit_choices (T : Tables 8 15) (d : ℕ) :
    (∃ i : T.Index, (T.record i).allowed d) ↔ d ∈ values := by
  have cases (e : ℕ) (h : e ∈ ({3,5,15} : Finset ℕ)) (j : ℕ)
      (hj : j ≤ if e = 3 then 1 else 2) : e * 2^j ∈ values := by
    have all : ∀ x ∈ ({3,5,15} : Finset ℕ), ∀ k ∈ range 3,
        k ≤ (if x = 3 then 1 else 2) → x * 2^k ∈ values := by decide
    exact all e h j (mem_range.mpr (by split at hj <;> omega)) hj
  constructor
  · rintro ⟨⟨⟨p,hp⟩,o⟩,h⟩
    have h2 : p = 2 := mem_singleton.mp (factors ▸ hp : p ∈ ({2} : Finset ℕ))
    subst p
    let F := T ⟨2,hp⟩
    change (F.data o).allowed d at h
    rcases h with e|⟨j,hj,e⟩
    · rw [e]; decide
    rw [cutoff F precision] at hj
    rw [e]
    exact cases _ ((base_orders F _).mp ⟨o, rfl⟩) j hj
  · intro hd
    let q : ↥(8:ℕ).primeFactors := ⟨2, by rw [factors]; exact mem_singleton_self _⟩
    let F := T q
    have all : ∀ x ∈ values, ∃ e ∈ ({3,5,15} : Finset ℕ),
        x = 1 ∨ ∃ j ∈ range 3, j ≤ (if e = 3 then 1 else 2) ∧ x = e * 2^j := by decide
    obtain ⟨e,he,h⟩ := all d hd
    obtain ⟨o,rfl⟩ := (base_orders F e).mpr he
    refine ⟨⟨q,o⟩, ?_⟩
    rcases h with h | ⟨j,_,hj,h⟩
    · exact Or.inl h
    exact Or.inr ⟨j, by change j ≤ (F.data o).cutoff; rw [cutoff F precision]; exact hj, h⟩

theorem periods (d : ℕ) : (∃ x : Word 8 15, ExactPeriod x d) ↔
    d ∈ ({1,3,5,6,10,15,20,30,60} : Finset ℕ) := by
  classical
  let T := tables 8 15
  rw [T.period_iff d]
  change T.Occurs d ↔ d ∈ values
  constructor
  · rintro ⟨f,hf,rfl⟩
    have closed : ∀ a ∈ values, ∀ b ∈ values, GCDMonoid.lcm a b ∈ values := by decide
    suffices ∀ s : Finset T.Index, s.lcm f ∈ values from this univ
    intro s
    induction s using Finset.induction_on with
    | empty => rw [lcm_empty]; decide
    | @insert i s _ ih =>
      rw [lcm_insert]
      exact closed _ ((orbit_choices T _).mp ⟨i,hf i⟩) _ ih
  · intro hd
    obtain ⟨i,hi⟩ := (orbit_choices T d).mpr hd
    let f : T.Index → ℕ := fun j => if j = i then d else 1
    refine ⟨f, fun j => ?_, Nat.dvd_antisymm ?_ ?_⟩
    · by_cases eq : j = i
      · subst j; simpa [f] using hi
      · rw [show f j = 1 from ite_eq_right eq]
        exact Or.inl rfl
    · apply Finset.lcm_dvd
      intro j _
      unfold f
      split
      · exact dvd_refl _
      · exact one_dvd _
    · have h := Finset.dvd_lcm (f := f) (mem_univ i)
      simpa only [f, ite_true] using h

theorem missing :
    (∃ x : Word 8 15, ExactPeriod x 60) ∧ 12 ∣ (60:ℕ) ∧
      ¬∃ x : Word 8 15, ExactPeriod x 12 := by
  rw [periods, periods]
  decide

section Exceptions

theorem ternary {a n B : ℕ} (F : Setup 3 a n B) (o : F.Orbits)
    (rat : (F.data o).rational = true) :
    F.X o.out = 1 ∧ F.Y o.out = -1 ∧ (F.data o).base = 2 ∧
      (F.data o).depth = some 1 := by
  let _ := F.S.field.toField
  have three : (3:F.S.R 1) = 0 := by simpa using F.S.residue_p_zero Nat.prime_three
  have hx : F.X o.out = F.X o.out ^ 3 := by
    classical
    simpa [Setup.data, Setup.param] using rat
  obtain ⟨x, y, _⟩ := OddReturn.third_pair three _ _ _ o.out.property hx
  refine ⟨x, y, ?_, ?_⟩
  · have ne : (-1:F.S.R 1) ≠ 1 := by
      intro h
      have z := neg_eq_iff_add_eq_zero.mp h
      rw [show (3:F.S.R 1) = 1+1+1 by ring,z,zero_add] at three
      exact one_ne_zero three
    change orderOf ((F.W 1).val o.out.val.2) = 2
    rw [y]
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by simp) ne
  · change OddReturn.depth F.S F.Z F.W o.out.val = some 1
    exact OddReturn.third_depth F.S F.Z F.W F.hb F.ht F.cz F.cw o.out.val
      o.out.property hx _ (fun j => OddReturn.depth_spec F.S F.Z F.W F.cz F.cw F.hp _ (j+1))

theorem cubic_orbit {a B : ℕ} (F : Setup 2 a 15 B) (u v : F.Pt)
    (hx : orderOf (F.X u) = 3) (hy : orderOf (F.X v) = 3) :
    F.orbit u = F.orbit v := by
  let _ := F.S.field.toField
  have eq (z : F.S.R 1) (hz : orderOf z = 3) : z^2+z+1 = 0 := by
    have ne : z - 1 ≠ 0 := sub_ne_zero.mpr fun q => by simp [q] at hz
    have h : z^3 = 1 := hz ▸ pow_orderOf_eq_one z
    have prod : (z-1)*(z^2+z+1) = 0 := by
      rw [show (z-1)*(z^2+z+1) = z^3-1 by ring,h,sub_self]
    exact (mul_eq_zero.mp prod).resolve_left ne
  have e := eq (F.X u) hx
  have f := eq (F.X v) hy
  have prod : (F.X u - F.X v) * (F.X u + F.X v + 1) = 0 := by
    rw [show ∀ x y : F.S.R 1, (x-y)*(x+y+1) = (x^2+x+1) - (y^2+y+1) from
      fun x y => by ring, e, f, sub_self]
  rcases mul_eq_zero.mp prod with r|r
  · have same := OddReturn.proj_inj _ _ u.property v.property (sub_eq_zero.mp r)
    exact congrArg F.orbit (Subtype.ext same)
  · apply Quotient.sound
    apply Relation.EqvGen.rel
    apply (F.adjacent_iff u v).mpr
    apply sub_eq_zero.mp
    rw [show ∀ x y : F.S.R 1, x^2-y = (x^2+x+1)-(x+y+1) from
      fun x y => by ring, e, r, sub_self]

end Exceptions

end
end Ducci.SupportCases
