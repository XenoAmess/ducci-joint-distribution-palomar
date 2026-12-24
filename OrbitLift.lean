module
public import OrbitRings
public import CompleteTower
@[expose] public section

namespace Ducci.Grid.Orbit
open LiftRealization
noncomputable section

variable {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
  [Field L] [CharP L p] [Fact p.Prime]

/-- A choice of one pair of roots per orbit. Only equations in the ambient
ring and its residue field are required, with no smaller fields supplied. -/
structure Representatives (p b t : ℕ) (I R L : Type) [CommRing R] [Field L]
    [CharP L p] where
  hb : Nat.Coprime b p
  ht : Nat.Coprime t p
  red : R →+* L
  ker : ∀ z, red z = 0 ↔ (p:R) ∣ z
  nz : (p:R) ≠ 0
  sep : ∀ z : R, (∀ a : ℕ, (p:R)^a ∣ z) → z = 0
  incl : Integral p →+* R
  residual : ∀ z, red (incl z) = scalarMap p L (integralRed p z)
  approx : ∀ z a, ∃ n : ℕ, (p:R)^a ∣ incl z - n
  x : I → R
  y : I → R
  hx : ∀ i, x i ^ b = 1
  hy : ∀ i, y i ^ t = 1
  d : I → ℕ
  pos : ∀ i, 0 < d i
  fx : ∀ i, red (x i) ^ (p^d i) = red (x i)
  fy : ∀ i, red (y i) ^ (p^d i) = red (y i)
  distinct : ∀ i j (k : Fin (d j)),
    red (x i) = red (x j) ^ (p^k.val) →
    red (y i) = red (y j) ^ (p^k.val) → i = j ∧ k.val = 0

namespace Representatives
variable (g : Representatives p b t I R L)
abbrev K (i : I) := ↥(small (g.red (g.x i)) (g.red (g.y i)))
abbrev O (i : I) := ↥(ring p (g.x i) (g.y i))

variable [Finite L]

local instance instField (i : I) : Field (g.K i) := (small_field _ _).toField
local instance instChar (i : I) : CharP (g.K i) p := small_char _ _
local instance instFinite (i : I) : Fintype (g.K i) := Fintype.ofFinite _

def charts : LiftRealization.Grid p b t g.K L where
  hb := fun e => (Fact.out : p.Prime).not_dvd_one (g.hb ▸ Nat.dvd_gcd e (dvd_refl p))
  ht := fun e => (Fact.out : p.Prime).not_dvd_one (g.ht ▸ Nat.dvd_gcd e (dvd_refl p))
  d := g.d
  hd := g.pos
  fixed := fun i z => Subtype.ext (small_power (g.fx i) (g.fy i) _ z.property)
  embed := fun i => (small _ _).subtype
  x := fun i => ⟨_,Subring.subset_closure (show g.red (g.x i) ∈
    ({g.red (g.x i),g.red (g.y i)} : Set L) from Or.inl rfl)⟩
  y := fun i => ⟨_,Subring.subset_closure (show g.red (g.y i) ∈
    ({g.red (g.x i),g.red (g.y i)} : Set L) from Or.inr rfl)⟩
  hx := fun i => Subtype.ext (show g.red (g.x i)^b = 1 by rw [← map_pow,g.hx,map_one])
  hy := fun i => Subtype.ext (show g.red (g.y i)^t = 1 by rw [← map_pow,g.hy,map_one])
  disjoint := g.distinct

omit [IsDomain R] in
theorem size (i : I) : Fintype.card (g.K i) = p^g.d i := by
  rw [← Nat.card_eq_fintype_card]
  apply small_size (g.pos i) (g.fx i) (g.fy i)
  intro e he x y
  by_contra! h
  exact he.ne' (g.distinct i i ⟨e,h⟩ x.symm y.symm).2

def includeAt (i : I) : Integral p →+* g.O i :=
  g.incl.codRestrict _ fun z a => by
    obtain ⟨n,hn⟩ := g.approx z a
    let A := Subring.closure ({g.x i,g.y i} : Set R)
    exact ⟨n,show (n:R) ∈ A by rw [← A.coe_natCast]; exact Subtype.property _,hn⟩

def X (i : I) : g.O i := ⟨_,left_mem p (g.x i) (g.y i)⟩
def Y (i : I) : g.O i := ⟨_,right_mem p (g.x i) (g.y i)⟩

def rho (i : I) : g.O i →+* g.K i := reduce p g.red g.ker (g.x i) (g.y i)

omit [IsDomain R] [Finite L] [Fact p.Prime] in
theorem onto (i : I) : Function.Surjective (g.rho i) :=
  reduce_surj g.red g.ker (g.x i) (g.y i)

omit [IsDomain R] [Finite L] [Fact p.Prime] in
theorem separated (i : I) (a : g.O i) (h : ∀ n : ℕ, (p:g.O i)^n ∣ a) :
    a = 0 := by
  apply Subtype.ext
  apply g.sep
  intro n
  obtain ⟨y,hy⟩ := h n
  exact ⟨y.val,congrArg Subtype.val hy⟩

omit [IsDomain R] [Finite L] [Fact p.Prime] in
theorem prime_nz (i : I) : (p:g.O i) ≠ 0 := fun h => g.nz (congrArg Subtype.val h)

omit [IsDomain R] [Fact p.Prime] [Finite L] in
theorem sign_red (i : I) (u : g.O i) (s : Bool) (h : p ≠ 2 → s = false) :
    g.rho i (signAt u s) = g.rho i u := by
  by_cases e : p = 2
  · have two : (2:g.K i) = 0 := by simpa only [e,Nat.cast_ofNat] using CharP.cast_eq_zero (g.K i) p
    cases s
    · rfl
    · simp only [signAt,ite_true,map_neg]
      rw [neg_eq_iff_add_eq_zero,← two_mul,two,zero_mul]
  · rw [h e];rfl

variable [NeZero b] [NeZero t] {S : Type}

def signed (u v : S → Bool) (hu : ∀ s, p ≠ 2 → u s = false)
    (hv : ∀ s, p ≠ 2 → v s = false) :
    Signed g.charts S (Integral p) g.O where
  red := g.rho
  kernel i := reduce_kernel Fact.out g.nz g.red g.ker g.hb g.ht (g.hx i) (g.hy i)
  coeff := integralRed p
  incl := g.includeAt
  comm := by
    intro i z
    apply Subtype.ext
    let f := (small (g.red (g.x i)) (g.red (g.y i))).subtype
    change g.red (g.incl z) = f (scalarMap p (g.K i) (integralRed p z))
    rw [g.residual,← ZMod.natCast_zmod_val (integralRed p z),map_natCast,map_natCast,map_natCast]
  X := fun i s => signAt (g.X i) (u s)
  Y := fun i s => signAt (g.Y i) (v s)
  xred := fun i s => g.sign_red i (g.X i) _ (hu s)
  yred := fun i s => g.sign_red i (g.Y i) _ (hv s)

variable [Fintype I] [Fintype S] [Nonempty S] {N : Type} [Fintype N] [DecidableEq N]
    (u v : S → Bool) (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)

theorem full_rectangle (A : Matrix N N (Symbol2 (Integral p)))
    (simple : ∀ i, ((g.signed u v hu hv).reducedY A i).det.derivative.eval (g.charts.y i) ≠ 0)
    (init : (g.signed u v hu hv).Initial A)
    (r : I → Option (S × Option ℕ)) :
    (∃ B : Rectangle b t N (Integral p), ∀ i, Family.matchesRecord p (r i)
      (fun s => ((g.signed u v hu hv).matrixAt (A + p • Signed.expandBox B) i s).det)) ↔
      ∀ i, r i = none → Fintype.card S < p^g.d i := by
  let z := g.signed u v hu hv
  have real := z.rectangle_realize A simple init g.prime_nz g.onto
    (complete_integral Fact.out) g.separated r
  have ev (B : Rectangle b t N (Integral p)) (i : I) (s : S) :=
    z.box_evaluation A B 1 i s
  simp only [pow_one] at ev
  simp only [g.size] at real
  simp only [← real,← ev]
  rfl

theorem full_strip (P : Matrix N N (Polynomial (Integral p)))
    (zero : ∀ i, (g.charts.returnAt ((g.signed u v hu hv).reduceP P) i).det = 0)
    (simple : ∀ i, (characteristic ((g.charts.atX i).mapMatrix
      ((g.signed u v hu hv).reduceP P))).det.derivative.eval (g.charts.y i) ≠ 0)
    (init : (g.signed u v hu hv).Initial (Signed.returnSymbol P))
    (r : I → Option (S × Option ℕ)) :
    (∃ B : Strip b N (Integral p), ∀ i, Family.matchesRecord p (r i)
      (fun s => ((g.signed u v hu hv).matrixAt
        (Signed.returnSymbol (P + p • Signed.expandLine B)) i s).det)) ↔
      ∀ i, r i = none → Fintype.card S < p^g.d i := by
  let z := g.signed u v hu hv
  have real := z.strip_realize _ P rfl zero simple init g.prime_nz g.onto
    (complete_integral Fact.out) g.separated r
  have ev (B : Strip b N (Integral p)) (i : I) (s : S) :=
    z.strip_evaluation P B 1 i s
  simp only [pow_one] at ev
  simp only [g.size] at real
  simp only [← real,← ev]
  rfl

omit [Fintype S] [Nonempty S]

/-- Simultaneous interpolation at any precision, at a separately chosen
sign of each orbit. Every sign retains every threshold through h. -/
theorem prescribe_box (A : Matrix N N (Symbol2 (Integral p)))
    (simple : ∀ i, ((g.signed u v hu hv).reducedY A i).det.derivative.eval (g.charts.y i) ≠ 0)
    (h : ℕ) (hh : 0 < h) (sign : I → S) (target : ∀ i, g.O i)
    (agree : ∀ i, (p:g.O i)^h ∣ target i - ((g.signed u v hu hv).matrixAt A i (sign i)).det) :
    ∃ B : Rectangle b t N (Integral p),
      let z := g.signed u v hu hv
      let A' := A + (p^h : ℕ) • Signed.expandBox B
      (∀ i, (z.matrixAt A' i (sign i)).det = target i) ∧
      ∀ i s n, n ≤ h → ((p:g.O i)^n ∣ (z.matrixAt A' i s).det ↔
        (p:g.O i)^n ∣ (z.matrixAt A i s).det) := by
  let z := g.signed u v hu hv
  obtain ⟨B,hB⟩ := (z.rectangle A).prescribe hh (z.rectangle_surjective A simple)
    (complete_matrix (complete_pi (complete_integral Fact.out))) g.separated sign target agree
  refine ⟨B,?_⟩
  dsimp only
  simp only [Signed.box_evaluation]
  exact ⟨hB,fun i s n hn => (z.rectangle A).fixed_precision hh B i s n hn⟩

theorem prescribe_strip (P : Matrix N N (Polynomial (Integral p)))
    (zero : ∀ i, (g.charts.returnAt ((g.signed u v hu hv).reduceP P) i).det = 0)
    (simple : ∀ i, (characteristic ((g.charts.atX i).mapMatrix
      ((g.signed u v hu hv).reduceP P))).det.derivative.eval (g.charts.y i) ≠ 0)
    (h : ℕ) (hh : 0 < h) (sign : I → S) (target : ∀ i, g.O i)
    (agree : ∀ i, (p:g.O i)^h ∣ target i -
      ((g.signed u v hu hv).matrixAt (Signed.returnSymbol P) i (sign i)).det) :
    ∃ B : Strip b N (Integral p),
      let z := g.signed u v hu hv
      let A' := Signed.returnSymbol (P + (p^h : ℕ) • Signed.expandLine B)
      (∀ i, (z.matrixAt A' i (sign i)).det = target i) ∧
      ∀ i s n, n ≤ h → ((p:g.O i)^n ∣ (z.matrixAt A' i s).det ↔
        (p:g.O i)^n ∣ (z.matrixAt (Signed.returnSymbol P) i s).det) := by
  let z := g.signed u v hu hv
  obtain ⟨B,hB⟩ := (z.strip P).prescribe hh (z.strip_surjective P zero simple)
    (complete_matrix (complete_pi (complete_integral Fact.out))) g.separated sign target agree
  refine ⟨B,?_⟩
  dsimp only
  simp only [Signed.strip_evaluation]
  exact ⟨hB,fun i s n hn => (z.strip P).fixed_precision hh B i s n hn⟩

end Representatives

open Function

def frobPair (p : ℕ) (z : L × L) := (z.1^p,z.2^p)

omit [Fact p.Prime] [CharP L p] in
theorem pair_iter (n : ℕ) (z : L × L) :
    (frobPair p)^[n] z = (z.1^(p^n),z.2^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,pow_succ,pow_mul,pow_mul];rfl

theorem pair_injective : Injective (frobPair p (L := L)) := by
  intro x y h
  exact Prod.ext ((primePower p L).injective (congrArg Prod.fst h))
    ((primePower p L).injective (congrArg Prod.snd h))

/-- Every selected zero occurs in one of the orbits. The construction
also works on an empty set and does not need a generator of the field. -/
theorem choose_reps [Finite L] (good : L → L → Prop) :
    ∃ (J : Type) (_ : Finite J) (P : J → L × L) (d : J → ℕ),
      (∀ i, good (P i).1 (P i).2) ∧
      (∀ i, 0 < d i) ∧ (∀ i, (frobPair p)^[d i] (P i) = P i) ∧
      (∀ i j (k : Fin (d j)), P i = (frobPair p)^[k.val] (P j) → i = j ∧ k.val = 0) ∧
      (∀ x y, good x y → ∃ i, ∃ k : Fin (d i), (frobPair p)^[k.val] (P i) = (x,y)) := by
  classical
  let f := frobPair p (L := L)
  let A := {a : L × L // good a.1 a.2}
  let orbs := fun x : A => periodicOrbit f x.val
  let J := Set.range orbs
  let P := fun i : J => i.property.choose.val
  let d := fun i : J => minimalPeriod f (P i)
  have spec (i : J) : periodicOrbit f (P i) = i.val := i.property.choose_spec
  have per (z : L × L) : z ∈ periodicPts f := pair_injective.mem_periodicPts z
  have pos (i : J) : 0 < d i := minimalPeriod_pos_of_mem_periodicPts (per _)
  refine ⟨J,inferInstance,P,d,fun i => i.property.choose.property,pos,
    fun i => isPeriodicPt_minimalPeriod f _,?_,?_⟩
  · intro i j k h
    change P i = f^[k.val] (P j) at h
    have e : i = j := by
      apply Subtype.ext
      rw [← spec,← spec,h,periodicOrbit_apply_iterate_eq (per _)]
    subst i
    refine ⟨rfl,?_⟩
    by_contra hk
    exact Nat.not_le_of_gt k.isLt ((show IsPeriodicPt f k.val (P j) from h.symm).minimalPeriod_le
      (Nat.pos_of_ne_zero hk))
  · intro x y h
    let i : J := ⟨orbs ⟨(x,y),h⟩,⟨⟨(x,y),h⟩,rfl⟩⟩
    have e : (x,y) ∈ periodicOrbit f (P i) := by
      rw [spec]
      exact self_mem_periodicOrbit (per _)
    obtain ⟨n,hn⟩ := (mem_periodicOrbit_iff (per _)).mp e
    exact ⟨i,⟨n%d i,Nat.mod_lt _ (pos i)⟩,((isPeriodicPt_minimalPeriod f (P i)).iterate_mod_apply n).trans hn⟩

variable (T : Tower p)

omit [Fact p.Prime] in
theorem root_in_limit [NeZero b] (hp : p.Prime) (hb : Nat.Coprime b p) (Z : Roots (T.R 1) b)
    (a : T.R 1) (ha : a^b = 1) : ∃ x : T.Limit, T.red x = a ∧ x^b = 1 := by
  obtain ⟨i,hi⟩ := (T.complete Z a).mp ha
  obtain ⟨z,hz,cz⟩ := lift_roots (T.co.drop hp.pos) hp T.hf T.unit hb Z
  let x : T.Limit := ⟨fun n => (z n).val i,fun n => cz n i⟩
  refine ⟨x,show (z 1).val i = a from hz.symm ▸ hi,?_⟩
  apply T.limit_ext
  intro n
  rw [map_pow,map_one]
  exact (z n).pow_eq_one i

/-- Start with a split tower and a predicate on residue zeros. All lifts
and disjointness data are constructed here. -/
theorem system [NeZero b] [NeZero t] (hp : p.Prime)
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t) (good : T.R 1 → T.R 1 → Prop) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    ∃ (J : Type) (_ : Fintype J) (g : Representatives p b t J T.Limit (T.R 1)),
      g.red = T.red ∧ g.incl = T.incl hp ∧
      (∀ i, good (T.red (g.x i)) (T.red (g.y i))) ∧
      ∀ x y, x^b = 1 → y^t = 1 → good x y →
        ∃ i, ∃ k : Fin (g.d i), T.red (g.x i)^(p^k.val) = x ∧ T.red (g.y i)^(p^k.val) = y := by
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  have _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨J,fin,P,d,memb,pos,fix,dis,all⟩ := choose_reps (p := p) (L := T.R 1)
    (fun x y => x^b = 1 ∧ y^t = 1 ∧ good x y)
  choose x xz xh using fun i => root_in_limit T hp hb Z (P i).1 (memb i).1
  choose y yw yh using fun i => root_in_limit T hp ht W (P i).2 (memb i).2.1
  simp only [pair_iter,Prod.mk.injEq] at all
  refine ⟨J,Fintype.ofFinite J,⟨hb,ht,T.red,T.red_kernel hp,T.p_ne hp,T.separated hp,
    T.incl hp,T.red_incl hp,T.approx_incl hp,x,y,xh,yh,d,pos,?_,?_,?_⟩,
    rfl,rfl,?_,?_⟩
  · intro i
    rw [xz]
    have e := fix i
    rw [pair_iter] at e
    exact congrArg Prod.fst e
  · intro i
    rw [yw]
    have e := fix i
    rw [pair_iter] at e
    exact congrArg Prod.snd e
  · intro i j k h l
    rw [xz,xz] at h
    rw [yw,yw] at l
    exact dis i j k (by rw [pair_iter]; exact Prod.ext h l)
  · intro i
    change good (T.red (x i)) (T.red (y i))
    rw [xz,yw]
    exact (memb i).2.2
  · intro a b ha hb h
    obtain ⟨i,k,hs⟩ := all a b ⟨ha,hb,h⟩
    exact ⟨i,k,by simpa only [xz,yw] using hs⟩
end
end Ducci.Grid.Orbit
