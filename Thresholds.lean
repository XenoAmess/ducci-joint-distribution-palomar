module
public import LiftConditions
public import Recovery
@[expose] public section

namespace Ducci.Grid.Orbit
noncomputable section
open LiftRealization Function

variable {p b t : ℕ} {I L R : Type} [Field L] [CharP L p]
    [CommRing R] (g : Representatives p b t I R L)

def node (a : Σ i, Fin (g.d i)) : L × L :=
  (g.red (g.x a.1) ^ (p^a.2.val),g.red (g.y a.1) ^ (p^a.2.val))

theorem node_injective [Fact p.Prime] : Injective (node g) := by
  have half (i j : I) (k : Fin (g.d i)) (l : Fin (g.d j)) (h : k.val ≤ l.val)
      (eq : node g ⟨i,k⟩ = node g ⟨j,l⟩) :
      (⟨i,k⟩ : Σ i, Fin (g.d i)) = ⟨j,l⟩ := by
    let x := fun i => (g.red (g.x i),g.red (g.y i))
    have e : (frobPair p)^[k.val] (x i) = (frobPair p)^[l.val] (x j) := by
      rw [pair_iter,pair_iter]; exact eq
    have split : (frobPair p)^[l.val] (x j) =
        (frobPair p)^[k.val] ((frobPair p)^[l.val-k.val] (x j)) := by
      rw [← iterate_add_apply,Nat.add_sub_of_le h]
    rw [split] at e
    have he := (pair_injective.iterate k.val) e
    rw [pair_iter] at he
    obtain ⟨rfl,e0⟩ := g.distinct i j ⟨l.val-k.val,by omega⟩
      (congrArg Prod.fst he) (congrArg Prod.snd he)
    have c : k = l := Fin.ext (by dsimp at e0;omega)
    rw [c]
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  rcases le_total k.val l.val with e | e
  · exact half i j k l e h
  · exact (half j i l k e h.symm).symm

def Covers (G : Symbol2 L) : Prop :=
  (∀ i, value G (g.red (g.x i)) (g.red (g.y i)) = 0) ∧
  ∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
    ∃ i, ∃ k : Fin (g.d i), g.red (g.x i)^(p^k.val) = x ∧ g.red (g.y i)^(p^k.val) = y

theorem fill [Fact p.Prime] (G : Symbol2 L) (cover : Covers g G)
    (Z : Roots L b) (W : Roots L t)
    (cz : ∀ x, x^b = 1 ↔ ∃ i, Z.val i = x)
    (cw : ∀ y, y^t = 1 ↔ ∃ i, W.val i = y)
    (fro : ∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 → value G (x^p) (y^p) = 0) :
    ∃ j : ((i : I) × Fin (g.d i)) → Charts b t,
      (∀ a, (Z.val (j a).1,W.val (j a).2) = node g a) ∧
      Injective j ∧ (∀ a, j a ∈ zeroGrid G Z W) ∧ (∀ u ∈ zeroGrid G Z W, ∃ a, j a = u) := by
  have ok (i : I) (k : ℕ) :
      let x := (g.red (g.x i))^(p^k)
      let y := (g.red (g.y i))^(p^k)
      x^b = 1 ∧ y^t = 1 ∧ value G x y = 0 := by
    induction k with
    | zero => simp [← map_pow,g.hx,g.hy,cover.1]
    | succ k ih =>
      dsimp only at ih ⊢
      rw [pow_succ,pow_mul,pow_mul]
      exact ⟨by rw [← pow_mul,Nat.mul_comm,pow_mul,ih.1,one_pow],
        by rw [← pow_mul,Nat.mul_comm,pow_mul,ih.2.1,one_pow],fro _ _ ih.1 ih.2.1 ih.2.2⟩
  have assign (a : Σ i, Fin (g.d i)) : ∃ u : Charts b t,
      (Z.val u.1,W.val u.2) = node g a := by
    obtain ⟨k,hk⟩ := (cz _).mp (ok a.1 a.2.val).1
    obtain ⟨l,hl⟩ := (cw _).mp (ok a.1 a.2.val).2.1
    exact ⟨(k,l),Prod.ext hk hl⟩
  choose j hj using assign
  have inj {m : ℕ} (z : Roots L m) : Injective z.val := by
    intro i k h
    by_contra ne
    exact (z.separated i k ne).ne_zero (sub_eq_zero.mpr h)
  refine ⟨j,hj,fun a c h => node_injective g (by rw [← hj,← hj,h]),?_,?_⟩
  · intro a
    rw [mem_zeroGrid,show Z.val (j a).1 = _ from congrArg Prod.fst (hj a),
        show W.val (j a).2 = _ from congrArg Prod.snd (hj a)]
    exact (ok a.1 a.2.val).2.2
  · intro u hu
    obtain ⟨i,k,hx,hy⟩ := cover.2 _ _ (Z.pow_eq_one u.1) (W.pow_eq_one u.2)
      ((mem_zeroGrid G Z W u).mp hu)
    exact ⟨⟨i,k⟩,Prod.ext (inj Z ((congrArg Prod.fst (hj ⟨i,k⟩)).trans hx))
      (inj W ((congrArg Prod.snd (hj ⟨i,k⟩)).trans hy))⟩

variable [Fintype I] [Fact p.Prime]

theorem orbit_sum (G : Symbol2 L) (cover : Covers g G)
    (Z : Roots L b) (W : Roots L t)
    (cz : ∀ x, x^b = 1 ↔ ∃ i, Z.val i = x)
    (cw : ∀ y, y^t = 1 ↔ ∃ i, W.val i = y)
    (fro : ∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 → value G (x^p) (y^p) = 0)
    (w : Charts b t → ℕ) (e : I → ℕ)
    (at_rep : ∀ i a, Z.val a.1 = g.red (g.x i) → W.val a.2 = g.red (g.y i) → w a = e i)
    (step : ∀ a ∈ zeroGrid G Z W, ∀ c : Charts b t,
      Z.val a.1 ^ p = Z.val c.1 → W.val a.2 ^ p = W.val c.2 → w a = w c) :
    ∑ a ∈ zeroGrid G Z W, w a = ∑ i, g.d i * e i := by
  classical
  obtain ⟨j,hj,inj,mem,onto⟩ := fill g G cover Z W cz cw fro
  have coord (i : I) (n : ℕ) (h : n < g.d i) :
      Z.val (j ⟨i,⟨n,h⟩⟩).1 = g.red (g.x i) ^ (p^n) ∧
      W.val (j ⟨i,⟨n,h⟩⟩).2 = g.red (g.y i) ^ (p^n) :=
    Prod.mk.inj (hj ⟨i,⟨n,h⟩⟩)
  have constant (i : I) (n : ℕ) (h : n < g.d i) : w (j ⟨i,⟨n,h⟩⟩) = e i := by
    induction n with
    | zero =>
      apply at_rep
      · simpa using (coord i 0 h).1
      · simpa using (coord i 0 h).2
    | succ n ih =>
      have l : n < g.d i := by omega
      rw [← ih l]
      symm
      exact step _ (mem _) _ (by rw [(coord i n l).1,(coord i (n+1) h).1,pow_succ,pow_mul])
        (by rw [(coord i n l).2,(coord i (n+1) h).2,pow_succ,pow_mul])
  symm
  calc
    _ = ∑ a : (Σ i, Fin (g.d i)), e a.1 := by
      rw [Fintype.sum_sigma]
      simp
    _ = _ := by
      apply Finset.sum_bij (fun a _ => j a) (fun a _ => mem a) (fun _ _ _ _ h => inj h)
      · intro c hc
        obtain ⟨a,rfl⟩ := onto c hc
        exact ⟨a,Finset.mem_univ _,rfl⟩
      · intro a _
        exact (constant a.1 a.2.val a.2.isLt).symm

theorem above_append (a : ℕ) (xs ys : List (Option ℕ)) :
    aboveLevel a (xs ++ ys) = aboveLevel a xs + aboveLevel a ys := by
  simp [aboveLevel]

theorem above_units (a k : ℕ) : aboveLevel a (List.replicate k (some 0)) = 0 := by
  simp [aboveLevel]

theorem above_middle (p s r c k n : ℕ) : aboveLevel (s+r+1+n) (middleRow p s r c k) = 0 := by
  induction k with
  | zero => simp [middleRow,aboveLevel]
  | succ k ih =>
    unfold middleRow at ih ⊢
    rw [List.range_succ,List.flatMap_append,above_append,ih]
    have eq : ¬ s+r+1+n < s+r+1-2*(k+1) := by omega
    simp [aboveLevel,eq]

theorem above_entries (p s r m n : ℕ) (Z : Finset (Charts b t)) (d : Charts b t → Option ℕ) :
    aboveLevel (s+r+1+n) (entries p s r m Z d) =
      ∑ a ∈ Z, if 2+n ≤ (d a).getD (2+n) then 1 else 0 := by
  rw [entries,above_append,above_append,above_units,above_middle,zero_add,zero_add]
  rw [← Finset.toList_toFinset Z, List.sum_toFinset _ Z.nodup_toList, Finset.toList_toFinset]
  unfold aboveLevel
  rw [List.map_map]
  congr 2
  funext a
  cases h : d a with
  | none => simp [h]
  | some c =>
    simp only [Function.comp_apply,h,Option.map_some,Option.getD_some]
    by_cases hc : 2 + n ≤ c
    · rw [ite_eq_left hc,ite_eq_left (by omega)]
    · rw [ite_eq_right hc,ite_eq_right (by omega)]

open scoped Classical in
def weight (p : ℕ) (T : Tower p) (hp : p.Prime)
    {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N (Symbol2 (Integral p)))
    (s r n : ℕ) (x y : T.Limit) : ℕ :=
  if signedValueZero p s r (detAt T.co hp (levels A) (n+2))
    (T.proj (n+2) x) (T.proj (n+2) y) then 1 else 0

variable [NeZero b] [NeZero t]
theorem representative_count (hp : p.Prime) (T : Tower p)
    {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N (Symbol2 (Integral p)))
    (Z : ∀ a, Roots (T.R a) b) (W : ∀ a, Roots (T.R a) t)
    (cz : ∀ a i, T.π a ((Z (a+1)).val i) = (Z a).val i)
    (cw : ∀ a i, T.π a ((W (a+1)).val i) = (W a).val i)
    (s r n : ℕ) (d : Charts b t → Option ℕ)
    (test : ∀ u ∈ zeroGrid (detAt T.co hp (levels A) 1) (Z 1) (W 1), ∀ a : ℕ,
      signedValueZero p s r (detAt T.co hp (levels A) (a+1))
        ((Z (a+1)).val u.1) ((W (a+1)).val u.2) ↔ a+1 ≤ (d u).getD (a+1)) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let G := detAt T.co hp (levels A) 1
    ∀ g : Representatives p b t I T.Limit (T.R 1), g.red = T.red → Covers g G →
      aboveLevel (s+r+1+n) (entries p s r (Fintype.card N) (zeroGrid G (Z 1) (W 1)) d) =
        ∑ i, g.d i * weight p T hp A s r n (g.x i) (g.y i) := by
  classical
  intro _ _ G g red cover
  rw [above_entries]
  apply orbit_sum g G cover (Z 1) (W 1) (T.complete _) (T.complete _)
  · intro x y hx hy h
    have e := T.signed_frobenius hp g.hb g.ht (a := 0) 0 0 (levels A 1).det x y hx hy
    simp [signedValueZero] at e
    exact e.mp h
  · intro i a hx hy
    have mem : a ∈ zeroGrid G (Z 1) (W 1) := by rw [mem_zeroGrid,hx,hy];exact cover.1 i
    rw [red] at hx hy
    have X := T.root_unique hp g.hb (fun k => (Z k).val a.1) (fun k => T.proj k (g.x i))
      (fun k => cz k _) (fun k => T.proj_comp k _) (fun k => (Z k).pow_eq_one _)
      (fun k => by rw [← map_pow,g.hx,map_one]) hx
    have Y := T.root_unique hp g.ht (fun k => (W k).val a.2) (fun k => T.proj k (g.y i))
      (fun k => cw k _) (fun k => T.proj_comp k _) (fun k => (W k).pow_eq_one _)
      (fun k => by rw [← map_pow,g.hy,map_one]) hy
    have e := test a mem (n+1)
    rw [show (Z (n+2)).val a.1 = _ from congrFun X (n+2),
        show (W (n+2)).val a.2 = _ from congrFun Y (n+2)] at e
    simp only [weight,e,Nat.add_comm 2 n]
  · intro a ha c x y
    rw [(T.depth_conjugate hp g.hb g.ht Z W cz cw (levels A) s r d test ha x y).2]

namespace Representatives
attribute [local instance] instField instChar instFinite
variable [IsDomain R] [Finite L]

omit [Finite L] [Fintype I] in
theorem power_divides (i : I) (a : ℕ) (x : g.O i) :
    (p : g.O i)^a ∣ x ↔ (p:R)^a ∣ x.val := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z.val,congrArg Subtype.val hz⟩
    · intro h
      have dvd := (dvd_pow_self (p:R) (Nat.succ_ne_zero a)).trans h
      have kr : g.rho i x = 0 := Subtype.ext ((g.ker _).mpr dvd)
      obtain ⟨y,hy⟩ := (reduce_kernel Fact.out g.nz g.red g.ker g.hb g.ht (g.hx i) (g.hy i) x).mp kr
      rw [hy,pow_succ',mul_dvd_mul_iff_left (g.prime_nz i),ih]
      apply (mul_dvd_mul_iff_left g.nz).mp
      rw [hy,pow_succ'] at h
      exact h

end Representatives

theorem map_value {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (x y : B) (P : Symbol2 A) :
    ψ (atPair φ x y P) = value (mapSymbol (ψ.comp φ) P) (ψ x) (ψ y) := by
  rw [switch_eval,← Polynomial.eval_map_apply,asX_reduce,eval_reduced]
  exact (switch_eval _ _ _ _).symm

omit [Fact p.Prime] in
theorem det_levels (hp : p.Prime) (T : Tower p) {N : Type} [Fintype N] [DecidableEq N]
    (A : Matrix N N (Symbol2 (Integral p))) (a : ℕ) :
    detAt T.co hp (levels A) a = mapSymbol ((T.proj a).comp (T.incl hp)) A.det := by
  rw [detAt,levels,← RingHom.map_det,mapSymbol_comp]
  rfl

def allowed (s r : ℕ) (e δ : Bool) : Prop :=
  (e = true → 0 < s) ∧ (δ = true → 0 < r)

def allSigns (p : ℕ) {S : Type} (u v : S → Bool) : Prop :=
  ∀ e δ : Bool, (p ≠ 2 → e = false ∧ δ = false) → ∃ a, u a = e ∧ v a = δ

omit [Fact p.Prime] in
theorem signs_iff {C : Type} [CommRing C] {S : Type} (u v : S → Bool)
    (hu : ∀ a, p ≠ 2 → u a = false) (hv : ∀ a, p ≠ 2 → v a = false)
    (all : allSigns p u v) (s r : ℕ) (P : Symbol2 C) (x y : C) :
    signedValueZero p s r P x y ↔
      ∃ a, allowed s r (u a) (v a) ∧ value P (signAt x (u a)) (signAt y (v a)) = 0 := by
  constructor
  · rintro (h|⟨h,r',h'⟩|⟨h,s',h'⟩|⟨h,s',r',h'⟩)
    · obtain ⟨a,f,g⟩ := all false false (fun _ => ⟨rfl,rfl⟩)
      exact ⟨a,by simp [allowed,f,g],by rw [f,g];exact h⟩
    · obtain ⟨a,f,g⟩ := all false true (fun e => (e h).elim)
      exact ⟨a,by simp [allowed,f,g,r'],by rw [f,g];exact h'⟩
    · obtain ⟨a,f,g⟩ := all true false (fun e => (e h).elim)
      exact ⟨a,by simp [allowed,f,g,s'],by rw [f,g];exact h'⟩
    · obtain ⟨a,f,g⟩ := all true true (fun e => (e h).elim)
      exact ⟨a,by simp [allowed,f,g,s',r'],by rw [f,g];exact h'⟩
  · rintro ⟨a,⟨X,Y⟩,z⟩
    by_cases e : p = 2
    · cases h : u a <;> cases k : v a <;>
        simp only [h,k,signAt,Bool.false_eq_true,ite_false,ite_true] at z <;>
        simp [signedValueZero,e,z,h,k,X,Y]
    · rw [hu a e,hv a e] at z
      exact Or.inl z

namespace Representatives
attribute [local instance] instField instChar instFinite
variable [Finite L] [IsDomain R] {S N : Type} [Fintype N] [DecidableEq N]

omit [Fintype I] in
theorem value_threshold (u v : S → Bool)
    (hu : ∀ a, p ≠ 2 → u a = false) (hv : ∀ a, p ≠ 2 → v a = false)
    (A : Matrix N N (Symbol2 (Integral p))) (i : I) (a : S)
    {C : Type} [CommRing C] (ψ : R →+* C) (m : ℕ)
    (ker : ∀ z, ψ z = 0 ↔ (p:R)^m ∣ z) :
    (p:g.O i)^m ∣ ((g.signed u v hu hv).matrixAt A i a).det ↔
      value (mapSymbol (ψ.comp g.incl) A.det)
        (signAt (ψ (g.x i)) (u a)) (signAt (ψ (g.y i)) (v a)) = 0 := by
  let F := (ring p (g.x i) (g.y i)).subtype
  rw [g.power_divides,← ker,Signed.matrixAt,← RingHom.map_det]
  change (ψ.comp F) (atPair (g.includeAt i) (signAt (g.X i) (u a))
    (signAt (g.Y i) (v a)) A.det) = 0 ↔ _
  rw [map_value]
  cases u a <;> cases v a <;> simp only [signAt, Bool.false_eq_true,ite_false,ite_true,map_neg] <;> rfl

end Representatives

attribute [local instance] Representatives.instField Representatives.instChar Representatives.instFinite
open scoped Classical in
/-- Exact H at level 2+n as a sum over the distinct orbits. -/
theorem observed_height (hp : p.Prime) (T : Tower p)
    {N : Type} [Fintype N] [DecidableEq N] [Nonempty N] (A : Matrix N N (Symbol2 (Integral p)))
    (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (s r n : ℕ) (L : List (Option ℕ)) (removed : ℕ)
    (counts : KernelProfile p 1 (Fintype.card N * (b*p^s) * (t*p^r))
      (fun a => globalCount (b*p^s) (t*p^r) (levels A a))
      (List.replicate removed (some 0) ++ L))
    (test : T.logarithmicTest hp b t (detAt T.co hp (levels A) 1))
    {S : Type} (u v : S → Bool)
    (hu : ∀ a, p ≠ 2 → u a = false) (hv : ∀ a, p ≠ 2 → v a = false)
    (all : allSigns p u v) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain hp
    ∀ g : Representatives p b t I T.Limit (T.R 1),
      g.red = T.red → g.incl = T.incl hp → Covers g (detAt T.co hp (levels A) 1) →
      aboveLevel (s+r+1+n) L =
        ∑ i, g.d i * (if ∃ a, allowed s r (u a) (v a) ∧
          (p:g.O i)^(n+2) ∣ ((g.signed u v hu hv).matrixAt A i a).det then 1 else 0) := by
  intro _ _ _ _ g red incl cover
  have regular : ∀ i j, independentAt p (detAt T.co hp (levels A) 1) (Z.val i) (W.val j) :=
    fun i j h => (T.slope_iff hp _ _).mp (test _ _ (Z.pow_eq_one i) (W.pow_eq_one j) h)
  obtain ⟨X,Y,hx,hy,cx,cy,H⟩ := global_kernel_profile T.co hp (levels A) T.hf T.unit
    g.hb g.ht Z W (levels_det A) regular
  subst Z W
  obtain ⟨d,ht,pr⟩ := H s r
  have h := KernelProfile.unique hp.two_le one_pos counts pr
  have eq := (h.map (fun e => if s+r+1+n < e.getD (s+r+1+n+1) then 1 else (0:ℕ))).sum_eq
  change aboveLevel (s+r+1+n) (List.replicate removed (some 0) ++ L) =
    aboveLevel (s+r+1+n) (entries p s r (Fintype.card N)
      (zeroGrid (detAt T.co hp (levels A) 1) (X 1) (Y 1)) d) at eq
  rw [above_append,above_units,zero_add] at eq
  rw [eq, representative_count hp T A X Y cx cy s r n d ht g red cover]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [weight,signs_iff u v hu hv all,det_levels,
      g.value_threshold u v hu hv A i _ (T.proj (n+2)) (n+2) (T.proj_kernel hp _),incl]

theorem cap_height (N : Option ℕ) (a : ℕ) (xs : List (Option ℕ)) :
    aboveLevel a (xs.map (observe 0 N)) =
      if a < N.getD (a+1) then aboveLevel a xs else 0 := by
  induction xs with
  | nil => simp [aboveLevel]
  | cons x xs ih =>
    have eq (y : Option ℕ) (ys : List (Option ℕ)) :
        aboveLevel a (y::ys) = (if a < y.getD (a+1) then 1 else 0) + aboveLevel a ys := by
      simp [aboveLevel]
    rw [List.map_cons,eq,eq,ih]
    clear ih
    cases N <;> cases x <;> simp [observe,lt_min_iff] <;> grind

theorem positive_height {b t : ℕ} (Z : Finset (Charts b t)) (d : Charts b t → Option ℕ)
    (h : ∀ x ∈ Z, 1 ≤ (d x).getD 1) : aboveLevel 0 (Z.toList.map d) = Z.card := by
  unfold aboveLevel
  rw [List.map_map,← List.sum_toFinset _ Z.nodup_toList,Finset.toList_toFinset]
  have e : ∑ x ∈ Z, ((fun y : Option ℕ => if 0 < y.getD (0+1) then 1 else (0:ℕ)) ∘ d) x =
      ∑ _x ∈ Z, (1:ℕ) :=
    Finset.sum_congr rfl fun x hx => ite_eq_left (h x hx)
  rw [e]
  simp

theorem recovers_height (N : Option ℕ) {xs ys : List (Option ℕ)}
    (size : xs.length = ys.length) (first : aboveLevel 0 xs = aboveLevel 0 ys) :
    (xs.map (observe 0 N)).Perm (ys.map (observe 0 N)) ↔
      ∀ n : ℕ, n+1 < N.getD (n+2) → aboveLevel (n+1) xs = aboveLevel (n+1) ys := by
  constructor
  · intro perm n k
    have e : aboveLevel (n+1) (xs.map (observe 0 N)) = aboveLevel (n+1) (ys.map (observe 0 N)) :=
      (perm.map _).sum_eq
    simpa only [cap_height,ite_eq_left k] using e
  · intro h
    refine recover_with_rank (by simpa only [List.length_map]) ?_
    intro n
    induction n with
    | zero =>
      have z (l : List (Option ℕ)) : truncMass 0 l = 0 := by simp [truncMass]
      rw [z,z]
    | succ n ih =>
      rw [mass_succ,mass_succ,ih,cap_height,cap_height]
      cases n with
      | zero => rw [first]
      | succ i =>
        by_cases e : i+1 < N.getD (i+2)
        · rw [h i e]
        · simp only [ite_eq_right e]

omit [NeZero b] [NeZero t] in
theorem height_iff (p s r m : ℕ) (N : Option ℕ) (Z : Finset (Charts b t))
    (d e : Charts b t → Option ℕ) (hd : ∀ x ∈ Z, 1 ≤ (d x).getD 1)
    (he : ∀ x ∈ Z, 1 ≤ (e x).getD 1) :
    agrees s r N (entries p s r m Z d) (entries p s r m Z e) ↔
    ∀ n : ℕ, n+1 < N.getD (n+2) →
      aboveLevel (s+r+1+n) (entries p s r m Z d) =
      aboveLevel (s+r+1+n) (entries p s r m Z e) := by
  have q := recovers_height N (xs := Z.toList.map d) (ys := Z.toList.map e)
    (by simp) ((positive_height _ _ hd).trans (positive_height _ _ he).symm)
  have calcH (c : Charts b t → Option ℕ) (n : ℕ) :
      aboveLevel (n+1) (Z.toList.map c) = aboveLevel (s+r+1+n) (entries p s r m Z c) := by
    rw [above_entries,aboveLevel,List.map_map,← List.sum_toFinset _ Z.nodup_toList,Finset.toList_toFinset]
    apply Finset.sum_congr rfl
    intro a _
    simp only [comp_apply,Nat.add_comm 2 n,show n+1+1=n+2 from rfl]
    split_ifs <;> omega
  simpa only [agrees_iff,List.map_map,comp_def,calcH] using q

end
end Ducci.Grid.Orbit
