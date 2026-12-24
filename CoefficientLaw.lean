module
public import LiftRealization
@[expose] public section
namespace Ducci.CoefficientLaw

open LiftRealization
noncomputable section

/-! We index the cap by m+2. A nonempty choice (s,k) means sign s
and depth k+2. The event probability is the actual sample count
divided by the number of coefficient digit vectors. -/

variable {S I O : Type*} {m : ℕ}

def mass (Q : ℕ) [Fintype S] (a : LiftChoice S m) : ℚ :=
  (liftMultiplicity Q (Fintype.card S) a : ℚ) / (Q : ℚ)^(m+1)

theorem mass_none [Fintype S] {Q : ℕ} (pos : 0 < Q) (le : Fintype.card S ≤ Q) :
    mass Q (none : LiftChoice S m) = 1 - (Fintype.card S : ℚ) / Q := by
  have nz : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  rw [mass,liftMultiplicity,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub le,
      pow_succ',mul_div_mul_right _ _ (pow_ne_zero _ nz),sub_div,div_self nz]

theorem mass_capped [Fintype S] (Q : ℕ) (a : S) :
    mass Q (some (a, Fin.last m) : LiftChoice S m) = 1 / (Q : ℚ)^(m+1) := by
  simp [mass,liftMultiplicity]

theorem mass_interior [Fintype S] {Q : ℕ} (pos : 0 < Q)
    (a : S) (k : Fin (m+1)) (lt : k.val < m) :
    mass Q (some (a,k) : LiftChoice S m) = ((Q : ℚ)-1) / (Q : ℚ)^(k.val+2) := by
  have nz : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have h : (Q : ℚ)^(m+1) = (Q : ℚ)^(k.val+2) * Q^(m-k.val-1) := by
    rw [← pow_add,show k.val+2+(m-k.val-1) = m+1 by omega]
  rw [mass,liftMultiplicity,ite_eq_right lt.ne,Nat.cast_mul,Nat.cast_sub pos,Nat.cast_one,
    Nat.cast_pow,h,mul_div_mul_right _ _ (pow_ne_zero _ nz)]

section Distribution
variable {p m : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]

def probability (E : (I → LiftChoice S m) → Prop) : ℚ :=
  (P.frequency E : ℚ) / Nat.card (Fin (m+1) → V)

omit [Fintype I] [Fintype S] [Nonempty S] [∀ i, Fintype (K i)] [∀ i, IsDomain (R i)] in
theorem positive_iff (E : (I → LiftChoice S m) → Prop) :
    0 < probability P E ↔ ∃ x r, P.outcome x r ∧ E r := by
  constructor
  · intro h
    have hn : P.frequency E ≠ 0 := by
      intro he
      simp [probability,he] at h
    obtain ⟨⟨x,r,hr,er⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hn)).1
    exact ⟨x,r,hr,er⟩
  · rintro ⟨x,r,hr,er⟩
    apply div_pos _ (Nat.cast_pos.mpr Nat.card_pos)
    exact Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨⟨⟨x,r,hr,er⟩⟩,inferInstance⟩)

theorem probability_sum [DecidableEq I] (sur : Function.Surjective f.F)
    (E : (I → LiftChoice S m) → Prop) [DecidablePred E] :
    probability P E =
      ∑ r : {r // E r}, ∏ i, mass (Fintype.card (K i)) (r.val i) := by
  classical
  have h (r : I → LiftChoice S m) :=
    f.determinant_law P.nz P.hz P.lift P.section_lift sur P.d P.start P.inj r
  rw [probability,Family.Sampling.frequency,partition_size P.outcome P.unique E,
      Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold Family.Sampling.outcome
  rw [← div_eq_mul_inv,(h r.val).1,(h r.val).2,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ Nat.card_pos.ne'))]
  simp only [mass,Finset.prod_div_distrib,Nat.cast_prod,Nat.cast_pow]

open MvPolynomial

variable {T : Type*}

/-- A record may mark a particular sign and depth or just a coarser statistic. -/
def generating (Q : I → ℕ) (mark : I → LiftChoice S m → T →₀ ℕ) : MvPolynomial T ℚ :=
  ∏ i, ∑ a, monomial (mark i a) (mass (Q i) a)

omit [Fintype S] [Nonempty S] in
theorem prod_terms (u : I → T →₀ ℕ) (a : I → ℚ) :
    ∏ i, monomial (u i) (a i) = monomial (∑ i, u i) (∏ i, a i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.prod_insert hi,ih,monomial_mul_monomial]

theorem coefficient (sur : Function.Surjective f.F)
    (mark : I → LiftChoice S m → T →₀ ℕ) (n : T →₀ ℕ) :
    probability P (fun r => n = ∑ i, mark i (r i)) =
      (generating (fun i => Fintype.card (K i)) mark).coeff n := by
  classical
  let E (r : I → LiftChoice S m) := n = ∑ i, mark i (r i)
  rw [probability_sum P sur E,generating,Fintype.prod_sum,MvPolynomial.coeff_sum]
  simp only [prod_terms,coeff_monomial]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun r => by simp [E])
    (fun r : I → LiftChoice S m => ∏ i, mass (Fintype.card (K i)) (r i))).symm

end Distribution

section Tables
open MvPolynomial

abbrev Bin (S : Type*) (m : ℕ) := S × Fin (m+1)
abbrev Counts (S : Type*) (m : ℕ) := Bin S m →₀ ℕ

def recordMark (w : I → ℕ) (i : I) (a : LiftChoice S m) : Counts S m :=
  match a with
  | none => 0
  | some b => Finsupp.single b (w i)

variable [Fintype S]

/-- The displayed factor of the generating polynomial, with k indexing depth k+2. -/
theorem factor {Q : ℕ} (pos : 0 < Q) (le : Fintype.card S ≤ Q) (w : I → ℕ) (i : I) :
    (∑ a : LiftChoice S m, monomial (recordMark w i a) (mass Q a)) =
      MvPolynomial.C (1 - (Fintype.card S : ℚ) / Q) +
      ∑ s : S, ∑ k : Fin (m+1),
        MvPolynomial.C (mass Q (some (s,k) : LiftChoice S m)) * X (s,k) ^ w i := by
  rw [Fintype.sum_option,Fintype.sum_prod_type,mass_none pos le]
  simp only [recordMark,monomial_zero',C_mul_X_pow_eq_monomial]

variable [Fintype I]

def totals (w : I → ℕ) (r : I → LiftChoice S m) : Counts S m :=
  ∑ i, recordMark w i (r i)

omit [Fintype S] in
theorem totals_apply (w : I → ℕ) (r : I → LiftChoice S m) (b : Bin S m) :
    totals w r b = ∑ i, recordMark w i (r i) b :=
  map_sum (FunLike.evalAddMonoidHom (Counts S m) b) _ _

open scoped Classical in
def tail (n : Counts S m) (s : S) (j : ℕ) : ℕ :=
  ∑ k : Fin (m+1), if j ≤ k.val then n (s,k) else 0

open scoped Classical in
def read (allowed : O → S → Prop) (n : Counts S m) (o : O) (j : ℕ) : ℕ :=
  ∑ s : S, if allowed o s then tail n s j else 0

theorem distribute {A : Type*} [Fintype A] (P : Prop) [Decidable P] (f : A → ℕ) :
      (if P then ∑ a, f a else 0) = ∑ a, if P then f a else 0 := by
    by_cases h : P <;> simp [h]

theorem read_table (w : I → ℕ) (allowed : O → S → Prop) (r : I → LiftChoice S m)
    (o : O) (j : ℕ) :
    read allowed (totals w r) o j = Family.table w allowed r o j := by
  classical
  simp only [read,tail,totals_apply,distribute,Family.table,Finset.sum_filter]
  rw [show (∑ s : S, ∑ k : Fin (m+1), ∑ i,
      if allowed o s then if j ≤ k.val then recordMark w i (r i) (s,k) else 0 else 0) =
    ∑ i, ∑ b : Bin S m,
      if allowed o b.1 then if j ≤ b.2.val then recordMark w i (r i) b else 0 else 0 by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α := Bin S m)),
          Fintype.sum_prod_type]]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : r i with
  | none => simp [recordMark]
  | some b =>
    rw [Fintype.sum_eq_single b]
    · rcases b with ⟨s,k⟩
      simp [recordMark,ite_and]
    · intro c hc
      simp [recordMark,hc]

omit [Fintype S] in
theorem tail_step (n : Counts S m) (s : S) (k : Fin (m+1)) :
    tail n s k.val = n (s,k) + tail n s (k.val+1) := by
  unfold tail
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq k (fun j => n (s,j))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : k = l
  · subst l
    simp
  · by_cases h' : k.val ≤ l.val
    · have lt : k.val + 1 ≤ l.val := by omega
      simp [h,h',lt]
    · have lt : ¬ k.val + 1 ≤ l.val := by omega
      simp [h,h',lt]

omit [Fintype S] in
theorem tail_end (n : Counts S m) (s : S) :
    tail n s (m+1) = 0 := by
  exact Finset.sum_eq_zero fun k _ => ite_eq_right (Nat.not_le_of_gt k.isLt)

end Tables

section Recovery

variable [Fintype S]

open scoped Classical in
/-- Inversion of the admission sums at a single threshold. -/
def Inverts (allowed : O → S → Prop) (inv : (O → ℕ) → S → ℤ) : Prop :=
  ∀ (v : S → ℕ) (s : S), inv (fun o => ∑ a, if allowed o a then v a else 0) s = v s

def allSigns (_ : O) (_ : S) : Prop := True

theorem odd_inverse [Unique S] (o : O) :
    Inverts (allSigns : O → S → Prop) (fun H _ => H o) := by
  intro v s
  simp [allSigns,Subsingleton.elim s default]

abbrev Signs := Bool × Bool

def admits (o a : Signs) : Prop := (a.1 = true → o.1 = true) ∧ (a.2 = true → o.2 = true)

def binaryWeight (H : Signs → ℕ) : Signs → ℤ
  | (false,false) => H (false,false)
  | (true,false) => (H (true,false) : ℤ) - H (false,false)
  | (false,true) => (H (false,true) : ℤ) - H (false,false)
  | (true,true) => (H (true,true) : ℤ) - H (true,false) - H (false,true) + H (false,false)

theorem binary_inverse : Inverts admits binaryWeight := by
  intro v s
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [binaryWeight,admits,Fintype.sum_prod_type]
  omega

abbrev Observation (O : Type*) (m : ℕ) := O → Fin (m+1) → ℕ

def weights (inv : (O → ℕ) → S → ℤ) (H : Observation O m) (s : S) (j : ℕ) : ℤ :=
  if h : j < m+1 then inv (fun o => H o ⟨j,h⟩) s else 0

def differences (inv : (O → ℕ) → S → ℤ) (H : Observation O m) (s : S) (k : Fin (m+1)) : ℤ :=
  weights inv H s k.val - weights inv H s (k.val+1)

def extract (inv : (O → ℕ) → S → ℤ) (H : Observation O m) : Counts S m :=
  Finsupp.equivFunOnFinite.symm fun b => (differences inv H b.1 b.2).toNat

def fits (allowed : O → S → Prop) (H : Observation O m) (n : Counts S m) : Prop :=
  ∀ o k, read allowed n o k.val = H o k

theorem weights_of_fit {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) {H : Observation O m} {n : Counts S m}
    (h : fits allowed H n) (s : S) (j : ℕ) (hj : j ≤ m+1) :
    weights inv H s j = tail n s j := by
  by_cases lt : j < m+1
  · have eq : (fun o => H o ⟨j,lt⟩) = fun o => read allowed n o j :=
      funext fun o => (h o ⟨j,lt⟩).symm
    rw [weights,dite_eq_left lt,eq]
    exact left (fun a => tail n a j) s
  · have eq : j = m+1 := by omega
    subst j
    simp [weights,tail_end]

theorem differences_of_fit {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) {H : Observation O m} {n : Counts S m}
    (h : fits allowed H n) (s : S) (k : Fin (m+1)) :
    differences inv H s k = n (s,k) := by
  rw [differences,weights_of_fit left h s _ k.isLt.le,
    weights_of_fit left h s (k.val+1) k.isLt,tail_step,Int.natCast_add,add_sub_cancel_right]

theorem extract_of_fit {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}
    (left : Inverts allowed inv) {H : Observation O m} {n : Counts S m}
    (h : fits allowed H n) : extract inv H = n := by
  ext b
  rcases b with ⟨s,k⟩
  change (differences inv H s k).toNat = _
  rw [differences_of_fit left h,Int.toNat_natCast]

/-- Telescoping the first differences includes the final atom at the cap. -/
theorem tail_extract {inv : (O → ℕ) → S → ℤ} {H : Observation O m}
    (ok : ∀ s k, 0 ≤ differences inv H s k) (s : S) (k : Fin (m+1)) :
    (tail (extract inv H) s k.val : ℤ) = inv (fun o => H o k) s := by
  have step (l j : ℕ) (e : j+l = m+1) :
      (tail (extract inv H) s j : ℤ) = weights inv H s j := by
    induction l generalizing j with
    | zero =>
      have ej : j = m+1 := by omega
      simp [ej,weights,tail_end]
    | succ l ih =>
      let a : Fin (m+1) := ⟨j,by omega⟩
      have hj := ih (j+1) (by omega)
      have hv : ((extract inv H (s,a) : ℕ) : ℤ) = differences inv H s a :=
        Int.toNat_of_nonneg (ok s a)
      rw [tail_step (extract inv H) s a,Int.natCast_add,hv,hj,differences,
          sub_add_cancel]
  have hx := step (m+1-k.val) k.val (by omega)
  simpa [weights,k.isLt] using hx

theorem odd_check [Unique S] (H : Observation O m) (base : O)
    (consistent : ∀ o k, H o k = H base k)
    (ok : ∀ (s : S) k, 0 ≤ differences (fun h _ => h base) H s k) :
    fits allSigns H (extract (fun h (_ : S) => h base) H) := by
  intro o k
  have e := tail_extract ok default k
  simpa [read,allSigns,consistent o k] using (Int.ofNat_inj.mp e :
    tail (extract (fun h (_ : S) => h base) H) default k.val = H base k)

theorem binary_check (H : Observation Signs m)
    (ok : ∀ s k, 0 ≤ differences binaryWeight H s k) :
    fits admits H (extract binaryWeight H) := by
  intro o k
  have e00 := tail_extract ok (false,false) k
  have e01 := tail_extract ok (false,true) k
  have e10 := tail_extract ok (true,false) k
  have e11 := tail_extract ok (true,true) k
  rcases o with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [read,admits,Fintype.sum_prod_type,binaryWeight] at * <;> omega

variable [Fintype I]

def tableEvent (w : I → ℕ) (allowed : O → S → Prop) (H : Observation O m)
    (r : I → LiftChoice S m) : Prop :=
  ∀ o k, Family.table w allowed r o k.val = H o k

theorem tableEvent_iff (w : I → ℕ) (allowed : O → S → Prop) (H : Observation O m)
    (r : I → LiftChoice S m) :
    tableEvent w allowed H r ↔ fits allowed H (totals w r) := by
  simp only [tableEvent,fits,read_table]

end Recovery

section Formula
variable {p m : ℕ} {S N V W I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]

variable {O : Type*}

omit [∀ i, IsDomain (R i)] [Fintype I] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)] in
theorem impossible (E : (I → LiftChoice S m) → Prop) (h : ∀ r, ¬ E r) :
    probability P E = 0 := by
  classical
  have empty : IsEmpty {x : Fin (m+1) → V // ∃ r, P.outcome x r ∧ E r} :=
    ⟨fun ⟨_,r,_,hr⟩ => h r hr⟩
  simp [probability,Family.Sampling.frequency]

variable {allowed : O → S → Prop} {inv : (O → ℕ) → S → ℤ}

omit [∀ i, IsDomain (R i)] [Nonempty S] [Finite V] [∀ i, Fintype (K i)] in
/-- Mismatched observations have zero probability, also for restrictions
that do not have full rank. -/
theorem rejected (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (bad : ¬ fits allowed H (extract inv H)) :
    probability P (tableEvent w allowed H) = 0 := by
  apply impossible
  intro r hr
  have h := (tableEvent_iff w allowed H r).mp hr
  exact bad ((extract_of_fit left h).symm ▸ h)

omit [∀ i, IsDomain (R i)] [Nonempty S] [Finite V] [∀ i, Fintype (K i)] in
theorem negative_rejected (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (s : S) (k : Fin (m+1)) (bad : weights inv H s k.val < 0 ∨ differences inv H s k < 0) :
    probability P (tableEvent w allowed H) = 0 := by
  apply rejected P left
  intro h
  rw [weights_of_fit left h s _ k.isLt.le,differences_of_fit left h] at bad
  omega

omit [∀ i, IsDomain (R i)] [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)] in
theorem odd_disagreement (w : I → ℕ) (H : Observation O m) (o o' : O)
    (k : Fin (m+1)) (bad : H o k ≠ H o' k) :
    probability P (tableEvent w allSigns H) = 0 := by
  apply impossible
  intro r h
  exact bad ((h o k).symm.trans (h o' k))

/-- Coefficient extraction for the actual unlabelled tables. A full-rank
choice of positions suffices, since the only digit hypothesis is surjectivity. -/
theorem unlabelled (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (check : fits allowed H (extract inv H)) :
    probability P (tableEvent w allowed H) =
      (generating (fun i => Fintype.card (K i)) (recordMark w)).coeff (extract inv H) := by
  have same : tableEvent w allowed H =
      fun r : I → LiftChoice S m => extract inv H = totals w r := by
    ext r
    rw [tableEvent_iff]
    exact ⟨extract_of_fit left, fun eq => eq ▸ check⟩
  rw [same]
  exact coefficient P sur (recordMark w) (extract inv H)

/-- The formula with the constant and all the monomials displayed.
The mass for each depth is simplified by mass_capped or mass_interior. -/
theorem unlabelled_explicit (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (check : fits allowed H (extract inv H)) :
    probability P (tableEvent w allowed H) =
      (∏ i, (MvPolynomial.C (1 - (Fintype.card S : ℚ) / Fintype.card (K i)) +
        ∑ s : S, ∑ k : Fin (m+1),
          MvPolynomial.C (mass (Fintype.card (K i)) (some (s,k) : LiftChoice S m)) *
            MvPolynomial.X (s,k) ^ w i)).coeff (extract inv H) := by
  rw [unlabelled P sur left w H check]
  unfold generating
  exact congrArg (fun a : MvPolynomial (Bin S m) ℚ => a.coeff (extract inv H))
    (Finset.prod_congr rfl fun i _ => factor Fintype.card_pos
      (Fintype.card_le_of_injective _ (P.inj i)) w i)

theorem attainable (sur : Function.Surjective f.F)
    (left : Inverts allowed inv) (w : I → ℕ) (H : Observation O m)
    (check : fits allowed H (extract inv H)) :
    0 < (generating (fun i => Fintype.card (K i)) (recordMark w)).coeff (extract inv H) ↔
      ∃ x r, P.outcome x r ∧ tableEvent w allowed H r := by
  rw [← unlabelled P sur left w H check,positive_iff]

end Formula

section BinaryExamples
/-! The full-order observation at threshold two counts precisely the
nonempty records. The finite sample calculations below work for every cap. -/

theorem mass_total {A : Type*} [Field A] [Fintype A] [Fintype S] (m : ℕ)
    (a : S → A) (inj : Function.Injective a) :
    (∑ r : LiftChoice S m, mass (Fintype.card A) r) = 1 := by
  classical
  let P := fun (x : Fin (m+1) → A) (r : LiftChoice S m) => liftEvent a r x
  have h := partition_size P (liftEvent_unique a inj) (fun _ => True)
  have hs : (∑ r : LiftChoice S m, liftMultiplicity (Fintype.card A) (Fintype.card S) r) =
      (Fintype.card A)^(m+1) := by
    have eq : (fun x : Fin (m+1) → A => ∃ r, P x r ∧ True) = fun _ => True :=
      funext fun x => propext (iff_true_intro
        (by simpa only [and_true] using (liftEvent_unique a inj x).exists))
    rw [eq,Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : Fin (m+1) → A => True) (fun _ => trivial)),
      Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] at h
    rw [h]
    have s := Finset.sum_subtype (p := fun _ : LiftChoice S m => True)
      (F := inferInstanceAs (Fintype {r : LiftChoice S m // True}))
      Finset.univ (fun _ => by simp)
      (fun r => liftMultiplicity (Fintype.card A) (Fintype.card S) r)
    rw [s]
    exact Finset.sum_congr rfl fun r _ => (liftEvent_card a inj r.val).symm
  simp only [mass,div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum,hs,Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))

def hit (a : LiftChoice S m) : ℕ :=
  match a with
  | none => 0
  | some _ => 1

theorem two_groups [Fintype S] (size : Fintype.card S = 4)
    (total : (∑ a : LiftChoice S m, mass 8 a) = 1) (g : ℕ → ℚ) :
    (∑ a : LiftChoice S m, mass 8 a * g (hit a)) = g 0/2 + g 1/2 := by
  have e : mass 8 (none : LiftChoice S m) = 1/2 := by
    rw [mass_none (by decide) (by omega),size]
    norm_num
  rw [Fintype.sum_option,e] at total
  rw [Fintype.sum_option,e]
  simp only [hit,← Finset.sum_mul,eq_sub_of_add_eq' total]
  ring

theorem two_orbits [Fintype S] (size : Fintype.card S = 4)
    (total : (∑ a : LiftChoice S m, mass 8 a) = 1) (g : ℕ → ℚ) :
    (∑ r : Bool → LiftChoice S m, (∏ i, mass 8 (r i)) *
        g (Family.table (fun _ => 3) allSigns r () 0)) =
      g 0/4 + g 3/2 + g 6/4 := by
  classical
  have val (r : Bool → LiftChoice S m) :
      Family.table (fun _ => 3) allSigns r () 0 = 3 * hit (r false) + 3 * hit (r true) := by
    rw [Family.table,Finset.sum_filter,Fintype.sum_bool]
    cases hf : r false with
    | none =>
      cases ht : r true <;> simp [allSigns,hit]
      exact ⟨_,_,rfl⟩
    | some b =>
      rcases b with ⟨s,k⟩
      cases ht : r true <;> simp [allSigns,hit]
      exact ⟨_,_,rfl⟩
  let h (a b : LiftChoice S m) := mass 8 a * (mass 8 b * g (3 * hit a + 3 * hit b))
  rw [Fintype.sum_equiv (Equiv.boolArrowEquivProd (LiftChoice S m)) _
    (fun t => h t.1 t.2) (fun r => by rw [val,Fintype.prod_bool]; simp only [h,Equiv.boolArrowEquivProd_apply]; ring),
    Fintype.sum_prod_type]
  simp only [h,← Finset.mul_sum]
  have inner (a : LiftChoice S m) := two_groups size total (fun k => g (3 * hit a + 3 * k))
  simp only [inner]
  rw [two_groups size total (fun j => g (3 * j + 3 * 0) / 2 + g (3 * j + 3 * 1) / 2)]
  norm_num
  ring

variable {p : ℕ} {N V W : Type*} {K R : Bool → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype S] [Nonempty S] [Finite V] [∀ i, Fintype (K i)]

/-- For two weight-three orbits with residue field size eight,
the distribution of H₁₁(2) for the actual coefficient sample. -/
theorem binary_seven (sur : Function.Surjective f.F)
    (size : Fintype.card S = 4) (fields : ∀ i, Fintype.card (K i) = 8) (m j : ℕ) :
    probability P (m := m) (fun r => Family.table (fun _ => 3) allSigns r () 0 = j) =
      (if j = 0 then 1/4 else if j = 3 then 1/2 else if j = 6 then 1/4 else 0) := by
  classical
  have total := mass_total m _ (P.inj false)
  rw [fields] at total
  let test (x : ℕ) : ℚ := if x = j then 1 else 0
  let E := fun r : Bool → LiftChoice S m => Family.table (fun _ => 3) allSigns r () 0 = j
  rw [probability_sum P sur E]
  simp only [fields]
  have es := Finset.sum_subtype (p := E) (F := inferInstanceAs (Fintype {r // E r})) (Finset.univ.filter E)
    (fun _ => by simp) (fun r => ∏ i, mass 8 (r i))
  rw [← es,Finset.sum_filter]
  have core := two_orbits size total test
  simp only [test,mul_ite,mul_one,mul_zero] at core
  change (∑ r : Bool → LiftChoice S m, if Family.table (fun _ => 3) allSigns r () 0 = j
    then ∏ i, mass 8 (r i) else 0) = _
  rw [core]
  by_cases h : j = 0
  · subst j; norm_num
  by_cases h' : j = 3
  · subst j; norm_num
  by_cases h'' : j = 6
  · subst j; norm_num
  simp [h,h',h'',Ne.symm h,Ne.symm h',Ne.symm h'']

end BinaryExamples

section SingleOrbit

variable {p : ℕ} {N V W : Type*} {K R : Unit → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Family.Sampling f)
    [Fintype S] [∀ i, Fintype (K i)]

include P in
/-- With one orbit of size two and four sign choices, some cancellation
is forced for every coefficient vector, without a sampling hypothesis. -/
theorem binary_three (size : Fintype.card S = 4) (field : Fintype.card (K ()) = 4)
    (w : W) (r : Unit → LiftChoice S m) (obs : ∀ i, f.observed w i (r i)) :
    Family.table (fun _ => 2) allSigns r () 0 = 2 := by
  classical
  obtain ⟨s,hs⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨P.inj (),size.trans field.symm⟩).2 (-(f.F (f.reduce w) ()))
  have hit := (f.first_iff P.nz w () s (P.d () s) (P.start () s)).mpr
    (add_eq_zero_iff_eq_neg.mpr hs)
  obtain ⟨k,hk⟩ := (f.selected_iff P.nz P.d P.start P.inj w () (r ()) (obs ()) s).mpr hit
  rw [Family.table,Finset.sum_filter,Fintype.sum_unique]
  exact ite_eq_left ⟨s,k,hk,trivial,Nat.zero_le _⟩

end SingleOrbit

section Five

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem cube_identity {A : Type*} [CommRing A] [IsDomain A] {z : A}
    (cube : z^3 = 1) (nontrivial : z ≠ 1) : 1 + z = -z^2 ∧ (1+z)^6 = 1 := by
  have h : 1 + z = -z^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nontrivial)
    calc
      (z-1)*(1+z) = (z-1)*(-z^2) + (z^3-1) := by ring
      _ = _ := by rw [cube,sub_self,add_zero]
  refine ⟨h,?_⟩
  rw [h,show (-z^2)^6 = (z^3)^4 by ring,cube,one_pow]

abbrev Triple := ZMod 5 × ZMod 5 × ZMod 5

def diagonal (B : Triple) := B.1 = B.2.2 ∧ B.2.1 = B.2.2

variable {A : Type*} [Field A] [CharP A 5]

def evalFive (B : Triple) (z : A) : A :=
  scalarMap 5 A B.1 + scalarMap 5 A B.2.1 * z + scalarMap 5 A B.2.2 * z^2

omit [CharP A 5] in
/-- No nontrivial cube root is fixed by Frobenius at five. -/
theorem five_frobenius {z : A} (cube : z^3 = 1) (nz : z ≠ 1) :
    z^5 = z^2 ∧ z^5 ≠ z ∧ (z^2)^5 = z := by
  have h : z^5 = z^2 := by rw [show 5 = 3+2 by decide,pow_add,cube,one_mul]
  have n : z ≠ 0 := fun e => by simp [e] at cube
  refine ⟨h,fun e => nz (mul_left_cancel₀ n ?_),?_⟩
  · rw [← sq,← h,e,mul_one]
  · rw [← pow_mul,show 2*5 = 3*3+1 by decide,pow_add,pow_mul,cube,one_pow,one_mul,pow_one]

theorem five_kernel {z : A} (cube : z^3 = 1) (nz : z ≠ 1) (B : Triple) :
    evalFive B z = 0 ↔ diagonal B := by
  let φ := scalarMap 5 A
  have eq : evalFive B z = φ (B.1-B.2.2) + φ (B.2.1-B.2.2)*z := by
    rw [evalFive,map_sub,map_sub,show z^2 = -(1+z) from
      by rw [(cube_identity cube nz).1,neg_neg]]
    dsimp [φ]
    ring
  have inj : Function.Injective φ := ZMod.castHom_injective A
  rw [eq]
  constructor
  · intro h
    have b : B.2.1 = B.2.2 := by
      by_contra ne
      have unit : φ (B.2.1-B.2.2) ≠ 0 :=
        (map_ne_zero_iff φ inj).mpr (sub_ne_zero.mpr ne)
      have root : φ (B.2.1-B.2.2)*z = φ (B.2.2-B.1) := by
        rw [add_comm] at h
        rw [add_eq_zero_iff_eq_neg.mp h,← map_neg,neg_sub]
      have raised := congrArg (fun x : A => x^5) root
      have fixed (x : ZMod 5) : φ x ^ 5 = φ x := LiftRealization.scalar_fixed x
      change (φ (B.2.1-B.2.2)*z)^5 = φ (B.2.2-B.1)^5 at raised
      rw [mul_pow,fixed,fixed] at raised
      exact (five_frobenius cube nz).2.1 (mul_left_cancel₀ unit (raised.trans root.symm))
    rw [b,sub_self,map_zero,zero_mul,add_zero] at h
    exact ⟨sub_eq_zero.mp ((map_eq_zero_iff φ inj).mp h),b⟩
  · rintro ⟨a,b⟩
    simp [a,b]

/-- The determinant at the signed lift has capped depth two exactly
when the three digits of B coincide. -/
theorem five_depth {R : Type*} [CommRing R] [IsDomain R] (π : R →+* A)
    (ker : ∀ v, π v = 0 ↔ (5 : R) ∣ v) (nz : (5 : R) ≠ 0)
    (z : R) (cube : z^3 = 1) (nontrivial : π z ≠ 1)
    (B : Triple) (b : R) (evaluation : π b = evalFive B (π z)) :
    (5 : R)^2 ∣ (-z^2) - (1 + z + 5*b) ↔ diagonal B := by
  have ne : z ≠ 1 := fun e => nontrivial (e ▸ map_one π)
  have e : -z^2 - (1 + z + 5*b) = -(5*b) := by
    rw [(cube_identity cube ne).1]
    ring
  rw [e,dvd_neg,sq,mul_dvd_mul_iff_left nz,← ker,evaluation,
    five_kernel (by rw [← map_pow,cube,map_one]) nontrivial]

theorem five_counts :
    Nat.card Triple = 125 ∧ Nat.card {B // diagonal B} = 5 ∧
      Nat.card {B // ¬ diagonal B} = 120 ∧ (Nat.card {B // diagonal B} : ℚ) / Nat.card Triple = 1/25 := by
  classical
  let e : {B // diagonal B} ≃ ZMod 5 :=
    { toFun := fun B => B.val.2.2
      invFun := fun a => ⟨(a,a,a),rfl,rfl⟩
      left_inv := by
        rintro ⟨⟨a,b,c⟩,h⟩
        change a = c ∧ b = c at h
        simp [h.1,h.2]
      right_inv := fun _ => rfl }
  have total : Fintype.card Triple = 125 := by
    rw [Fintype.card_prod,Fintype.card_prod,ZMod.card]
  have count : Fintype.card {B // diagonal B} = 5 := (Fintype.card_congr e).trans (ZMod.card 5)
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,total,count]
  norm_num


theorem five_residue_grid {z : A} (cube : z^3 = 1) (nz : z ≠ 1) (x : A) :
    x^3 = 1 ∧ (1+x)^6 = 1 ↔ x = z ∨ x = z^2 := by
  have no : (1+(1 : A))^6 ≠ 1 := by
    have h := (ZMod.castHom_injective (n := 5) A).ne
      (by decide : (1+(1 : ZMod 5))^6 ≠ 1)
    rwa [map_pow,map_add,map_one] at h
  constructor
  · rintro ⟨c,e⟩
    have ne : x ≠ 1 := fun h => no (h ▸ e)
    have f : (x-z)*(x-z^2) = 0 := by
      calc
        _ = x^2 - x*(1+z+z^2) + x + z^3 := by ring
        _ = 0 := by
          rw [(cube_identity cube nz).1,neg_add_cancel,cube]
          have ex := (cube_identity c ne).1
          rw [show x^2 = -(1+x) by rw [ex,neg_neg]]
          ring
    exact (mul_eq_zero.mp f).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl|rfl)
    · exact ⟨cube,(cube_identity cube nz).2⟩
    · have c : (z^2)^3 = 1 := by rw [← pow_mul,mul_comm,pow_mul,cube,one_pow]
      have n : z^2 ≠ 1 := fun h => nz (by simpa [pow_succ z 2,h] using cube)
      exact ⟨c,(cube_identity c n).2⟩

/-- The normalized slope at either primitive cube root is outside the prime field. -/
theorem five_slope {z : A} (cube : z^3 = 1) (nz : z ≠ 1) (a : ZMod 5) :
    z / (1+z) ≠ scalarMap 5 A a := by
  have n : z ≠ 0 := fun e => by simp [e] at cube
  have t := (cube_identity cube nz).1
  have ne : 1+z ≠ 0 := by rw [t]; exact neg_ne_zero.mpr (pow_ne_zero _ n)
  have eq : z / (1+z) = 1+z := by
    rw [div_eq_iff ne,t]
    calc
      z = z^3 * z := by rw [cube,one_mul]
      _ = _ := by ring
  rw [eq]
  intro h
  have e : z = scalarMap 5 A (a-1) := by rw [map_sub,map_one,← h,add_sub_cancel_left]
  exact (five_frobenius cube nz).2.1 (by rw [e]; exact LiftRealization.scalar_fixed _)

open scoped Classical in
def fiveRecord (B : Triple) : Unit → LiftChoice Unit 0 :=
  fun _ => if diagonal B then some ((),0) else none

def fiveTable (B : Triple) (o : Signs) :=
  Family.table (fun _ => 2) allSigns (fiveRecord B) o 0

open scoped Classical in
theorem five_table (B : Triple) (o : Signs) :
    fiveTable B o = if diagonal B then 2 else 0 := by
  rw [fiveTable,Family.table,Finset.sum_filter,Fintype.sum_unique]
  by_cases h : diagonal B <;> simp [fiveRecord,h,allSigns]

theorem five_histogram :
    Nat.card {B // ∀ o, fiveTable B o = 2} = 5 ∧
    Nat.card {B // ∀ o, fiveTable B o = 0} = 120 ∧
    Nat.card {B // fiveTable B (false,false) = 2 ∧ fiveTable B (true,false) = 0 ∧
      fiveTable B (false,true) = 0 ∧ fiveTable B (true,true) = 0} = 0 ∧
    (Nat.card {B // fiveTable B (false,false) = 2} : ℚ) / Nat.card Triple = 1/25 := by
  classical
  have two (B : Triple) (o : Signs) : fiveTable B o = 2 ↔ diagonal B := by
    by_cases h : diagonal B <;> simp [five_table,h]
  have zero (B : Triple) (o : Signs) : fiveTable B o = 0 ↔ ¬diagonal B := by
    by_cases h : diagonal B <;> simp [five_table,h]
  simp only [two,zero,forall_const]
  exact ⟨five_counts.2.1,five_counts.2.2.1,by simp,five_counts.2.2.2⟩

end Five

end
end Ducci.CoefficientLaw
