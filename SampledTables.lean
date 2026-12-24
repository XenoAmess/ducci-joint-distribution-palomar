module
public import Thresholds

open scoped Classical
open Finset
@[expose] public section

namespace Ducci.LiftRealization.Family
variable {p m : ℕ} {S N V W I O : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    (f : Family p S N V W K R) (nz : ∀ i, (p : R i) ≠ 0)
    (d : ∀ i, S → R i) (start : ∀ i s, (f.A i s).det = p*d i s)
    (inj : ∀ i, Function.Injective (fun s => f.red i (d i s)))

include nz start inj in
theorem value_record (w : W) (i : I) (a : S) {r : LiftChoice S m} (obs : f.observed w i r)
    (n : ℕ) (le : n ≤ m) :
    (p:R i)^(n+2) ∣ f.value 1 w i a ↔ ∃ k, r = some (a,k) ∧ n ≤ k.val := by
  have h (e : (p:R i)^(n+2) ∣ f.value 1 w i a) : (p:R i)^2 ∣ f.value 1 w i a :=
    (pow_dvd_pow _ (by omega : 2 ≤ n+2)).trans e
  cases r with
  | none =>
    change ¬ ∃ s, (p:R i)^2 ∣ f.value 1 w i s at obs
    exact ⟨fun e => (obs ⟨a,h e⟩).elim,by simp⟩
  | some u =>
    obtain ⟨s,k⟩ := u
    simp only [observed] at obs
    constructor
    · intro e
      have hs := f.unique_sign nz d start inj w i a s (h e) obs.1
      subst s
      exact ⟨k,rfl,(obs.2 n le).mp (by rwa [Nat.add_comm])⟩
    · rintro ⟨j,hj,hn⟩
      cases hj
      rw [Nat.add_comm]
      exact (obs.2 n le).mpr hn

variable [Fintype I]
include nz start inj in
theorem actual_table (weight : I → ℕ) (admitSign : O → S → Prop)
    (w : W) (r : I → LiftChoice S m) (hr : ∀ i, f.observed w i (r i))
    (o : O) (n : ℕ) (le : n ≤ m) :
    table weight admitSign r o n = ∑ i, weight i *
      (if ∃ a, admitSign o a ∧ (p:R i)^(n+2) ∣ f.value 1 w i a then 1 else 0) := by
  rw [table,Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (∃ s k, r i = some (s,k) ∧ admitSign o s ∧ n ≤ k.val) ↔
      ∃ a, admitSign o a ∧ (p:R i)^(n+2) ∣ f.value 1 w i a := by
    simp only [f.value_record nz d start inj w i _ (hr i) n le]
    exact ⟨fun ⟨s,k,e,v,q⟩ => ⟨s,v,k,e,q⟩,fun ⟨s,v,k,e,q⟩ => ⟨s,k,e,v,q⟩⟩
  simp only [h,mul_ite,mul_one,mul_zero]

end Ducci.LiftRealization.Family

namespace Ducci.LiftRealization
namespace Family
variable {p m : ℕ} {S N I V W O : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [AddCommGroup V] [AddCommGroup W] [Fintype I]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N V W K R} (P : Sampling f)

/-- Every event on finite threshold tables has its stated pushforward,
including samples with a fixed complement. -/
theorem Sampling.table_frequency (weight : I → ℕ) (allow : O → S → Prop)
    (D : (Fin (m+1) → V) → ∀ i, S → R i)
    (eval : ∀ x i a, D x i a = f.value 1 (assemble p P.lift x) i a)
    (E : (O → Fin (m+1) → ℕ) → Prop) :
    P.frequency (fun r : I → LiftChoice S m => E (fun o n => table weight allow r o n.val)) =
      Nat.card {x : Fin (m+1) → V // E (fun o n => ∑ i, weight i *
        (if ∃ a, allow o a ∧ (p:R i)^(n.val+2) ∣ D x i a then 1 else 0))} := by
  have eq (x : Fin (m+1) → V) (r : I → LiftChoice S m) (hr : P.outcome x r) :
      (fun o (n : Fin (m+1)) => table weight allow r o n.val) =
      fun o (n : Fin (m+1)) => ∑ i, weight i *
        (if ∃ a, allow o a ∧ (p:R i)^(n.val+2) ∣ D x i a then 1 else 0) := by
    funext o n
    simp only [eval]
    exact f.actual_table P.nz P.d P.start P.inj weight allow _ r hr o n.val (by omega)
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  constructor
  · rintro ⟨r,h,e⟩
    exact (congrArg E (eq x r h)).mp e
  · intro e
    obtain ⟨r,h,_⟩ := P.unique x
    exact ⟨r,h,(congrArg E (eq x r h)).mpr e⟩

end Family
namespace Family
variable {p : ℕ} [NeZero p] {S N E I C : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [DecidableEq E] [CommRing C]
    [∀ i, Field (K i)] [∀ i, CommRing (R i)]
    (f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → C)) K R)

theorem restricted_value (φ : C →+* ZMod p) (red : f.reduce = coeffReduce φ)
    (U : Finset (Position N E)) (fixed : Matrix N N (E → C)) (x : U → C) (i : I) (a : S) :
    (f.restrict φ red U fixed).value 1 x i a = f.value 1 (fixed + place U x) i a := by
  simp only [value,restrict,AddMonoidHom.comp_apply,map_add,smul_add,add_assoc,pow_one]

omit [NeZero p] [Fintype N] [DecidableEq N] [DecidableEq E] in
theorem free_representatives [IsDomain C] (nz : (p:C) ≠ 0)
    (φ : C →+* ZMod p) (ker : ∀ z : C, φ z = 0 → (p : C) ∣ z)
    (U : Finset (Position N E)) (lift : (U → ZMod p) → U → C)
    (hl : ∀ v, freeReduce U φ (lift v) = v) (n : ℕ) (w : U → C) :
    ∃! x : Fin n → (U → ZMod p), ∃ u, w = assemble p lift x + p^n • u := by
  refine digit_representatives (freeReduce U φ) (free_kernel U φ ker) ?_ ?_ lift hl n w
  · intro v
    ext i
    change p • v i = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  · intro a b h
    ext i
    have e : p • a i = p • b i := congrFun h i
    rw [nsmul_eq_mul,nsmul_eq_mul] at e
    exact mul_left_cancel₀ nz e
end Family
end Ducci.LiftRealization

namespace Ducci.LiftRealization.Signed
open Polynomial
variable {p b t : ℕ} [Fact p.Prime] {I L S N C : Type*} {K R : I → Type*}
    [Field L] [CommRing C] [Fintype N] [DecidableEq N]
    [∀ i, Field (K i)] [∀ i, CharP (K i) p] [∀ i, CommRing (R i)]
    {g : Grid p b t K L} (z : Signed g S C R)

theorem rectangle_value (A : Matrix N N (Polynomial (Polynomial C)))
    (B : Rectangle b t N C) (i : I) (a : S) :
    (z.matrixAt (A + p • expandBox B) i a).det = (z.rectangle A).value 1 B i a := by
  have h := z.box_evaluation A B 1 i a
  simp only [pow_one] at h
  rw [h,Family.value,pow_one]
  rfl

theorem strip_value (P : Matrix N N (Polynomial C))
    (B : Strip b N C) (i : I) (a : S) :
    (z.matrixAt (returnSymbol (P + p • expandLine B)) i a).det = (z.strip P).value 1 B i a := by
  have h := z.strip_evaluation P B 1 i a
  simp only [pow_one] at h
  rw [h,Family.value,pow_one]
  rfl

end Ducci.LiftRealization.Signed

namespace Ducci.LiftRealization.Family
open Ducci.Grid

theorem reduction_kernel {p : ℕ} (hp : p.Prime) (z : Integral p) (h : integralRed p z = 0) :
    (p : Integral p) ∣ z := by
  apply ((Tower.prime hp).red_kernel hp z).mp
  change projection p 1 z = 0
  have aux (q : ℕ) (e : q = p) (d : p ∣ q) (x : ZMod q)
      (hx : ZMod.castHom d (ZMod p) x = 0) : x = 0 := by
    subst q
    simpa using hx
  exact aux (p^1) (pow_one p) (by simp) _ h

variable {p : ℕ} [Fact p.Prime] {S N E I : Type*} {K R : I → Type*}
    [Fintype N] [DecidableEq N] [DecidableEq E] [∀ i, Field (K i)]
    [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    {f : Family p S N (Matrix N N (E → ZMod p)) (Matrix N N (E → Integral p)) K R}

omit [∀ i, IsDomain (R i)] in
theorem Sampling.free_digits (P : Sampling f) (red : f.reduce = coeffReduce (integralRed p))
    (U : Finset (Position N E)) (fixed : Matrix N N (E → Integral p))
    (n : ℕ) (w : U → Integral p) :
    let Q := P.restricted (integralRed p) red U fixed
    ∃! x : Fin n → (U → ZMod p), ∃ u, w = assemble p Q.lift x + p^n • u := by
  intro Q
  have hp : p.Prime := Fact.out
  let _ : IsDomain (Integral p) := (Tower.prime hp).domain hp
  exact free_representatives (C := Integral p) ((Tower.prime hp).p_ne hp) _ (reduction_kernel hp) U Q.lift
    Q.section_lift n w

theorem Sampling.square (P : Sampling f) (red : f.reduce = coeffReduce (integralRed p))
    (U : Finset (Position N E)) (fixed : Matrix N N (E → Integral p))
    (D : ℕ) (size : Nat.card (∀ i, K i) = p^D)
    (full : Function.Surjective (columns f.F U)) (sq : D = U.card)
    (sep : ∀ i (z : R i), (∀ n : ℕ, (p : R i)^n ∣ z) → z = 0) (a : I → S) :
    ∃ T : (U → Integral p) ≃ (∀ i, R i),
      (∀ w i, f.value 1 (fixed + place U w) i (a i) = p * T w i) ∧
      ∀ n : ℕ, ∀ w v, (∀ i, (p : R i)^n ∣ T w i - T v i) ↔
        ∃ u, w = v + p^n • u := by
  have hp : p.Prime := Fact.out
  let Q := P.restricted (integralRed p) red U fixed
  have reg (z : U → Integral p) (h : ∀ n : ℕ, ∃ u, z = p^n • u) : z = 0 := by
    funext j
    apply (Tower.prime hp).separated hp
    intro n
    obtain ⟨u,e⟩ := h n
    refine ⟨u j,?_⟩
    have en : z j = p^n • u j := congrFun e j
    rwa [nsmul_eq_mul,Nat.cast_pow] at en
  have bij := (coordinate_budget f.F size U full).2 sq
  obtain ⟨T,hT,iso⟩ := (f.restrict (integralRed p) red U fixed).divided_bijection
    P.nz bij (free_kernel U _ (reduction_kernel hp))
    (complete_pi (complete_integral hp)) reg sep a (fun i => ⟨_,Q.start i (a i)⟩)
  exact ⟨T,fun w i => (f.restricted_value _ red U fixed w i (a i)).symm.trans (hT w i),iso⟩

end Ducci.LiftRealization.Family
