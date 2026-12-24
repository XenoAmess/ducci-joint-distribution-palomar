module
public import Splitting
public import Uniform
@[expose] public section

namespace Ducci.Grid

variable {p : ℕ} {K : Type*} [Field K] (F : Type*) [Field F] [Fintype F] [Algebra F K]

/-- The Frobenius test used in the split-grid computation is exactly the
linear independence condition over the field with p elements. -/
theorem prime_pair (hp : p.Prime) (card : Fintype.card F = p) (x y : K) :
    (y ≠ 0 ∧ ∀ c : K, c = c^p → x + c*y ≠ 0) ↔
      LinearIndependent F ![x, y] := by
  rw [linearIndependent_fin2]
  change _ ↔ y ≠ 0 ∧ ∀ a : F, a • y ≠ x
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h a eq
    have ha : (-a)^p = -a := by
      by_cases h0 : -a = 0
      · simp [h0, hp.ne_zero]
      calc
        (-a)^p = (-a)^(p-1)*(-a) := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
        _ = -a := by rw [Uniform.fermat card h0, one_mul]
    apply h (algebraMap F K (-a))
    · rw [← map_pow, ha]
    rw [map_neg, neg_mul, ← Algebra.smul_def, eq, add_neg_cancel]
  · intro h c hc eq
    obtain ⟨a,rfl⟩ := Uniform.prime_range (algebraMap F K) hp card c hc.symm
    apply h (-a)
    rw [Algebra.smul_def, map_neg, neg_mul]
    exact (eq_neg_of_add_eq_zero_left eq).symm

theorem independentAt_iff (hp : p.Prime) (card : Fintype.card F = p)
    (P : Symbol2 K) (ζ η : K) :
    independentAt p P ζ η ↔
      (value P ζ η = 0 → LinearIndependent F
        ![ζ * (P.eval (Polynomial.C η)).derivative.eval ζ, η * value P.derivative ζ η]) := by
  unfold independentAt
  exact imp_congr_right fun _ => prime_pair F hp card _ _


/-- Scalar specialization of the slope hypothesis at a return zero. -/
theorem scalar_slope (hp : p.Prime) (card : Fintype.card F = p)
    (P : Polynomial K) (ζ : K) (unit : P.eval ζ ≠ 0) :
    independentAt p (Polynomial.X - Polynomial.C P) ζ (P.eval ζ) ↔
      ζ * P.derivative.eval ζ / P.eval ζ ∉ Set.range (algebraMap F K) := by
  rw [independentAt_iff F hp card]
  simp only [value, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_self, sub_zero, zero_sub, Polynomial.eval_neg, Polynomial.eval_one,
    mul_one, mul_neg, true_implies, linearIndependent_fin2]
  change (P.eval ζ ≠ 0 ∧ ∀ a : F, a • P.eval ζ ≠ -(ζ * P.derivative.eval ζ)) ↔ _
  rw [and_iff_right unit]
  constructor
  · rintro h ⟨a, e⟩
    apply h (-a)
    rw [Algebra.smul_def, map_neg, neg_mul, (eq_div_iff unit).mp e]
  · intro h a e
    apply h
    refine ⟨-a, (eq_div_iff unit).mpr ?_⟩
    rw [map_neg, neg_mul, ← Algebra.smul_def, e, neg_neg]

end Ducci.Grid
