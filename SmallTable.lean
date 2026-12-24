module
public import Ducci
@[expose] public section
namespace Ducci

/-- Table 1. The final coordinate in each row counts all its labelled starts. -/
def tableRow (f : ℕ → ℕ) : List ℕ :=
  [f 1, f 3, f 6, f 12, f 1 + f 3 + f 6 + f 12]

/-- Include every marginal as in the preprint. -/
def smallTable (N : ℕ → ℕ → ℕ) : List (List ℕ) :=
  [tableRow (N 0), tableRow (N 1), tableRow (N 2), tableRow (N 3),
   tableRow (fun d => N 0 d + N 1 d + N 2 d + N 3 d)]

theorem table_one :
    smallTable (jointCount 4 6) =
      [[1,15,48,192,256], [3,45,144,576,768], [4,60,192,768,1024],
       [8,120,384,1536,2048], [16,240,768,3072,4096]] := by
  have c := C_layers 2 1
  have c6 : C 2 1 6 = 48 := (c.2.2.1 0).trans (by decide)
  have c12 : C 2 1 12 = 192 := (c.2.2.1 1).trans (by decide)
  have c3 : C 2 1 3 = 15 := c.2.1.trans (by decide)
  have e : jointCount 4 6 = count 2 1 := rfl
  rw [e]
  simp only [smallTable,tableRow,count_diff,tailCount_eq,c.1,c3,c6,c12]
  decide

theorem table_one_support (h d : ℕ) :
    0 < jointCount 4 6 h d ↔ h ≤ 3 ∧ (d = 1 ∨ d = 3 ∨ d = 6 ∨ d = 12) := by
  change 0 < count 2 1 h d ↔ _
  rw [joint_support (by decide : 0 < 2)]
  change (h ≤ 3 ∧ (d = 1 ∨ ∃ r ≤ 2, d = 3*2^r)) ↔ _
  constructor
  · rintro ⟨hh, one | ⟨r,hr,rfl⟩⟩
    · exact ⟨hh, Or.inl one⟩
    · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl|rfl|rfl <;> exact ⟨hh, by decide⟩
  · rintro ⟨hh, rfl|rfl|rfl|rfl⟩
    · exact ⟨hh, Or.inl rfl⟩
    · exact ⟨hh, Or.inr ⟨0,by decide,rfl⟩⟩
    · exact ⟨hh, Or.inr ⟨1,by decide,rfl⟩⟩
    · exact ⟨hh, Or.inr ⟨2,by decide,rfl⟩⟩

theorem table_one_factors :
    [kernelCount 4 6 0, kernelCount 4 6 1, kernelCount 4 6 2, kernelCount 4 6 3] =
      [1,4,8,16] ∧
    [fixedCount 4 6 3, fixedCount 4 6 6, fixedCount 4 6 12] = [16,64,256] ∧
    fixedCount 8 3 6 = 64 ∧ fixedCount 8 6 3 = 16 := by
  have k : kernelCount 4 6 = K 2 1 := rfl
  rw [k]
  simp only [tailCount_eq]
  refine ⟨by decide,?_, (triple_return_six 3).trans (by decide),
    (F_three 3 1).trans (by decide)⟩
  have a : fixedCount 4 6 3 = 16 := (F_layer 2 1 0).trans (by decide)
  have b : fixedCount 4 6 6 = 64 := (F_layer 2 1 1).trans (by decide)
  have c : fixedCount 4 6 12 = 256 := (F_layer 2 1 2).trans (by decide)
  rw [a,b,c]

end Ducci
