module
public import GridTower
public import ReturnGrid
@[expose] public section

namespace Ducci.Grid

/-- None keeps the complete list. A finite N caps the terminal depth at N. -/
def observe (shift : ℕ) (N : Option ℕ) (e : Option ℕ) : Option ℕ :=
  match N with
  | none => e
  | some k => some (min (shift + k) (e.getD (shift + k)))

theorem observe_shift (s : ℕ) (N e : Option ℕ) :
    observe s N (e.map (· + s)) = (observe 0 N e).map (· + s) := by
  cases N <;> cases e <;> simp [observe] <;> omega

variable {b t : ℕ}

def agrees (s r : ℕ) (N : Option ℕ) (xs ys : List (Option ℕ)) : Prop :=
  (xs.map (observe (s+r) N)).Perm (ys.map (observe (s+r) N))

/-- Cancellation uses the same unit and middle rows for both lifts. -/
theorem agrees_iff (p s r m : ℕ) (N : Option ℕ) (Z : Finset (Charts b t))
    (d e : Charts b t → Option ℕ) :
    agrees s r N (entries p s r m Z d) (entries p s r m Z e) ↔
      (Z.toList.map (fun u => observe 0 N (d u))).Perm
        (Z.toList.map (fun u => observe 0 N (e u))) := by
  unfold agrees entries
  simp only [List.map_append]
  rw [List.perm_append_left_iff]
  simp only [List.map_map, Function.comp_def, observe_shift]
  constructor
  · intro h
    have h' := h.map (Option.map (· - (s+r)))
    have ident (a : Option ℕ) : Option.map (fun i : ℕ => i) a = a := by cases a <;> rfl
    simpa only [List.map_map, Function.comp_def, Option.map_map, Nat.add_sub_cancel, ident] using h'
  · intro h
    simpa only [List.map_map, Function.comp_def] using h.map (Option.map (· + (s+r)))

def orderType (p i : ℕ) := if p = 2 then min i 1 else 0

theorem orderType_le (p i : ℕ) : orderType p i ≤ 1 := by
  unfold orderType
  split <;> omega

theorem signed_type {R : Type*} [CommRing R] (p s r : ℕ) (P : Symbol2 R) (ζ η : R) :
    signedValueZero p (orderType p s) (orderType p r) P ζ η ↔ signedValueZero p s r P ζ η := by
  by_cases h : p = 2
  · have h1 : 0 < min s 1 ↔ 0 < s := by omega
    have h2 : 0 < min r 1 ↔ 0 < r := by omega
    simp only [signedValueZero, orderType, ite_eq_left h, h1, h2]
  · simp [signedValueZero, h]


/-- The signed depth data used by the integral theorem on its zero grid.
The same roots are used for every pair of orders. -/
def signedData {R : ℕ → Type*} [∀ a, CommRing (R a)] (p : ℕ)
    (Z : Finset (Charts b t)) (G : ∀ a, Symbol2 (R a))
    (ζ : ∀ a, Fin b → R a) (η : ∀ a, Fin t → R a)
    (d : ℕ → ℕ → Charts b t → Option ℕ) : Prop :=
  ∀ s r, ∀ u ∈ Z, ∀ a : ℕ,
    signedValueZero p s r (G (a+1)) (ζ (a+1) u.1) (η (a+1) u.2) ↔
      a+1 ≤ (d s r u).getD (a+1)

theorem depth_type {R : ℕ → Type*} [∀ a, CommRing (R a)] {p : ℕ}
    {Z : Finset (Charts b t)} {G : ∀ a, Symbol2 (R a)}
    {ζ : ∀ a, Fin b → R a} {η : ∀ a, Fin t → R a}
    {d : ℕ → ℕ → Charts b t → Option ℕ} (data : signedData p Z G ζ η d)
    (s r : ℕ) {u : Charts b t} (hu : u ∈ Z) :
    d (orderType p s) (orderType p r) u = d s r u := by
  apply depth_ext
  rintro (_|a)
  · simp
  · rw [← data _ _ u hu a, ← data s r u hu a, signed_type]

def represents (p m : ℕ) (Z : Finset (Charts b t))
    (d : ℕ → ℕ → Charts b t → Option ℕ)
    (L : ℕ → ℕ → List (Option ℕ)) (removed : ℕ → ℕ → ℕ) : Prop :=
  ∀ s r, (entries p s r m Z (d s r)).Perm
    (List.replicate (removed s r) (some 0) ++ L s r)

/-- Either retain the grid lists or delete the common number of unit
exponents in the return matrices. This applies also at a finite cap. -/
theorem four_orders {R : ℕ → Type*} [∀ a, CommRing (R a)] {p m : ℕ}
    {Z : Finset (Charts b t)} {G G' : ∀ a, Symbol2 (R a)}
    {ζ : ∀ a, Fin b → R a} {η : ∀ a, Fin t → R a}
    {ζ' : ∀ a, Fin b → R a} {η' : ∀ a, Fin t → R a}
    {d e : ℕ → ℕ → Charts b t → Option ℕ}
    {L M : ℕ → ℕ → List (Option ℕ)} {removed : ℕ → ℕ → ℕ}
    (x : signedData p Z G ζ η d) (y : signedData p Z G' ζ' η' e)
    (l : represents p m Z d L removed) (k : represents p m Z e M removed)
    (N : Option ℕ) (s r : ℕ) :
    agrees s r N (L s r) (M s r) ↔
    agrees (orderType p s) (orderType p r) N
      (L (orderType p s) (orderType p r)) (M (orderType p s) (orderType p r)) := by
  have eq (i j : ℕ) : agrees i j N (L i j) (M i j) ↔
      (Z.toList.map (fun u => observe 0 N (d i j u))).Perm
        (Z.toList.map (fun u => observe 0 N (e i j u))) := by
    rw [← agrees_iff p i j m]
    have a := (l i j).map (observe (i+j) N)
    have c := (k i j).map (observe (i+j) N)
    rw [List.map_append] at a c
    exact ⟨fun h => a.trans ((h.append_left _).trans c.symm),
      fun h => (List.perm_append_left_iff _).mp (a.symm.trans (h.trans c))⟩
  rw [eq, eq]
  have dx := List.map_congr_left (l := Z.toList) (fun u hu =>
    congrArg (observe 0 N) (depth_type x s r (Finset.mem_toList.mp hu)))
  have dy := List.map_congr_left (l := Z.toList) (fun u hu =>
    congrArg (observe 0 N) (depth_type y s r (Finset.mem_toList.mp hu)))
  rw [dx,dy]


variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

def isListing {p : ℕ} (b t : ℕ) (A : Matrix I I (Symbol2 (Integral p)))
    (L : ℕ → ℕ → List (Option ℕ)) (removed : ℕ → ℕ → ℕ) : Prop :=
  ∀ s r, KernelProfile p 1 (Fintype.card I * (b*p^s) * (t*p^r))
    (fun a => globalCount (b*p^s) (t*p^r) (levels A a))
    (List.replicate (removed s r) (some 0) ++ L s r)

/-- The two matrices need only agree in their reduced determinants. -/
theorem integral_recovery {p : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ S : Tower p, ∀ (A B : Matrix I I (Symbol2 (Integral p))),
      let G := detAt S.co hp (levels A)
      let G' := detAt S.co hp (levels B)
      G 1 = G' 1 → S.logarithmicTest hp b t (G 1) →
      ∀ (L M : ℕ → ℕ → List (Option ℕ)) (removed : ℕ → ℕ → ℕ),
        isListing b t A L removed → isListing b t B M removed →
        ∀ (N : Option ℕ) (s r : ℕ),
          agrees s r N (L s r) (M s r) ↔
          agrees (orderType p s) (orderType p r) N
            (L (orderType p s) (orderType p r)) (M (orderType p s) (orderType p r)) := by
  obtain ⟨S,z,w,_,_,grid⟩ := integral_grid hp hb ht
  refine ⟨S,?_⟩
  intro A B G G' eq reg L M removed l k N s r
  obtain ⟨Z,W,_,_,_,_,h⟩ := grid A reg
  obtain ⟨Z',W',_,_,_,_,h'⟩ := grid B (show S.logarithmicTest hp b t (G' 1) from eq ▸ reg)
  unfold G G' at eq
  simp only [← eq] at h'
  choose d dd dx using h
  choose e ee ex using h'
  exact four_orders (G := G) (G' := G') (ζ := fun a => (Z a).val) (η := fun a => (W a).val)
    (ζ' := fun a => (Z' a).val) (η' := fun a => (W' a).val) (d := d) (e := e)
    (Z := zeroGrid (G 1) z w) (m := Fintype.card I) (removed := removed)
    dd ee (fun i j => KernelProfile.unique hp.two_le one_pos (dx i j) (l i j))
    (fun i j => KernelProfile.unique hp.two_le one_pos (ex i j) (k i j)) N s r

theorem odd_type {p : ℕ} (h : p ≠ 2) (s : ℕ) : orderType p s = 0 := by
  simp [orderType, h]

omit [Nonempty I] in
theorem isListing_return {p : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (P : Matrix I I (Polynomial (Integral p)))
    (L : ℕ → ℕ → List (Option ℕ))
    (counts : ∀ s r, KernelProfile p 1 (Fintype.card I * (b*p^s))
      (fun a => returnCount (b*p^s) (t*p^r) (spatialLevels P a)) (L s r)) :
    isListing b t (timeSymbol P) L (fun s r => Fintype.card I*(b*p^s)*(t*p^r-1)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro s r
  have ht : 0 < t*p^r := NeZero.pos _
  constructor
  · rw [List.length_append, List.length_replicate, (counts s r).1,
      ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
  · intro a
    have level : levels (timeSymbol P) a = timeSymbol (spatialLevels P a) :=
      map_timeSymbol (projection p a) P
    have h := (counts s r).2 a
    dsimp only at h ⊢
    rw [level, return_count, h]
    simp [truncMass]

end Ducci.Grid
