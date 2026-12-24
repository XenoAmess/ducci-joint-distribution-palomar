module
public import LiftTable
public import UnequalSizes
@[expose] public section
namespace Ducci.LiftParameters
open Grid Grid.Orbit Function LiftRealization Polynomial LiftTable
noncomputable section
attribute [local instance] Representatives.instField Representatives.instFinite Representatives.instChar

variable {p b t w : ℕ} {I S L R N : Type} [Field L] [CommRing R] [Fintype N] [DecidableEq N]

/-- Residue representatives, with no unramified lifting choices supplied. -/
structure Seed (p b t w : ℕ) (I L : Type) [Field L] (G : Symbol2 L) where
  x : I → L
  y : I → L
  hx : ∀ i, x i ^ b = 1
  hy : ∀ i, y i ^ t = 1
  fx : ∀ i, x i ^ (p^w) = x i
  fy : ∀ i, y i ^ (p^w) = y i
  disjoint : ∀ i j (k : Fin w), x i = x j ^ (p^k.val) → y i = y j ^ (p^k.val) →
    i = j ∧ k.val = 0
  zero : ∀ i, value G (x i) (y i) = 0
  reg : ∀ x y, x ^ b = 1 → y ^ t = 1 → independentAt p G x y
  cover : ∀ X Y, X^b = 1 → Y^t = 1 → value G X Y = 0 →
    ∃ i, ∃ k : Fin w, x i^(p^k.val) = X ∧ y i^(p^k.val) = Y

variable [NeZero b] [NeZero t] [Fact p.Prime]
abbrev Base (p : ℕ) (N : Type) := Matrix N N (Polynomial (Integral p))

omit [Fact p.Prime] in
theorem time_eq (P : Base p N) : Signed.returnSymbol P = timeSymbol P := by
  ext i j : 2
  by_cases h : i = j <;> simp [Signed.returnSymbol,timeSymbol,h]

omit [Fact p.Prime] in
theorem materialize (hp : p.Prime) (hb : Nat.Coprime b p) (ht : Nat.Coprime t p)
    (hw : 0 < w) (T : Tower p) (Z : Roots (T.R 1) b) (W : Roots (T.R 1) t)
    (P : Base p N) :
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let G := mapSymbol (T.red.comp (T.incl hp)) (Signed.returnSymbol P).det
    ∀ s : Seed p b t w I (T.R 1) G,
    ∃ g : Representatives p b t I T.Limit (T.R 1),
      g.red = T.red ∧ g.incl = T.incl hp ∧ g.d = (fun _ => w) ∧
      (∀ i, g.red (g.x i) = s.x i) ∧ (∀ i, g.red (g.y i) = s.y i) ∧
      Covers g G ∧ g.good (Signed.returnSymbol P) := by
  intro _ _ G s
  choose x xred hx using fun i => root_in_limit T hp hb Z _ (s.hx i)
  choose y yred hy using fun i => root_in_limit T hp ht W _ (s.hy i)
  let g : Representatives p b t I T.Limit (T.R 1) :=
    ⟨hb,ht,T.red,T.red_kernel hp,T.p_ne hp,T.separated hp,T.incl hp,T.red_incl hp,
     T.approx_incl hp,x,y,hx,hy,fun _ => w,fun _ => hw,
     fun i => by rw [xred,s.fx],fun i => by rw [yred,s.fy],
     fun i j k eq ey => by
       rw [xred,xred] at eq; rw [yred,yred] at ey; exact s.disjoint i j k eq ey⟩
  have xr (i : I) : g.red (g.x i) = s.x i := xred i
  have yr (i : I) : g.red (g.y i) = s.y i := yred i
  refine ⟨g,rfl,rfl,rfl,xr,yr,⟨?_,?_⟩,?_⟩
  · intro i; rw [xr,yr];exact s.zero i
  · intro X Y u v h
    obtain ⟨i,k,e,f⟩ := s.cover X Y u v h
    exact ⟨i,k,by rw [xr]; exact e,by rw [yr];exact f⟩
  · intro i;dsimp only; rw [xr,yr];exact ⟨s.zero i,s.reg _ _ (s.hx i) (s.hy i)⟩

section Counting
variable [CharP L p] [Finite L] [IsDomain R] [Fintype I] [Fintype S] [Nonempty S]
    (g : Representatives p b t I R L) (P : Base p N)
    (u v : S → Bool) (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)

/-- The support and frequencies are for the actual signed determinants
of the integral return family, for arbitrary records and precisions. -/
def Law (w free : ℕ) : Prop :=
  let f := (g.signed u v hu hv).strip P
  Surjective f.F ∧ Nat.card f.F.ker = free ∧
  (∀ i, Fintype.card (g.K i) = p^w) ∧
  ∃ A : f.Sampling, ∀ m : ℕ, ∀ r : I → LiftChoice S m,
    Nat.card {v // A.outcome v r} =
      free^(m+1) * ∏ i, liftMultiplicity (p^w) (Fintype.card S) (r i)

theorem actual_law (deg : g.d = fun _ => w)
    (good : g.good (Signed.returnSymbol P)) (inj : Injective fun s => (u s,v s))
    (free : ℕ) (size : p^(b*Fintype.card N*Fintype.card N) = free * (p^w)^Fintype.card I) :
    Law g P u v hu hv w free := by
  let z := g.signed u v hu hv
  let A := z.stripSampling P (g.first u v hu hv good inj) g.prime_nz
  have sur : Surjective (z.strip P).F := by
    apply z.strip_surjective
    · intro i
      have h := (g.zero_simple u v hu hv good i).1
      have e := g.return_identity u v hu hv P i
      dsimp only at e
      rw [e] at h
      rw [LiftRealization.Grid.returnAt,← characteristic_eval,← RingHom.map_det]
      exact h
    · intro i
      have e := g.return_identity u v hu hv P i
      dsimp only at e
      rw [← e]
      exact (g.zero_simple u v hu hv good i).2
  have card (i : I) : Fintype.card (g.K i) = p^w := by rw [g.size,deg]
  have ker : Nat.card (z.strip P).F.ker = free := by
    have total := ((z.strip P).determinant_law A.nz A.hz A.lift A.section_lift
      sur A.d A.start A.inj (fun _ => (none : LiftChoice S 0))).2
    rw [Nat.card_fun] at total
    simp only [card,zero_add,pow_one,Finset.prod_const,Finset.card_univ] at total
    have vol : Nat.card (Strip b N (ZMod p)) = p^(b*Fintype.card N*Fintype.card N) := by
      simp [Strip,Matrix,← pow_mul]
    rw [vol,size,show Nat.card (Fin (0+1)) = 1 by simp,pow_one] at total
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (pow_pos (Fact.out : p.Prime).pos _) _) total.symm
  refine ⟨sur,ker,card,A,fun m r => ?_⟩
  have freq := ((z.strip P).determinant_law A.nz A.hz A.lift A.section_lift
    sur A.d A.start A.inj r).1
  simp only [ker,card] at freq
  exact freq

end Counting

section Powers
open UnequalSizes

omit [NeZero b] in
theorem power_eq {a : L} (nz : a ≠ 0) (ord : orderOf a = b) (m n : ℕ) :
    a^m = a^n ↔ m%b = n%b := by
  let u := Units.mk0 a nz
  have hu : orderOf u = b := (orderOf_units (y := u)).symm.trans ord
  rw [← hu,← pow_inj_mod]
  exact ⟨fun h => Units.ext (by simpa [u] using h),fun h => by
    simpa [u] using congrArg (fun z : Lˣ => (z : L)) h⟩

theorem power_cover {a : L} (nz : a ≠ 0) (ord : orderOf a = b) (x : L) (hx : x^b = 1) :
    ∃ j : Fin b, a^j.val = x := by
  classical
  let v := fun i : Fin b => a^i.val
  have inj : Injective v := by
    intro i j e
    have u := (power_eq nz ord i.val j.val).mp e
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at u
    exact Fin.ext u
  by_contra no
  let F := (X^b - Polynomial.C (1:L) : L[X])
  have h : x ∉ Finset.univ.image v := by simpa [v] using no
  apply X_pow_sub_C_ne_zero (NeZero.pos b) (1:L)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' F (insert x (Finset.univ.image v))
  · intro y hy
    simp only [F,eval_sub,eval_X_pow,eval_C,sub_eq_zero]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    have ab : a^b = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [ord])
    dsimp only [v]
    rw [← pow_mul,Nat.mul_comm,pow_mul,ab,one_pow]
  · rw [Finset.card_insert_of_notMem h,Finset.card_image_of_injective _ inj,Finset.card_univ,
      Fintype.card_fin]
    dsimp only [F]
    rw [natDegree_X_pow_sub_C]
    exact Nat.lt_succ_self _

/-- Exponents for a complete set of Frobenius representatives other than one. -/
structure Powers (b w : ℕ) (I : Type) where
  e : I → ℕ
  gap : ∀ i, e i % b ≠ 0
  disjoint : ∀ i j (k : Fin w), e i % b = (e j * 2^k.val)%b → i = j ∧ k.val = 0
  cover : ∀ j : Fin b, j.val ≠ 0 → ∃ i, ∃ k : Fin w, (e i * 2^k.val)%b = j.val

def exponents3 : Powers 3 2 Unit := ⟨fun _ => 1, by decide, by decide, by decide⟩
def exponents7 : Powers 7 3 Bool := ⟨fun i => if i then 3 else 1, by decide, by decide, by decide⟩

variable [CharP L 2]

omit [CharP L 2] in
theorem plus_regular {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    independentAt 2 (scalarTime (1+X)) x y := by
  rw [scalarTime_slope _ _ _ _ hy]
  simp only [eval_add,eval_one,eval_X,derivative_add,derivative_one,derivative_X,
    zero_add,mul_one]
  intro h
  exact ratio hx (h ▸ hy)

theorem plus_seed (prime : b.Prime) (exp : b+1 = 2^w)
    (Z : Roots L b) (r : Powers b w I) :
    Nonempty (Seed 2 b b w I L (scalarTime (1+X))) := by
  let _ : Fact b.Prime := ⟨prime⟩
  obtain ⟨a,ha,no⟩ := nonidentity Z prime.one_lt (dvd_refl b)
  have nz := root_nz ha prime.pos
  have ord := orderOf_eq_prime ha no
  let x := fun i => a^(r.e i)
  have hx (i) : x i ^ b = 1 := by
    dsimp [x];rw [← pow_mul,Nat.mul_comm,pow_mul,ha,one_pow]
  have fx (i) : x i ^ (2^w) = x i := by rw [← exp,pow_succ,hx,one_mul]
  have fy (i) : (1+x i) ^ (2^w) = 1+x i := by rw [Choice.plus_iter,fx]
  have hy (i) : (1+x i)^b = 1 := by
    have h : x i ≠ 1 := by
      intro e
      exact r.gap i (by simpa using (power_eq nz ord (r.e i) 0).mp (by rw [pow_zero];exact e))
    have y : 1+x i ≠ 0 := fun e => h (by rw [eq_neg_of_add_eq_zero_right e,LiftTable.negative])
    apply mul_right_cancel₀ y
    rw [← pow_succ,exp,fy,one_mul]
  refine ⟨⟨x,fun i => 1+x i,hx,hy,fx,fy,?_,?_,?_,?_⟩⟩
  · intro i j k e _
    dsimp only [x] at e
    rw [← pow_mul] at e
    exact r.disjoint i j k ((power_eq nz ord _ _).mp e)
  · intro i;simp [scalarTime_zero]
  · intro X Y h e
    exact plus_regular (root_nz h prime.pos) (root_nz e prime.pos)
  · intro z y hz hy zero
    rw [scalarTime_zero,eval_add,eval_one,eval_X] at zero
    obtain ⟨j,rfl⟩ := power_cover nz ord z hz
    have ne : j.val ≠ 0 := by
      intro e
      rw [zero,e,pow_zero,double_zero,zero_pow prime.ne_zero] at hy
      exact zero_ne_one hy
    obtain ⟨i,k,h⟩ := r.cover j ne
    have eq : (x i)^(2^k.val) = a^j.val := by
      dsimp only [x]
      rw [← pow_mul,power_eq nz ord,Nat.mod_eq_of_lt j.isLt,h]
    exact ⟨i,k,eq,by rw [Choice.plus_iter,eq,zero]⟩
end Powers

section Third
variable [CharP L 3]

def thirdPoly (K : Type) [CommRing K] : K[X] := (X^2-1)*(1+X)

theorem three_eq : (3:L) = 0 := by simpa using CharP.cast_eq_zero L 3

omit [CharP L 3] in
theorem primitive4 (Z : Roots L 4) : ∃ a : L, a^2 = -1 := by
  classical
  by_contra no
  have inj : Injective Z.val := by
    intro i j eq
    by_contra ne
    exact (Z.separated i j ne).ne_zero (sub_eq_zero.mpr eq)
  apply X_pow_sub_C_ne_zero (by decide : 0 < 2) (1:L)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (Finset.univ.image Z.val)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [eval_sub,eval_X_pow,eval_C,sub_eq_zero]
    have h : (Z.val i^2)^2 = 1 := by rw [← pow_mul];exact Z.pow_eq_one i
    exact (sq_eq_one_iff.mp h).resolve_right (fun e => no ⟨_,e⟩)
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,natDegree_X_pow_sub_C]
    decide

theorem quartic {a : L} (ha : a^2 = -1) :
    a^4 = 1 ∧ a^3 = -a ∧ a^3 ≠ a ∧ (1+a)^8 = 1 ∧ (1+a)^9 = 1+a := by
  have four : a^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,ha];ring
  have ne := UnequalSizes.root_nz four (by decide)
  have cube : a^3 = -a := by rw [show 3 = 2+1 by decide,pow_succ,ha,neg_one_mul]
  have eq : (1+a)^2 = -a := by
    linear_combination ha + a * (three_eq (L := L))
  have y : (1+a)^8 = 1 := by rw [show 8 = 2*4 by decide,pow_mul,eq];linear_combination four
  refine ⟨four,cube,?_,y,by rw [show 9 = 8+1 by decide,pow_succ,y,one_mul]⟩
  intro bad
  rw [cube] at bad
  apply ne
  linear_combination a * (three_eq (L := L)) + bad

theorem third_eval {a : L} (ha : a^2 = -1) :
    (thirdPoly L).eval a = 1+a ∧
    a * (thirdPoly L).derivative.eval a / (thirdPoly L).eval a = -a := by
  have u : a^2-1 = 1 := by linear_combination ha - (three_eq (L := L))
  have e : (thirdPoly L).eval a = 1+a := by simp [thirdPoly,u]
  refine ⟨e,?_⟩
  have ne := UnequalSizes.root_nz (quartic ha).2.2.2.1 (by decide)
  rw [e,div_eq_iff ne]
  simp [thirdPoly,derivative_mul,derivative_pow]
  linear_combination a^3 * (three_eq (L := L)) + a^2 * (three_eq (L := L))

theorem third_zero {x y : L} (hx : x^4 = 1) (hy : y^8 = 1) :
    value (scalarTime (thirdPoly L)) x y = 0 ↔ x^2 = -1 ∧ y = 1+x := by
  rw [scalarTime_zero]
  constructor
  · intro h
    have sq : x^2 = -1 := by
      have t : (x^2)^2 = 1 := by rw [← pow_mul];exact hx
      refine (sq_eq_one_iff.mp t).resolve_left fun e => ?_
      exact (UnequalSizes.root_nz hy (by decide)) (by rw [h];simp [thirdPoly,e])
    exact ⟨sq,h.trans (third_eval sq).1⟩
  · rintro ⟨sq,h⟩; rw [h,(third_eval sq).1]

theorem third_seed (Z : Roots L 4) :
    Nonempty (Seed 3 4 8 2 Unit L (scalarTime (thirdPoly L))) := by
  obtain ⟨a,ha⟩ := primitive4 Z
  obtain ⟨hx,cube,ne,hy,fy⟩ := quartic ha
  refine ⟨⟨fun _ => a,fun _ => 1+a,fun _ => hx,fun _ => hy,?_,fun _ => fy,?_,?_,?_,?_⟩⟩
  · intro i;rw [show 3^2 = 4*2+1 by decide,pow_succ,pow_mul,hx];simp
  · intro i j k e _
    refine ⟨Subsingleton.elim _ _,?_⟩
    by_contra h
    have eq : k.val = 1 := by omega
    rw [eq,pow_one] at e
    exact ne e.symm
  · intro i;exact (third_zero hx hy).mpr ⟨ha,rfl⟩
  · intro x y ux uy
    rw [scalarTime_slope _ _ _ _ (UnequalSizes.root_nz uy (by decide))]
    intro e
    have sq := ((third_zero ux uy).mp ((scalarTime_zero _ _ _).mpr e)).1
    rw [(third_eval sq).2,show (-x)^3 = -(x^3) by ring]
    exact fun h => (quartic sq).2.2.1 (neg_inj.mp h.symm)
  · intro x y ux uy h
    obtain ⟨sq,rfl⟩ := (third_zero ux uy).mp h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans ha.symm) with rfl|rfl
    · exact ⟨(),0,by simp,by simp⟩
    · refine ⟨(),1,cube,?_⟩
      change (1+a)^3 = 1 + -a
      linear_combination cube + (a+a^2) * (three_eq (L := L))

end Third

section Last

def fourthPoly (K : Type) [CommRing K] : Matrix (Fin 2) (Fin 2) K[X] :=
  !![1+X,1;0,X+X^2]

def fourthDet (K : Type) [CommRing K] : Symbol2 K :=
  scalarTime (1+X) * scalarTime (X+X^2)

theorem fourth_value (x y : L) : value (fourthDet L) x y = (block x y).det := by
  rw [determinant]
  simp [fourthDet,value,scalarTime]

omit [Fact p.Prime] in
theorem regular_product {x y : L} {F H : Symbol2 L}
    (zero : value F x y = 0) (nz : value H x y ≠ 0) (reg : independentAt p F x y) :
    independentAt p (F*H) x y := by
  obtain ⟨dy,irr⟩ := reg zero
  have Z : (F.eval (Polynomial.C y)).eval x = 0 := zero
  have DX : ((F*H).eval (Polynomial.C y)).derivative.eval x =
      ((F.eval (Polynomial.C y)).derivative.eval x) * value H x y := by
    rw [eval_mul,derivative_mul,eval_add,eval_mul,eval_mul,Z,zero_mul,add_zero];rfl
  have DY : value (F*H).derivative x y = value F.derivative x y * value H x y := by
    simp only [value,derivative_mul,eval_add,eval_mul,Z,zero_mul,add_zero]
  intro _
  rw [DX,DY,← mul_assoc y]
  refine ⟨mul_ne_zero dy nz,fun c fixed => ?_⟩
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_ne_zero (irr c fixed) nz

variable [CharP L 2]

theorem fourth_regular {x y : L} (hx : x^3 = 1) (hy : y^3 = 1) :
    independentAt 2 (fourthDet L) x y := by
  have ne := UnequalSizes.root_nz hy (by decide)
  by_cases h : value (fourthDet L) x y = 0
  · rw [fourth_value,residue_grid _ _ hx hy] at h
    obtain ⟨a,b,d,r,s,u,v⟩ := slopes hx h.1
    rcases h.2 with rfl|rfl
    · apply regular_product
      · exact (scalarTime_zero _ _ _).mpr a.symm
      · rw [ne_eq,scalarTime_zero,b];exact d
      · exact plus_regular (UnequalSizes.root_nz hx (by decide)) ne
    · rw [fourthDet,mul_comm]
      apply regular_product
      · exact (scalarTime_zero _ _ _).mpr b.symm
      · rw [ne_eq,scalarTime_zero,a];exact d.symm
      · rw [scalarTime_slope _ _ _ _ ne]
        intro _
        rw [s]
        exact (UnequalSizes.not_fixed (UnequalSizes.root_nz hx (by decide)) h.1).symm
  · exact fun e => (h e).elim

theorem fourth_seed (Z : Roots L 3) :
    ∃ s : Seed 2 3 3 2 Bool L (fourthDet L),
      (∀ i, s.x i ≠ 1) ∧ s.y false = s.x false ^ 2 ∧ s.y true = 1 := by
  obtain ⟨a,ha,no⟩ := UnequalSizes.nonidentity Z (by decide : 1<3) (dvd_refl 3)
  have ne := UnequalSizes.root_nz ha (by decide)
  have ord := orderOf_eq_prime ha no
  have d := (slopes ha no).2.2.1
  let Y (i : Bool) := if i then (1:L) else a^2
  have hy (i : Bool) : Y i ^ 3 = 1 := by
    cases i
    · change (a^2)^3 = 1;rw [← pow_mul,Nat.mul_comm,pow_mul,ha,one_pow]
    · exact one_pow _
  have fixed (x : L) (hx : x^3 = 1) : x^(2^2) = x := by
    rw [show 2^2 = 3+1 by decide,pow_succ,hx,one_mul]
  refine ⟨⟨fun _ => a,Y,fun _ => ha,hy,fun _ => fixed a ha,fun i => fixed _ (hy i),
    ?_,?_,fun _ _ => fourth_regular,?_⟩,fun _ => no,rfl,rfl⟩
  · intro i j k eq ey
    have e : k.val = 0 := by
      by_contra h
      have h1 : k.val = 1 := by omega
      rw [h1,pow_one] at eq
      exact UnequalSizes.not_fixed ne no eq.symm
    rw [e,pow_zero,pow_one] at ey
    refine ⟨?_,e⟩
    cases i <;> cases j <;> simp [Y,d,d.symm] at ey ⊢
  · intro i
    rw [fourth_value,residue_grid _ _ ha (hy i)]
    exact ⟨no,by cases i <;> simp [Y]⟩
  · intro x y hx hY h
    rw [fourth_value,residue_grid _ _ hx hY] at h
    obtain ⟨j,rfl⟩ := power_cover ne ord x hx
    have nonzero : j.val ≠ 0 := fun e => h.1 (by rw [e,pow_zero])
    obtain ⟨_,k,eq⟩ := exponents3.cover j nonzero
    have e : a^(2^k.val) = a^j.val := by
      rw [power_eq ne ord,Nat.mod_eq_of_lt j.isLt]
      simpa [exponents3] using eq
    rcases h.2 with rfl|rfl
    · exact ⟨false,k,e,by change (a^2)^(2^k.val) = _;rw [← pow_mul,Nat.mul_comm,pow_mul,e]⟩
    · exact ⟨true,k,e,one_pow _⟩

end Last

def firstP : Base 2 (Fin 1) := fun _ _ => 1+X
def thirdP : Base 3 (Fin 1) := fun _ _ => thirdPoly _
def fourthP : Base 2 (Fin 2) := fourthPoly _

theorem first_reduction (φ : Integral 2 →+* L) :
    mapSymbol φ (Signed.returnSymbol firstP).det = scalarTime (1+X) := by
  rw [time_eq,map_timeSymbol_det,scalarTime_det]
  simp [firstP]

theorem third_reduction (φ : Integral 3 →+* L) :
    mapSymbol φ (Signed.returnSymbol thirdP).det = scalarTime (thirdPoly L) := by
  rw [time_eq,map_timeSymbol_det,scalarTime_det]
  simp [thirdP,thirdPoly]

theorem fourth_reduction (φ : Integral 2 →+* L) :
    mapSymbol φ (Signed.returnSymbol fourthP).det = fourthDet L := by
  rw [time_eq,map_timeSymbol_det,Matrix.det_fin_two]
  simp [timeSymbol,fourthP,fourthPoly,fourthDet,scalarTime]

abbrev binaryX : ∀ s : Sign, 2 ≠ 2 → s.1 = false := fun _ h => (h rfl).elim
abbrev binaryY : ∀ s : Sign, 2 ≠ 2 → s.2 = false := fun _ h => (h rfl).elim
abbrev plain : Unit → Bool := fun _ => false
abbrev plain3 : ∀ s, 3 ≠ 2 → plain s = false := fun _ _ => rfl

section Realize
variable [Fintype I] [Fintype S] [Nonempty S]

/-- A row has a splitting tower, complete residue-orbit representatives,
the claimed orbit weights, and the law of the chosen return polynomial. -/
def Row (p b t w free : ℕ) [Fact p.Prime] [NeZero b] [NeZero t] (I : Type) [Fintype I]
    (P : Base p N) (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    (extra : ∀ L : Type, [Field L] → (I → L) → (I → L) → Prop) : Prop :=
  let hp := (Fact.out : p.Prime)
  ∃ T : Tower p,
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain hp
    let G := mapSymbol (T.red.comp (T.incl hp)) (Signed.returnSymbol P).det
    ∃ g : Representatives p b t I T.Limit (T.R 1),
      g.red = T.red ∧ g.incl = T.incl hp ∧ g.d = (fun _ => w) ∧
      Covers g G ∧ (∀ x y, x^b = 1 → y^t = 1 → independentAt p G x y) ∧
      g.good (Signed.returnSymbol P) ∧ Law g P u v hu hv w free ∧
      extra _ (g.red ∘ g.x) (g.red ∘ g.y)

theorem realize (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) (hw : 0 < w) (free : ℕ)
    (P : Base p N) (u v : S → Bool)
    (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    (inj : Injective fun s => (u s,v s))
    (size : p^(b*Fintype.card N*Fintype.card N) = free * (p^w)^Fintype.card I)
    (extra : ∀ L : Type, [Field L] → (I → L) → (I → L) → Prop)
    (build : ∀ (K : Type) [Field K] [CharP K p] (φ : Integral p →+* K),
      Roots K b → ∃ s : Seed p b t w I K (mapSymbol φ (Signed.returnSymbol P).det),
        extra K s.x s.y) :
    Row p b t w free I P u v hu hv extra := by
  let hp := (Fact.out : p.Prime)
  obtain ⟨T,⟨Z⟩,⟨W⟩⟩ := Tower.exists_grid hp hb ht
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain hp
  obtain ⟨s,hs⟩ := build _ (T.red.comp (T.incl hp)) Z
  obtain ⟨g,hr,hi,deg,hx,hy,cover,good⟩ := materialize hp hb ht hw T Z W P s
  refine ⟨T,g,hr,hi,deg,cover,s.reg,good,actual_law g P u v hu hv deg good inj free size,?_⟩
  rw [show g.red ∘ g.x = s.x from funext hx,show g.red ∘ g.y = s.y from funext hy]
  exact hs

theorem binary_row {b w : ℕ} [NeZero b] (prime : b.Prime) (eq : b+1 = 2^w)
    (hb : Nat.Coprime b 2) (hw : 0 < w) (r : Powers b w I)
    (size : 2^b = 2*(2^w)^Fintype.card I) :
    Row 2 b b w 2 I firstP Prod.fst Prod.snd binaryX binaryY
      (fun _ _ x y => ∀ i, y i = 1+x i) := by
  apply realize hb hb hw _ _ _ _ _ _ (fun _ _ e => e) (by simpa using size)
  intro K _ _ φ Z
  rw [first_reduction]
  obtain ⟨s⟩ := plus_seed prime eq Z r
  exact ⟨s,fun i => by simpa [scalarTime_zero] using s.zero i⟩

theorem row_one :
    Row 2 3 3 2 2 Unit firstP Prod.fst Prod.snd binaryX binaryY
      (fun _ _ x y => ∀ i, y i = 1+x i) :=
  binary_row (by decide) (by decide) (by decide) (by decide) exponents3 (by decide)

theorem row_two :
    Row 2 7 7 3 2 Bool firstP Prod.fst Prod.snd binaryX binaryY
      (fun _ _ x y => ∀ i, y i = 1+x i) :=
  binary_row (by decide) (by decide) (by decide) (by decide) exponents7 (by decide)

theorem row_three :
    Row 3 4 8 2 9 Unit thirdP plain plain plain3 plain3
      (fun _ _ x y => ∀ i, x i ^ 2 = -1 ∧ y i = 1+x i) := by
  apply realize (by decide) (by decide) (by decide) _ _ _ _ _ _
    (fun _ _ _ => Subsingleton.elim _ _) (by decide)
  intro K _ _ φ Z
  rw [third_reduction]
  obtain ⟨s⟩ := third_seed Z
  exact ⟨s,fun i => (third_zero (s.hx i) (s.hy i)).mp (s.zero i)⟩

theorem row_four :
    Row 2 3 3 2 256 Bool fourthP Prod.fst Prod.snd binaryX binaryY
      (fun _ _ x y => (∀ i, x i ≠ 1) ∧ y false = x false ^ 2 ∧ y true = 1) := by
  apply realize (by decide) (by decide) (by decide) _ _ _ _ _ _ (fun _ _ e => e) (by decide)
  intro K _ _ φ Z
  rw [fourth_reduction]
  exact fourth_seed Z

end Realize

section FinalCoordinates
variable [CharP L 2] [Finite L] [IsDomain R] (g : Representatives 2 3 3 Bool R L)

def fourthFamily := (g.signed Prod.fst Prod.snd binaryX binaryY).strip fourthP

theorem fourth_digit (B : Input) (i : Bool) :
    (fourthFamily g).F B i = variation (g.charts.x i) (g.charts.y i) B := by
  let z := g.signed Prod.fst Prod.snd binaryX binaryY
  have eq : (g.charts.atX i).mapMatrix (z.reduceP fourthP) = pointMatrix (g.charts.x i) := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [LiftRealization.Grid.atX,Signed.reduceP,fourthP,fourthPoly,pointMatrix]
  change jac (g.charts.returnAt (z.reduceP fourthP) i) _ = _
  rw [LiftRealization.Grid.returnAt,eq]
  rfl

theorem fourth_columns (deg : g.d = fun _ => 2) (ne : ∀ i, g.red (g.x i) ≠ 1)
    (a : g.red (g.y false) = g.red (g.x false)^2) (b : g.red (g.y true) = 1)
    (U : Finset Pos) :
    Surjective (columns (fourthFamily g).F U) ↔ Surjective (columns digit U) := by
  have X (i : Bool) : g.charts.x i ≠ 1 := fun e => ne i (congrArg Subtype.val e)
  have Y0 : g.charts.y false = (g.charts.x false)^2 := Subtype.ext a
  have Y1 : g.charts.y true = 1 := Subtype.ext b
  have size (i : Bool) : Nat.card (g.K i) = 4 := by rw [Nat.card_eq_fintype_card,g.size,deg];rfl
  let E (i : Bool) := Equiv.ofBijective _ (root_bijective (size i) (g.charts.hx i) (X i))
  have eq0 (v : U → Bit) :
      columns (fourthFamily g).F U v false = E false (columns digit U v).1 := by
    change (fourthFamily g).F _ false = _
    rw [fourth_digit,Y0]
    exact congrArg Prod.fst (matrix_digit (g.charts.hx false) (X false) (place U v))
  have eq1 (v : U → Bit) :
      columns (fourthFamily g).F U v true = E true (columns digit U v).2 := by
    change (fourthFamily g).F _ true = _
    rw [fourth_digit,Y1]
    exact congrArg Prod.snd (matrix_digit (g.charts.hx true) (X true) (place U v))
  constructor
  · intro sur d
    let y : ∀ i, g.K i := fun i => E i (if i then d.2 else d.1)
    obtain ⟨v,hv⟩ := sur y
    refine ⟨v,Prod.ext ((E false).injective ?_) ((E true).injective ?_)⟩
    · exact (eq0 v).symm.trans (congrFun hv false)
    · exact (eq1 v).symm.trans (congrFun hv true)
  · intro sur y
    obtain ⟨v,hv⟩ := sur ((E false).symm (y false),(E true).symm (y true))
    refine ⟨v,funext ?_⟩
    intro i
    cases i
    · rw [eq0,hv];exact (E false).apply_symm_apply _
    · rw [eq1,hv];exact (E true).apply_symm_apply _

def preserves (A : (fourthFamily g).Sampling) (m : ℕ) (fixed : Strip 3 (Fin 2) (Integral 2))
    (U : Finset Pos) :=
  ∀ E : (Sign → ℕ → ℕ) → Prop,
    (A.restricted (integralRed 2) rfl U fixed).frequency (m := m)
      (E ∘ Family.table (fun _ => 2) admitsSign) * Nat.card (Fin (m+1) → Input) =
    A.frequency (m := m) (E ∘ Family.table (fun _ => 2) admitsSign) *
      Nat.card (Fin (m+1) → U → Bit)

def FourthResult : Prop :=
  ∃ A : (fourthFamily g).Sampling,
    (∀ r : Bool → Sign, Nat.card {v : Fin 1 → Input // A.outcome v
      (fun i => (some (r i,0) : LiftChoice Sign 0))} = 256) ∧
    ∀ m : ℕ, ∀ fixed : Strip 3 (Fin 2) (Integral 2),
      (∀ U : Finset Pos, (A.restricted (integralRed 2) rfl U fixed).frequency (m := m)
        (fun r => ∀ i, Family.selected (false,false) (r i)) * 16 =
        Nat.card (Fin (m+1) → U → Bit) ↔ preserves g A m fixed U) ∧
      Nat.card {U : Finset Pos // U.card = 4 ∧ preserves g A m fixed U} = 81

theorem fourth_result (deg : g.d = fun _ => 2) (ne : ∀ i, g.red (g.x i) ≠ 1)
    (a : g.red (g.y false) = g.red (g.x false)^2) (b : g.red (g.y true) = 1)
    (law : Law g fourthP Prod.fst Prod.snd binaryX binaryY 2 256) : FourthResult g := by
  obtain ⟨sur,_,size,A,freq⟩ := law
  refine ⟨A,?_,fun m fixed => ?_⟩
  · intro r
    exact (freq 0 (fun i => some (r i,0))).trans (by simp [liftMultiplicity])
  · have both (U : Finset Pos) := Family.coordinates A (integralRed 2) rfl sur U fixed m
      (fun _ => 2) (fun _ => by decide)
      (fun i => Nat.card_eq_fintype_card.trans (size i)) admitsSign (false,false) (false,false)
      (fun s => by rcases s with ⟨l,r⟩;cases l <;> cases r <;> simp [admitsSign])
    simp only [Fintype.sum_bool,show 2^(2+2) = 16 by decide] at both
    refine ⟨fun U => (both U).2.trans (both U).1.symm,?_⟩
    have same (U : Finset Pos) : preserves g A m fixed U ↔ Surjective (columns digit U) :=
      (both U).1.trans (fourth_columns g deg ne a b U)
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun U => and_congr_right fun _ => same U)]
    exact sets_exact

end FinalCoordinates

/-- The actual matrix symbol, with its two degree-two orbits. No
hypotheses on an external family or on a proposed digit map remain. -/
theorem fourth_complete :
    ∃ T : Tower 2,
      let _ := T.field.toField
      let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (T.residue_p_zero Nat.prime_two)
      let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
      let _ := T.domain Nat.prime_two
      let G := mapSymbol (T.red.comp (T.incl Nat.prime_two)) (Signed.returnSymbol fourthP).det
      ∃ g : Representatives 2 3 3 Bool T.Limit (T.R 1),
        g.red = T.red ∧ g.incl = T.incl Nat.prime_two ∧ g.d = (fun _ => 2) ∧
        Covers g G ∧ g.good (Signed.returnSymbol fourthP) ∧ FourthResult g := by
  obtain ⟨T,g,hr,hi,deg,cover,_,good,law,ne,a,b⟩ := row_four
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (T.residue_p_zero Nat.prime_two)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain Nat.prime_two
  exact ⟨T,g,hr,hi,deg,cover,good,fourth_result g deg ne a b law⟩

section Reports
variable [Fintype I] [Fintype S] {m Q : ℕ}

def mass (Q : ℕ) (r : I → LiftChoice S m) :=
  ∏ i, liftMultiplicity Q (Fintype.card S) (r i)

/-- An injective encoding of ordered records, with exactly the support
generated by the table calculation. -/
def Chart (Q : ℕ) (encode : (I → LiftChoice S m) → List (Rec m))
    (records : List (List (Rec m))) :=
  Injective encode ∧ ∀ l, l ∈ records ↔ ∃ r, encode r = l ∧ 0 < mass Q r

def firstCode (r : Unit → Rec m) := [r ()]
def pairCode (r : Bool → Rec m) := [r false,r true]
def plainSign (v : LiftChoice Unit m) : Rec m :=
  v.map fun q => ((false,false),q.2)
def thirdCode (r : Unit → LiftChoice Unit m) := [plainSign (r ())]

theorem in_choices (Q : ℕ) (r : Rec m) :
    r ∈ choices m Q signs ↔ 0 < liftMultiplicity Q 4 r := by
  rw [choices_iff]
  have h : ∀ s, s ∈ signs := by decide
  rcases r with _|⟨s,j⟩
  · exact and_iff_right (Or.inl rfl)
  · exact and_iff_right (Or.inr ⟨s,h s,j,rfl⟩)

theorem chart_single : Chart Q (firstCode (m := m)) (oneRow m Q signs) := by
  refine ⟨?_,fun l => ?_⟩
  · intro r s e
    have eq : r () = s () := (List.cons.inj e).1
    exact funext fun i => by cases i; exact eq
  rw [oneRow,List.mem_map]
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨fun _ => v,rfl,by simpa [mass,Sign] using (in_choices Q v).mp h⟩
  · rintro ⟨r,rfl,h⟩
    exact ⟨r (),(in_choices _ _).mpr (by simpa [mass,Sign] using h),rfl⟩

theorem chart_pair : Chart Q (pairCode (m := m)) (twoRow m Q) := by
  refine ⟨?_,fun l => ?_⟩
  · intro r s e
    obtain ⟨a,b⟩ := List.cons.inj e
    exact funext fun i => by cases i;exact a;exact (List.cons.inj b).1
  rw [twoRow,List.mem_map]
  constructor
  · rintro ⟨⟨v,w⟩,h,rfl⟩
    obtain ⟨hv,hw⟩ := List.mem_product.mp h
    refine ⟨fun i => if i then w else v,rfl,?_⟩
    simpa [mass,Sign] using Nat.mul_pos ((in_choices _ _).mp hw) ((in_choices _ _).mp hv)
  · rintro ⟨r,rfl,h⟩
    refine ⟨(r false,r true),List.mem_product.mpr ?_,rfl⟩
    rw [in_choices,in_choices]
    simp only [mass,Fintype.prod_bool,show Fintype.card Sign = 4 by decide] at h
    exact ⟨Nat.pos_of_mul_pos_left h,Nat.pos_of_mul_pos_right h⟩

theorem chart_plain : Chart 9 (thirdCode (m := 1)) (oneRow 1 9 [(false,false)]) := by
  have inj : Injective (plainSign (m := 1)) := by
    rintro (_|⟨⟨⟩,j⟩) (_|⟨⟨⟩,k⟩) <;> simp [plainSign]
  refine ⟨?_,fun l => ?_⟩
  · intro r s e
    have eq : r () = s () := inj (List.cons.inj e).1
    exact funext fun i => by cases i;exact eq
  rw [oneRow,List.mem_map]
  have pos (v : LiftChoice Unit 1) : 0 < liftMultiplicity 9 1 v := by revert v;decide
  constructor
  · rintro ⟨v,h,rfl⟩
    have m : ∃ z : LiftChoice Unit 1, plainSign z = v := by
      revert v
      decide
    obtain ⟨z,rfl⟩ := m
    exact ⟨fun _ => z,rfl,by simpa [mass] using pos z⟩
  · rintro ⟨r,rfl,_⟩
    refine ⟨plainSign (r ()),?_,rfl⟩
    exact (show ∀ v : LiftChoice Unit 1,
      plainSign v ∈ choices 1 9 [(false,false)] by decide) _

theorem card_list {α : Type} [DecidableEq α] (ls : List α) (pred : α → Prop)
    (h : ∀ x, x ∈ ls ↔ pred x) :
    Nat.card {x // pred x} = ls.dedup.length := by
  let f := ls.dedup.toFinset
  have e (x : α) : pred x ↔ x ∈ f := by simp [f,h]
  rw [Nat.card_congr (Equiv.subtypeEquivRight e),Nat.card_eq_fintype_card]
  exact (Fintype.card_coe f).trans (List.toFinset_card_of_nodup (List.nodup_dedup _))

end Reports

section Numerical
variable [Fintype I] [Fintype S] [Nonempty S] {m free : ℕ}

def Shows (p b t w : ℕ) [Fact p.Prime] [NeZero b] [NeZero t] (P : Base p N)
    (u v : S → Bool) (hu : ∀ s, p ≠ 2 → u s = false) (hv : ∀ s, p ≠ 2 → v s = false)
    (encode : (I → LiftChoice S m) → List (Rec m)) (total ordered frames : ℕ) : Prop :=
  let hp := (Fact.out : p.Prime)
  ∃ T : Tower p,
    let _ := T.field.toField
    let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
    let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
    let _ := T.domain hp
    let G := mapSymbol (T.red.comp (T.incl hp)) (Signed.returnSymbol P).det
    ∃ g : Representatives p b t I T.Limit (T.R 1),
      g.red = T.red ∧ g.incl = T.incl hp ∧ g.d = (fun _ => w) ∧
      Covers g G ∧ g.good (Signed.returnSymbol P) ∧
      ∃ A : ((g.signed u v hu hv).strip P).Sampling,
        Nat.card (Fin (m+1) → Strip b N (ZMod p)) = total ∧
        Injective encode ∧
        Nat.card {l // ∃ r, encode r = l ∧ ∃ x, A.outcome x r} = ordered ∧
        Nat.card {l // ∃ r, frame w (encode r) = l ∧ ∃ x, A.outcome x r} = frames

omit [Nonempty S] in
theorem calculate {P : Base p N} {u v : S → Bool}
    {hu : ∀ s, p ≠ 2 → u s = false} {hv : ∀ s, p ≠ 2 → v s = false}
    {extra : ∀ L : Type, [Field L] → (I → L) → (I → L) → Prop}
    {encode : (I → LiftChoice S m) → List (Rec m)} {records : List (List (Rec m))}
    {total ordered frames : ℕ}
    (row : Row p b t w free I P u v hu hv extra) (chart : Chart (p^w) encode records)
    (size : Nat.card (Fin (m+1) → Strip b N (ZMod p)) = total) (pos : 0 < free)
    (count : rowTotals w (p^w) (Fintype.card S) free records = (total,ordered,frames)) :
    Shows p b t w P u v hu hv encode total ordered frames := by
  obtain ⟨T,g,hr,hi,deg,cover,_,good,⟨_,_,_,A,freq⟩,_⟩ := row
  let hp := (Fact.out : p.Prime)
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  let _ : Finite (T.R 1) := Finite.of_injective _ (T.e 1).injective
  let _ := T.domain hp
  have avail (r : I → LiftChoice S m) : (∃ x, A.outcome x r) ↔ 0 < mass (p^w) r := by
    rw [← Nat.mul_pos_iff_of_pos_left (pow_pos pos (m+1)),mass,← freq m r,Nat.card_pos_iff]
    exact ⟨fun ⟨x,h⟩ => ⟨⟨⟨x,h⟩⟩,inferInstance⟩,fun ⟨⟨⟨x,h⟩⟩,_⟩ => ⟨x,h⟩⟩
  have support (l) : l ∈ records ↔ ∃ r, encode r = l ∧ ∃ x, A.outcome x r := by
    simp only [chart.2,avail]
  obtain ⟨n,k⟩ := Prod.mk.inj (Prod.mk.inj count).2
  refine ⟨T,g,hr,hi,deg,cover,good,A,size,chart.1,?_,?_⟩
  · exact (card_list records _ support).trans n
  · apply Eq.trans _ k
    apply card_list (records.map (frame w))
    intro l
    rw [List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨r,rfl,h⟩ := (support _).mp ha
      exact ⟨r,rfl,h⟩
    · rintro ⟨r,rfl,h⟩
      exact ⟨encode r,(support _).mpr ⟨r,rfl,h⟩,rfl⟩

/-- Distinct normalized ordered records and their four sorted terminal
lists, counted on the support of the actual integral families. -/
theorem numerical :
    Shows 2 3 3 2 firstP Prod.fst Prod.snd binaryX binaryY (firstCode (m := 2)) 512 12 12 ∧
    Shows 2 7 7 3 firstP Prod.fst Prod.snd binaryX binaryY (pairCode (m := 1)) 16384 81 45 ∧
    Shows 3 4 8 2 thirdP plain plain plain3 plain3 (thirdCode (m := 1)) 6561 3 3 ∧
    Shows 2 3 3 2 fourthP Prod.fst Prod.snd binaryX binaryY (pairCode (m := 0)) 4096 16 10 := by
  refine ⟨calculate row_one chart_single ?_ (by decide) lift_rows.1,
    calculate row_two chart_pair ?_ (by decide) lift_rows.2.1,
    calculate row_three chart_plain ?_ (by decide) lift_rows.2.2.1,
    calculate row_four chart_pair ?_ (by decide) lift_rows.2.2.2⟩ <;> simp [Strip,Matrix]

end Numerical

end
end Ducci.LiftParameters
