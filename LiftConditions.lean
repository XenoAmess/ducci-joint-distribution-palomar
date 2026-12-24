module
public import OrbitLift
@[expose] public section

namespace Ducci.Grid.Orbit
open LiftRealization Polynomial
noncomputable section

section
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem asX_reduce (φ : A →+* B) (ρ : B →+* C) (y : B) (G : Symbol2 A) :
    (asX φ y G).map ρ = asX (ρ.comp φ) (ρ y) G := by
  rw [asX, asX]
  have e : (mapRingHom ρ).comp (mapRingHom φ) = mapRingHom (ρ.comp φ) := by
    ext <;> simp
  change (mapRingHom ρ) (G.eval₂ _ (Polynomial.C y)) = _
  rw [eval₂_eq_eval_map,← eval₂_at_apply,eval₂_map,e]
  simp

theorem eval_reduced (φ : A →+* B) (x y : B) (G : Symbol2 A) :
    value (mapSymbol φ G) x y = (asY φ x G).eval y := by
  change _ = atPair φ x y G
  rw [switch_eval,value,mapSymbol,coe_mapRingHom,eval_map]
  rfl

theorem dx_reduced (φ : A →+* B) (x y : B) (G : Symbol2 A) :
    ((mapSymbol φ G).eval (Polynomial.C y)).derivative.eval x =
      (asX φ y G).derivative.eval x := by
  unfold asX mapSymbol
  rw [coe_mapRingHom,eval_map]
  rfl

theorem dy_reduced (φ : A →+* B) (x y : B) (G : Symbol2 A) :
    value (mapSymbol φ G).derivative x y = (asY φ x G).derivative.eval y := by
  have h : (mapSymbol φ G).derivative = mapSymbol φ G.derivative :=
    derivative_map _ _
  rw [h,eval_reduced]
  unfold asY
  rw [coe_mapRingHom,derivative_map]
end

namespace Representatives
attribute [local instance] instField instChar instFinite

variable {p b t : ℕ} {I R L : Type} [CommRing R] [IsDomain R]
  [Field L] [CharP L p] [Fact p.Prime] [Finite L]
  (g : Representatives p b t I R L) [NeZero b] [NeZero t]
  {N : Type} [Fintype N] [DecidableEq N]

def good (A : Matrix N N (Symbol2 (Integral p))) :=
  ∀ i, let G := mapSymbol (g.red.comp g.incl) A.det
       value G (g.red (g.x i)) (g.red (g.y i)) = 0 ∧
       independentAt p G (g.red (g.x i)) (g.red (g.y i))

omit [IsDomain R] [Finite L] [NeZero b] [NeZero t] in
theorem distinct_partials {A : Matrix N N (Symbol2 (Integral p))}
    (h : g.good A) (i : I) :
    let x := g.red (g.x i)
    let y := g.red (g.y i)
    let D := x * (asX (g.red.comp g.incl) y A.det).derivative.eval x
    let E := y * (asY (g.red.comp g.incl) x A.det).derivative.eval y
    (asY (g.red.comp g.incl) x A.det).eval y = 0 ∧ D ≠ 0 ∧ E ≠ 0 ∧ D ≠ E := by
  obtain ⟨z,gamma⟩ := h i
  obtain ⟨hy,t⟩ := gamma z
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hx := t 0 (by simp [hp.ne'])
  have hd := t (-1) (by
    have e : (-1:L)^p = -1 := map_neg (primePower p L) 1 |>.trans (by simp)
    exact e.symm)
  simp only [zero_mul,add_zero,neg_one_mul,← sub_eq_add_neg,sub_ne_zero,dx_reduced,dy_reduced] at hx hd hy
  rw [eval_reduced] at z
  exact ⟨z,hx,hy,hd⟩

variable {S : Type} (u v : S → Bool) (hu : ∀ s, p ≠ 2 → u s = false)
    (hv : ∀ s, p ≠ 2 → v s = false)

theorem zero_simple {A : Matrix N N (Symbol2 (Integral p))} (h : g.good A) (i : I) :
    let P := ((g.signed u v hu hv).reducedY A i).det
    P.eval (g.charts.y i) = 0 ∧ P.derivative.eval (g.charts.y i) ≠ 0 := by
  let z := g.signed u v hu hv
  let F := g.charts.embed i
  let P := (z.reducedY A i).det
  have map : P.map F = asY (g.red.comp g.incl) (g.red (g.x i)) A.det := by
    unfold P Signed.reducedY
    rw [← RingHom.map_det,asY_reduce]
    rfl
  have hy : F (g.charts.y i) = g.red (g.y i) := rfl
  obtain ⟨zero,_,nz,_⟩ := g.distinct_partials h i
  change P.eval _ = _ ∧ P.derivative.eval _ ≠ _
  constructor
  · apply F.injective
    rw [map_zero,← eval_map_apply,map,hy,zero]
  · intro e
    apply nz
    have he := congrArg F e
    rw [map_zero,← eval_map_apply,← derivative_map,map,hy] at he
    rw [he,mul_zero]

omit [IsDomain R] [NeZero b] [NeZero t] in
theorem sign_distinct {A : Matrix N N (Symbol2 (Integral p))} (h : g.good A) (i : I) :
    let dx := g.rho i (g.X i * (asX (g.includeAt i) (g.Y i) A.det).derivative.eval (g.X i))
    let dy := g.rho i (g.Y i * (asY (g.includeAt i) (g.X i) A.det).derivative.eval (g.Y i))
    dx ≠ 0 ∧ dy ≠ 0 ∧ dx ≠ dy := by
  let F := g.charts.embed i
  let ρ := g.rho i
  let ψ := F.comp ρ
  let x := g.X i
  let y := g.Y i
  let φ := g.includeAt i
  have ex : ψ x = g.red (g.x i) := rfl
  have ey : ψ y = g.red (g.y i) := rfl
  have eφ : ψ.comp φ = g.red.comp g.incl := rfl
  have D : ψ (x * (asX φ y A.det).derivative.eval x) ≠ 0 ∧
      ψ (y * (asY φ x A.det).derivative.eval y) ≠ 0 ∧
      ψ (x * (asX φ y A.det).derivative.eval x) ≠ ψ (y * (asY φ x A.det).derivative.eval y) := by
    simp only [map_mul,← eval_map_apply,← derivative_map,asX_reduce,asY_reduce,ex,ey,eφ]
    exact (g.distinct_partials h i).2
  refine ⟨fun e => D.1 ?_,fun e => D.2.1 ?_,fun e => D.2.2 ?_⟩
  · exact (congrArg F e).trans (map_zero F)
  · exact (congrArg F e).trans (map_zero F)
  · exact congrArg F e

theorem first {A : Matrix N N (Symbol2 (Integral p))} (h : g.good A)
    (inj : Function.Injective fun s => (u s,v s)) :
    (g.signed u v hu hv).Initial A := by
  by_cases two : p = 2
  · subst p
    let z := g.signed (S := Bool × Bool) Prod.fst Prod.snd
      (fun _ h => (h rfl).elim) (fun _ h => (h rfl).elim)
    have hz : ∀ i, (z.reducedY A i).det.eval (g.charts.y i) = 0 :=
      fun i => (g.zero_simple u v hu hv h i).1
    obtain ⟨D,d,di⟩ := Signed.binary_initial z A g.X g.Y (fun _ _ => rfl) (fun _ _ => rfl)
      hz (fun i => (g.sign_distinct h i).1) (fun i => (g.sign_distinct h i).2.1)
      (fun i => (g.sign_distinct h i).2.2)
    exact ⟨fun i s => D i (u s,v s),fun i s => d i (u s,v s),fun i => (di i).comp inj⟩
  · have sub : Subsingleton S := ⟨fun a b => inj (by simp only [hu _ two,hv _ two])⟩
    exact Signed.single_initial _ _ (fun i => (g.zero_simple u v hu hv h i).1)

theorem return_identity (P : Matrix N N (Polynomial (Integral p))) (i : I) :
    let z := g.signed u v hu hv
    z.reducedY (Signed.returnSymbol P) i =
      characteristic ((g.charts.atX i).mapMatrix (z.reduceP P)) := by
  let z := g.signed u v hu hv
  have comm : (z.red i).comp (z.incl i) = (scalarMap p (g.K i)).comp z.coeff :=
    RingHom.ext (z.comm i)
  unfold z at comm
  ext j k : 2
  by_cases e : j = k <;>
    simp [Signed.reducedY,Signed.returnSymbol,asY,characteristic,e,
      Grid.atX,Signed.reduceP,eval₂_map,comm]

variable [Fintype I] [Fintype S] [Nonempty S]

/-- Full orbit prescriptions from only the original reduced zero and
independence tests. A finite record is indexed by its excess over two. -/
theorem box_records (A : Matrix N N (Symbol2 (Integral p))) (h : g.good A)
    (inj : Function.Injective fun s => (u s,v s)) (r : I → Option (S × Option ℕ)) :
    (∃ B : Rectangle b t N (Integral p), ∀ i, Family.matchesRecord p (r i)
      (fun s => ((g.signed u v hu hv).matrixAt (A + p • Signed.expandBox B) i s).det)) ↔
      ∀ i, r i = none → Fintype.card S < p^g.d i :=
  g.full_rectangle u v hu hv A (fun i => (g.zero_simple u v hu hv h i).2)
    (g.first u v hu hv h inj) r

theorem strip_records (P : Matrix N N (Polynomial (Integral p))) (h : g.good (Signed.returnSymbol P))
    (inj : Function.Injective fun s => (u s,v s)) (r : I → Option (S × Option ℕ)) :
    (∃ B : Strip b N (Integral p), ∀ i, Family.matchesRecord p (r i)
      (fun s => ((g.signed u v hu hv).matrixAt
        (Signed.returnSymbol (P + p • Signed.expandLine B)) i s).det)) ↔
      ∀ i, r i = none → Fintype.card S < p^g.d i := by
  apply g.full_strip u v hu hv P _ _ (g.first u v hu hv h inj) r
  · intro i
    have z := (g.zero_simple u v hu hv h i).1
    have e := g.return_identity u v hu hv P i
    dsimp only at e
    rw [e] at z
    rw [Grid.returnAt,← characteristic_eval,← RingHom.map_det]
    exact z
  · intro i
    have e := g.return_identity u v hu hv P i
    dsimp only at e
    rw [← e]
    exact (g.zero_simple u v hu hv h i).2

end Representatives

/-- The returned index meets each reduced zero orbit once. -/
theorem lifting_setup {p b t : ℕ} (hp : p.Prime) [NeZero b] [NeZero t]
    (hb : Nat.Coprime b p) (ht : Nat.Coprime t p) :
    ∃ T : Tower p,
      let _ := T.field.toField
      let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
      ∀ {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N (Symbol2 (Integral p))),
        let G := mapSymbol (T.red.comp (T.incl hp)) A.det
        T.logarithmicTest hp b t G →
        ∃ (I : Type) (_ : Fintype I) (g : Representatives p b t I T.Limit (T.R 1)),
          g.red = T.red ∧ g.incl = T.incl hp ∧ g.good A ∧
          ∀ x y, x^b = 1 → y^t = 1 → value G x y = 0 →
            ∃ i, ∃ k : Fin (g.d i),
              T.red (g.x i)^(p^k.val) = x ∧ T.red (g.y i)^(p^k.val) = y := by
  obtain ⟨T,⟨Z⟩,⟨W⟩⟩ := Tower.exists_grid hp hb ht
  let _ := T.field.toField
  let _ := (CharP.charP_iff_prime_eq_zero hp).mpr (T.residue_p_zero hp)
  have _ : Fact p.Prime := ⟨hp⟩
  refine ⟨T,?_⟩
  intro _ _ N _ _ A G reg
  obtain ⟨I,fin,g,hr,hi,good,full⟩ := system T hp hb ht Z W (fun x y => value G x y = 0)
  refine ⟨I,fin,g,hr,hi,?_,full⟩
  intro i
  rw [hr,hi]
  refine ⟨good i,fun z => ?_⟩
  exact (T.slope_iff hp _ _).mp (reg _ _ (by rw [← map_pow,g.hx,map_one])
    (by rw [← map_pow,g.hy,map_one]) z)

end
end Ducci.Grid.Orbit
