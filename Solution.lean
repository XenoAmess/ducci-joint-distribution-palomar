module
public import FiniteStart
@[expose] public section

namespace DucciClaims
noncomputable section
open Ducci Ducci.Grid Ducci.FiniteStart PowerSeries Function
variable {p : ℕ} (T : Tower p) (hp : Nat.Prime p)
variable {a w m n : ℕ} {h z : PowerSeries T.Limit} {xs ys : List (Option ℕ)}
variable {u t : PowerSeries T.Limit} {v : ℕ}

include hp in
theorem finiteStartWidthIff (h : PowerSeries T.Limit) (w : ℕ) :
    InitialOrder (p:T.Limit) w h ↔ (PowerSeries.map T.red h).order = w :=
  Ducci.FiniteStart.width_iff T hp h w

include hp in
theorem finiteStartInitialWidth (hn : (PowerSeries.map T.red h).order < ⊤) :
    ∃! w : ℕ, InitialOrder (p:T.Limit) w h :=
  Ducci.FiniteStart.initial_width T hp hn

include hp in
theorem finiteStartProfileExists (oh : InitialOrder (p:T.Limit) w h) (z : PowerSeries T.Limit) :
    ∃ xs, Profile T w h z xs :=
  Ducci.FiniteStart.profile_exists T hp oh z

include hp in
theorem finiteStartMassOfCount (pr : Profile T w h z xs)
    (e : blockCount (atLevel T h a) (atLevel T z a) = p^(T.f*m)) :
    m = truncMass a xs :=
  Ducci.FiniteStart.mass_of_count T hp pr e

include hp in
theorem finiteStartRemainderTest (r : Fin w → T.Limit) :
    ((PowerSeries.map T.red (shortSeries w r) = 0) ∧
      ∃ u : Fin w → T.Limit, shortSeries w r = (p:PowerSeries T.Limit)*shortSeries w u) ∨
    ((PowerSeries.map T.red (shortSeries w r) ≠ 0) ∧
      ∃ v < w, InitialOrder (p:T.Limit) v (shortSeries w r)) :=
  Ducci.FiniteStart.remainder_test T hp r

include hp in
theorem finiteStartRunExists (oh : InitialOrder (p:T.Limit) w h) (z : PowerSeries T.Limit) (a : ℕ) :
    ∃ m n, Run T a w h z m n :=
  Ducci.FiniteStart.run_exists T hp oh z a

theorem finiteStartRunProject (tr : Run T a w h z m n) :
    KernelTrace p T.π a w (atLevel T h a) (atLevel T z a) m n :=
  Ducci.FiniteStart.Run.project T tr

include hp in
theorem finiteStartRunSound (tr : Run T a w h z m n) (oh : InitialOrder (p:T.Limit) w h)
    (pr : Profile T w h z xs) : m = truncMass a xs ∧ n ≤ a+w ∧ m ≤ a*w :=
  Ducci.FiniteStart.Run.sound T hp tr oh pr

include hp in
theorem finiteStartDropProfile (oh : InitialOrder (p:T.Limit) w h)
    (div : h ∣ z - (p:PowerSeries T.Limit)*u) (py : Profile T w h u ys) :
    Profile T w h z (raiseEntries ys) :=
  Ducci.FiniteStart.drop_profile T hp oh div py

include hp in
theorem finiteStartContentStep (oh : InitialOrder (p:T.Limit) w h)
    (div : h ∣ z - (p:PowerSeries T.Limit)*u)
    (px : Profile T w h z xs) (py : Profile T w h u ys) :
    xs.Perm (raiseEntries ys) ∧ ∀ i, truncMass (i+1) xs = w + truncMass i ys :=
  Ducci.FiniteStart.content_step T hp oh div px py

include hp in
theorem finiteStartExchangeStep (oh : InitialOrder (p:T.Limit) w h)
    (dv : h ∣ z - t) (ord : InitialOrder (p:T.Limit) v t)
    (px : Profile T w h z xs) (py : Profile T v t h ys) :
    ∀ i, truncMass i xs = truncMass i ys :=
  Ducci.FiniteStart.exchange_step T hp oh dv ord px py

include hp in
theorem finiteStartQuotientPrecision (a : ℕ) (u t : PowerSeries T.Limit) :
    atLevel T ((p:PowerSeries T.Limit)*u) (a+1) =
      atLevel T ((p:PowerSeries T.Limit)*t) (a+1) ↔ atLevel T u a = atLevel T t a :=
  Ducci.FiniteStart.quotient_precision T hp a u t

include hp in
theorem finiteStartResidueMass (oh : InitialOrder (p:T.Limit) w h)
    (px : Profile T w h z xs) :
    (truncMass 1 xs : ℕ∞) = min (w : ℕ∞) (PowerSeries.map T.red z).order :=
  Ducci.FiniteStart.residue_mass T hp oh px

theorem finiteStartPrincipalQuotientCard {R : Type*} [CommRing R] (pos : 0 < Nat.card R) (z : R) :
    Nat.card (R ⧸ Ideal.span {z}) = Nat.card {x : R // z*x = 0} :=
  Ducci.FiniteStart.principal_quotient_card pos z

include hp in
theorem finiteStartSeriesKernel (a : ℕ) (f : PowerSeries T.Limit) :
    atLevel T f a = 0 ↔ (p:PowerSeries T.Limit)^a ∣ f :=
  Ducci.FiniteStart.series_kernel T hp a f

include hp in
theorem finiteStartCommonQuotientCard (oh : InitialOrder (p:T.Limit) w h) (pr : Profile T w h z xs)
    (a : ℕ) :
    Nat.card (PowerSeries T.Limit ⧸ Ideal.span {(p:PowerSeries T.Limit)^a,h,z}) =
      p^(T.f*truncMass a xs) :=
  Ducci.FiniteStart.common_quotient_card T hp oh pr a

theorem finiteStartProjectionPrefix (a n : ℕ) (h : PowerSeries T.Limit) :
    atLevel T (seriesPrefix n h) a = seriesPrefix n (atLevel T h a) :=
  Ducci.FiniteStart.projection_prefix T a n h

include hp in
theorem finiteStartTruncateRelations (oh : InitialOrder (p:T.Limit) w h) (z : PowerSeries T.Limit)
    (ha : 0 < a) :
    InitialOrder (p:T.Limit) w (seriesPrefix (a*w+1) h) ∧
    (atLevel T h a ∣ X^(a*w)) ∧
    Ideal.span {atLevel T h a} = Ideal.span {seriesPrefix (a*w+1) (atLevel T h a)} ∧
    blockCount (atLevel T h a) (atLevel T z a) =
      blockCount (seriesPrefix (a*w+1) (atLevel T h a))
        (seriesPrefix (a*w) (atLevel T z a)) :=
  Ducci.FiniteStart.truncate_relations T hp oh z ha

include hp in
theorem finiteStartFiniteTraceSound (oh : InitialOrder (p:T.Limit) w h) (pr : Profile T w h z xs)
    (tr : InputTrace T a w h z m n) :
    m = truncMass a xs ∧ n ≤ a+w ∧ m ≤ a*w :=
  Ducci.FiniteStart.finite_trace_sound T hp oh pr tr

include hp in
theorem finiteStartFiniteTrace (oh : InitialOrder (p:T.Limit) w h) (pr : Profile T w h z xs) (a : ℕ) :
    ∃ n, Run T a w (seriesPrefix (a*w+1) h) (seriesPrefix (a*w) z) (truncMass a xs) n ∧
      InputTrace T a w h z (truncMass a xs) n ∧ n ≤ a+w ∧ truncMass a xs ≤ a*w :=
  Ducci.FiniteStart.finite_trace T hp oh pr a

theorem finiteStartXInP (oh : InitialOrder (p:T.Limit) w h) :
    (p:SeriesBlock h) ∣ blockMap h (X^w) :=
  Ducci.FiniteStart.x_in_p T oh

theorem finiteStartRankSplit (xs : List (Option ℕ)) :
    truncMass 1 xs + xs.count (some 0) = xs.length :=
  Ducci.FiniteStart.rank_split xs

include hp in
theorem finiteStartResidueRank (oh : InitialOrder (p:T.Limit) w h) (px : Profile T w h z xs) :
    xs.count (some 0) =
      w - (min (w : ℕ∞) (PowerSeries.map T.red z).order).toNat ∧
    Nat.card (Set.range fun x : SeriesBlock (atLevel T h 1) =>
      x * blockMap (atLevel T h 1) (atLevel T z 1)) = p^(T.f*xs.count (some 0)) :=
  Ducci.FiniteStart.residue_rank T hp oh px

theorem finiteStartFirstDifference (j : ℕ) (xs : List (Option ℕ)) :
    truncMass (j+1) xs - truncMass j xs = aboveLevel j xs :=
  Ducci.FiniteStart.first_difference j xs

theorem finiteStartRecoverDifferences (len : xs.length = ys.length)
    (diff : ∀ j < a, aboveLevel j xs = aboveLevel j ys) :
    (capEntries a xs).Perm (capEntries a ys) :=
  Ducci.FiniteStart.recover_differences len diff

include hp in
theorem finiteStartRecoverRuns (oh : InitialOrder (p:T.Limit) w h) (pr : Profile T w h z xs)
    (mass : ℕ → ℕ) (runs : ∀ j ≤ a, ∃ n, InputTrace T j w h z (mass j) n) :
    mass 0 = 0 ∧
    (∀ j < a, mass (j+1) - mass j = aboveLevel j xs) ∧
    (∀ ys : List (Option ℕ), ys.length = w →
      (∀ j < a, mass (j+1) - mass j = aboveLevel j ys) →
      (capEntries a xs).Perm (capEntries a ys)) :=
  Ducci.FiniteStart.recover_runs T hp oh pr mass runs

include hp in
theorem finiteStartFromSeries (hn : (PowerSeries.map T.red h).order < ⊤) (z : PowerSeries T.Limit) :
    ∃ (w : ℕ) (xs : List (Option ℕ)),
      (PowerSeries.map T.red h).order = w ∧ InitialOrder (p:T.Limit) w h ∧
      Bijective (shortMap w h) ∧ Profile T w h z xs ∧
      (∀ ys, Profile T w h z ys → xs.Perm ys) ∧
      (∀ a, ∃ n, Run T a w h z (truncMass a xs) n ∧
        KernelTrace p T.π a w (atLevel T h a) (atLevel T z a) (truncMass a xs) n ∧ n ≤ a+w) ∧
      (∀ a, ∃ n, InputTrace T a w h z (truncMass a xs) n) ∧
      (∀ a m n, InputTrace T a w h z m n →
        m = truncMass a xs ∧ n ≤ a+w ∧ m ≤ a*w) :=
  Ducci.FiniteStart.from_series T hp hn z

include hp in
theorem finiteStartPrefixMonotone {a j k l : ℕ} (hj : j ≤ a) (hk : k ≤ l)
    (eq : seriesPrefix l (atLevel T h a) = seriesPrefix l (atLevel T t a)) :
    seriesPrefix k (atLevel T h j) = seriesPrefix k (atLevel T t j) :=
  Ducci.FiniteStart.prefix_monotone T hp hj hk eq

include hp in
theorem finiteStartFiniteInputDetermines (oh : InitialOrder (p:T.Limit) w h)
    (ot : InitialOrder (p:T.Limit) w t) (px : Profile T w h z xs) (py : Profile T w t u ys)
    (eh : seriesPrefix (a*w+1) (atLevel T h a) = seriesPrefix (a*w+1) (atLevel T t a))
    (ez : seriesPrefix (a*w) (atLevel T z a) = seriesPrefix (a*w) (atLevel T u a)) :
    (capEntries a xs).Perm (capEntries a ys) :=
  Ducci.FiniteStart.finite_input_determines T hp oh ot px py eh ez

include hp in
theorem finiteStartWidthZero (oh : InitialOrder (p:T.Limit) 0 h) (z : PowerSeries T.Limit) :
    Profile T 0 h z [] ∧ ∀ a, ∃ n ≤ a, InputTrace T a 0 h z 0 n :=
  Ducci.FiniteStart.width_zero T hp oh z

end
end DucciClaims
