import JournalR44
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17

open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Cut59
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)
open Review189 Review161 PairRead60 Gauge62
open RealCut68




namespace Route45
theorem expanded
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (mix : Independent.Printed23) (sieve : Projection.Lemma39)
    (R27 : Projection.Lemma38) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : Independent.ParameterBound) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have trF := Independent.printed_formula mix
  have raw := Projection.sieve sieve
  have g := Audit217.exact_strip.mp (Audit217.critical_of_standard grh)
  have gap := Independent.printed_gap mix ks
  have bare := Fricke64.scalar64 trF
  have loc := local39_of_scalar73 bare raw
  have bands := bands65 bare loc
  have tr := source_of_py62 (py_of_scalar63 T24 bare bands g gap)
  exact exact_direct62 T24 (paired_of_source62 T24 g tr) loc
    (books65 bare (local27_of_raw72 tr (Projection.point R27))
      (local28_of_raw72 tr M28 H28)) g gap

theorem expanded_min
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (mix : Independent.Printed23) (sieve : Projection.Lemma39)
    (R27 : Projection.Lemma38) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : Independent.ParameterBound) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨T,hT⟩ := expanded T24 mix sieve R27 M28 H28 grh ks
  exact ⟨T, fun N e h => weaken_prints (hT N e h).1⟩

#print axioms expanded
end Route45
end Cut59
end GoldbachBelowTwo.Hydra051

namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R44
open R43
open R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Replay45
open R18.ClassicalTrace
variable (p : PapersR44.Trace true) (a : PapersR44.LargeH) (b : PapersR44.LargeM)
variable (r : PapersR44.PointM) (u : PapersR44.PointH) (m : PapersR44.Mean) (g : R7.GRH) (k : PapersR44.Gap)

theorem estimates (a : PapersR44.LargeH) (b : PapersR44.LargeM) (r : PapersR44.PointM)
    (u : PapersR44.PointH) (m : PapersR44.Mean) (g : R7.GRH) (k : PapersR44.Gap) :
    ArticlesR28.Six := by
  have sb := LinksR44.maa k b
  exact QuadR42.combine (LinksR44.hol a sb) sb (LinksR44.ptM k r) (LinksR44.ptH u)
    (LinksR44.moment k m) g (LinksR44.gap k sb)

include p a b k
theorem trace : Concrete23 := by
  have sb := LinksR44.maa k b
  exact DoubleR43.trace (DoubleR43.from_paper (LinksR44.selected k p))
    (GroundR42.sieve (LinksR44.hol a sb) sb)

theorem data (w : PapersR44.Trace false) : T17Data ∧ F07Data := by
  have sb := LinksR44.maa k b
  exact DoubleR43.data (DoubleR43.from_paper (LinksR44.selected k p))
    (LinksR44.hol a sb) sb (LinksR44.selected k w)

#print axioms estimates
#print axioms trace
#print axioms data

include r u m g


theorem target : ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := estimates a b r u m g k
  have mix := DoubleR43.trace (DoubleR43.from_paper (LinksR44.selected k p)) s
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.Route45.expanded_min (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) ks

theorem exact_target :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  obtain ⟨s,pt,ma,ho,gr,ks⟩ := estimates a b r u m g k
  have mix := DoubleR43.trace (DoubleR43.from_paper (LinksR44.selected k p)) s
  obtain ⟨l39,l38,m28,h28,ks⟩ := Sources24.estimates s pt ma ho ks mix
  exact Cut59.Route45.expanded (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (Sources24.dirichlet gr) ks

#print axioms target
#print axioms exact_target
end Replay45
end R44
end GoldbachBelowTwo.Hydra051.Independent

namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R44
open R43
open R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Check45
open JournalR44 SpectrumR44
variable (p : T23 true) (d : JournalR44.DI) (r : JournalR44.First) (u : PapersR44.PointH) (m : BHM)
variable (k : PapersR44.Gap) (l : Weyl) (g : R7.GRH)

include p d k l
theorem trace : Concrete23 := Replay45.trace (kuz l p) d.1 (sieve l d) k

theorem data (v : T23 false) : T17Data ∧ F07Data :=
  Replay45.data (kuz l p) d.1 (sieve l d) k (kuz l v)

include r u m g
theorem target : ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  Replay45.target (kuz l p) d.1 (sieve l d) (one l r) u (mean l m) g k

theorem exact_target :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) :=
  Replay45.exact_target (kuz l p) d.1 (sieve l d) (one l r) u (mean l m) g k

#print axioms trace
#print axioms data
#print axioms target
#print axioms exact_target
end Check45
end R44
end GoldbachBelowTwo.Hydra051.Independent
