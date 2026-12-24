import M11
import Linear16
import Same16
import M12
import M13
import M14
import M15
import M16
import M19
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Samples
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
variable {q h n : ℕ} [NeZero q] {C : Spatial.CuspBasis q} {H : HolData} {J : Incident q} {b : Bool}

theorem reconstruct (s : R7.Published.Sieve) (a : B2.AreaHol q H) (hh : 0 < h) (hn : 0 < n) :
    Single C H J b h n ↔ ∀ f, FoldPairs.test f → TwoCusps.identity C H J false b h n f := by
  rw [atoms]
  refine ⟨fun unit => ?_,fun t _ f hf _ _ => t f hf⟩
  let P := TwoCusps.identity C H J false b h n
  let ok := fun f => FoldPairs.test f ∧ White f
  have sum : ∀ {f g}, FoldPairs.test f → FoldPairs.test g → P f → P g → P (f+g) :=
    fun {_ _} => add s a hh hn
  have mul : ∀ z : ℂ, ∀ {f}, FoldPairs.test f → P f → P (z • f) :=
    fun z {_} => scale s a hh hn z
  have white : ∀ f, ok f → P f := by
    refine M16.ext (fun f d => f (pt q h n d)) ok P (fun f x => M12.finite_samples q h n x.1)
      (fun _ _ g j => sum g.1 j.1) ?_ ?_
    · intro f z k
      exact M15.single (pt q h n) P sum mul (M11.exists_unit q hh hn) unit z.1 z.2 k
    intro f z i j hi hj e
    obtain ⟨g,l,tg,wg,tl,wl,r⟩ := M14.partition (M12.inj_node q hh hn) z.1 z.2 hi hj e
    exact ⟨g,l,⟨tg,wg⟩,⟨tl,wl⟩,r⟩
  exact fun _ hf => M13.complex_of_white P sum mul (fun x y => white _ ⟨x,y⟩) hf

def Same (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    Rows14.supported q h → Single (D q) (D.atQ q).H (D.atQ q).J b h n

def Mixed (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ (c : AdmC q) (f : ℝ → ℂ), FoldPairs.test f → White f → UnitAt q 1 n c f →
      geoWeight q b 1 n c = Moves.side (D q) (D.atQ q).H (D.atQ q).J b f 1 n

theorem iff_trace (D : Original.Bases) (s : Rotate.Infinity D) :
    Concrete23 ↔ Mixed D := by
  rw [Minimal.trace_iff (Articles.at_infinity ⟨D,s⟩)]
  exact ⟨fun v q _ => M19.single_w v (Rotate.sieve D s) q (D q) (D.atQ q).H (D.atQ q).J
    (D.atQ q).area, M19.first_w D⟩

theorem supported_one {h : ℕ} (p : Rows14.supported 1 h) : h = 1 := by
  by_contra neg
  obtain ⟨r,hr,d⟩ := Nat.exists_prime_and_dvd neg
  exact hr.not_dvd_one (p r hr d)

theorem iff_two (D : Original.Bases) (s : Rotate.Infinity D) :
    TwoCusps.Theorem23 ↔ Mixed D ∧ Same D := by
  rw [Canon.gap_to_data D s,← iff_trace D s]
  have w := Rotate.sieve D s
  constructor
  · rintro ⟨a,v⟩
    exact ⟨v,fun q _ _ b h n hh hn p => (reconstruct w (D.atQ q).area hh hn).mpr
      (a q b h n hh hn p)⟩
  rintro ⟨v,a⟩
  refine ⟨?_,v⟩
  intro q _ b h n hh hn p
  rcases (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)).eq_or_lt with e|e
  · subst q
    have eq := supported_one p
    subst h
    exact ((Disjoint.trace_iff D s).mp v).1 b n hn
  exact (reconstruct w (D.atQ q).area hh hn).mp (a q e b h n hh hn p)

theorem data (D : Original.Bases) (s : Rotate.Infinity D) (v : Mixed D) (p : Same D) :
    T17Data ∧ F07Data :=
  Disjoint.data D s ((Canon.fixed D s).mp ((iff_two D s).mpr ⟨v,p⟩))

#print axioms reconstruct
#print axioms iff_trace
#print axioms iff_two
#print axioms data
end Samples

end R16
end GoldbachBelowTwo.Hydra051.Independent
