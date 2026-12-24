import Joint20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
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
namespace R20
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
namespace Opposite20
open R18.ClassicalTrace

/-- Only the negative second frequency and the first incoming Fourier mode.
The two-height test and the two real project charts are fixed explicitly. -/
def Negative (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ g, FoldPairs.test g →
    Tendsto (Fourier20.cutoff (Read19.row D q true) 1 n
      (Joint20.raw (Heights19.packet g))) atTop
      (𝓝 (OrbitSum19.read q 1 n (Heights19.packet g)))

def Sign (D : Original.Bases) (b : Bool) : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ) (hn : 0 < n),
    Functional19.Probes (Q06.A_pos (NeZero.pos q) one_pos hn)
      (spect (Read19.row D q true) b 1 n) (Read19.mWeight q b 1 n)

theorem negative_iff (D : Original.Bases) (s : Journals.LargeSieve) :
    Negative D ↔ Sign D true := by
  unfold Negative Sign
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun n =>
    forall_congr' fun hn => ?_
  rw [Read19.mixed D s true one_pos hn]
  refine forall_congr' fun g => forall_congr' fun hg => ?_
  rw [OrbitSum19.unfold_packet one_pos hn hg]
  have a := Joint20.spatial_limit D s q one_pos hn hg
  exact ⟨fun t => tendsto_nhds_unique t a,fun e => by rw [e];exact a⟩

theorem mixed (D : Original.Bases) (s : Journals.LargeSieve) (n : Negative D)
    (p : Sign D false) : Trace19.Mixed := by
  refine ⟨D,?_⟩
  intro q hq b m hm
  cases b
  · exact p q m hm
  · exact (negative_iff D s).mp n q m hm

theorem trace (s : Mixed18.SieveInfty) (D : Original.Bases) (n : Negative D)
    (p : Sign D false) : Concrete23 :=
  Trace19.trace s (mixed D (Mixed18.sieve s) n p)

theorem iff_trace (s : Mixed18.SieveInfty) (D : Original.Bases) :
    (Negative D ∧ Sign D false) ↔ Concrete23 := by
  refine ⟨fun h => trace s D h.1 h.2,fun h => ?_⟩
  have v := Trace19.reverse s h D
  exact ⟨(negative_iff D (Mixed18.sieve s)).mpr (fun q _ => v q true),
    fun q _ => v q false⟩

/-- Factorization at one spectral vector, before any spectral or group sum.
Both test functions use multiplicative Haar measure. -/
def moment (ν : ℂ) (F : ℝ → ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), F u * besselK ν u / (u:ℂ)

theorem tensor (t : ℂ) (F H : ℝ → ℂ) :
    Joint20.raw (fun u w => F u * H w) t =
      moment (Complex.I*t) F * moment (Complex.I*t) H := by
  let : SFinite Weight20.pos := by unfold Weight20.pos; infer_instance
  let f (u : ℝ) := F u * besselK (Complex.I*t) u / (u:ℂ)
  let h (w : ℝ) := H w * besselK (Complex.I*t) w / (w:ℂ)
  refine Eq.trans ?_ (integral_prod_mul (μ := Weight20.pos) (ν := Weight20.pos) f h)
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Joint20.pair,f,h,div_eq_mul_inv]
  ring

#print axioms negative_iff
#print axioms trace
#print axioms iff_trace
#print axioms tensor
end Opposite20
end R20
end GoldbachBelowTwo.Hydra051.Independent
