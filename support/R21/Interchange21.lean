import Tensors21
import S07
import S09
import S10
import S11
import S12
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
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
namespace R21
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
namespace Interchange21
open Tensors21 R19.Heights19
variable {g : ℝ → ℂ} (hg : FoldPairs.test g) {C : Idx → ℝ}
  (hc : Summable C) (hf : ∀ i u, ‖Tensors21.F g i u‖ ≤ C i)
include hg hc hf

theorem kernel {t : ℂ} (ht : |(Complex.I * t).re| ≤ 1) :
    HasSum (fun i => Joint20.raw (Tensors21.atom g i) t) (Joint20.raw (packet g) t) := by
  obtain ⟨a,ha,w⟩ := gap hg
  exact Cell07.hasSum_raw (b := Tensors21.atom g)
    (fun u _ _ hw => Tensors21.expansion hg u hw)
    (fun i => (continuous_atom hg i).continuousOn)
    ⟨a,ha,C,hc,fun i u w' _ _ => ⟨Tensors21.bound hf _ _ _, w i u w'⟩⟩ t ht

theorem separated {t : ℂ} (ht : |(Complex.I * t).re| ≤ 1) :
    HasSum (fun i => Opposite20.moment (Complex.I * t) (Tensors21.F g i) *
      Opposite20.moment (Complex.I * t) (Tensors21.H i))
      (2 * ∫ x in Ioi (0:ℝ), besselK (2*Complex.I*t) x * g x / (x:ℂ)) := by
  have h := kernel hg hc hf ht
  rw [Joint20.kernel ht hg] at h
  have he (i : Idx) : Joint20.raw (Tensors21.atom g i) t =
      Opposite20.moment (Complex.I * t) (Tensors21.F g i) *
      Opposite20.moment (Complex.I * t) (Tensors21.H i) :=
    Opposite20.tensor t (Tensors21.F g i) (Tensors21.H i)
  simp_rw [he] at h
  exact h

theorem slice_sum (r : ℝ) (hr : 0 < r) (s : ℝ) :
    HasSum (fun i => slice (Tensors21.atom g i) r s) (slice (packet g) r s) :=
  Cell09.hasSum_slice (K := Prod.fst) (b := Tensors21.atom g) hr s
    (fun i => (continuous_atom hg i).continuousOn)
    (fun u _ _ hw => Tensors21.expansion hg u hw) hc
    (fun i u w _ _ => Tensors21.bound hf i u w) (fun i _ _ _ _ => band_right i)

theorem geometric_sum (x : ℝ) (hx : 0 < x) :
    HasSum (fun i => geometric (Tensors21.atom g i) x) (geometric (packet g) x) := by
  obtain ⟨a,ha,hab⟩ := gap hg
  refine Cell10.hasSum_geometric (slice_sum hg hc hf) hc
    (fun i => (norm_nonneg _).trans (hf i 0)) ?_ ha (fun i u w _ _ => hab i u w) hx ?_
  · intro i r hr s
    exact Cell09.norm_slice_le (b := Tensors21.atom g i) (k := i.1) hr s
      (continuous_atom hg i).continuousOn (fun u w _ _ => Tensors21.bound hf i u w)
      (fun _ _ _ _ => band_right i)
  · intro i
    exact Cell11.continuous_slice (continuous_atom hg i) (Real.exp_pos ((i.1:ℝ)-2))
      (b' := Real.exp ((i.1:ℝ)+2)) (fun _ _ _ _ => band_right i) hx

#print axioms kernel
#print axioms separated
#print axioms slice_sum
#print axioms geometric_sum

theorem read_sum {q h n : ℕ} (hq : 0 < q) (hh : 0 < h) (hn : 0 < n) :
    HasSum (fun i => OrbitSum19.read q h n (Tensors21.atom g i))
      (OrbitSum19.read q h n (packet g)) := by
  obtain ⟨d,hd,w⟩ := gap hg
  refine Cell12.hasSum_read hq hh hn (geometric_sum hg hc hf) ⟨d,hd,?_⟩
  exact fun i _ hx hlt => Cell10.geometric_eq_zero_of_sq_lt (fun u w' _ _ => w i u w') hx hlt
#print axioms read_sum
end Interchange21
end R21
end GoldbachBelowTwo.Hydra051.Independent
