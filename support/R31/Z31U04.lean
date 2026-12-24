import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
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
namespace R31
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
namespace Lemma04

lemma shell (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) :
    R26.ScatterR26.Band (Set.Ioc (d / 2) d) := by
  have hhalf : 0 < d / 2 := half_pos hd
  refine ⟨⟨measurableSet_Ioc, 1, ?_⟩, d / 2, hhalf, fun _ ht => ht.1.le⟩
  intro t ht
  rw [Set.mem_Icc, Nat.cast_one]
  exact ⟨(neg_nonpos.mpr zero_le_one).trans (hhalf.trans ht.1).le, ht.2.trans hd1⟩

lemma norm_weight {k : ℕ} (hk : 0 < k) (d t : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (ht : t ∈ Set.Ioc (d / 2) d) : ‖(d : ℂ)⁻¹ * (t : ℂ) ^ k‖ ≤ 1 := by
  have ht0 : 0 ≤ t := ((half_pos hd).trans ht.1).le
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg hd.le,
    Complex.norm_of_nonneg ht0, inv_mul_le_one₀ hd]
  exact (pow_le_of_le_one ht0 (ht.2.trans hd1) hk.ne').trans ht.2

def scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

lemma pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

lemma le_one (n : ℕ) : scale n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))

lemma lim : Tendsto scale atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

#print axioms shell
#print axioms norm_weight
#print axioms scale
#print axioms pos
#print axioms le_one
#print axioms lim

end Lemma04
end R31
end GoldbachBelowTwo.Hydra051.Independent
