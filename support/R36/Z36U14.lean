import GroundR35
import GroundR34
import SplitR33
import SourcesR32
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
namespace R36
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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
/-- A smooth cutoff lets us take differences of squares without enlarging
the support beyond a compact subset of the positive half-line. -/
theorem split {F : ℝ → ℂ} (hf : FoldPairs.test F) :
    ∃ A B C D : ℝ → ℂ, FoldPairs.test A ∧ White A ∧ FoldPairs.test B ∧ White B ∧
      FoldPairs.test C ∧ White C ∧ FoldPairs.test D ∧ White D ∧
      F = (A + (-1 : ℂ) • B) + Complex.I • (C + (-1 : ℂ) • D) := by
  have hk : IsCompact (tsupport F) := hf.2.1
  obtain ⟨K, hK, hsub, hpos⟩ := exists_compact_between hk isOpen_Ioi hf.2.2
  obtain ⟨b, hb, hrange, hs, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hk.isClosed hsub
  let piece (u : ℝ → ℝ) (c : ℝ) : ℝ → ℂ :=
    fun x => (((u x + c)^2 / 4 * b x : ℝ) : ℂ)
  have good (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (c : ℝ) :
      FoldPairs.test (piece u c) ∧ White (piece u c) := by
    have ht : tsupport (piece u c) ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro x hx
      apply interior_subset
      rw [← hs]
      intro hz
      exact hx (by simp [piece, show b x = 0 from hz])
    refine ⟨⟨Sampling.real_smooth ?_, hK.of_isClosed_subset (isClosed_tsupport _) ht,
      ht.trans hpos⟩, ?_⟩
    · exact (((hu.add (contDiff_const (c := c))).pow 2).div_const 4).mul hb
    · intro x
      exact ⟨mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
        (hrange (Set.mem_range_self x)).1, rfl⟩
  let u := fun x => (F x).re
  let v := fun x => (F x).im
  have hu : ContDiff ℝ ∞ u := Complex.reCLM.contDiff.comp hf.1
  have hv : ContDiff ℝ ∞ v := Complex.imCLM.contDiff.comp hf.1
  obtain ⟨ha, wa⟩ := good u hu 1
  obtain ⟨hc, wc⟩ := good v hv 1
  obtain ⟨hd, wd⟩ := good v hv (-1)
  obtain ⟨he, we⟩ := good u hu (-1)
  refine ⟨piece u 1, piece u (-1), piece v 1, piece v (-1),
    ha, wa, he, we, hc, wc, hd, wd, ?_⟩
  funext x
  have diff (g : ℝ → ℝ) :
      piece g 1 x + (-1 : ℂ) * piece g (-1) x = (g x : ℂ) * (b x : ℂ) := by
    simp only [piece, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, diff]
  rw [← mul_assoc, ← add_mul, mul_comm Complex.I (v x : ℂ)]
  change F x = ((F x).re + ((F x).im : ℂ) * Complex.I) * (b x : ℂ)
  rw [Complex.re_add_im]
  by_cases hx : x ∈ tsupport F
  · rw [(hone x).mp hx, Complex.ofReal_one, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

#print axioms split

end Lemma14
end R36
end GoldbachBelowTwo.Hydra051.Independent
