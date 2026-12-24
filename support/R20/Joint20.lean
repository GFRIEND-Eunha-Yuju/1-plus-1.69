import R23
import R24
import Weight20
import Fourier20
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
namespace Joint20
open Weight20
def quad : Set (ℝ × ℝ) := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)

def pair (ν : ℂ) (B : ℝ → ℝ → ℂ) (u w : ℝ) : ℂ :=
  B u w * (besselK ν u * besselK ν w)

def raw (B : ℝ → ℝ → ℂ) (t : ℂ) : ℂ :=
  ∫ z : ℝ × ℝ, pair (Complex.I * t) B z.1 z.2 / (z.1:ℂ) / (z.2:ℂ)
    ∂(Weight20.pos.prod Weight20.pos)

theorem continuous_pair (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    ContinuousOn (fun z : ℝ × ℝ => pair ν (Heights19.packet g) z.1 z.2) quad := by
  intro z hz
  have hu : 0 < z.1 := hz.1
  have hw : 0 < z.2 := hz.2
  exact ((R23.continuous_packet g hg).continuousAt.mul
    (((R09.continuousAt_besselK ν hu).comp (f := Prod.fst) continuous_fst.continuousAt).mul
     ((R09.continuousAt_besselK ν hw).comp (f := Prod.snd) continuous_snd.continuousAt))).continuousWithinAt

theorem continuous_kernel (ν : ℂ) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    ContinuousOn (integrand ν g) quad := by
  have h1 : ContinuousOn (fun z : ℝ × ℝ => (z.1:ℂ)) quad :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn
  have h2 : ContinuousOn (fun z : ℝ × ℝ => (z.2:ℂ)) quad :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn
  exact ((continuous_pair ν hg).div h1 (fun z hz =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < z.1 from hz.1)))).div h2
    (fun z hz => Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < z.2 from hz.2)))

theorem absolute {ν : ℂ} (hv : |ν.re| ≤ 1) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    Integrable (integrand ν g) (Weight20.pos.prod Weight20.pos) := by
  obtain ⟨a,ha,hs⟩ := R22.exists_pos_le_of_four_ne_zero g hg
  obtain ⟨C,hC,hb⟩ := R22.exists_pos_norm_four_le g hg
  have m : MeasurableSet quad := measurableSet_Ioi.prod measurableSet_Ioi
  apply (Weight20.integrable_weight.const_mul (Weight20.factor a C)).mono'
  · rw [Weight20.pos,Measure.prod_restrict]
    exact (continuous_kernel ν hg).aestronglyMeasurable m
  · rw [Weight20.pos,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem m] with z hz
    exact Weight20.bound hv ha hC hs hb hz.1 hz.2

theorem strip_real (t : ℝ) : |(Complex.I * t).re| ≤ 1 := by simp

theorem strip_frame {q : ℕ} [NeZero q] (A : R18.ClassicalTrace.Frame q true) (i : ℕ) :
    |(Complex.I * A.t i).re| ≤ 1 := by
  rw [R18.P06.branch_eq_spec (A.eig i) (A.branchRe i) (A.branchIm i)]
  have h := (FoldPairs.EKBlock.strip_spec_pos (A.C.positive i)).1
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,abs_neg]
  linarith only [h]
#print axioms absolute
#print axioms strip_frame
/-- This is the genuine product measure in the two input heights, not
an iterated Mellin integral imposed by a choice of summation. -/
theorem pairing {t : ℂ} (ht : |(Complex.I * t).re| ≤ 1) {g : ℝ → ℂ}
    (hg : FoldPairs.test g) :
    raw (Heights19.packet g) t = Fourier20.localValue (Heights19.packet g) t :=
  R24.change_var (f := pair (Complex.I*t) (Heights19.packet g))
    (absolute ht hg) (continuous_pair _ hg)

theorem kernel {t : ℂ} (ht : |(Complex.I * t).re| ≤ 1) {g : ℝ → ℂ}
    (hg : FoldPairs.test g) :
    raw (Heights19.packet g) t =
    2 * ∫ x in Ioi (0:ℝ), besselK (2*Complex.I*t) x * g x / (x:ℂ) :=
  (pairing ht hg).trans (Fourier20.local_packet hg t)

open R18.ClassicalTrace
attribute [local instance] Incident.fin

theorem finite {q : ℕ} [NeZero q] (A : Frame q true) (h n : ℕ)
    {g : ℝ → ℂ} (hg : FoldPairs.test g) (N : ℕ) :
    Fourier20.cutoff A h n (raw (Heights19.packet g)) N =
      R18.ClassicalTrace.disc A true h n g N + R18.ClassicalTrace.eis A true h n g N := by
  refine Eq.trans ?_ (Fourier20.finite A h n hg N)
  unfold Fourier20.cutoff
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairing (strip_frame A i) hg]
  · refine congrArg (fun z : ℂ => (1/(4*Real.pi):ℂ)*z) ?_
    refine intervalIntegral.integral_congr fun t _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pairing (strip_real t) hg]

theorem spatial_limit (D : Original.Bases) (s : Journals.LargeSieve)
    (q : ℕ) [NeZero q] {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {g : ℝ → ℂ}
    (hg : FoldPairs.test g) :
    Tendsto (Fourier20.cutoff (Read19.row D q true) h n (raw (Heights19.packet g)))
      atTop (𝓝 (Moves.side (D q) (D.atQ q).H (D.atQ q).J true g h n)) :=
  (W16.disc_eis_limit D s q hh hn hg).congr'
    (Eventually.of_forall fun N => (finite (Read19.row D q true) h n hg N).symm)

#print axioms pairing
#print axioms kernel
#print axioms finite
#print axioms spatial_limit
end Joint20
end R20
end GoldbachBelowTwo.Hydra051.Independent
