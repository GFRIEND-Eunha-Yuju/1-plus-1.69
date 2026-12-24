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
namespace Lemma02
/-- The interval has length half its right endpoint, giving half the right limit. -/
lemma average (g : ℝ → ℂ) (c : ℂ) (hc : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 c))
    (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0))
    (hi : ∀ n, IntegrableOn g (Set.Ioc (d n / 2) (d n))) :
    Tendsto (fun n ↦ (d n : ℂ)⁻¹ * ∫ t in Set.Ioc (d n / 2) (d n), g t)
      atTop (𝓝 (c / 2)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hnear : {t : ℝ | dist (g t) c < ε} ∈ 𝓝[>] (0 : ℝ) :=
    Metric.tendsto_nhds.mp hc ε hε
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  change 0 < u at hu
  filter_upwards [ht.eventually (gt_mem_nhds hu)] with n hn
  have hμ : volume (Set.Ioc (d n / 2) (d n)) < ⊤ := measure_Ioc_lt_top
  have hlen : volume.real (Set.Ioc (d n / 2) (d n)) = d n / 2 := by
    rw [Real.volume_real_Ioc_of_le (half_le_self (hd n).le)]
    ring
  have hconst : (d n : ℂ)⁻¹ * (∫ _t in Set.Ioc (d n / 2) (d n), c) = c / 2 := by
    have hne : (d n : ℂ) ≠ 0 := by exact_mod_cast (hd n).ne'
    rw [setIntegral_const, hlen, Complex.real_smul]
    push_cast
    field_simp
  have hbound : ∀ t ∈ Set.Ioc (d n / 2) (d n), ‖g t - c‖ ≤ ε := by
    intro t h
    have hdist : dist (g t) c < ε := hsub ⟨(half_pos (hd n)).trans h.1, h.2.trans hn.le⟩
    simpa only [dist_eq_norm] using hdist.le
  have ic : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc (d n / 2) (d n)) :=
    integrableOn_const hμ.ne
  rw [dist_eq_norm, ← hconst, ← mul_sub, ← integral_sub (hi n) ic, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd n), inv_mul_lt_iff₀ (hd n)]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hμ hbound) ?_
  rw [hlen]
  linarith [mul_pos (hd n) hε]

#print axioms average

end Lemma02
end R31
end GoldbachBelowTwo.Hydra051.Independent
