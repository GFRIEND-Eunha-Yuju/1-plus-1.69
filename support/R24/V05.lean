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
namespace R24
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

namespace Unit05

/-- The nonzero locus of a single periodized test seed has relatively compact image
modulo Γ₀(q), for either cusp. -/
theorem seed_compact (q : ℕ) [NeZero q] {n : ℕ} (b : Bool) (hn : 0 < n)
    {F : ℝ → ℂ} (hf : FoldPairs.test F) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, Period21.series q n b F z ≠ 0 →
      ∃ γ : SL2R, InGamma0 q γ ∧ γ • z ∈ K := by
  obtain ⟨a, d, ha, _, hF⟩ := Norm22.band hf
  simp only [mul_one] at hF
  have hp : 0 < 2 * Real.pi * n := by positivity
  let J := Icc (a / (2 * Real.pi * n)) (d / (2 * Real.pi * n))
  let R := Complex.reProdIm (Icc (0 : ℝ) 1) J
  have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hpos : R ⊆ range UpperHalfPlane.coe := by
    intro w hw
    exact ⟨⟨w, (div_pos ha hp).trans_le (Complex.mem_reProdIm.mp hw).2.1⟩, rfl⟩
  have hc := UpperHalfPlane.isEmbedding_coe.isInducing.isCompact_preimage' hR hpos
  have hm : Continuous (fun w : ℍ => Period21.chart q b • w) := continuous_const_smul _
  refine ⟨_, hc.image hm, ?_⟩
  intro z hz
  let hσ := Period21.valid (q := q) b
  obtain ⟨i, hi⟩ : ∃ i : Cosets hσ, Period21.term q n b F i z ≠ 0 := by
    by_contra! he
    apply hz
    simp [Period21.series, he]
  have e : F (2 * Real.pi * n * (Cosets21.point i z).im) ≠ 0 := by
    intro he
    apply hi
    simp [Period21.term, Period21.shape, he]
  have hy : (Cosets21.point i z).im ∈ J := by
    unfold J
    rw [mem_Icc, div_le_iff₀ hp, le_div_iff₀ hp, mul_comm _ (2 * Real.pi * n)]
    exact hF e
  obtain ⟨k, hk, _⟩ := Piece06.existsUnique_T_zpow_re_mem_Ico (Cosets21.point i z)
  -- Tess22.acts composes the normalized translation with i.out.
  refine ⟨_, Tess22.acts hσ (i, k), Core22.piece hσ (i, k) z, ?_,
    (Tess22.act hσ (i, k) z).symm⟩
  refine Complex.mem_reProdIm.mpr ⟨Ico_subset_Icc_self hk, ?_⟩
  change (ModularGroup.T ^ k • Cosets21.point i z).im ∈ J
  rwa [Piece06.T_zpow_im]

#print axioms seed_compact

end Unit05
end R24
end GoldbachBelowTwo.Hydra051.Independent
