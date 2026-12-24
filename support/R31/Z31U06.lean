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
namespace Lemma06

theorem positive_mem {f : ℝ → ℂ}
    (hf : ∀ n : ℕ, MemLp f 2 (volume.restrict (Set.Icc (((n : ℝ) + 1)⁻¹) (n + 1 : ℝ))))
    (hb : ∃ B : ℝ, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖f t‖ ≤ B)
    {S : Set ℝ} (hs : SpectrumR25.segment S) (hp : S ⊆ SpectrumR25.side true) :
    MemLp f 2 (volume.restrict S) := by
  let K (n : ℕ) := Set.Icc (((n : ℝ) + 1)⁻¹) (n + 1 : ℝ)
  have enlarge (x y : ℝ) (hx : 0 < x) :
      ∃ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ x ∧ y ≤ (n : ℝ) + 1 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max x⁻¹ y)
    have h : max x⁻¹ y < (n : ℝ) + 1 := hn.trans (lt_add_one _)
    exact ⟨n, (inv_lt_of_inv_lt₀ hx (lt_of_le_of_lt (le_max_left _ _) h)).le,
      (le_max_right _ _).trans h.le⟩
  obtain ⟨B, hB⟩ := hb
  have hU : {t : ℝ | ‖f t‖ ≤ B} ∈ 𝓝[>] (0 : ℝ) := hB
  obtain ⟨δ, hδ, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  -- Local L² on the countable cover supplies measurability even near zero.
  have hm : AEStronglyMeasurable f (volume.restrict (⋃ n, K n)) :=
    AEStronglyMeasurable.iUnion fun n ↦ (hf n).aestronglyMeasurable
  have hsub : Set.Ioo 0 δ ⊆ ⋃ n, K n := by
    intro t ht
    obtain ⟨n, hlo, hhi⟩ := enlarge t t ht.1
    exact Set.mem_iUnion.mpr ⟨n, hlo, hhi⟩
  have hnear : MemLp f 2 (volume.restrict (Set.Ioo 0 δ)) := by
    refine MemLp.of_bound (hm.mono_measure (Measure.restrict_mono hsub le_rfl)) B ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ hbound ht
  obtain ⟨N, hN⟩ := hs.2
  obtain ⟨n, hlo, hhi⟩ := enlarge δ N hδ
  have hcover : S ⊆ Set.Ioo 0 δ ∪ K n := by
    intro t ht
    rcases lt_or_ge t δ with hlt | hge
    · exact Or.inl ⟨hp ht, hlt⟩
    · exact Or.inr ⟨hlo.trans hge, (hN ht).2.trans hhi⟩
  exact (hnear.add_measure (hf n)).mono_measure
    ((Measure.restrict_mono hcover le_rfl).trans (Measure.restrict_union_le _ _))

#print axioms positive_mem

end Lemma06
end R31
end GoldbachBelowTwo.Hydra051.Independent
