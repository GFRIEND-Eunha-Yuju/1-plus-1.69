import GramR25
import Z25U01
import Z25U02
import Z25U10
import CuspPatch24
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
namespace R25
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
namespace UpperR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

open GramR25
theorem energy_all {ι : Type} [Fintype ι] (E : ℝ → ι → ℂ)
    (he : ∀ j, MemLp (fun t => E t j) 2 volume) :
    Integrable (SpectrumR25.energy E) :=
  integrable_finsetSum _ (f := fun j t => ‖E t j‖^2)
    (fun j _ => (he j).integrable_norm_pow (by norm_num))

theorem distance (A : Frame q true) (hx : Space23.Good q X)
    (ho : ∀ o, SpectrumR25.Orthogonal A o) (N : ℕ) :
    (∫ z, ‖Adapt24.partialSum A.C A.J X (W A hx) N z-X z‖^2 ∂areaAt q) ≤
      Parse23.mass q X - Window24.cut (d A.C X) (e A.J X) (W A hx) N := by
  obtain ⟨hy,hu⟩ := finite_bound A hx ho N
  rw [Lemma01.diff_energy hx.two hy,
    (Adapt24.formula A hx (W A hx) N (Trunc24.local_integral A hx N)).1,Complex.ofReal_re]
  unfold Parse23.mass at *
  linarith

theorem upper (A : Frame q true) (hx : Space23.Good q X) (ho : ∀ o, SpectrumR25.Orthogonal A o) :
    Summable (fun i => ‖d A.C X i‖^2) ∧ (∀ j, MemLp (fun t => e A.J X t j) 2 volume) ∧
    (∑' i, ‖d A.C X i‖^2) + 1/(4*Real.pi) * (∫ t:ℝ, ∑ j, ‖e A.J X t j‖^2) ≤
      Parse23.mass q X :=
  Lemma10.window_upper _ _ (W A hx) (Trunc24.cover A hx) _
    (Packet24.measurable (Spectral24.joint A hx))
    (fun j N => (Adapt24.formula A hx (W A hx) N (Trunc24.local_integral A hx N)).2 j)
    (fun N => sub_nonneg.mp (le_trans (integral_nonneg fun z => sq_nonneg _) (distance A hx ho N)))

theorem rec_of_norm (A : Frame q true) (hx : Space23.Good q X) (ho : ∀ o, SpectrumR25.Orthogonal A o)
    (hn : Parse23.exactNorm (d A.C X) (e A.J X) (Parse23.mass q X)) :
    Adapt24.Rec A X (W A hx) := by
  have hl : Tendsto (Window24.cut (d A.C X) (e A.J X) (W A hx)) atTop
      (𝓝 (Parse23.mass q X)) := by
    rw [hn.2.2]
    exact (Part14.tsum_norm_sq hn.1).add
      (((Trunc24.cover A hx).integral_tendsto_of_countably_generated
        (energy_all _ hn.2.1)).const_mul _)
  have hlim := hl.const_sub (Parse23.mass q X)
  rw [sub_self] at hlim
  refine ⟨fun N => (finite_bound A hx ho N).1, Lemma02.l2_limit
    (fun N => (finite_bound A hx ho N).1.sub hx.two) ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => integral_nonneg fun z => sq_nonneg _) (distance A hx ho)

#print axioms energy_all
#print axioms distance
#print axioms upper
#print axioms rec_of_norm
end UpperR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
