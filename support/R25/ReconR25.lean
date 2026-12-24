import LowerR25
import UpperR25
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
namespace ReconR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

open PairR25
theorem norm_law (A : Frame q true) (hx : Space23.Good q X) (hk : Small24.Small q X)
    (h : ∀ o, SpectrumR25.OneSide A o) :
    Parse23.exactNorm (d A.C X) (e A.J X) (Parse23.mass q X) := by
  obtain ⟨hd,he,hu⟩ := UpperR25.upper A hx (fun o => (h o).1)
  have lo (o) := LowerR25.lower (h o).1 hx hd he ((h o).2 X hx hk)
  refine ⟨hd,he,le_antisymm ?_ hu⟩
  calc
    _ ≤ (total A X true + total A X false)/2 := by linarith only [lo true,lo false]
    _ = _ := by
      unfold PairR25.total
      rw [show SpectrumR25.side false = (SpectrumR25.side true)ᶜ from rfl,
        show ∀ r s t u : ℝ, (r + u*s + (r + u*t))/2 = r+u/2*(s+t) by intros; ring,
        integral_add_compl (side_meas true) (UpperR25.energy_all _ he), SpectrumR25.scale]
      rfl

theorem inversion (p : SpectrumR25.Spectral) : Adapt24.Inversion := by
  intro q _
  obtain ⟨A,h⟩ := p q
  exact ⟨A,fun X hx hk => UpperR25.rec_of_norm A hx (fun o => (h o).1) (norm_law A hx hk h)⟩

#print axioms norm_law
#print axioms inversion
end ReconR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
