import Z30U01
import Z30U02
import Z30U03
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
namespace R30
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
namespace LocationR30
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

def label (i : Tile q) := (Fintype.equivFin J.ι) (P.e.symm i).1
def u (i : Tile q) (w : ℍ) := Real.log (w.im / (wid P i:ℝ)) / (2*Real.pi)
def panel (i : Tile q) := {z : ℍ | i.val⁻¹ • z ∈ ModularGroup.fdo}
def info (i : Tile q) (z : ℍ) : Base J.ι := (label P i,u P i (i.val⁻¹ • z))
structure Locator (P : Fans J) where
  r : ℍ → Base J.ι
  mr : Measurable r
  at_tile : ∀ (i : Tile q) (w : ℍ), w ∈ ModularGroup.fdo →
      r (i.val • w) = (label P i, u P i w)

theorem disjoint (i j : Tile q) (z : ℍ) (hi : z ∈ panel i) (hj : z ∈ panel j) : i = j := by
  exact Lemma01.interiors (w:=i.val⁻¹ • z) (v:=j.val⁻¹ • z)
    hi (ModularGroup.fdo_subset_fd hj) (by simp)

theorem locator : Nonempty (Locator P) := by
  obtain ⟨l,_⟩ := Lemma28.exists_cusp J 1
  have m (i : Tile q) : Measurable (fun z : ℍ => i.val⁻¹ • z) :=
    (continuous_const_smul ((i.val⁻¹ : SL(2,ℤ)) : GL (Fin 2) ℝ)).measurable
  have md (i : Tile q) : MeasurableSet (panel i) := Lemma02.measurableSet_fdo.preimage (m i)
  have mf (i : Tile q) : Measurable (info P i) := by
    refine measurable_const.prodMk ?_
    exact (((UpperHalfPlane.continuous_im.measurable.comp (m i)).div_const
      (wid P i:ℝ)).log).div_const _
  obtain ⟨r,mr,hr⟩ := Lemma03.glue panel md disjoint (info P) mf ((Fintype.equivFin J.ι) l,0)
  refine ⟨⟨r,mr,?_⟩⟩
  intro i w hw
  have hp : i.val • w ∈ panel i := by simpa only [panel,mem_setOf_eq,inv_smul_smul] using hw
  rw [hr i _ hp,info,inv_smul_smul]
#print axioms disjoint
#print axioms locator
end LocationR30
end R30
end GoldbachBelowTwo.Hydra051.Independent
