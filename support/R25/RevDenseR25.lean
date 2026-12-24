import ResidualR25
import MirrorR25
import Z25U22
import Z25U24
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
namespace RevDenseR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

open ResidualR25
theorem conj_error (x y w : ℂ) : ‖conj y + conj w - x‖^2 = ‖y+w-conj x‖^2 := by
  have t := Complex.norm_conj (y+w-conj x)
  rw [map_sub,map_add,starRingEnd_self_apply] at t
  rw [t]

theorem mirror_error (J : Incident q) (X Y : ℍ → ℂ) (b : ℝ → J.ι → ℂ) (S : Set ℝ) :
    (∫ z, ‖conj (Y z) + SpectrumR25.wave J (MirrorR25.flip b) (MirrorR25.rev S) z - X z‖^2 ∂areaAt q)
      = ∫ z, ‖Y z + SpectrumR25.wave J b S z - conj (X z)‖^2 ∂areaAt q := by
  apply integral_congr_ae
  filter_upwards with z
  rw [MirrorR25.wave_rev]
  exact conj_error _ _ _
theorem bound_flip {S : Set ℝ} (hs : SpectrumR25.segment S) (ho : S ⊆ SpectrumR25.side true) :
    SpectrumR25.segment (MirrorR25.rev S) ∧ MirrorR25.rev S ⊆ SpectrumR25.side false := by
  have h := Lemma24.pos_to_neg (S:=S) hs.1 hs.2 ho
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

set_option maxHeartbeats 120000 in
theorem flipped (hr : ResidualR25.residual A true (fun z => conj (X z))) :
    ResidualR25.residual A false X := by
  intro ε he
  unfold ResidualR25.residual at hr
  obtain ⟨Y,b,S,hy,hs,ho,hb,herr⟩ := hr ε he
  have h := bound_flip (S:=S) hs ho
  have hm (j : A.J.ι) : MemLp (fun t => MirrorR25.flip b t j) 2 volume :=
    Lemma22.flip_mem (fun t => b t j) (hb j)
  have hlim := (mirror_error A.J X Y b S).trans_lt herr
  exact ⟨(fun z => conj (Y z)), MirrorR25.flip b, MirrorR25.rev S, CuspR25.conjugate hy,
    h.1,h.2,hm,hlim⟩

#print axioms conj_error
#print axioms mirror_error
#print axioms bound_flip
#print axioms flipped
end RevDenseR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
