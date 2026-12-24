import DecayEdgeR27
import FrontR27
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
namespace R27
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
namespace NormalizeR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open EdgeR27 AtlasR27 VolumeR27 DecayEdgeR27
theorem cancel (N : ℕ) : (DecayEdgeR27.scale N : ℂ) * (Real.exp (Real.pi*N) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul]
  unfold DecayEdgeR27.scale level
  rw [← Real.exp_add,show -(2*Real.pi*(N:ℝ))/2 + Real.pi*N = 0 from by ring, Real.exp_zero,
     Complex.ofReal_one]
theorem norm_err (J : Incident q) (F : ℍ → ℂ) (P : Scattering J.ι)
    (j l : J.ι) (t : ℝ) (N : ℕ) (x : ℝ) :
    ‖bdy J F l N x - FluxR26.boundary P j l N t‖ =
      DecayEdgeR27.scale N * ‖F (OrbitR27.point J ((Fintype.equivFin J.ι) l,(N:ℝ)) x) -
        avg0 P j t ((Fintype.equivFin J.ι) l,(N:ℝ))‖ := by
  simp only [OrbitR27.point,avg0,Equiv.symm_apply_apply,ConstantR27.wave0]
  have hn : ‖(DecayEdgeR27.scale N : ℂ)‖ = DecayEdgeR27.scale N := by
    unfold DecayEdgeR27.scale
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [← hn,← norm_mul, mul_sub,← mul_assoc (DecayEdgeR27.scale N : ℂ) (Real.exp _ : ℂ),
    cancel,one_mul]
  rfl
#print axioms norm_err
end NormalizeR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
