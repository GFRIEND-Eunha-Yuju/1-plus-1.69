import PrimaryR35
import Z35U18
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
namespace R35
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
namespace SplitR35
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open SeedMeasure60 PairGcd60 ThetaBase60
set_option maxHeartbeats 500000

open HeatR35

theorem combine (J : Incident q) (l : J.ι) (r : Res q) (s : ℂ)
    (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ (x : Region) (t : ℝ), 1 ≤ t →
      ‖(ThetaBase60.pair r (z J l x)).g t - (ThetaBase60.pair r (z J l x)).g₀‖ ≤
        D * W x * t⁻¹ ^ 2) :
    ∃ A : ℝ, ∀ x, ‖HeatR33.U r (z J l x) s‖ ≤ A * W x := by
  obtain ⟨C,hC,hp⟩ := PrimaryR35.primary J l r
  apply major s r _ (B:=C+D)
  intro x
  have hn := zero_le_one.trans (large x)
  have h₂ : (1-s).re ≤ 1 := by rw [Complex.sub_re,Complex.one_re]; linarith
  let P := ThetaBase60.pair r (z J l x)
  rw [ThetaSplit60.Λ₀_split P rfl rfl,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (Lemma18.mellin (F:=fun t => P.f t - P.f₀) (mul_nonneg hC hn) (hp x) h₁)
    (Lemma18.mellin (F:=fun t => P.g t - P.g₀) (mul_nonneg hD hn) (hd x) h₂))

theorem spectral_line (t : ℝ) : (spectral t).re = 1/2 := by
  change ((1 / 2 : ℂ) + (t:ℂ) * Complex.I).re = _
  norm_num
#print axioms combine
#print axioms spectral_line
end SplitR35
end R35
end GoldbachBelowTwo.Hydra051.Independent
