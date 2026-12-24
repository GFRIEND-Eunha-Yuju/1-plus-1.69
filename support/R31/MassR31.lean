import HeightR31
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
namespace MassR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 HeightR31
variable (c : Cut A) (b : ℝ → A.J.ι → ℂ)
theorem mass (hs : Band S) (hb : SpectrumR25.Sq S b) :
    Tendsto (fun N => ∫ z, ‖Y c b S N z‖^2 ∂areaAt q) atTop
      (𝓝 (2 * Real.pi * ∫ t in S, SpectrumR25.energy b t)) := by
  have lim (j k : A.J.ι) : Tendsto
      (fun N => ∫ z, C c b S N j z * conj (C c b S N k z) ∂areaAt q) atTop
      (𝓝 (delta j k * (2*(Real.pi:ℂ) * ↑(∫ t in S, ‖b t j‖^2)))) := by
    refine (IntegratedR26.limit c.P j k hs b hb).congr' ?_
    filter_upwards [c.identity S hs] with N hn
    exact (ColumnR26.pair hs.seg (c.columns S hs N j) (c.columns S hs N k)
      (hb j) (hb k) (hn N le_rfl j k)).symm
  have L := tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_finsetSum Finset.univ fun k _ => lim j k
  have ht : Tendsto
      (fun N => (↑(∫ z, ‖Y c b S N z‖^2 ∂areaAt q) : ℂ)) atTop
      (𝓝 (↑(2 * Real.pi * ∫ t in S, SpectrumR25.energy b t) : ℂ)) := by
    have hi (j : A.J.ι) : IntegrableOn (fun t => ‖b t j‖^2) S :=
      (hb j).integrable_norm_pow (by norm_num)
    simp only [delta, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at L
    unfold SpectrumR25.energy
    rw [integral_finsetSum Finset.univ (f := fun j t => ‖b t j‖^2) (fun j _ => hi j)]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
    refine L.congr' (Eventually.of_forall fun N => ?_)
    exact (R26.Lemma18.square_sum _ _ (c_mem c b hs hb N)).symm
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp ht

#print axioms mass
end MassR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
