import HeightR31
import BandGramR31
import MassR31
import AgreeR31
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
namespace PassR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 HeightR31 AgreeR31
variable (c : Cut A) (b : ℝ → A.J.ι → ℂ)
include c
theorem pass (hs : Band S) (hb : SpectrumR25.Sq S b) :
    MemLp (SpectrumR25.wave A.J b S) 2 (areaAt q) ∧
    (∫ z, ‖SpectrumR25.wave A.J b S z‖^2 ∂areaAt q) = SpectrumR25.factor * ∫ t in S, SpectrumR25.energy b t ∧
    (∀ i, (∫ z, A.C.form i z * conj (SpectrumR25.wave A.J b S z) ∂areaAt q) = 0) := by
  have hy := y_mem c b hs hb
  have ht := MassR31.mass c b hs hb
  have hc := NormLimitR26.nested hy ht (BandGramR31.nestedY c b hs hb)
  have ha : ∀ᵐ z ∂areaAt q, Tendsto (fun N => Y c b S N z) atTop (𝓝 (raw b S z)) := by
    filter_upwards [agree c b hs hb] with z hz
    exact (tendsto_const_nhds (x := raw b S z)).congr' (hz.mono fun _ he => he.symm)
  obtain ⟨hx,hl⟩ := R26.Lemma05.section_limit _ _ hy hc ha
  have hmass := tendsto_nhds_unique (NormLimitR26.norm_limit hx hy hl) ht
  refine ⟨hx.const_mul (SpectrumR25.factor : ℂ), ?_, ?_⟩
  · change (∫ z, ‖(SpectrumR25.factor : ℂ) * raw b S z‖^2 ∂areaAt q) = _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos SpectrumR25.pos,
      mul_pow, integral_const_mul, hmass]
    unfold SpectrumR25.factor
    field_simp [Real.pi_ne_zero]
  · intro i
    have ho := R26.Lemma09.orth_limit hx (R25.Lemma07.cusp_L2 A.C i) hy hl
      (BandGramR31.cuspY c b hs hb i)
    change (∫ z, A.C.form i z * conj ((SpectrumR25.factor : ℂ) * raw b S z) ∂areaAt q) = 0
    simp only [map_mul, mul_left_comm (A.C.form i _)
      (conj (SpectrumR25.factor : ℂ)), integral_const_mul, ho, mul_zero]

#print axioms pass
end PassR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
