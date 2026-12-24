import V01
import V02
import V03
import V04
import V06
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
namespace Packet24
open Columns23 R18.ClassicalTrace Cell24
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]
def band (N : ℕ) : Measure ℝ := volume.restrict (Icc (-(N:ℝ)) N)
def D (C : Spatial.CuspBasis q) (X : ℍ → ℂ) (N : ℕ) (z : ℍ) :=
  ∑ i ∈ Finset.range N, conj (d C X i) * C.form i z
def U (J : Incident q) (X : ℍ → ℂ) (t : ℝ) (z : ℍ) :=
  ∑ j, conj (e J X t j) * J.E j z (spectral t)
def packet (C : Spatial.CuspBasis q) (J : Incident q) (X : ℍ → ℂ) (N : ℕ) (z : ℍ) :=
  D C X N z + (1 / (4 * Real.pi) : ℂ) * (∫ t, U J X t z ∂band N)
def Joint (J : Incident q) (X : ℍ → ℂ) : Prop :=
  ∀ j : J.ι, AEStronglyMeasurable
    (fun p : ℝ × ℍ => J.E j p.2 (spectral p.1) * conj (X p.2)) (volume.prod (areaAt q))
def LocalInt (J : Incident q) (X : ℍ → ℂ) : Prop :=
  ∀ N : ℕ, Integrable (fun p : ℝ × ℍ => U J X p.1 p.2 * conj (X p.2))
    ((band N).prod (areaAt q))
def Recovers (C : Spatial.CuspBasis q) (J : Incident q) (X : ℍ → ℂ) : Prop :=
  (∀ N, MemLp (packet C J X N) 2 (areaAt q)) ∧
    Tendsto (fun N => eLpNorm (packet C J X N - X) 2 (areaAt q)) atTop (𝓝 0)

theorem finite_area (q : ℕ) : SFinite (areaAt q) := by
  rw [Domain22.area]
  infer_instance

theorem finite_band (N : ℕ) : SFinite (band N) := by unfold band; infer_instance
attribute [local instance] finite_area finite_band

theorem measurable {J : Incident q} {X : ℍ → ℂ} (h : Joint J X) (j : J.ι) :
    AEStronglyMeasurable (fun t => e J X t j) volume :=
  Unit06.measurableCoeff _ (fun t z => J.E j z (spectral t)) X (h j)

theorem formula (A : Frame q true) {X : ℍ → ℂ} (hx : Space23.Good q X)
    (hm : Joint A.J X) (hi : LocalInt A.J X) (N : ℕ) :
    (∫ z, packet A.C A.J X N z * conj (X z) ∂areaAt q) =
      (Cut23.cut (d A.C X) (e A.J X) N : ℂ) ∧
    ∀ j, Integrable (fun t => ‖e A.J X t j‖^2) (band N) := by
  obtain ⟨idisc,hdisc⟩ := Unit02.discrete (areaAt q) X A.C.form (d A.C X)
    (fun i => hx.test _ (Part07.disc_reg A i).1 (Part07.disc_reg A i).2)
    (fun i => rfl) N
  have h := Unit04.ae_columns (areaAt q) X (fun t j z => A.J.E j z (spectral t))
    (e A.J X) (band N) (by
      rw [ae_all_iff]
      intro j
      apply ae_restrict_of_ae
      filter_upwards [Part06.eis_reg A j] with t ht
      exact hx.test _ ht.1 ht.2) (fun _ _ => rfl)
  obtain ⟨iu,hu,ha⟩ := Unit03.cont_pair (areaAt q) X (U A.J X) (band N)
    (fun t => ∑ j, ‖e A.J X t j‖^2) (hi N) h
  refine ⟨?_,Unit06.component_local _ _ (fun j => (measurable hm j).restrict) ha⟩
  simp only [packet,D,add_mul,mul_assoc (1 / (4 * Real.pi) : ℂ)]
  rw [integral_add idisc (iu.const_mul _),integral_const_mul,hdisc,hu]
  simp only [Cut23.cut,band,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]

theorem norm (A : Frame q true) {X : ℍ → ℂ} (hx : Space23.Good q X)
    (hm : Joint A.J X) (hi : LocalInt A.J X) (hl : Recovers A.C A.J X) :
    Parse23.exactNorm (d A.C X) (e A.J X) (Parse23.mass q X) := by
  refine Cut23.complete _ _ _ (measurable hm) (fun j N => (formula A hx hm hi N).2 j) ?_
  have t := Unit01.pairing_limit hx.two hl.1 hl.2
  simp_rw [fun N => (formula A hx hm hi N).1] at t
  simpa only [Complex.ofReal_re,Function.comp_def,Parse23.mass] using
    (Complex.continuous_re.tendsto _).comp t
#print axioms formula
#print axioms norm
end Packet24
end R24
end GoldbachBelowTwo.Hydra051.Independent
