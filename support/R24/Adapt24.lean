import Window24
import Trunc24
import Local24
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
namespace Adapt24
open Packet24 Columns23 R18.ClassicalTrace Cell24
attribute [local instance] Incident.fin finite_area
variable {q : ℕ} [NeZero q]
def partialSum (C : Spatial.CuspBasis q) (J : Incident q) (X : ℍ → ℂ) (S : ℕ → Set ℝ)
    (N : ℕ) (z : ℍ) :=
  Packet24.D C X N z + (1 / (4 * Real.pi) : ℂ) * (∫ t in S N, Packet24.U J X t z)

def Rec (A : Frame q true) (X : ℍ → ℂ) (S : ℕ → Set ℝ) : Prop :=
  (∀ N, MemLp (partialSum A.C A.J X S N) 2 (areaAt q)) ∧
    Tendsto (fun N => eLpNorm (partialSum A.C A.J X S N - X) 2 (areaAt q)) atTop (𝓝 0)

theorem formula (A : Frame q true) {X : ℍ → ℂ} (hx : Space23.Good q X)
    (S : ℕ → Set ℝ) (N : ℕ)
    (hi : Integrable (Trunc24.product A.J X) ((volume.restrict (S N)).prod (areaAt q))) :
    (∫ z, partialSum A.C A.J X S N z * conj (X z) ∂areaAt q) =
      (Window24.cut (d A.C X) (e A.J X) S N : ℂ) ∧
    ∀ j, Integrable (fun t => ‖e A.J X t j‖^2) (volume.restrict (S N)) := by
  have hm := Spectral24.joint A hx
  obtain ⟨idisc,hdisc⟩ := Unit02.discrete (areaAt q) X A.C.form (d A.C X)
    (fun i => hx.test _ (Part07.disc_reg A i).1 (Part07.disc_reg A i).2)
    (fun i => rfl) N
  have h := Unit04.ae_columns (areaAt q) X (fun t j z => A.J.E j z (spectral t))
    (e A.J X) (volume.restrict (S N)) (by
      rw [ae_all_iff]
      intro j
      apply ae_restrict_of_ae
      filter_upwards [Part06.eis_reg A j] with t ht
      exact hx.test _ ht.1 ht.2) (fun _ _ => rfl)
  obtain ⟨iu,hu,ha⟩ := Unit03.cont_pair (areaAt q) X (Packet24.U A.J X) (volume.restrict (S N))
    (fun t => ∑ j, ‖e A.J X t j‖^2) hi h
  refine ⟨?_,Unit06.component_local _ _ (fun j => (Packet24.measurable hm j).restrict) ha⟩
  simp only [partialSum,Packet24.D,add_mul,mul_assoc (1 / (4 * Real.pi) : ℂ)]
  rw [integral_add idisc (iu.const_mul _),integral_const_mul,hdisc,hu]
  simp only [Window24.cut,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]


theorem norm (A : Frame q true) {X : ℍ → ℂ} (hx : Space23.Good q X)
    (hl : Rec A X (Trunc24.window A hx)) :
    Parse23.exactNorm (d A.C X) (e A.J X) (Parse23.mass q X) := by
  have f := fun N => formula A hx (Trunc24.window A hx) N (Trunc24.local_integral A hx N)
  refine Window24.complete _ _ _ (Trunc24.cover A hx) _
    (Packet24.measurable (Spectral24.joint A hx)) (fun j N => (f N).2 j) ?_
  have t := Unit01.pairing_limit hx.two hl.1 hl.2
  simp_rw [fun N => (f N).1] at t
  simpa only [Complex.ofReal_re,Function.comp_def,Parse23.mass] using
    (Complex.continuous_re.tendsto _).comp t
#print axioms formula
#print axioms norm
def Inversion : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ A : Frame q true,
    ∀ X : ℍ → ℂ, ∀ hx : Space23.Good q X, Small24.Small q X →
        Rec A X (Trunc24.window A hx)

theorem local_norm (d : Inversion) : Local24.LocalLaw := by
  intro q _
  obtain ⟨A,r⟩ := d q
  exact ⟨A.C,A.J,fun X hx hk => norm A hx (r X hx hk)⟩

theorem minus (d : Inversion) : Frames21.Row true :=
  Local24.minus (local_norm d)
#print axioms local_norm
#print axioms minus
end Adapt24
end R24
end GoldbachBelowTwo.Hydra051.Independent
