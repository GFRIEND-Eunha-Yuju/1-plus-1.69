import BoundR43
import SelectedR42
import PhaseR42
import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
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
namespace R43
open R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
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
namespace GramR43
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open R11.H10 R11.Sampling R11.Moves
variable {h n : ℕ} {b : Bool} {f g : ℝ → ℂ}

open R28.Lemma42 R28.Lemma44 R42.QuadR42 R42.DuoR42



theorem form_ne (C : Spatial.CuspBasis q) (i : ℕ) : C.form i ≠ 0 := by
  intro h
  have a := C.gram i i
  simp [h] at a

theorem image_eq (D E : Original.Bases) (q : ℕ) [NeZero q] (K : ℝ) :
    (windowDI D q K).image (D q).ev = (windowDI E q K).image (E q).ev := by
  have inc (B G : Original.Bases) :
      (windowDI B q K).image (B q).ev ⊆ (windowDI G q K).image (G q).ev := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj⟩ := R37.Lemma19.eigenvalue_in_basis (G q) ((B q).eig i) (form_ne (B q) i)
    refine Finset.mem_image.mpr ⟨j,?_,hj⟩
    rw [mem_windowDI, hj]
    exact (mem_windowDI B q K i).mp hi
  exact Finset.Subset.antisymm (inc D E) (inc E D)

theorem gram (C D : Spatial.CuspBasis q) (a : ℝ) (h n : ℕ) :
    (∑' i : H17.Block C a, conj (H17.coeff C 1 i h) * H17.coeff C 1 i n) =
    ∑' i : H17.Block D a, conj (H17.coeff D 1 i h) * H17.coeff D 1 i n := by
  rcases Nat.eq_zero_or_pos h with rfl | u
  · simp [H17.coeff]
  rcases Nat.eq_zero_or_pos n with rfl | v
  · simp [H17.coeff]
  exact R16.M06.block_eq C D a (by exact_mod_cast u.ne') (by exact_mod_cast v.ne')

def energy (C : Spatial.CuspBasis q) (s : Finset ℕ) (b : ℕ → ℂ) (i : ℕ) : ℝ :=
  ‖∑ n ∈ s, b n * H17.coeff C 1 i n‖^2

theorem expand (C : Spatial.CuspBasis q) (s : Finset ℕ) (b : ℕ → ℂ) (a : ℝ) :
    ((∑' j : H17.Block C a, energy C s b j : ℝ) : ℂ) =
      ∑ h ∈ s, ∑ n ∈ s, conj (b h) * b n *
        ∑' j : H17.Block C a, conj (H17.coeff C 1 j h) * H17.coeff C 1 j n := by
  let : Fintype (H17.Block C a) := (H17.finite_block C a).fintype
  have sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  simp only [tsum_fintype,energy,Complex.ofReal_sum,sq,map_sum,map_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ac_rfl

theorem block_energy (C D : Spatial.CuspBasis q) (s : Finset ℕ) (b : ℕ → ℂ) (a : ℝ) :
    (∑' j : H17.Block C a, energy C s b j) =
      ∑' j : H17.Block D a, energy D s b j := by
  apply Complex.ofReal_injective
  rw [expand,expand]
  simp only [gram C D a]

#print axioms form_ne
#print axioms image_eq
#print axioms gram
#print axioms expand
#print axioms block_energy
end GramR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
