import S01
import S02
import S03
import S04
import S05
import Box21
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
namespace R21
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
namespace Tensors21
open Cellular21 Box21 R19.Heights19
abbrev Idx := ℤ × ℤ
def F (g : ℝ → ℂ) (i : Idx) := Cellular21.first (packet g) i.1 i.2
def H (i : Idx) := Cell02.H i.1 i.2
def atom (g : ℝ → ℂ) (i : Idx) (u w : ℝ) := F g i u * H i w

theorem window : Cellular21.Window Cell02.χ :=
  ⟨fun _ => Cell02.χ_eq_one, fun _ => Cell02.χ_eq_zero⟩

theorem seed_smooth {g : ℝ → ℂ} (hg : FoldPairs.test g) (k : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => Cellular21.seed (packet g) k z.1 z.2) :=
  Cell05.contDiff_eta_packet g hg (Cell01.contDiff_four g hg) k

theorem section_smooth {g : ℝ → ℂ} (hg : FoldPairs.test g) (u : ℝ) (k : ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (Cellular21.seed (packet g) k u) := by
  have d := (seed_smooth hg k).comp ((contDiff_const (c := u)).prodMk
    (contDiff_id (𝕜 := ℝ) (E := ℝ) (n := (⊤ : ℕ∞))))
  exact d

theorem test_left {g : ℝ → ℂ} (hg : FoldPairs.test g) (i : Idx) : FoldPairs.test (F g i) := by
  obtain ⟨a,b,ha,_,h⟩ := Cell04.exists_mul_bounds_of_packet_ne_zero g hg
  exact test_f (B := packet g) (b := b) ha h _ _
    (Cell03.contDiff_fourier_coeff _ (seed_smooth hg i.1) (seed_zero _ _) i.2)

theorem test_right (i : Idx) : FoldPairs.test (H i) := Cell02.test_H _ _

theorem continuous_atom {g : ℝ → ℂ} (hg : FoldPairs.test g) (i : Idx) :
    Continuous (fun z : ℝ × ℝ => atom g i z.1 z.2) :=
  ((test_left hg i).1.continuous.comp continuous_fst).mul
    ((test_right i).1.continuous.comp continuous_snd)

theorem band_right {g : ℝ → ℂ} (i : Idx) {u w : ℝ} (h : atom g i u w ≠ 0) :
    w ∈ Icc (Real.exp ((i.1:ℝ)-2)) (Real.exp ((i.1:ℝ)+2)) :=
  Ioo_subset_Icc_self (Cell02.support_H i.1 i.2 (mul_ne_zero_iff.mp h).2)

theorem gap {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    ∃ d : ℝ, 0 < d ∧ ∀ i u w, atom g i u w ≠ 0 → d ≤ u*w := by
  obtain ⟨a,b,ha,_,h⟩ := Cell04.exists_mul_bounds_of_packet_ne_zero g hg
  refine ⟨a / Real.exp 3, by positivity, ?_⟩
  intro i u w hn
  exact (box (B := packet g) (b := b) (k := i.1) (l := i.2) ha h
    (u := u) (mul_ne_zero_iff.mp hn).1 (band_right i hn)).1

theorem expansion {g : ℝ → ℂ} (hg : FoldPairs.test g) (u : ℝ) {w : ℝ} (hw : 0 < w) :
    HasSum (fun i : Idx => atom g i u w) (packet g u w) :=
  Cellular21.expansion window u hw (section_smooth hg u)

theorem bound {g : ℝ → ℂ} {C : Idx → ℝ} (h : ∀ i u, ‖F g i u‖ ≤ C i) (i : Idx) (u w : ℝ) :
    ‖atom g i u w‖ ≤ C i := by
  rw [atom,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Cell02.norm_H_le _ _ w)).trans (h i u)
#print axioms gap
#print axioms expansion
#print axioms test_left
#print axioms test_right
#print axioms continuous_atom
end Tensors21
end R21
end GoldbachBelowTwo.Hydra051.Independent
