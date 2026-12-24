import Energy21
import Projective21
import S21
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
namespace Seed21
open Tensors21 R18.ClassicalTrace

variable {q : ℕ} [NeZero q]

def leftBand (k : ℤ) (a b : ℝ) : Set ℝ :=
  Icc (a / Real.exp ((k:ℝ)+1)) (b / Real.exp ((k:ℝ)-1))

def rightBand (k : ℤ) : Set ℝ :=
  Icc (Real.exp ((k:ℝ)-2)) (Real.exp ((k:ℝ)+2))

/-- Separate one-column estimates. No mixed spectral equality is requested here. -/
def Caps (A : Frame q true) (n : ℕ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ k : ℤ,
    (∀ F : ℝ → ℂ, FoldPairs.test F → Function.support F ⊆ leftBand k a b →
      ∀ m : ℝ, 0 ≤ m → (∀ u, ‖F u‖ ≤ m) →
        Energy21.left A F (C * (1 + Real.exp k) * m ^ 2)) ∧
    (∀ H : ℝ → ℂ, FoldPairs.test H → Function.support H ⊆ rightBand k →
      (∀ w, ‖H w‖ ≤ 1) → Energy21.right A n H (D * (1 + Real.exp (-(k:ℝ)))))

/-- Rank-one identity restricted to products of independently chosen
compact height tests. No automorphic pairing is asserted without proof. -/
def Bilinear (A : Frame q true) (n : ℕ) : Prop :=
  ∀ F H : ℝ → ℂ, FoldPairs.test F → FoldPairs.test H →
    Energy21.paired A n F H = OrbitSum19.read q 1 n (fun u w => F u * H w)

theorem domination {A : Frame q true} {n : ℕ} (hh : Caps A n)
    {g : ℝ → ℂ} (hg : FoldPairs.test g) {M : Idx → ℝ}
    (hs : Summable fun i => Real.exp |(i.1:ℝ)| * M i)
    (hm : ∀ i u, ‖Tensors21.F g i u‖ ≤ M i) :
    ∃ W : Idx → ℝ, Summable W ∧ ∀ i, RankLimit21.finiteMass A n (RankLimit21.spatial g i) (W i) := by
  obtain ⟨a,b,ha,hab,hh'⟩ := Cell04.exists_mul_bounds_of_packet_ne_zero g hg
  obtain ⟨C,D,hC,hD,bds⟩ := hh a b ha hab
  refine ⟨_, hs.mul_left (4 * Real.pi * (2 * (1 + C) * (1 + D))), ?_⟩
  intro i
  have hn := (norm_nonneg _).trans (hm i 0)
  have l := (bds i.1).1 (Tensors21.F g i) (test_left hg i)
    (Box21.support_f (B := Heights19.packet g) (b := b) ha hh' i.1 i.2) (M i) hn (hm i)
  have r := (bds i.1).2 (Tensors21.H i) (test_right i)
    ((Cell02.support_H i.1 i.2).trans Ioo_subset_Icc_self) (Cell02.norm_H_le i.1 i.2)
  obtain ⟨u,v,w⟩ := Energy21.mass (by positivity) (by positivity) l r
  refine ⟨u,v,w.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left (Cell21.seed_sqrt_mul_le i.1 hC hD hn)
    (show 0 ≤ 4 * Real.pi by positivity)
  simpa only [mul_assoc] using h

theorem transfer {A : Frame q true} {n : ℕ} (hn : 0 < n)
    (c : Caps A n) (v : Bilinear A n) {g : ℝ → ℂ} (hg : FoldPairs.test g) :
    Tendsto (Fourier20.cutoff A 1 n (Joint20.raw (Heights19.packet g))) atTop
      (𝓝 (OrbitSum19.read q 1 n (Heights19.packet g))) := by
  obtain ⟨M,sm,w,f⟩ := Projective21.weights hg
  obtain ⟨W,hW,d⟩ := domination c hg w f
  apply RankLimit21.pairing A hn hg sm f hW d
  intro i
  exact (Energy21.value_eq A n (Tensors21.F g i) (Tensors21.H i)).trans
    (v _ _ (test_left hg i) (test_right i))

def Inputs (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n →
    Caps (Read19.row D q true) n ∧ Bilinear (Read19.row D q true) n

theorem negative (D : Original.Bases) (h : Inputs D) : Opposite20.Negative D := by
  intro q _ n hn g hg
  exact transfer hn (h q n hn).1 (h q n hn).2 hg

#print axioms domination
#print axioms transfer
#print axioms negative
end Seed21
end R21
end GoldbachBelowTwo.Hydra051.Independent
