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

namespace Cell06

/-- Tannery's theorem for a spectral series with prescribed sums. -/
theorem tendsto_spectral_dominated {ι : Type*} [Countable ι]
    {Z : ι → ℕ → ℂ} {L : ι → ℂ} {G : ℕ → ℂ} {g : ℂ}
    (hlim : ∀ i, Tendsto (Z i) atTop (𝓝 (L i)))
    (hG : ∀ N, HasSum (fun i ↦ Z i N) (G N)) (hg : HasSum L g)
    (hdom : ∃ b : ι → ℝ, Summable b ∧ ∀ i N, ‖Z i N‖ ≤ b i) :
    Tendsto G atTop (𝓝 g) := by
  obtain ⟨b, hb, hle⟩ := hdom
  have hsum : (fun N ↦ ∑' i, Z i N) = G := funext fun N ↦ (hG N).tsum_eq
  rw [← hsum, ← hg.tsum_eq]
  exact tendsto_tsum_of_dominated_convergence (f := fun N i ↦ Z i N) (g := L)
    hb hlim (Eventually.of_forall fun N i ↦ hle i N)

/-- Absolute summability identifies the sum on pairs with the prescribed iterated sum. -/
theorem hasSum_of_iterated {F : ℤ × ℤ → ℂ} {R : ℤ → ℂ} {s : ℂ}
    {B : ℤ × ℤ → ℝ} (hB : Summable B) (hle : ∀ p, ‖F p‖ ≤ B p)
    (hrow : ∀ k, HasSum (fun l ↦ F (k, l)) (R k)) (hout : HasSum R s) :
    HasSum F s := by
  have hf : Summable F := hB.of_norm_bounded hle
  exact hf.hasSum_iff.mpr ((hf.hasSum.prod_fiberwise hrow).unique hout)

section Iterated

variable {Z : ℤ × ℤ → ℕ → ℂ} {L : ℤ × ℤ → ℂ} {G : ℕ → ℂ} {g : ℂ}
    {R : ℤ → ℕ → ℂ} {r : ℤ → ℂ} {b d : ℤ → ℝ}
    (hlim : ∀ p, Tendsto (Z p) atTop (𝓝 (L p)))
    (hrow : ∀ N k, HasSum (fun l ↦ Z (k, l) N) (R k N))
    (hout : ∀ N, HasSum (fun k ↦ R k N) (G N))
    (hrowL : ∀ k, HasSum (fun l ↦ L (k, l)) (r k)) (houtL : HasSum r g)
    (hb : Summable b) (hd : Summable d) (hb0 : ∀ k, 0 ≤ b k) (hd0 : ∀ l, 0 ≤ d l)
    (hle : ∀ k l N, ‖Z (k, l) N‖ ≤ b k * d l)

include hlim hrow hout hrowL houtL hb hd hb0 hd0 hle

/-- A single product majorant suffices for the sums at every stage and at the limit. -/
theorem hasSum_spectral_iterated :
    (∀ N, HasSum (fun p ↦ Z p N) (G N)) ∧ HasSum L g := by
  have hB : Summable (fun p : ℤ × ℤ ↦ b p.1 * d p.2) := hb.mul_of_nonneg hd hb0 hd0
  constructor
  · intro N
    exact hasSum_of_iterated hB (fun p ↦ hle p.1 p.2 N) (hrow N) (hout N)
  · refine hasSum_of_iterated hB (fun p ↦ ?_) hrowL houtL
    exact le_of_tendsto (hlim p).norm (Eventually.of_forall (hle p.1 p.2))

/-- A dominated limit for iterated spectral sums, with the second coordinate summed first. -/
theorem tendsto_spectral_iterated : Tendsto G atTop (𝓝 g) := by
  obtain ⟨hG, hg⟩ :=
    hasSum_spectral_iterated hlim hrow hout hrowL houtL hb hd hb0 hd0 hle
  exact tendsto_spectral_dominated hlim hG hg
    ⟨fun p ↦ b p.1 * d p.2, hb.mul_of_nonneg hd hb0 hd0, fun p ↦ hle p.1 p.2⟩

end Iterated

#print axioms tendsto_spectral_dominated
#print axioms hasSum_of_iterated
#print axioms hasSum_spectral_iterated
#print axioms tendsto_spectral_iterated

end Cell06
end R21
end GoldbachBelowTwo.Hydra051.Independent
