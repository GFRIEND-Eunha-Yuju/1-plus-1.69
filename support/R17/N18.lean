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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace N18

def seed (m n : ℤ) (F ρ : ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  eAdd ((m : ℝ) * p.1) * F p.2.1 * eAdd ((n : ℝ) * p.2.2) * ρ p.2.2

theorem contDiff_seed (m n : ℤ) {F ρ : ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (seed m n F ρ) := by
  have he : ContDiff ℝ (⊤ : ℕ∞) eAdd := by
    have hc : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    unfold eAdd
    exact (contDiff_const.mul hc).cexp
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2) := contDiff_snd
  have hm := he.comp (contDiff_const.mul contDiff_fst :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ (m : ℝ) * p.1))
  have hn := he.comp (contDiff_const.mul hp.snd :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ (n : ℝ) * p.2.2))
  exact ((hm.mul (hF.comp hp.fst)).mul hn).mul (hρ.comp hp.snd)

theorem tsupport_seed_subset (m n : ℤ) (F ρ : ℝ → ℂ) :
    tsupport (seed m n F ρ) ⊆ Prod.snd ⁻¹' (tsupport F ×ˢ tsupport ρ) := by
  refine closure_minimal ?_ (((isClosed_tsupport F).prod (isClosed_tsupport ρ)).preimage
    continuous_snd)
  intro p hp
  change seed m n F ρ p ≠ 0 at hp
  refine ⟨subset_tsupport F ?_, subset_tsupport ρ ?_⟩
  · intro h
    exact hp (by simp [seed, h])
  · intro h
    exact hp (by simp [seed, h])

theorem isCompact_tsupport_seed_inter (m n : ℤ) {F ρ : ℝ → ℂ}
    (hF : HasCompactSupport F) (hρ : HasCompactSupport ρ) :
    IsCompact (tsupport (seed m n F ρ) ∩ {p | p.1 ∈ Set.Icc 0 1}) := by
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (hF.isCompact.prod hρ.isCompact)
  refine hK.of_isClosed_subset ((isClosed_tsupport _).inter
    (isClosed_Icc.preimage continuous_fst)) ?_
  exact fun _ hp ↦ ⟨hp.2, tsupport_seed_subset m n F ρ hp.1⟩

theorem periodic_seed_fst (m n : ℤ) (F ρ : ℝ → ℂ) (y z : ℝ) :
    Function.Periodic (fun x ↦ seed m n F ρ (x, y, z)) 1 := by
  intro x
  simp only [seed, mul_add, mul_one, Kl.eAdd_add, HoloAL.eAdd_intCast]

theorem periodic_seed (m n : ℤ) (F ρ : ℝ → ℂ) :
    Function.Periodic (seed m n F ρ) (1, 0, 0) := by
  rintro ⟨x, y, z⟩
  change seed m n F ρ (x + 1, y + 0, z + 0) = seed m n F ρ (x, y, z)
  rw [add_zero, add_zero]
  exact periodic_seed_fst m n F ρ y z x

#print axioms contDiff_seed
#print axioms tsupport_seed_subset
#print axioms isCompact_tsupport_seed_inter
#print axioms periodic_seed_fst
#print axioms periodic_seed

end N18
end R17
end GoldbachBelowTwo.Hydra051.Independent
