import SeriesR28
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
namespace R28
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
namespace Lemma42
open SeriesR28 EKLimit

open WitnessMove Paper39 P39 R9.Original

/-- The closed DI spectral window, with one index per basis vector. -/
def windowDI (D : Bases) (q : ℕ) [NeZero q] (K : ℝ) : Finset ℕ :=
  ((D q).rows.cut ⌈K⌉₊).filter fun i ↦ ‖spec ((D q).ev i)‖ ≤ K

theorem mem_windowDI (D : Bases) (q : ℕ) [NeZero q] (K : ℝ) (i : ℕ) :
    i ∈ windowDI D q K ↔ ‖spec ((D q).ev i)‖ ≤ K := by
  rw [windowDI, Finset.mem_filter, Spatial.Roster.cut, Set.Finite.mem_toFinset]
  exact ⟨And.right, fun h ↦ ⟨h.trans (Nat.le_ceil K), h⟩⟩

theorem exceptionalDI (D : Bases) (q : ℕ) [NeZero q] {K : ℝ} (hK : 1 ≤ K)
    (i : ℕ) (hi : (D q).ev i < 1/4) :
    let t := spec ((D q).ev i)
    i ∈ windowDI D q K ∧ 0 < ‖t‖ ∧ ‖t‖ < 1/2 ∧
      Complex.cosh (Real.pi * t) = (Real.cos (Real.pi * ‖t‖) : ℂ) ∧
      0 < (Complex.cosh (Real.pi * t)).re := by
  obtain ⟨hp, hl, hw, hc⟩ := G15.exceptional ((D q).positive i) hi (spec_sq _) hK
  exact ⟨(mem_windowDI D q K i).mpr hw, hp, hl, hc,
    (G15.cosh_real ((D q).positive i) (spec_sq _)).2⟩

abbrev MomentDI := ∀ (q : ℕ) [NeZero q], ℝ → ℝ → (ℕ → ℂ) → ℝ

/-- DI (1.28) at the identity scaling of infinity. -/
def hol128 (D : Bases) : MomentDI := fun q _ K N a ↦
  let H := (D.atQ q).H
  ∑ k ∈ (Finset.Icc 2 ⌊K⌋₊).filter Even,
    ((k-1).factorial : ℝ) / (4*Real.pi)^(k-1) *
    ∑ j : Fin (H.dim k),
      ‖∑ n ∈ dyadic N, a n * (((n:ℝ)^(-(((k:ℝ)-1)/2)) : ℝ) : ℂ) *
        PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH 1 k (H.form k j)))‖^2

/-- DI (1.29), converting positive W coefficients to the square-root-y K convention. -/
def maass129 (D : Bases) : MomentDI := fun q _ K N a ↦
  ∑ i ∈ windowDI D q K, ‖∑ n ∈ dyadic N, a n *
    ((D.atQ q).S.F.rhoW i 1 n * (2 * (Real.sqrt (n:ℝ) : ℂ)))‖^2 /
      (Complex.cosh (Real.pi * spec ((D q).ev i))).re

def costDI (ε : ℝ) (q : ℕ) (K N : ℝ) (a : ℕ → ℂ) : ℝ :=
  (K^2 + N^(1+ε)/(q:ℝ)) * ∑ n ∈ dyadic N, ‖a n‖^2

def EstimateDI (F : MomentDI) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q],
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ, F q K N a ≤ C * costDI ε q K N a

def JointDI (D : Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q],
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
      hol128 D q K N a ≤ C * costDI ε q K N a ∧
      maass129 D q K N a ≤ C * costDI ε q K N a

theorem joint_iff_split (D : Bases) :
    JointDI D ↔ EstimateDI (hol128 D) ∧ EstimateDI (maass129 D) := by
  constructor
  · intro h
    constructor
    · intro ε he
      obtain ⟨C, _, b⟩ := h ε he
      exact ⟨C, fun q _ K hk N hn a ↦ (b q K hk N hn a).1⟩
    · intro ε he
      obtain ⟨C, _, b⟩ := h ε he
      exact ⟨C, fun q _ K hk N hn a ↦ (b q K hk N hn a).2⟩
  · rintro ⟨h, m⟩ ε he
    obtain ⟨Ch, H⟩ := h ε he
    obtain ⟨Cm, M⟩ := m ε he
    refine ⟨max 0 (max Ch Cm), le_max_left _ _, ?_⟩
    intro q _ K hk N hn a
    have hn0 : 0 ≤ N := by linarith
    have hp : 0 ≤ costDI ε q K N a := by unfold costDI; positivity
    exact ⟨(H q K hk N hn a).trans (mul_le_mul_of_nonneg_right
      ((le_max_left Ch Cm).trans (le_max_right _ _)) hp),
      (M q K hk N hn a).trans (mul_le_mul_of_nonneg_right
      ((le_max_right Ch Cm).trans (le_max_right _ _)) hp)⟩

/-- From the two real-height bounds at infinity to the R18 integer tests. -/
theorem infinity_of_joint (D : Bases) (h : JointDI D) : Rotate.Infinity D := by
  intro ε he
  obtain ⟨C, hc, b⟩ := h ε he
  refine ⟨C, hc, ?_⟩
  intro q _ m hm N hn a _
  have hk : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hw : windowDI D q (m:ℝ) = (D q).rows.cut m := by
    ext i
    rw [mem_windowDI, Spatial.Roster.cut, Set.Finite.mem_toFinset]
    rfl
  obtain ⟨H, M⟩ := b q m hk N hn a
  unfold maass129 at M
  rw [hw] at M
  rw [G17.price, Spatial.Roster.numeric, G17.hol_eq hk, G17.maass_eq D q 1]
  exact ⟨H, M⟩

/-- Recover real heights and arbitrary tests, then retain only the identity chart. -/
theorem infinity_iff_split (D : Bases) :
    Rotate.Infinity D ↔ EstimateDI (hol128 D) ∧ EstimateDI (maass129 D) := by
  refine ⟨?_, fun h ↦ infinity_of_joint D ((joint_iff_split D).mpr h)⟩
  intro s
  obtain ⟨h, m⟩ := (Rotate.theorem2 D).mpr s
  constructor
  · intro ε he
    obtain ⟨C, H⟩ := h ε he
    refine ⟨C, ?_⟩
    intro q _ K hk N hn a
    have b := H q 1 (.inl rfl) K hk N hn a
    dsimp only at b
    rw [G17.frequencies hn] at b
    exact b
  · intro ε he
    obtain ⟨C, M⟩ := m ε he
    refine ⟨C, ?_⟩
    intro q _ K hk N hn a
    have b := M q 1 (.inl rfl) K hk N hn a (windowDI D q K) (mem_windowDI D q K)
    dsimp only at b
    rw [G17.frequencies hn] at b
    exact b

theorem sieveInfty_iff_split :
    Mixed18.SieveInfty ↔ ∃ D : Bases, EstimateDI (hol128 D) ∧ EstimateDI (maass129 D) :=
  exists_congr infinity_iff_split

theorem sieveInfty_iff_joint : Mixed18.SieveInfty ↔ ∃ D : Bases, JointDI D :=
  sieveInfty_iff_split.trans (exists_congr fun D ↦ (joint_iff_split D).symm)

theorem sieveInfty_of_split (D : Bases) (h : EstimateDI (hol128 D))
    (m : EstimateDI (maass129 D)) : Mixed18.SieveInfty :=
  ⟨D, infinity_of_joint D ((joint_iff_split D).mpr ⟨h, m⟩)⟩

#print axioms mem_windowDI
#print axioms exceptionalDI
#print axioms joint_iff_split
#print axioms infinity_of_joint
#print axioms infinity_iff_split
#print axioms sieveInfty_iff_split
#print axioms sieveInfty_iff_joint
#print axioms sieveInfty_of_split

end Lemma42
end R28
end GoldbachBelowTwo.Hydra051.Independent
