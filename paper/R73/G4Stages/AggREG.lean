import GoldbachBelowTwo.Sieve.BuchstabFunctions.Monotonicity
import GoldbachBelowTwo.Upper170.TreeStage5R2Even
import G4FirstFourStatement

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GoldbachBelowTwo.Upper170.TrackG.R165AggBridge

open Finset Sieve

structure SelectedCell where
  sOld : ℝ
  bOld : ℝ
  aNew : ℝ
  sNew : ℝ
  vMin : ℝ
  physicalV : ℝ

noncomputable def endpointScore (cell : SelectedCell) : ℝ :=
  cell.vMin * (buchstabF cBuchstab cell.bOld - buchstabF cBuchstab cell.aNew)

noncomputable def physicalScore (cell : SelectedCell) : ℝ :=
  cell.physicalV * (buchstabF cBuchstab cell.sOld - buchstabF cBuchstab cell.sNew)

/-- Forward cap separation suffices. No reverse cap inequality is used. -/
theorem endpointScore_le_physicalScore (cell : SelectedCell)
    (hVmin : 0 < cell.vMin) (hV : cell.vMin ≤ cell.physicalV)
    (hOld : 0 < cell.sOld) (hOldUpper : cell.sOld ≤ cell.bOld)
    (hSeparated : cell.bOld ≤ cell.aNew) (hNewLower : cell.aNew ≤ cell.sNew) :
    0 ≤ endpointScore cell ∧ endpointScore cell ≤ physicalScore cell := by
  have hBPos : 0 < cell.bOld := hOld.trans_le hOldUpper
  have hAPos : 0 < cell.aNew := hBPos.trans_le hSeparated
  have hNewPos : 0 < cell.sNew := hAPos.trans_le hNewLower
  have hEndpointNonneg :
      0 ≤ buchstabF cBuchstab cell.bOld - buchstabF cBuchstab cell.aNew :=
    sub_nonneg.mpr (buchstabF_antitoneOn cBuchstab_pos hBPos hAPos hSeparated)
  have hActualNonneg :
      0 ≤ buchstabF cBuchstab cell.sOld - buchstabF cBuchstab cell.sNew :=
    sub_nonneg.mpr (buchstabF_antitoneOn cBuchstab_pos hOld hNewPos
      (hOldUpper.trans hSeparated |>.trans hNewLower))
  have hDiff :
      buchstabF cBuchstab cell.bOld - buchstabF cBuchstab cell.aNew ≤
        buchstabF cBuchstab cell.sOld - buchstabF cBuchstab cell.sNew :=
    sub_le_sub
      (buchstabF_antitoneOn cBuchstab_pos hOld hBPos hOldUpper)
      (buchstabF_antitoneOn cBuchstab_pos hAPos hNewPos hNewLower)
  constructor
  · exact mul_nonneg hVmin.le hEndpointNonneg
  · calc
      endpointScore cell ≤ cell.vMin *
          (buchstabF cBuchstab cell.sOld - buchstabF cBuchstab cell.sNew) :=
        mul_le_mul_of_nonneg_left hDiff hVmin.le
      _ ≤ physicalScore cell := mul_le_mul_of_nonneg_right hV hActualNonneg

/-- Nonempty finite selected family with pairwise-disjoint physical cells. -/
structure SelectedFamily (ι κ : Type*) [DecidableEq ι] where
  indices : Finset ι
  nonempty : indices.Nonempty
  carrier : ι → Finset κ
  pairwiseDisjoint : Set.Pairwise (↑indices : Set ι)
    (fun i j ↦ Disjoint (carrier i) (carrier j))
  cell : ι → SelectedCell

/-- Sum the forward endpoint minorants over a pairwise-disjoint selected family. -/
theorem aggregate_endpoint_le_physical {ι κ : Type*} [DecidableEq ι]
    (family : SelectedFamily ι κ)
    (hCell : ∀ i ∈ family.indices,
      0 < (family.cell i).vMin ∧
      (family.cell i).vMin ≤ (family.cell i).physicalV ∧
      0 < (family.cell i).sOld ∧
      (family.cell i).sOld ≤ (family.cell i).bOld ∧
      (family.cell i).bOld ≤ (family.cell i).aNew ∧
      (family.cell i).aNew ≤ (family.cell i).sNew) :
    0 ≤ ∑ i ∈ family.indices, endpointScore (family.cell i) ∧
      (∑ i ∈ family.indices, endpointScore (family.cell i)) ≤
        ∑ i ∈ family.indices, physicalScore (family.cell i) := by
  constructor
  · apply sum_nonneg
    intro i hi
    exact (endpointScore_le_physicalScore (family.cell i)
      (hCell i hi).1 (hCell i hi).2.1 (hCell i hi).2.2.1
      (hCell i hi).2.2.2.1 (hCell i hi).2.2.2.2.1 (hCell i hi).2.2.2.2.2).1
  · apply sum_le_sum
    intro i hi
    exact (endpointScore_le_physicalScore (family.cell i)
      (hCell i hi).1 (hCell i hi).2.1 (hCell i hi).2.2.1
      (hCell i hi).2.2.2.1 (hCell i hi).2.2.2.2.1 (hCell i hi).2.2.2.2.2).2

/-- Exact β-reduction to the final rank-six consumer. The producer must provide the same-tree
identity/subsum inequality; the endpoint bridge itself assumes only forward cap inequalities. -/
theorem g4RankSixBound_of_aggregate {ι κ : Type*} [DecidableEq ι]
    (family : ℕ → SelectedFamily ι κ) (credit : ℝ)
    (hCell : ∀ N i, i ∈ (family N).indices →
      0 < ((family N).cell i).vMin ∧
      ((family N).cell i).vMin ≤ ((family N).cell i).physicalV ∧
      0 < ((family N).cell i).sOld ∧
      ((family N).cell i).sOld ≤ ((family N).cell i).bOld ∧
      ((family N).cell i).bOld ≤ ((family N).cell i).aNew ∧
      ((family N).cell i).aNew ≤ ((family N).cell i).sNew)
    (hSameTree : ∀ N,
      (∑ i ∈ (family N).indices, physicalScore ((family N).cell i)) ≤ g4SignedDrop 2 6 N)
    (hGross : ∃ cutoff : ℕ, ∀ N, cutoff ≤ N → Even N →
      credit * g4EulerScale N ≤ ∑ i ∈ (family N).indices, endpointScore ((family N).cell i)) :
    EvLowerEven (g4SignedDrop 2 6) credit g4EulerScale := by
  intro ε hε
  obtain ⟨cutoff, hGross⟩ := hGross
  refine ⟨cutoff, fun N hN hEven ↦ ?_⟩
  have hAgg := (aggregate_endpoint_le_physical (family N) (hCell N)).2
  have hScale : 0 ≤ g4EulerScale N := g4EulerScale_spec.1 N
  calc
    (credit - ε) * g4EulerScale N ≤ credit * g4EulerScale N := by
      exact mul_le_mul_of_nonneg_right (sub_le_self credit hε.le) hScale
    _ ≤ ∑ i ∈ (family N).indices, endpointScore ((family N).cell i) := hGross N hN hEven
    _ ≤ ∑ i ∈ (family N).indices, physicalScore ((family N).cell i) := hAgg
    _ ≤ g4SignedDrop 2 6 N := hSameTree N

/-- Frozen rank-six target in integer `10^-15` ticks. -/
def frozenRankSixTicks : ℕ := 7498788642322

/-- Already certified singleton receipt in integer `10^-15` ticks. -/
def certifiedSingletonTicks : ℕ := 2972

/-- Exact unfilled rank-six ticks after any list of further certified pair receipts. -/
def missingTicks (pairTicks : List ℕ) : ℕ :=
  frozenRankSixTicks - (certifiedSingletonTicks + pairTicks.sum)

/-- Necessary and sufficient condition for the singleton plus further pair receipts to fill the slot. -/
theorem fills_frozen_slot_iff (pairTicks : List ℕ) :
    missingTicks pairTicks = 0 ↔ frozenRankSixTicks ≤ certifiedSingletonTicks + pairTicks.sum := by
  simp [missingTicks, Nat.sub_eq_zero_iff_le]

/-- Exact closed form for `m` additional certified pairs each worth exactly `ticksPerPair` ticks. -/
theorem missingTicks_replicate (m ticksPerPair : ℕ) :
    missingTicks (List.replicate m ticksPerPair) =
      frozenRankSixTicks - (certifiedSingletonTicks + m * ticksPerPair) := by
  simp [missingTicks]

/-- Current exact residual after the sole certified singleton. -/
theorem current_residual : missingTicks [] = 7498788639350 := by
  norm_num [missingTicks, frozenRankSixTicks, certifiedSingletonTicks]

/-- Whole-tick form of the strict final G4 gate after audited rank-four and no-G8. -/
theorem fixed_gate_min_whole_ticks :
    (65523080454886 : ℤ) < (650801617444 - 1) + 64872278837444 ∧
      ¬ (65523080454886 : ℤ) < (650801617444 - 1) + 64872278837443 := by
  norm_num

#print axioms endpointScore_le_physicalScore
#print axioms aggregate_endpoint_le_physical
#print axioms g4RankSixBound_of_aggregate

end GoldbachBelowTwo.Upper170.TrackG.R165AggBridge
