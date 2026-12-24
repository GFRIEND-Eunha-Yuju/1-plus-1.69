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
namespace R30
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
namespace Lemma04

theorem segments (f : ℝ → ℂ) (hm : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (hp : Function.Periodic f 1)
    (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (∑ k : Fin n, ∫ x in (-(1/2 : ℝ))..(1/2), f (a + ((k.val : ℝ) + x) / n) / (n : ℂ)) =
      ∫ x in (0 : ℝ)..1, f x := by
  obtain ⟨C, hC⟩ := hb
  have hi (u v : ℝ) : IntervalIntegrable f volume u v :=
    (intervalIntegrable_const (c := C)).mono_fun' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let b (k : ℕ) := a + ((k : ℝ) + -(1/2)) / n
  have hlast : b n = b 0 + 1 := by
    simp only [b, Nat.cast_zero, add_div, div_self hnR]
    ring
  calc
    _ = ∑ k ∈ Finset.range n, ∫ x in b k..b (k + 1), f x := by
      rw [Finset.sum_range (fun k ↦ ∫ x in b k..b (k + 1), f x)]
      refine Finset.sum_congr rfl ?_
      intro k _
      have hright : b (k.val + 1) = a + ((k.val : ℝ) + 1/2) / n := by
        simp only [b, Nat.cast_add, Nat.cast_one]
        ring
      rw [hright, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_add_left (fun y : ℝ ↦ f (a + y / n)) (k.val : ℝ),
        intervalIntegral.integral_comp_add_div f hnR a, Complex.real_smul,
        Complex.ofReal_natCast, mul_div_cancel_left₀ _ hnC]
    _ = ∫ x in b 0..b n, f x :=
      intervalIntegral.sum_integral_adjacent_intervals (a := b)
        (fun k _ ↦ hi _ _)
    _ = ∫ x in (0 : ℝ)..1, f x := by
      rw [hlast, hp.intervalIntegral_add_eq (b 0) 0, zero_add]

#print axioms segments

theorem ae_segments (P : ℝ → Prop) (hp : ∀ x, P (x + 1) ↔ P x)
    (n : ℕ) (hn : 0 < n) (a : ℝ)
    (h : ∀ k : Fin n, ∀ᵐ x ∂volume.restrict (Set.Ioo (-(1/2 : ℝ)) (1/2)),
      P (a + ((k.val : ℝ) + x) / n)) :
    ∀ᵐ x ∂CollarR26.dx, P x := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have per : Function.Periodic P 1 := fun x ↦ propext (hp x)
  -- Pull all charts back at once. Half-open cells handle the boundary points.
  have hall : ∀ᵐ x : ℝ ∂volume, ∀ j : ℤ, ∀ k : Fin n,
      (n : ℝ) * (x - a) - j ∈ Ico (-(1/2 : ℝ)) (1/2) →
      P (a + ((k.val : ℝ) + ((n : ℝ) * (x - a) - j)) / n) := by
    refine ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ ?_
    have hk := h k
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ico, ae_restrict_iff' measurableSet_Ico] at hk
    exact (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hnR).ae
        ((measurePreserving_sub_right volume (j : ℝ)).quasiMeasurePreserving.ae hk))
  unfold CollarR26.dx
  apply ae_restrict_of_ae
  filter_upwards [hall] with x hx
  let y := (n : ℝ) * (x - a)
  let j : ℤ := ⌊y + 1/2⌋
  have hj : y - j ∈ Ico (-(1/2 : ℝ)) (1/2) := by
    dsimp only [j, mem_Ico]
    constructor
    · linarith [Int.floor_le (y + 1/2)]
    · linarith [Int.lt_floor_add_one (y + 1/2)]
  -- Reduce the cell index modulo n and remove the integer period.
  have hr := Int.emod_nonneg j hnZ.ne'
  let k : Fin n := ⟨(j % (n : ℤ)).toNat, (Int.toNat_lt hr).mpr (Int.emod_lt_of_pos j hnZ)⟩
  let q := j / (n : ℤ)
  have hdiv : (k.val : ℝ) + (n : ℝ) * (q : ℝ) = (j : ℝ) := by
    have hz : (k.val : ℤ) + (n : ℤ) * q = j := by
      dsimp only [k, q]
      rw [Int.toNat_of_nonneg hr, Int.emod_add_mul_ediv]
    exact_mod_cast hz
  have he : a + ((k.val : ℝ) + ((n : ℝ) * (x - a) - j)) / n = x - (q : ℝ) * 1 := by
    rw [← hdiv]
    field_simp
    ring
  have hh := hx j k hj
  rw [he, per.sub_int_mul_eq] at hh
  exact hh

#print axioms ae_segments

end Lemma04
end R30
end GoldbachBelowTwo.Hydra051.Independent
