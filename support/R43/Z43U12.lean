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
namespace Lemma12
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

open WitnessMove Paper39 P39

/-- Squaring the DI factor gives the denominator in the raw Fourier moment. -/
private theorem hol_weight {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (z : ℂ) :
    ‖(((n : ℝ) ^ (-(((k : ℝ) - 1) / 2)) : ℝ) : ℂ) * z‖ ^ 2 =
      ‖z‖ ^ 2 / (n : ℝ) ^ (k - 1) := by
  have h : 0 ≤ (n : ℝ) := (Nat.cast_pos.mpr hn).le
  have he : -(((k : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = -((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg h _), mul_pow,
    ← Real.rpow_mul_natCast h, he, Real.rpow_neg h, Real.rpow_natCast,
    div_eq_mul_inv, mul_comm]

/-- At the closed right endpoint of the dyadic band, the point mass reads
the BHM diagonal with the normalization of the p.150 coefficients. -/
theorem hol_delta (D : Original.Bases) (q : ℕ) [NeZero q] (T : ℝ) {n : ℕ} (hn : 0 < n) :
    R42.DuoR42.holSum D q T ((n : ℝ) / 2) (fun j => if j = n then 1 else 0) =
      4 * Real.pi * R42.QuadR42.hc q (D.atQ q).H T n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmem : n ∈ dyadic ((n : ℝ) / 2) := by
    rw [dyadic_ends n (by linarith : (1 : ℝ) / 2 ≤ (n : ℝ) / 2)]
    constructor <;> linarith
  rw [R42.DuoR42.hol_eq, R42.QuadR42.hc_eq (D.atQ q).area T hn,
    ← R18.Exchange.normalize (D.atQ q).H T hn]
  unfold R28.Lemma42.hol128 R18.Exchange.bhm
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hr, ek⟩ := Finset.mem_filter.mp hk
  have h2 := (Finset.mem_Icc.mp hr).1
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hs : slashH 1 k ((D.atQ q).H.form k i) = (D.atQ q).H.form k i := by
    funext z
    simp [slashH, ent]
  rw [Finset.sum_eq_single_of_mem n hmem]
  · simp only [ite_true, one_mul]
    rw [hs, hol_weight h2 hn]
    exact (B5.norm704 h2 ek hn ((D.atQ q).H.form k i)).symm
  · intro j _ hj
    simp only [ite_eq_right hj, zero_mul]

#print axioms hol_weight
#print axioms hol_delta

end Lemma12
end R43
end GoldbachBelowTwo.Hydra051.Independent
