import Ranges15
import Sieve15
import L11
import L12
import L14
import L15
import L17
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
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Ranges
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open WitnessMove Paper39 P39
variable {q n N : ℕ} {ε : ℝ}

theorem high_bound (D : Original.Bases) (s : Rotate.Infinity D) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ), 1 ≤ N → ∀ n : ℕ, 0 < n →
      high q N n ε →
        M D q N n ≤ 3/8*C*(N:ℝ)^2 ∧ H D q N n ≤ 3/(8*Real.pi)*C*(N:ℝ)^2 := by
  obtain ⟨C,hC,e⟩ := s ε he
  refine ⟨C,hC,?_⟩
  intro q _ N hN n hn d
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨nrm,supp⟩ := L14.delta_half hn
  have t := e q N hN ((n:ℝ)/2) (by linarith) _ supp
  rw [Spatial.Roster.numeric,nrm,one_pow,mul_one] at t
  have g := L14.diagonal_le_three_halves (Nat.cast_nonneg n) hq he.le
    (T:=(N:ℝ)) (by simpa only [high,p,mul_comm ((N:ℝ)^2)] using d)
  have l := mul_le_mul_of_nonneg_left g hC
  have ma : 4 * M D q N n ≤ C * (3/2 * (N:ℝ)^2) :=
    (L11.maass_diagonal D q N hN n hn).symm.le.trans (t.2.trans l)
  have ho : 4 * Real.pi * H D q N n ≤ C * (3/2 * (N:ℝ)^2) :=
    (L12.holSum_delta (D.atQ q).H (D.atQ q).S.F N hN n hn).symm.le.trans (t.1.trans l)
  refine ⟨by linarith only [ma], ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 8*Real.pi)]
  linarith only [ho]

theorem cost_m (hq : 0 < q) (hn : 0 < n) (hN : 1 ≤ N) (he : 0 < ε)
    (low : p q N ≤ m q n) : BM q N n ε ≤ T q N n ε :=
  L15.maass_le_majorant hq hn hN he low

theorem cost_h (hq : 0 < q) (hn : 0 < n) (hN : 1 ≤ N) (he : 0 < ε)
    (low : p q N ≤ h q n) : BH q N n ε ≤ T q N n ε :=
  L15.hol_le_majorant hq hn hN he low

theorem price_m (hq : 0 < q) (hn : 0 < n) (hN : 1 ≤ N) (he : 0 < ε)
    (large : m q n ≤ p q N) : T q N n ε ≤ 2 * BM q N n ε := by
  have d := L17.majorant_le_maass he hq hn hN
    ((show Real.sqrt (q.gcd n) * (n:ℝ)^(9/32:ℝ) ≤ (N:ℝ)^2*q from large).trans_eq (mul_comm _ _))
  simpa only [T,BM,mul_assoc] using d

theorem price_h (hq : 0 < q) (hn : 0 < n) (hN : 1 ≤ N) (he : 0 < ε)
    (large : h q n ≤ p q N) : T q N n ε ≤ 2 * BH q N n ε := by
  have d := L17.majorant_le_hol he hq hn hN
    ((show Real.sqrt (q.gcd n) * Real.sqrt n ≤ (N:ℝ)^2*q from large).trans_eq (mul_comm _ _))
  simpa only [T,BH,mul_assoc] using d

#print axioms high_bound
#print axioms price_m
#print axioms price_h
end Ranges
end R15
end GoldbachBelowTwo.Hydra051.Independent
