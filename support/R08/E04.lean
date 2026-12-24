import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E04

variable {q n h : ℕ} [NeZero q]

/-- Conjugation reverses the horizontal frequency, including on exceptional rows. -/
private theorem mode_bar (u : ℍ → ℂ) (w : ℍ) (m : ℤ) :
    Z216.Fold.Print.T17.mode (lineAt (bar u) w) m =
      conj (Z216.Fold.Print.T17.mode (lineAt u w) (-m)) := by
  unfold Z216.Fold.Print.T17.mode
  rw [← bar_interval]
  simp only [lineAt, bar, map_mul, bar_e, Int.cast_neg, neg_neg, neg_mul]

/-- Recover the positive W coefficient of the conjugate form by projection at the
height selected for the positive mode. No parity or rowwise sign symmetry is used. -/
theorem conjugate_sample (S : Bare q) (H : HolData) (i : ℕ) (hn : 0 < n) :
    B4.rhoInfinity (S.F.ev i) (bar (S.F.form i)) n =
      conj (S.F.rhoW i 1 (-(n : ℤ))) := by
  have a : AtM (table S.F H) q 1 :=
    ⟨S.base H, fun j => S.exp.read ((S.base H).pos j) H⟩
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn.ne'
  have hw : ∃ w, Z216.Fold.Print.T17.radial (spec (S.F.ev i)) n w ≠ 0 :=
    a.radial_ne i hn'
  have hp := (a.read i).project hw.choose (-(n : ℤ))
  simp only [table, one_smul, Int.natAbs_neg, Int.natAbs_natCast] at hp
  have hr : conj (Z216.Fold.Print.T17.radial (spec (S.F.ev i)) (-(n : ℤ)) hw.choose) =
      Z216.Fold.Print.T17.radial (spec (S.F.ev i)) n hw.choose := by
    simp only [Z216.Fold.Print.T17.radial, neg_eq_zero, ite_eq_right hn', Int.cast_neg,
      abs_neg, map_mul, Complex.conj_ofReal, K_real]
  have hd : (2 : ℂ) * (Real.sqrt n : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [B4.rhoInfinity, sampleDI, dite_eq_left hw, mode_bar, hp, map_mul, hr,
    mul_div_cancel_right₀ _ hw.choose_spec, map_mul, map_mul, map_ofNat,
    Complex.conj_ofReal, mul_div_cancel_right₀ _ hd]

/-- Sign reversal acts on the whole basis, preserving the complete spectral window. -/
theorem signed_moment (S : Bare q) (H : HolData) (b : Bool) (hn : 0 < n)
    (T : ℝ) :
    B4.moment S.F.ev (fun i => orient b (S.F.form i)) (mc17 (S.base H).discrete T) n =
      ∑ i ∈ mc17 (S.base H).discrete T,
        mWeight (S.F.ev i) * n * ‖S.F.rhoW i 1 (Review101.idx b n)‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  have e : ‖B4.rhoInfinity (S.F.ev i) (orient b (S.F.form i)) n‖ =
      ‖S.F.rhoW i 1 (Review101.idx b n)‖ := by
    cases b
    · exact congrArg norm (S.sample H i hn)
    · exact (congrArg norm (conjugate_sample S H i hn)).trans (Complex.norm_conj _)
  rw [e, (B4.cosh_weight (a := S.F.ev i) (S.rows.positive i)).1, div_eq_mul_inv, inv_inv]
  ring

/-- The same constant works for both signs and all positive frequencies,
with the original DI cost at the right endpoint of (n/2,n]. -/
theorem signed_spike (s : Sieve) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (q : ℕ) [NeZero q] (S : Bare q) (H : HolData) (b : Bool)
      (n : ℕ), 0 < n → ∀ T : ℝ, 1 ≤ T →
      (∑ i ∈ mc17 (S.base H).discrete T, mWeight (S.F.ev i) * n *
        ‖S.F.rhoW i 1 (Review101.idx b n)‖ ^ 2) ≤
        M * (T ^ 2 + ((n : ℝ) / 2) ^ (1 + ε) / q) := by
  let t := selected (classical_large (unpack s))
  obtain ⟨M, hM, spike⟩ := B4.spike_bound t he
  refine ⟨M, hM, ?_⟩
  intro q hq S H b n hn T hT
  have base := S.base H
  have onb := base.canonical.full_onb (base.full.turn b)
  obtain ⟨I, cut, eq⟩ := B4.transport t onb hT hn
  have hi : I = mc17 base.discrete T := by
    ext i
    exact (cut i).trans (mc17_iff base.discrete (base.pos i) hT).symm
  subst I
  rw [← signed_moment S H b hn T]
  exact eq.symm.trans_le (spike q T hT n hn)

/-- Absorb the fixed frequency term using only T ≥ 1. -/
theorem discrete_bound (s : Sieve) (S : Bare q) (H : HolData) :
    DiscreteBound (S.base H).discrete := by
  obtain ⟨M, hM, bound⟩ := signed_spike s (ε := 1) one_pos
  intro b n hn
  let A := ((n : ℝ) / 2) ^ (1 + (1 : ℝ)) / q
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨M * (1 + A), ?_⟩
  intro T hT
  have hsq : 1 ≤ T ^ 2 := by nlinarith only [hT]
  calc
    _ ≤ M * (T ^ 2 + A) := bound q S H b n hn T hT
    _ ≤ M * (T ^ 2 + A * T ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (le_mul_of_one_le_right hA hsq) _) hM.le
    _ = _ := by ring

/-- At infinity, for either sign and every strictly positive frequency. -/
theorem disc_estimate (s : Sieve) (S : Bare q) (b : Bool) (hn : 0 < n) :
    DiscEstimate S.F b n := by
  obtain ⟨H, _⟩ := R6.holomorphic (q := q)
  exact disk_bound (S.base H).pos (discrete_bound s S H) b n hn

/-- The discrete part of FDiagonal on the given Bare rows. -/
theorem discrete (s : Sieve) (S : Bare q) (hh : 0 < h) :
    DiscEstimate S.F false h ∧ ∀ j : ℕ, DiscEstimate S.F true (j + 1) :=
  ⟨disc_estimate s S false hh, fun j => disc_estimate s S true (Nat.succ_pos j)⟩

#print axioms conjugate_sample
#print axioms signed_moment
#print axioms signed_spike
#print axioms discrete_bound
#print axioms disc_estimate
#print axioms discrete
#check @discrete
end E04
end R8
end GoldbachBelowTwo.Hydra051.Independent
