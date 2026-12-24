import Finish8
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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace F01

open Paper39 WitnessMove

/-- Both original Point bounds on the same level, chosen before height and frequency. -/
def Fixed (s : R7.Published.Sieve) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M H : ℝ, ∀ q : ℕ, ∀ [NeZero q],
    let A := R7.fixed (R7.classical_large (R7.Published.unpack s)) q
    ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, 0 < n →
    (∑ i ∈ mc17 (A.S.base A.H).discrete N, (n:ℝ) * ‖A.S.F.rhoW i 1 n‖^2 /
      (Complex.cosh (Real.pi * A.S.t i)).re) ≤ M * B3.majorant q n N d ∧
    (∑ i ∈ hc17 (table A.S.F A.H) N, ((i.1.val-1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (A.H.form i.1.val i.2)) /
          holoScale i.1.val n‖^2 * n) ≤ H * B3.majorant q n N d

/-- Transfer at the original closed window, inside the quantifiers for both constants. -/
theorem fixed_iff (s : R7.Published.Sieve) : R6.Sources.Point ↔ Fixed s := by
  unfold R6.Sources.Point Fixed
  refine forall_congr' fun d => imp_congr_right fun _ =>
    exists_congr fun M => exists_congr fun H => ?_
  constructor
  · intro p q hq A N hN n hn
    obtain ⟨S,K,area,x,y⟩ := p q N hN n hn
    constructor
    · have b : AtM (table S.F K) q 1 :=
        ⟨S.base K, fun i => S.exp.read ((S.base K).pos i) K⟩
      have e := B4.rotate (Article5.atI A.toPair) b N hn
      change B4.moment A.S.F.ev A.S.F.form (mc17 (A.S.base A.H).discrete N) n =
        B4.moment S.F.ev S.F.form (mc17 (S.base K).discrete N) n at e
      simp only [B4.moment, fun i => A.S.sample A.H i hn, fun i => S.sample K i hn] at e
      simp only [Sources.cosh_param] at x ⊢
      exact e.trans_le x
    · have hp := NeZero.pos q
      have eq (F : Maa) (L : HolData) (hL : B2.AreaHol q L) :
          B5.qMoment A.H N n = 4 * Real.pi *
            (∑ i ∈ hc17 (table F L) N, ((i.1.val-1).factorial : ℝ) *
              ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (L.form i.1.val i.2)) /
                holoScale i.1.val n‖^2 * n) := by
        have pL := B2.hol_of_area hL
        rw [B5.invariant hp (B2.hol_of_area A.area) pL N hn, ← B5.sum_eq hp pL N hn,
          bhmPoint72 F L, Audit236.point]
        apply congrArg ((4 * Real.pi) * ·)
        refine Finset.sum_congr rfl fun i _ => ?_
        have hs : slashH 1 i.1.val (L.form i.1.val i.2) = L.form i.1.val i.2 := by
          funext z
          simp [slashH,ent]
        simp only [rh17,wh17,table,psiQ,Int.toNat_natCast,hs]
      exact (mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity)
        ((eq A.S.F A.H A.area).symm.trans (eq S.F K area))).trans_le y
  · intro p q hq N hN n hn
    let A := R7.fixed (R7.classical_large (R7.Published.unpack s)) q
    exact ⟨A.S, A.H, A.area, p q N hN n hn⟩

#print axioms fixed_iff
end F01
end R9
end GoldbachBelowTwo.Hydra051.Independent
