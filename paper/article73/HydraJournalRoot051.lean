import HydraFixed051
import CoreBMLevel209
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
namespace GoldbachBelowTwo.Hydra051
open Audit217
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals journal_iff_height)
namespace Kuznetsov151
variable (tr : Kuznetsov151)

/-- The four large-sieve and two point inequalities at a single choice of
    actual frames, the same frames as in Rows150 and One12. None of the
    constants may depend on the level, vector or spectral cutoff. -/
def One153 : Prop := ∀ δ : ℝ, 0 < δ → ∃ c : Costs, ∀ z : ℕ, ∀ hz : 1 ≤ z,
    let A := tr.refBook hz
    let w := (tr.refFrames hz).1
    Band26 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z z |c.ml| δ ∧
    Band26 (mc17 w.right.basis.discrete) (mW A) (rm17 A (sigmaCusp z 1) false) z 1 |c.mr| δ ∧
    Point27 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z c.mp δ ∧
    Band26 (hc17 A) (wh17 A) (rh17 A 1) z z |c.hl| δ ∧
    Band26 (hc17 A) (wh17 A) (rh17 A (sigmaCusp z 1)) z 1 |c.hr| δ ∧
    Point27 (hc17 A) (wh17 A) (rh17 A 1) z c.hp δ

/-- Direct isometries on complete spectral blocks, with the *same* constants.
    In particular the point laws are not being obtained from an estimate
    with the wrong n-dependence. -/
theorem one153_iff : tr.One153 ↔ Sieve153 := by
  constructor
  · intro s δ hδ
    obtain ⟨c,H⟩ := s δ hδ
    refine ⟨c,fun z hz U K w p => ?_⟩
    obtain ⟨ml,mr,mp,hl,hr,hp⟩ := H z hz
    have d := (tr.refFrames hz).1
    have a := p.frame (charts hz).1 U
    have b := p.frame (charts hz).2.1 U
    have l := (tr.refFrames hz).2.frame (charts hz).1 (tr.refM hz)
    have r := (tr.refFrames hz).2.frame (charts hz).2.1 (tr.refM hz)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro T ht N hn f
      exact (w.left.cap d.left T N f).trans_le (ml T ht N hn f)
    · intro T ht N hn f
      exact (w.right.cap d.right T N f).trans_le (mr T ht N hn f)
    · intro T ht n hn
      exact (w.left.point d.left T hn).trans_le (mp T ht n hn)
    · intro T ht N hn f
      exact (a.cap l T N f).trans_le (hl T ht N hn f)
    · intro T ht N hn f
      exact (b.cap r T N f).trans_le (hr T ht N hn f)
    · intro T ht n hn
      exact (a.point l T hn).trans_le (hp T ht n hn)
  · intro s δ hδ
    obtain ⟨c,H⟩ := s δ hδ
    exact ⟨c,fun z hz => H z hz (tr.refM hz) (tr.refH hz) (tr.refFrames hz).1 (tr.refFrames hz).2⟩
end Kuznetsov151

/-- Published inputs remain explicit. For the continuous spectrum use only
    the a.e. positive diagonal for each n, at a uniform price. No pointwise
    choice at t=0 and no mixed inequality are assumed. -/
theorem integer_journal051 (grh : StandardGRH) (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (ma : MaassExist) (ho : HoloExist) (tr : Kuznetsov151)
    (ks : tr.Rows150) (he : tr.One12) (s : tr.One153) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ N = p + r*q ∧
          r^100000000000000 ≤ q^69719243072854) :=
  integer_fixed grh hp (journal_iff_height.mpr bm) ma ho tr ks he (tr.one153_iff.mp s)

#check @integer_journal051
#print axioms Kuznetsov151.one153_iff
#print axioms integer_journal051
end GoldbachBelowTwo.Hydra051
