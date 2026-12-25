import HydraSieve051
import P26OneBook255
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
variable {z h n : ℕ} {B D : Book} {b : Bool} {f : ℝ → ℂ} {C G δ : ℝ} {v : ℂ}
open Review207.Scalar216 (theta endpoint rate14 below_half)
open Audit255.Paper12 (lhs lhs_eq)

/- Fix one actual complete reference basis at each level, *before* every
   tolerance, width, vector or spectral parameter. No CommonRows is needed. -/
namespace Kuznetsov151
variable (tr : Kuznetsov151) (hz : 1 ≤ z)

def refM := (tr.source hz).choose
def refH := (tr.source hz).choose_spec.choose
def refBook := table (tr.refM hz) (tr.refH hz)

theorem refFrames : TwoM (tr.refBook hz) z ∧ Petersson (areaAt z) z (tr.refH hz) :=
  (tr.source hz).choose_spec.choose_spec

theorem basis : (tr.refBook hz).BasisAt z := (tr.refFrames hz).1.left.basis

theorem column : (tr.refBook hz).Right z :=
  fun i _ => ((tr.refFrames hz).1.right.read i).faithful

def family := (tr.refBook hz).fullList (tr.basis hz).discrete
def coeff (j : ℕ) : ℤ → ℂ := (tr.refBook hz).rho j (sigmaCusp z 1)

theorem onb : PeterssonONB z (tr.family hz) :=
  (tr.basis hz).canonical.full_onb (tr.basis hz).full

theorem di : SeriesDI z (tr.family hz) (tr.coeff hz) :=
  series_of_right (tr.basis hz) (tr.column hz)

/-- Only the actual exceptional rows in the reference list need the bound. -/
def Rows150 : Prop := ∀ z : ℕ, ∀ hz : 1 ≤ z, Bound150 (tr.refBook hz)

theorem rows_iff : tr.Rows150 ↔ Exceptional150 := by
  constructor
  · intro rows q hq a ha he u hu hn
    obtain ⟨i,hi⟩ := (realized_iff (tr.basis hq) ha).mp ⟨u,hu,hn⟩
    rw [← hi] at he ⊢
    exact rows q hq i he
  · intro ks q hq i hi
    have g := tr.basis hq
    exact ks q hq _ (g.pos i) hi _ (g.cusp i) (g.nz i)

/-- One numerical estimate for one actual list at one rescaled endpoint.
    R allows the unknown uniform implied constant in the X-window. -/
def One12 : Prop := ∀ ε : ℝ, 0 < ε → ∃ J R : ℝ, 0 < J ∧ 1 ≤ R ∧
    ∀ q : ℕ, ∀ hq : 1 ≤ q, ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      lhs (tr.family hq) (tr.coeff hq) (endpoint q N / R) a ≤ rate14 J ε q N * ‖a‖^2

theorem same_mass {D : Family} {r : ℕ → ℤ → ℂ} {N : ℝ}
    (h : PeterssonONB z D) (hs : SeriesDI z D r) (X : ℝ) (hn : 1/2 ≤ N) (a : Vector12 N) :
    lhs D r X a = lhs (tr.family hz) (tr.coeff hz) X a := by
  rw [lhs_eq D r X hn,lhs_eq _ _ X hn]
  exact (p26_series_mass hz (tr.basis hz) (tr.column hz) h hs X N _).trans
    (p26_series_mass hz (tr.basis hz) (tr.column hz) (tr.onb hz) (tr.di hz) X N _).symm

/-- For R ≥ 1 every row loses at most R, even if the rescaled endpoint is
    below 1. This is not a substitution of the largest exponent in X^θ. -/
theorem scaled_mass {N X R : ℝ} (a : Vector12 N) (hx : 0 < X) (hr : 1 ≤ R)
    (he : X ≤ endpoint z N) :
    lhs (tr.family hz) (tr.coeff hz) X a ≤
      R * lhs (tr.family hz) (tr.coeff hz) (endpoint z N / R) a := by
  have hp : 0 < R := one_pos.trans_le hr
  have ht : 0 < endpoint z N := hx.trans_le he
  unfold lhs
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  let t := 2 * Real.sqrt (1/4 - (tr.family hz).ev i)
  have tl : t ≤ 1 := by
    have h : theta ((tr.family hz).ev i) < 1/2 := below_half ((tr.basis hz).pos i)
    change 2 * theta ((tr.family hz).ev i) ≤ 1
    linarith
  have tu : R^t ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr tl
  calc
    X^t ≤ (R * (endpoint z N / R))^t := by
      rw [mul_div_cancel₀ _ hp.ne']
      exact Real.rpow_le_rpow hx.le he (by unfold t; positivity)
    _ = R^t * (endpoint z N / R)^t := Real.mul_rpow hp.le (div_nonneg ht.le hp.le)
    _ ≤ R * (endpoint z N / R)^t := mul_le_mul_of_nonneg_right tu (by positivity)

theorem one12_iff : tr.One12 ↔ P26Theorem12 := by
  constructor
  · intro h ε hε
    obtain ⟨J,R,hj,hr,H⟩ := h ε hε
    have hp : 0 < R := one_pos.trans_le hr
    refine ⟨R*J,1,mul_pos hp hj,one_pos,fun X hx N hn a q hq _ D ho r hs he => ?_⟩
    rw [one_mul] at he
    refine (tr.same_mass hq ho hs X hn a).trans_le ((tr.scaled_mass hq a hx hr he).trans ?_)
    refine (mul_le_mul_of_nonneg_left (H q hq N hn a) hp.le).trans_eq ?_
    unfold rate14
    ring
  · intro h ε hε
    obtain ⟨J,c,hj,hc,H⟩ := h ε hε
    refine ⟨J,p26Ratio c,hj,le_max_left _ _,fun q hq N hn a => ?_⟩
    obtain ⟨_,hx,he⟩ := p26_sample q N hc
    exact H _ hx N hn a q hq (cusp_one hq) _ (tr.onb hq) _ (tr.di hq) he
end Kuznetsov151

theorem integer_fixed (grh : StandardGRH) (hp : Page152) (bm : BM15)
    (ma : MaassExist) (ho : HoloExist) (tr : Kuznetsov151)
    (ks : tr.Rows150) (he : tr.One12) (s : Sieve153) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ N = p + r*q ∧
          r^100000000000000 ≤ q^69719243072854) :=
  integer_sieve grh hp bm (tr.one12_iff.mp he) ma ho (tr.rows_iff.mp ks) tr s

#check @integer_fixed
#print axioms Kuznetsov151.rows_iff
#print axioms Kuznetsov151.one12_iff
#print axioms integer_fixed
end GoldbachBelowTwo.Hydra051
