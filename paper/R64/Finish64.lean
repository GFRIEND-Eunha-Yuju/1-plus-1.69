import Budget64
import Candidate64
import Explicit64
import R64A04
import R64A08
import R64A09
import R64A11
import R64A12
import R64A13
import R64A14
import R64A15
import R64A16

/-! All inequalities in progress are unconditional for sufficiently large even N.
The count and integer conclusions below have explicit residual hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Finish64
open Filter Finset Sift Tables Base59
variable {N : ℕ}

theorem progress : ∀ᶠ N : ℕ in atTop, Even N →
    62.147104524651 * H N + 5.3207547 * Third58.refund N < Budget64.S N ∧
    Joint.Pooled N 1.788849708069 ∧
    Budget64.available N < Budget64.balance N ∧
    0.58940477912397 * H N < ((BQ19.positive N).card:ℝ) ∧
    0.733295504823556199231940 * H N < Base60.charge N ∧
    Shift59.shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card:ℝ) <
      1.11617067931 * H N ∧
    (OffDiagonal.count N:ℝ) ≤ 5.253438408687352014 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold, R64A08.eventual] with N hb hn hh he
  exact ⟨Pool64.full hn he hb,Pool64.pooled hn he hb,Budget64.more hn he hb,
    Candidate64.candidates hn he hb,R64A03.lower hn he hb,R64A04.signed_cap hn he hb,(hh he).1⟩

/-- A choice of sufficient bounds, made separately for each N. -/
def Relief (N : ℕ) : Prop :=
  Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 62.147042618006 * H N ∨
  Shift59.shiftedNet N 0.2945 ≤ 0.733293518652061199231940 * H N ∨
  ((active N 3).card:ℝ) + ((active N 4).card:ℝ) ≤ 0.58940133986597 * H N ∨
  0.2772 * (∑ t ∈ R64A07.pairs N,
      V04.restricted N Sift.ordinary (R64A07.window N t) (t.1*t.2)) +
      0.188455 * ((active N 4).card:ℝ) + R64A06.bill N 0.089 / 3 ≤
      0.1633820514108474245 * H N ∨
  0.410869567041288800768060 * H N ≤
      (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) +
        ∑ j ∈ Icc 5 9, R64A16.rankCost N j ∨
  (1/10^98 ≤ Budget64.available N ∧ Joint.Groups N (Budget64.available N))

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) (h : Relief N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h|h|⟨h,g⟩
  · exact Pool64.count hn he hb h
  · exact R64A03.count hn he hb h (by norm_num [Band59.index,b170])
  · exact Candidate64.count hn he hb h
  · exact Candidate64.panel_count hn he hb h
  · apply R64A03.count hn he hb _ (by norm_num [Band59.index,b170])
    linarith only [R64A16.rank_window hn he hb,h]
  · exact Budget64.count hn he hb h g

theorem eventual_count (h : ∀ᶠ N : ℕ in atTop, Even N → Relief N) :
    ∀ᶠ N : ℕ in atTop, Even N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold, h] with N hb hn hh he
  exact count hn he hb (hh he)

def Printed : Prop := ∀ N, Even N → threshold ≤ N → Explicit64.Cut N ∧ Relief N

theorem printed_count (h : Printed) : Statement312 := by
  intro n he hn
  obtain ⟨hc,hr⟩ := h n he hn
  exact count hn he (Explicit64.from_cut hn hc) hr

theorem printed_integer (h : Printed) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (printed_count h) N he hn

#print axioms progress
#print axioms eventual_count
#print axioms printed_count
#print axioms printed_integer
end Article169.Finish64
