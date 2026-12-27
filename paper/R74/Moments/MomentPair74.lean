import MomentRange74
import R74PairGrid

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Article169.MomentPair74
open Filter Finset Real Sift Charge55
variable {N : ℕ}

-- The four-pair estimate changes the pair terms fixed by the ten-price model.
theorem pooled : ∀ᶠ N : ℕ in atTop, Even N →
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.627828987382673562 := by
  filter_upwards [R74PairGrid.eventual] with N h he
  exact ⟨(h he).2.2.1, (h he).2.2.2⟩

def allowance (N : ℕ) : ℝ :=
  65.04541559034849001138 * H N + 3.169811299999 * R70A12.markedErr N +
  35.7946184 * R74PairGrid.unused N

def adjustment (N : ℕ) : ℝ :=
  (232.190749692 - 55.9693683265151958491167262140640071610207185495416) *
    (H N / log N) + 469.11068400000018 * totalErr N

-- Peak66.pending has already subtracted the refund and a larger logarithmic term.
theorem budget_iff (N : ℕ) :
    Sharp54.bill N + 469.11068400000018 * totalErr N ≤
      65.04541559034849001138 * H N + R74PairGrid.bonus N ↔
    Peak66.pending N + adjustment N ≤ allowance N := by
  unfold Peak66.pending R74PairGrid.bonus allowance adjustment
  constructor <;> intro h <;> linarith only [h]

theorem count_of_budget (hn : threshold ≤ N) (he : Even N)
    (h : Peak66.pending N + adjustment N ≤ allowance N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) :=
  R74PairGrid.count_of_bill hn he ((budget_iff N).mpr h)

-- Substitute only a proved lower bound for the refund.
theorem count_of_moments (hn : threshold ≤ N) (he : Even N)
    (h : Sharp54.bill N - 5.3207547 * MomentPool74.credit N -
         232.190749692 * (H N / log N) + adjustment N ≤ allowance N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  apply count_of_budget hn he
  have hc : MomentPool74.credit N ≤ Third58.refund N := R64A01.refund_floor hn
  unfold Peak66.pending
  linarith only [hc, h]

theorem count_of_pending (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Peak66.pending N ≤ 65.04541559034849001137 * H N) :
    (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  apply count_of_budget hn he
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hl : H N / log N ≤ H N / 10^240 :=
    div_le_div_of_nonneg_left hp.le (by positivity) (K15.huge hn)
  unfold adjustment allowance
  linarith only [h, hp, hm, hl, Band55.small_error hn hb, R74PairGrid.unused_nonneg hn he]

theorem eventual_of_pending
    (h : ∀ᶠ N : ℕ in atTop, Even N → Peak66.pending N ≤ 65.04541559034849001137 * H N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      Joint.Pooled N 1.699998 ∧ (3439258 : ℝ) / 10^12 * H N < (D b170 N : ℝ) := by
  filter_upwards [h, Prefix54.eventual, eventually_ge_atTop threshold, pooled] with N hp hb hn hs he
  exact ⟨(hs he).1, count_of_pending hn he hb (hp he)⟩

end Article169.MomentPair74
