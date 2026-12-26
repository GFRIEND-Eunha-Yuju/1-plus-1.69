import Route60.Gross60
import Route60.Q01
import Route60.Q02
import Route60.Q03
import Route60.Q04
import Route60.Q07
import Route60.Q09

/-! The first three labels in the signed charge. Only the mixed triple is
lost when isolating the first band, with no charge for the other triples. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3800000
open scoped Classical
namespace Article169.Side60
open Finset Base60 Base59 Shift59
variable {N : ℕ}

def centre (N : ℕ) : ℝ :=
  ∑ p ∈ Base59.single N, ∑ q ∈ off N p, (0.1345 - V04.size N q)

theorem centre_nonneg (N : ℕ) : 0 ≤ centre N :=
  sum_nonneg fun _ _ => sum_nonneg fun _ hq => sub_nonneg.mpr (BQ03.off_size hq).le

theorem payment (hn : threshold ≤ N) :
    0.16 * (mixed N - 2 * missed N) + centre N ≤ debit N + 2.56 * (H N / 10^150) := by
  have hc : ∀ p ∈ V20.survivors N, Base60.b N p = (off N p).card := fun _ hp => BQ01.card hp
  unfold centre
  linarith only [BQ03.debit_with_gap hc, BQ04.keep_sharp hn]

theorem centre_cost (hn : threshold ≤ N) :
    Base60.charge N + 0.16 * (mixed N - 2 * missed N) + centre N ≤
      0.5775 * ((Base59.single N).card:ℝ) + 2.56 * (H N / 10^150) := by
  linarith only [payment hn, BQ02.charge_debit_le hn]

theorem all_cost (hn : threshold ≤ N) :
    shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card:ℝ) +
      0.16 * (mixed N - 2 * missed N) + centre N + logGain N ≤
      0.5775 * ((Base59.single N).card:ℝ) + 2.56 * (H N / 10^150) := by
  linarith only [payment hn,BQ09.upper_sharp hn]

theorem upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card:ℝ) +
      0.16 * mixed N + centre N + logGain N <
      1.19498178983 * H N + 0.32 * missed N := by
  linarith only [all_cost hn, Window59.upper hn he hb, P13.hpos (above hn)]

theorem deviation (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card:ℝ) +
      centre N + logGain N <
      1.101740751356 * H N + 0.16 * Base60.pairSum N + 0.32 * missed N := by
  linarith only [upper hn he hb,(BQ07.bounds hn he hb).1,BQ01.pairs N,P13.hpos (above hn)]

theorem bound_mixed (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.16 * mixed N + centre N < 0.464384497866 * H N + 0.32 * missed N := by
  linarith only [Gross60.shifted_lower hn he hb,centre_cost hn,Window59.upper hn he hb,
    P13.hpos (above hn)]

end Article169.Side60
