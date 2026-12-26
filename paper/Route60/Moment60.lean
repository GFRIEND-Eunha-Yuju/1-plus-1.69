import Route60.Side60
import Route60.Q05
import Route60.Q08
import Route60.Q13
import Route60.Q17

/-! Keep the mixed triple debt separate from the other three classes of triples. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 24576
open scoped Classical
namespace Article169.Moment60
open Finset Sift Base59 Base60 Shift59 Filter
variable {N : ℕ}

theorem mixed_floor (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.358949038987 * H N < mixed N := by
  have hu : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [BQ07.identity hn,BQ07.block N,BN07.block_upper hn he,hu,
    BQ08.mixed_lower hn he,Band55.small_error hn hb,BQ01.pairs N,BQ05.upper hn he hb,
    P13.hpos (above hn)]

theorem hits_floor (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.173876688060 * H N < hitsOne N := by
  linarith only [mixed_floor hn he hb,BQ04.keep_sharp hn,BQ17.missed_bound hn he hb,
    P13.hpos (above hn)]

theorem debit_floor (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.027820270089 * H N + Side60.centre N < debit N := by
  linarith only [Side60.payment hn,mixed_floor hn he hb,BQ17.missed_bound hn he hb,
    P13.hpos (above hn)]

theorem cap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Base60.charge N + Side60.centre N < 1.167161519741 * H N := by
  linarith only [debit_floor hn he hb,BQ02.charge_debit_le hn,Window59.upper hn he hb,
    P13.hpos (above hn)]

theorem ordered (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card:ℝ) +
      Side60.centre N + logGain N < 1.167161519741 * H N := by
  linarith only [debit_floor hn he hb,BQ09.upper_sharp hn,Window59.upper hn he hb,
    P13.hpos (above hn)]

theorem rebate (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    9.03600782940 * H N < BP16.refund N := by
  linarith only [BP16.moments hn,BQ08.mixed_lower hn he,BP08.explicit_lower hn he,
    BP17.explicit000 hn he,BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    58.21219636949 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb,BE15.singles hn he hb,BN05.pair_bound hn he,
    BP17.explicit000 hn he,Band55.small_error hn hb,rebate hn he hb,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    58.21219636949 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [full hn he hb,h]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 2.007455718 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.173876688060 * H N < hitsOne N ∧
    0.730597291964 * H N < Base60.charge N ∧
    Base60.charge N + Side60.centre N < 1.167161519741 * H N ∧
    58.21219636949 * H N < sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 2.007455718 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨hits_floor hn he hb,Gross60.shifted_lower hn he hb,cap hn he hb,lower hn he hb,pooled hn he hb⟩

end Article169.Moment60
