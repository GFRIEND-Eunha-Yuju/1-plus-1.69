import A96N04
import A96N05
import A96N08
import A96N10
import A96N11
import A96N12

/-! Compare the exact four-prime count with the signed price.
The reserve is measured using the actual higher multiplicities. The two
upper bounds on the four-factor term are alternatives, not additive. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Risk96
open Real Finset
open Square94 (rest part)
open B95N17 (actual)
variable {N : ℕ}

def fourReturn (N : ℕ) := max 0
  (A96N04.best N - 0.000000000004753225360709306040 * H N)

theorem fourth (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + fourReturn N < 0.598110236965909934959290693960 * H N := by
  rw [fourReturn,add_max,max_lt_iff,add_zero]
  exact ⟨A96N05.four hn he,by linarith only [A96N04.four_best hn he]⟩

def premium (N : ℕ) := fourReturn N + (A96N10.gain N - B95N20.credit N)

theorem premium_nn (hn : threshold ≤ N) : 0 ≤ premium N :=
  add_nonneg (le_max_left _ _) (sub_nonneg.mpr (A96N10.gain_credit hn))

theorem high (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) - (part N 2).card + B95N20.credit N + premium N <
      6.074561571008271183993804346909 * H N := by
  unfold premium
  linarith only [Pair95.split hn,A96N10.upper hn he,fourth hn he,
    A96N05.five hn he,High95.six hn he,P13.hpos (above hn)]

def release (N : ℕ) := 6.07496212075695534655734 * H N -
  (((rest N).card:ℝ) - (part N 2).card + B95N20.credit N) + A96N11.supplement N

theorem gain (hn : threshold ≤ N) (he : Even N) :
    0.000400549748684162563535653091 * H N + premium N + A96N11.supplement N <
      release N := by
  unfold release
  linarith only [high hn he]

theorem improves (hn : threshold ≤ N) (he : Even N) :
    0.000400549748684162563535653091 * H N < release N := by
  linarith only [gain hn he,premium_nn hn,A96N11.supplement_nn N]

def limit (N : ℕ) := Pair95.quadLimit N + release N

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - (actual N).card) < (D b170 N:ℝ) := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hs
  have hx := congrArg (Nat.cast (R:=ℝ)) (B95N17.exact_count hn)
  rw [Nat.cast_add] at hx
  unfold limit release Pair95.quadLimit Pair95.limit Pair95.retained
  linarith only [hs,hx,A96N11.count hn he,B95N17.bad_tiny hn,P13.hpos (above hn)]

def rebates (N : ℕ) := A96N12.spare N + (B95N17.bad N).card + A96N12.positive N +
  A96N12.recovered N + A96N11.supplement N

theorem rebates_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ rebates N :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (A96N12.spare_nn N)
    (Nat.cast_nonneg _)) (A96N12.positive_range hn he).1)
      (A96N12.recovered_nn N)) (A96N11.supplement_nn _)

theorem gap (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - limit N + rebates N <
      3.075307217252253865907788 * H N := by
  have ht := A96N12.best_gap hn he
  unfold A96N12.tail at ht
  unfold limit release rebates
  linarith only [ht,Pair95.split hn,B95N20.three hn he,P13.hpos (above hn)]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ((actual N).card:ℝ) ≤ limit N) : Statement312 := by
  intro N he hn
  linarith only [margin hn he,h N he hn]

def hardPrice (N : ℕ) (b : Bool) := 0.8718115527776867234298806 * H N - H N / 10^150 +
  A96N08.extra N + release N + A96N08.unused N b

theorem filtered (hn : threshold ≤ N) (he : Even N) (b : Bool) :
    (3439258:ℝ)/10^12 * H N +
      (hardPrice N b - (A96N08.hard N b).card) < (D b170 N:ℝ) := by
  have h := margin hn he
  unfold limit Pair95.quadLimit Pair95.limit Pair95.retained at h
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (A96N08.unpaid_sub hn b))
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (A96N08.paid_sub N b))
  rw [Nat.cast_add] at hc
  unfold hardPrice A96N08.extra
  unfold A96N08.unpaid at ha
  linarith only [h,ha,hc,A96N08.paid_le hn b]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) (b : Bool) :
    0.87221210252637088599341625309 * H N + premium N + A96N11.supplement N +
      A96N08.unused N b + A96N08.extra N < ((A96N08.hard N b).card:ℝ) := by
  have h := filtered hn he b
  unfold hardPrice at h
  linarith only [h,hd,gain hn he,P13.hpos (above hn)]

#print axioms improves
#print axioms gap
#print axioms article
#print axioms forced
end Article169.Risk96
