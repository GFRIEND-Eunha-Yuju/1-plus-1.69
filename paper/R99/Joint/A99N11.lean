import Gap98

/-! How much can the two successive lower-sieve optimizations still release?
The old row maximum already contains the upper signed test. On large prime
remainders this test is exactly one. We retain the full loss of transfer
in both directions and charge small remainders separately. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A99N11
open Finset Real
open A88N05 (region survivors PrimeBand)
open Annulus94 (small tall support pay epsilon)
open A93N11 (strip outer mid shell)
open A94N19 (live screened back tight)
open Cover94 (primeBox primeShell)
open A95N11 (net rate)
open A95N19 (area)
open A96N11 (supplement)
open A97N11 (gain joint shellBest)
open A97N12 (primary secondary clipped)
open Clip94 (kept)
open C86N05 (rem)
variable {N : ℕ} {S T : Finset ℕ}

theorem price_capture (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    ((survivors S T N).card:ℝ) ≤ kept N S T +
      2 * epsilon N * (region S T N).card + H N / 10^99 := by
  have hp : ((survivors S T N).card:ℝ) ≤
      ((survivors S T N).filter fun x ↦ rem N x ≤ A90N09.Joint.z N).card +
        ∑ x ∈ survivors S T N, pay N true x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors S T N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right ((B90N03.test_nn N x).trans
        (Annulus94.test_bounds hn (mem_filter.mp hx).1).2)
    · rename_i hz
      rw [zero_add]
      exact le_of_eq (A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)).symm
  have sm := A90N09.Joint.Flex.small_pairs S T hn (Annulus94.range_sub hn hs) hb
  have hk : (∑ r ∈ S, Clip94.score N T true r) ≤ kept N S T :=
    sum_le_sum fun _ _ ↦ (le_max_right _ _).trans (le_max_right _ _)
  rw [Clip94.sum_score,Annulus94.price,ite_eq_left rfl] at hk
  linarith only [hp,sm,hk,Annulus94.exact N S T true,
    (abs_le.mp (Annulus94.upper_approx hn he hs ht hb)).2,P13.hpos (above hn)]

theorem box_capture (hn : threshold ≤ N) (he : Even N) :
    ((primeBox N).card:ℝ) ≤ primary N +
      2 * epsilon N * (Extent94.box N).card + H N / 10^99 := by
  have h := price_capture hn he (S:=small N) (T:=tall N) (filter_subset _ _)
    ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
    (A88N05.band_above hn (by norm_num))
  exact h.trans (add_le_add (add_le_add ((A97N12.score_ge N _ _).trans
    (le_max_left _ _)) le_rfl) le_rfl)

theorem shell_capture (hn : threshold ≤ N) (he : Even N) :
    ((primeShell N).card:ℝ) ≤ secondary N +
      2 * epsilon N * (shell N).card + 2 * (H N / 10^99) := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  have hu := price_capture hn he hs ho (A88N05.band_above hn (by norm_num))
  have hv := price_capture hn he hm hs (A93N11.band_strip hn)
  have hc := A94N19.shell_sum hn (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  have hb : B95N11.shellGain N ≤ B95N11.bonus N := le_max_left _ _
  rw [Cover94.primeShell,Clip94.prime_split hn,hc,secondary]
  linarith only [hu,hv,hb,A97N12.score_ge N (strip N) (outer N),
    A97N12.score_ge N (mid N) (strip N)]

#print axioms price_capture
#print axioms box_capture
#print axioms shell_capture

/-- Cancellation of the intermediate optimum is exact, even if the
maximizing orientation changes. -/
theorem cancel (N : ℕ) :
    supplement N + A97N11.rebate N + primary N = joint N + H N / 10^98 := by
  unfold supplement A97N11.rebate A97N11.best net
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  have h := A97N12.primary_eq N
  unfold Composite94.wide Composite94.saved at h
  linarith only [h]

theorem box_ceiling (hn : threshold ≤ N) (he : Even N) :
    supplement N + A97N11.rebate N ≤
      2 * epsilon N * (Extent94.box N).card + 12 * (H N / 10^99) := by
  linarith only [cancel N, A97N11.joint_bound hn he,Composite94.wide_live hn,
    box_capture hn he,A92N20.four_small hn,P13.hpos (above hn)]

theorem shell_ceiling (hn : threshold ≤ N) (he : Even N) :
    shellBest N - B95N11.bonus N ≤
      2 * epsilon N * (shell N).card + 23 * (H N / 10^99) := by
  unfold shellBest
  rw [sub_le_iff_le_add,max_le_iff]
  constructor
  · linarith only [A97N11.shell_live hn he,Composite94.live_cap hn,shell_capture hn he,
      A97N12.secondary_eq hn]
  · have h : A94N19.gain N - 0.0000000000000001157149279125 * H N ≤
        B95N11.bonus N := le_max_right _ _
    have hc : 0 < CN N := by linarith only [Sector.cn N]
    have hl := A95N10.logpos hn
    have hp := P13.hpos (above hn)
    exact h.trans (le_add_of_nonneg_left (by unfold epsilon; positivity))

theorem ceiling (hn : threshold ≤ N) (he : Even N) :
    supplement N + gain N < 2.005e-39 * H N := by
  have h : 2 * epsilon N * area N ≤
      2 * (8.000000000000000015 * (1/10^40)) * A97N12.exactVol * H N := by
    have hc : 0 < CN N := by linarith only [Sector.cn N]
    have hl := A95N10.logpos hn
    refine (mul_le_mul_of_nonneg_left (A97N12.area_le hn)
      (by unfold epsilon; positivity : 0 ≤ 2 * epsilon N)).trans_eq ?_
    unfold epsilon H
    ring
  unfold area A97N12.exactVol at h
  unfold gain
  linarith only [box_ceiling hn he,shell_ceiling hn he,h,P13.hpos (above hn)]

theorem impossible (hn : threshold ≤ N) (he : Even N) :
    ¬ 6.861417356e-27 * H N ≤ supplement N + gain N := by
  linarith only [ceiling hn he,P13.hpos (above hn)]

#print axioms cancel
#print axioms ceiling
#print axioms impossible

open A94N19 (row)
open Clip94 (choose)
open A96N11 (offer adjusted extra)

/-- Include rows within half the true mass correction of the old upper test.
The volume counts prime pairs, not rows. -/
def closeRows (N : ℕ) (S T : Finset ℕ) :=
  S.filter fun r ↦ choose N T r ≤ row N T (net N) r +
    extra N / 2 * (region {r} T N).card

def volume (N : ℕ) (S T : Finset ℕ) := (region (closeRows N S T) T N).card

theorem raw_increment (hn : threshold ≤ N) (he : Even N) (S T : Finset ℕ) :
    A95N11.rebate N S T + extra N / 2 * volume N S T ≤ offer N S T := by
  have hc : (volume N S T : ℝ) =
      ∑ r ∈ closeRows N S T, ((region {r} T N).card:ℝ) := by
    simpa [volume] using (Clip94.fibers N (closeRows N S T) T (fun _ ↦ True) (fun _ ↦ 1)).symm
  rw [hc,mul_sum,closeRows,sum_filter,A95N11.rebate,offer,← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  have hd : row N T (adjusted N) r = row N T (net N) r +
      extra N * (region {r} T N).card := by
    unfold row adjusted
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (extra N)]
  have hp := mul_nonneg (A96N11.extra_pos hn he).le
    (Nat.cast_nonneg (α:=ℝ) (region {r} T N).card)
  rw [A96N11.bid,hd,← le_sub_iff_add_le, max_le_iff]
  have h1 := le_max_left (row N T (net N) r + extra N * (region {r} T N).card)
    (choose N T r)
  have h2 := le_max_right (row N T (net N) r + extra N * (region {r} T N).card)
    (choose N T r)
  split <;> constructor <;> linarith

/-- Use the R95 maximizing orientation to prevent charging an orientation
change as a second gain. -/
def exposed (N : ℕ) :=
  if A95N11.rebate N (tall N) (small N) ≤ A95N11.rebate N (small N) (tall N)
  then volume N (small N) (tall N) else volume N (tall N) (small N)

theorem supplement_floor (hn : threshold ≤ N) (he : Even N) :
    extra N / 2 * exposed N ≤ supplement N := by
  have h := A96N11.value_le (A96N11.full_mem hn)
  rw [A96N11.full_value] at h
  rw [supplement,le_sub_iff_add_le,add_comm,A95N11.gain,exposed]
  refine le_trans ?_ h
  split
  · rename_i hl
    rw [max_eq_left hl]
    exact (raw_increment hn he _ _).trans (le_max_left _ _)
  · rename_i hl
    rw [max_eq_right (le_of_not_ge hl)]
    exact (raw_increment hn he _ _).trans (le_max_right _ _)

#print axioms raw_increment
#print axioms supplement_floor

open A97N11 (gross stable)
open A96N11 (Block)

/-- Recover the entire loss of the unprofitable cells without extra overlap. -/
def losses (N : ℕ) (P : Finset Block) := ∑ b ∈ P, max 0 (-gross N b)

theorem prune {P : Finset Block} (hp : P ∈ A96N11.partitions N) :
    A97N11.value N P + losses N P ≤ joint N := by
  obtain ⟨_,hd,_,_⟩ := mem_filter.mp hp
  have hs : stable N P := fun _ hx _ hy hne ↦ Disjoint.mono
    (filter_subset _ _) (filter_subset _ _) (hd hx hy hne)
  let Q := P.filter fun b ↦ 0 ≤ gross N b
  have hq : Q ⊆ P := filter_subset _ _
  have hsq : stable N Q := fun _ hx _ hy hne ↦ hs (hq hx) (hq hy) hne
  refine le_trans ?_ (A97N11.value_le (hq.trans (A97N11.old_sub hp)))
  rw [A97N11.stable_value hs,A97N11.stable_value hsq,losses,← sum_add_distrib]
  unfold Q
  rw [sum_filter]
  refine sum_le_sum fun b _ ↦ ?_
  split
  · rename_i h
    rw [max_eq_left (neg_nonpos.mpr h),add_zero]
  · rename_i h
    rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge h)),add_neg_cancel]

theorem gain_floor (hn : threshold ≤ N) (he : Even N) :
    ∃ P ∈ A96N11.partitions N, A96N11.value N P = A96N11.best N ∧ P.Nonempty ∧
      (P.card:ℝ) * (H N / 10^98 - A97N11.fee N) + losses N P ≤ gain N := by
  obtain ⟨P,hp,hv⟩ := A97N11.old_attained hn he
  refine ⟨P,hp,hv,?_,?_⟩
  · by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hv
    simp only [A96N11.value,sum_empty,card_empty,Nat.cast_zero] at hv
    linarith only [hv,A96N11.floor hn he,P13.hpos (above hn)]
  · rw [gain,A97N11.realized_gain hp hv]
    linarith only [prune hp,A97N11.shell_le hn he]

theorem joint_floor (hn : threshold ≤ N) (he : Even N) :
    8.99e-99 * H N + 4.999e-22 * (CN N / log N) * exposed N <
      supplement N + gain N := by
  obtain ⟨P,_,_,hne,hg⟩ := gain_floor hn he
  have hc : (1:ℝ) ≤ P.card := by exact_mod_cast card_pos.mpr hne
  have hl : 0 ≤ losses N P := sum_nonneg fun _ _ ↦ le_max_left _ _
  have hfee : 8.99e-99 * H N < H N / 10^98 - A97N11.fee N := by
    unfold A97N11.fee
    linarith only [P13.hpos (above hn)]
  have h₁ := le_mul_of_one_le_left (show 0 ≤ H N / 10^98 - A97N11.fee N by
    linarith only [hfee,P13.hpos (above hn)]) hc
  have hp : 0 < CN N := by linarith only [Sector.cn N]
  have hx : 4.999e-22 * (CN N / log N) ≤ extra N / 2 := by
    linarith only [A96N11.extra_floor hn he, div_pos hp (A95N10.logpos hn)]
  have h₂ := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) (exposed N))
  linarith only [h₁,h₂,hfee,hl,hg,supplement_floor hn he]

theorem exposed_cap (hn : threshold ≤ N) (he : Even N) :
    (exposed N : ℝ) < 3.203e-18 * (Extent94.box N).card := by
  have hp : 0 < CN N := by linarith only [Sector.cn N]
  apply lt_of_mul_lt_mul_left _ (div_pos hp (A95N10.logpos hn)).le
  linarith only [ceiling hn he,joint_floor hn he,B95N11.scale hn,P13.hpos (above hn)]

#print axioms prune
#print axioms gain_floor
#print axioms joint_floor
#print axioms exposed_cap
end Article169.A99N11
