import Close87
import C86N14
import C86N08

/-! Keep the second early-refund partition after the rank adjustment.
The late-payment reserve covers the same anchor draw row by row.
The pure triple error is available once, at its original normalization. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A88N14
open Real Finset Charge55 Sift Base59 Anchor57
open A79N04.Estimate (unused)
open B81N14 (rows anchor draw)
open private Article169.A77N16.shared_nn from A77N16
open private Article169.A79N13.anchor_upper from A79N13
variable {N : ℕ}

def gain (N : ℕ) : ℝ :=
  (500/89) * (0.00013898422389 * (H N + 0.999999999999 * (H N / log N)))

def saved (N : ℕ) : ℝ :=
  A80N13.uplift N + A81N13.extra N + (500/89)*(A81N04.earlyRebate N + A81N04.rebate N) +
    A79N13.returned N + A79N13.gain N +
    (500/89)*(A80N04.reserve N + 0.0788125 * A80N04.newFee N)

theorem retained (N : ℕ) :
    gain N + saved N + A79N13.anchorErr N ≤ C86N18.retained N := by
  have hm := le_max_right (B81N20.margin N + (500/89)*A81N04.retainedRebate N)
    (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89)*A81N04.rebate N)
  unfold B81N20.delta B81N20.margin A80N04.extra at hm
  unfold gain saved C86N18.retained B81N20.recovered B81N20.delta B81N20.margin A80N04.extra
  linarith only [hm]

theorem draw_paid (N : ℕ) : draw N ≤ (500/89)*A80N04.reserve N := by
  have row (p : ℕ) : anchor N p ≤ (500/89)*A80N04.reserveAt N p := by
    have hc : BQ16.countAt N p 0 = (start N p).card := rfl
    have hu : 0 ≤ A80N04.unusedPay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    have ha : 0 ≤ ∑ i ∈ A80N04.ids, A80N04.rowPay N p i * unused (A80N04.hitsA N i p) := by
      refine sum_nonneg fun i _ => mul_nonneg (sum_nonneg fun _ _ => BG01.pay_nonneg _ _) ?_
      unfold unused
      split <;> positivity
    rw [A80N04.reserveAt,hc,anchor]
    split
    · rename_i h
      simp [h]
    linarith only [ha,hu]
  have hs : rows N ⊆ V20.survivors N := fun _ hp => (mem_inter.mp (mem_sdiff.mp hp).1).1
  unfold draw A80N04.reserve
  rw [mul_sum]
  exact le_trans (sum_le_sum_of_subset_of_nonneg hs (f:=anchor N) (fun _ _ _ => Nat.cast_nonneg _))
    (sum_le_sum fun p _ => row p)

theorem saved_ge (hn : threshold ≤ N) (he : Even N) :
    draw N + (500/89)*(A81N04.earlyRebate N + A81N04.rebate N) ≤ saved N := by
  unfold saved
  linarith only [draw_paid N,A80N13.uplift_nonneg hn he,A81N13.extra_nonneg hn,
    A79N13.returned_nonneg N,A79N13.gain_nonneg N,A80N04.fee_nonneg N]

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saved N := by
  have hd : 0 ≤ draw N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [saved_ge hn he,hd,A81N04.earlyRebate_nonneg N,A81N04.rebate_nonneg hn]

theorem kept (hn : threshold ≤ N) (he : Even N) :
    gain N + (500/89)*(A81N04.earlyRebate N + A81N04.rebate N) +
    B81N14.excess true N + B81N14.free N + B81N14.singles N + A79N13.anchorErr N ≤
    Rank86.kept N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ A81N14.shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hr := retained N
  unfold C86N18.retained at hr
  unfold Rank86.kept A85N12.saved A85N12.rankCredit B81N14.common B81N14.carry
  linarith only [hr,saved_ge hn he,ht,hb,hs,A79N16.orient_nn N,A79N08.early_nn N,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,
    Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N]

theorem kept_floor (hn : threshold ≤ N) (he : Even N) :
    0.000780810246573033 * H N + 0.000780810246572252 * (H N / log N) ≤ Rank86.kept N := by
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h := kept hn he
  unfold gain B81N14.singles at h
  have hp := P13.hpos (above hn)
  linarith only [h,hj,hp,div_nonneg hp.le (log_natCast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,A81N04.earlyRebate_nonneg N,
    A81N04.rebate_nonneg hn,B81N14.free_nn N,B81N14.excess_nn true hn,A79N13.anchorErr_nonneg N]

def reserve (N : ℕ) : ℝ :=
  0.990218174059049758 * (H N / log N) +
  0.178 * ((Band59.short N).card + saved N + Balance87.productSlack N)

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ reserve N := by
  unfold reserve Balance87.productSlack
  linarith only [Product86.off_diagonal hn he,saved_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]

theorem credit (hn : threshold ≤ N) :
    0.00013898422389 * H N + reserve N + 0.178 * A79N13.anchorErr N ≤ Balance87.credit N := by
  have h := retained N
  unfold gain at h
  unfold Balance87.credit reserve
  linarith only [h,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.445216554432707406 * H N + reserve N <
      Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N +
        0.178 * Close86.gap N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hp := P13.hpos (above hn)
  have h := retained N
  unfold C86N18.retained gain B81N20.margin at h
  have h4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold reserve Balance87.productSlack Close86.gap
  linarith only [h,h4,C86N14.corrected a hn,Article169.A79N13.anchor_upper hn he,
    A85N12.balance a hn he,A79N04.book hn,Balance78.separate hn,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]

open private Article169.A78N13.debit Article169.A78N13.same Article169.A78N13.mixed
  Article169.A78N13.nn Article169.A78N13.sieve Article169.A78N13.code_nn from A78N13
open private Article169.A79N13.local_debits Article169.A79N13.codes
  Article169.A79N13.pure00 from A79N13
open private Article169.A77N04.tail_nn Article169.A77N04.tailFee from A77N04
open private Article169.BQ16.diag_eq Article169.BQ16.cross_eq from Route60.Q16

/-- The double-row cap and the older pair payment use precisely the
same three moments. Charge the weighted sum to the side cells only. -/
theorem pairs (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, A85N11.pair N p) + 0.0221 * A86N11.countPairs N ≤
    0.0507067888733172803005 * H N + 0.1225 * A79N13.sideErr N := by
  have hd (i : ℕ) (hi : i < 3) : BQ16.diag N i ≤
      (∑ t ∈ Article169.A78N13.same N i, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.same N i) := by
    rw [Article169.BQ16.diag_eq N hi]
    exact Article169.A78N13.sieve hn he _
  have h2 : BQ16.cross N 1 2 ≤ (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.mixed N) := by
    rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide)]
    exact Article169.A78N13.sieve hn he _
  have h1 := hd 1 (by decide)
  have h3 := hd 2 (by decide)
  obtain ⟨u,v,w⟩ := A81N13.values hn he
  simp only [A85N11.pair,A86N11.countPairs,BQ16.diag,BQ16.cross,sum_add_distrib,← mul_sum]
  simp only [BQ16.diag,BQ16.cross] at h1 h2 h3
  linarith only [h1,h2,h3,u,v,w,Article169.A79N13.local_debits N,
    Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N)]

theorem triple_ge (N : ℕ) : A79N13.anchorErr N ≤ Next75A17.tripleErr N := by
  linarith only [Article169.A79N13.codes N,Article169.A78N13.code_nn N 2,
    Article169.A78N13.code_nn N 1,Article169.A78N13.code_nn N 0]

def unusedError (N : ℕ) : ℝ :=
  0.0555 * A79N13.sideErr N + 0.178 * (Next75A17.tripleErr N - A79N13.anchorErr N) +
    0.178 * (A78N17.singleCost N + Article169.A79N13.pure00 N + Article169.A77N04.tailFee N +
      A80N04.newFee N)

theorem unused_nn (N : ℕ) : 0 ≤ unusedError N := by
  have hs : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Article169.A79N13.pure00 N := sum_nonneg fun _ _ => abs_nonneg _
  unfold unusedError
  linarith only [hs,ht,triple_ge N,A79N13.sideErr_nonneg N,
    Article169.A77N04.tail_nn N,A80N04.fee_nonneg N]

/-- Shared absolute budget for the 000, 11, 12, 22 tests, before
projecting the middle rows. The compact fourth layer is not spent. -/
theorem joint_price (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.178 * Base58.triples N + (∑ p ∈ V20.survivors N, A85N11.pair N p) +
    0.0221 * A86N11.countPairs N + unusedError N + 0.178 * A85N12.fee a 4 ≤
    (0.0507067888733172803005 + 0.178*(0.0207588755618 + 1.00000000000001 *
      0.000186000024128)) * H N := by
  unfold unusedError
  linarith only [pairs hn he,Article169.A79N13.anchor_upper hn he,A85N12.joint_fine a hn he,
    A85N12.split_fee a,A85N12.fee_nn a hn 4]

section Medium
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (right stage)
open C86N02 (rate debit)
open private Article169.A81N07.rad Article169.A81N07.X Article169.A81N07.facts
  Article169.A81N07.moment Article169.A81N07.stage_eq from A81N07
open private Article169.C86N02.coeff_eq Article169.C86N02.stageAct Article169.C86N02.jointErr
  Article169.C86N02.joint_error Article169.C86N02.rate_nn from C86N02
open private Article169.BN05.point Article169.BN05.area Article169.BN05.integral_cap from Route58.N05
open private Article169.A78N02.scale from A78N02
open private Article169.A86N11.split_interval from A86N11
open private Article169.A77N01.log_down from A77N01
open private Article169.Next75A19.strip from Next75A19
local notation "strip" => Article169.Next75A19.strip
local notation "rad" => Article169.A81N07.rad
local notation "xScale" => Article169.A81N07.X
local notation "stageAct" => Article169.C86N02.stageAct
local notation "jointErr" => Article169.C86N02.jointErr
attribute [local irreducible] Mertens52.eps

/-- Fit the upper-sieve numerator locally. The product of the weight
and this bound has a secant majorant with the same endpoints. -/
private theorem vertex (A B : ℝ) (i : ℕ) (h : i ≤ 94) {s a : ℚ}
    (hs : Article169.BN05.point i = s-1) (ha : Article169.BN05.area i = a)
    (hl : (3:ℝ) ≤ s) (hr : (s:ℝ) ≤ 5) (hn : (0:ℝ) ≤ a)
    (hh : 3.5621452 * (1 + (a:ℝ)) ≤ A + B * (s:ℝ)) :
    (s:ℝ) * buchstabF cBuchstab s ≤ A + B * (s:ℝ) := by
  have hJ := Article169.BN05.integral_cap i h
  rw [hs,ha,Rat.cast_sub,Rat.cast_one] at hJ
  rw [buchstabF_eq_on_3_5 _ hl hr,← mul_assoc,mul_div_cancel₀ _ (by linarith : (s:ℝ) ≠ 0)]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ) cBuchstab_pos.le).trans
    ((mul_le_mul_of_nonneg_right BP15.constant_upper (by linarith : (0:ℝ) ≤ 1 + a)).trans hh)

private def edge (A B x : ℝ) :=
  (x - 0.1165) * (0.105*A + (B + 1/10^12)*(0.499899-x))

private theorem secant {a b x A B m c : ℝ} (hl : a ≤ x) (hu : x ≤ b) (hab : a < b)
    (hm : B + 1/10^12 ≤ m)
    (ha : edge A B a ≤ (m*a-c)*(0.499899-a))
    (hr : edge A B b ≤ (m*b-c)*(0.499899-b)) :
    edge A B x ≤ (m*x-c)*(0.499899-x) := by
  unfold edge at ha hr ⊢
  refine (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp ?_
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sub_pos.mpr hab).le)
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  linarith only [h1,h2,h3]

private def weighted (N q : ℕ) := rate N q * Kernel53.factor true N 0.105 (rad N q) * Z13.a q

private theorem panel (hn : threshold ≤ N) {a b : ℝ} (A B m c z : ℝ) {l u : ℝ}
    (ha : 0.1345 ≤ a) (hab : a < b) (hb : b ≤ 0.16675)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (hm' : B + 1/10^12 ≤ m)
    (kl : edge A B a ≤ (m*a-c)*(0.499899-a)) (kr : edge A B b ≤ (m*b-c)*(0.499899-b))
    (hl : 2 ≤ l) (h1 : l ≤ (0.499899-b)/0.105) (h2 : (0.499899-a)/0.105 ≤ u)
    (vlo : l * buchstabF cBuchstab l ≤ A+B*l)
    (vhi : u * buchstabF cBuchstab u ≤ A+B*u)
    (hlog : z ≤ log (b/a)) :
    (∑ q ∈ strip N a b, weighted N q) ≤ m*(b-a+1/10^12) - c*(z-2/10^12) := by
  have hmin : 0.01 ≤ a := by linarith only [ha]
  have hy : (∑ q ∈ strip N a b, size N q * Z13.a q) ≤ b-a + 1/10^12 := by
    simpa only [size,Z13.a,mul_one_div] using Article169.A81N07.moment hn hmin hab.le
  have hx : z-2/10^12 ≤ ∑ q ∈ strip N a b, Z13.a q :=
    (sub_le_sub hlog le_rfl).trans (BD11.interval_lower hn hmin hab.le (by linarith))
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hy hm)
      (mul_le_mul_of_nonneg_left hx hc))
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,hqa,hqb⟩ := Article169.A81N07.facts hn hq
  have hq' : 0 ≤ Z13.a q :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  rw [← mul_assoc,← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ hq'
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.105 (rad N q)) / log (Core53.z N 0.105) =
      (0.499899-size N q)/0.105 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N q by linarith only [hqb,hb])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  have hF := BQ15.numerator (x:=(0.499899-size N q)/0.105) (by linarith only [hl])
    (h1.trans (div_le_div_of_nonneg_right (sub_le_sub_left hqb.le _) (by norm_num)))
    ((div_le_div_of_nonneg_right (sub_le_sub_left hqa _) (by norm_num)).trans h2)
    (Or.inl hl) vlo vhi
  have hpos : 0 ≤ size N q - 0.1165 := by linarith only [hqa,ha]
  simp only [Kernel53.factor,ite_true,hs,rate]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) hpos).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < 0.499899 - size N q by linarith only [hqb,hb])
  have he' := secant hqa hqb.le hab hm' kl kr
  unfold edge at he'
  have hw := mul_le_mul_of_nonneg_left hF hpos
  linear_combination 0.105 * hw + he'

private theorem response (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, debit N p) ≤ xScale N * (∑ q ∈ right N, weighted N q) +
      0.05025 * (0.000187 * H N) := by
  have h : (∑ p ∈ stage N, debit N p) = ∑ q ∈ right N, rate N q * stageAct N q := by
    simp only [debit,C86N02.marks,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [Article169.C86N02.stageAct,← V04.sift_mark,expand _ _ _ (is_prime _ _),mul_sum,
      Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  rw [h]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Article169.C86N02.joint_error hn he) (by norm_num)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pq,_,_,hu⟩ := Article169.A81N07.facts hn hq
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q 0.105 (rad N q) (T09.X N)))
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') (Article169.C86N02.rate_nn hn hq)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold rate; linarith only [hu]) (abs_nonneg _))
  unfold Article169.A81N07.X Ideal53.price weighted
  rw [← Article169.C86N02.coeff_eq pq]
  exact le_of_eq (by ring)


set_option maxHeartbeats 36000000 in
private theorem envelope (hn : threshold ≤ N) : (∑ q ∈ right N, weighted N q) ≤ 0.007929705045 := by
  unfold right
  have s0 := Article169.A86N11.split_interval hn
    (by norm_num : (0.1345:ℝ) ≤ 0.13567295145) (by norm_num : (0.13567295145:ℝ) ≤ 0.16675)
  rw [s0.1,sum_union s0.2]
  have h0 := panel hn (a:=0.1345) (b:=0.13567295145) (l:=((3.46881951:ℚ):ℝ)) (u:=((3.48993951:ℚ):ℝ))
    1.758862576432 0.562629702637 1.094656890823 0.128006427220 0.008683021842
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 1.758862576432 0.562629702637 63 (by decide) (s:=3.46881951) (a:=0.041654188) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 1.758862576432 0.562629702637 66 (by decide) (s:=3.48993951) (a:=0.044990026) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s1 := Article169.A86N11.split_interval hn
    (by norm_num : (0.13567295145:ℝ) ≤ 0.13843760145) (by norm_num : (0.13843760145:ℝ) ≤ 0.16675)
  rw [s1.1,sum_union s1.2]
  have h1 := panel hn (a:=0.13567295145) (b:=0.13843760145) (l:=((3.44248951:ℚ):ℝ)) (u:=((3.46881951:ℚ):ℝ))
    1.821408409800 0.544598832715 1.101546879839 0.128941212365 0.020172472174
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 1.821408409800 0.544598832715 60 (by decide) (s:=3.44248951) (a:=0.037628724) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 1.821408409800 0.544598832715 63 (by decide) (s:=3.46881951) (a:=0.041654188) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s2 := Article169.A86N11.split_interval hn
    (by norm_num : (0.13843760145:ℝ) ≤ 0.14065520145) (by norm_num : (0.14065520145:ℝ) ≤ 0.16675)
  rw [s2.1,sum_union s2.2]
  have h2 := panel hn (a:=0.13843760145) (b:=0.14065520145) (l:=((3.42136951:ℚ):ℝ)) (u:=((3.44248951:ℚ):ℝ))
    1.885932326595 0.525855444650 1.110531320866 0.130184996831 0.015891822704
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 1.885932326595 0.525855444650 57 (by decide) (s:=3.42136951) (a:=0.034510921) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 1.885932326595 0.525855444650 60 (by decide) (s:=3.44248951) (a:=0.037628724) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s3 := Article169.A86N11.split_interval hn
    (by norm_num : (0.14065520145:ℝ) ≤ 0.14291165145) (by norm_num : (0.14291165145:ℝ) ≤ 0.16675)
  rw [s3.1,sum_union s3.2]
  have h3 := panel hn (a:=0.14065520145) (b:=0.14291165145) (l:=((3.39987951:ℚ):ℝ)) (u:=((3.42136951:ℚ):ℝ))
    1.945824540087 0.508350111386 1.119154074241 0.131397831944 0.015915101533
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 1.945824540087 0.508350111386 54 (by decide) (s:=3.39987951) (a:=0.031444105) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 1.945824540087 0.508350111386 57 (by decide) (s:=3.42136951) (a:=0.034510921) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s4 := Article169.A86N11.split_interval hn
    (by norm_num : (0.14291165145:ℝ) ≤ 0.14596662645) (by norm_num : (0.14596662645:ℝ) ≤ 0.16675)
  rw [s4.1,sum_union s4.2]
  have h4 := panel hn (a:=0.14291165145) (b:=0.14596662645) (l:=((3.37078451:ℚ):ℝ)) (u:=((3.39987951:ℚ):ℝ))
    2.019444526737 0.486696406767 1.130123121872 0.132965436656 0.021151392317
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.019444526737 0.486696406767 51 (by decide) (s:=3.37078451) (a:=0.027468851) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.019444526737 0.486696406767 54 (by decide) (s:=3.39987951) (a:=0.031444105) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s5 := Article169.A86N11.split_interval hn
    (by norm_num : (0.14596662645:ℝ) ≤ 0.14789390145) (by norm_num : (0.14789390145:ℝ) ≤ 0.16675)
  rw [s5.1,sum_union s5.2]
  have h5 := panel hn (a:=0.14596662645) (b:=0.14789390145) (l:=((3.35242951:ℚ):ℝ)) (u:=((3.37078451:ℚ):ℝ))
    2.090688653972 0.465560636437 1.141115141755 0.134569904716 0.013117124965
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.090688653972 0.465560636437 48 (by decide) (s:=3.35242951) (a:=0.025069913) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.090688653972 0.465560636437 51 (by decide) (s:=3.37078451) (a:=0.027468851) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s6 := Article169.A86N11.split_interval hn
    (by norm_num : (0.14789390145:ℝ) ≤ 0.15015035145) (by norm_num : (0.15015035145:ℝ) ≤ 0.16675)
  rw [s6.1,sum_union s6.2]
  have h6 := panel hn (a:=0.14789390145) (b:=0.15015035145) (l:=((3.33093951:ℚ):ℝ)) (u:=((3.35242951:ℚ):ℝ))
    2.152603495218 0.447091988234 1.150973109155 0.136027837975 0.015142000498
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.152603495218 0.447091988234 45 (by decide) (s:=3.33093951) (a:=0.02237266) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.152603495218 0.447091988234 48 (by decide) (s:=3.35242951) (a:=0.025069913) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s7 := Article169.A86N11.split_interval hn
    (by norm_num : (0.15015035145:ℝ) ≤ 0.15211647645) (by norm_num : (0.15211647645:ℝ) ≤ 0.16675)
  rw [s7.1,sum_union s7.2]
  have h7 := panel hn (a:=0.15015035145) (b:=0.15211647645) (l:=((3.31221451:ℚ):ℝ)) (u:=((3.33093951:ℚ):ℝ))
    2.216860650381 0.427800987911 1.161494823258 0.137607677046 0.013009384741
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.216860650381 0.427800987911 42 (by decide) (s:=3.31221451) (a:=0.020123854) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.216860650381 0.427800987911 45 (by decide) (s:=3.33093951) (a:=0.02237266) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s8 := Article169.A86N11.split_interval hn
    (by norm_num : (0.15211647645:ℝ) ≤ 0.15497615145) (by norm_num : (0.15497615145:ℝ) ≤ 0.16675)
  rw [s8.1,sum_union s8.2]
  have h8 := panel hn (a:=0.15211647645) (b:=0.15497615145) (l:=((3.28497951:ℚ):ℝ)) (u:=((3.31221451:ℚ):ℝ))
    2.292830730798 0.404864647228 1.174318449896 0.139558361945 0.018624723639
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.292830730798 0.404864647228 39 (by decide) (s:=3.28497951) (a:=0.017028391) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.292830730798 0.404864647228 42 (by decide) (s:=3.31221451) (a:=0.020123854) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s9 := Article169.A86N11.split_interval hn
    (by norm_num : (0.15497615145:ℝ) ≤ 0.15698112645) (by norm_num : (0.15698112645:ℝ) ≤ 0.16675)
  rw [s9.1,sum_union s9.2]
  have h9 := panel hn (a:=0.15497615145) (b:=0.15698112645) (l:=((3.26588451:ℚ):ℝ)) (u:=((3.28497951:ℚ):ℝ))
    2.371766353077 0.380835388586 1.188070590750 0.141689615809 0.012854340958
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.371766353077 0.380835388586 36 (by decide) (s:=3.26588451) (a:=0.01498691) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.371766353077 0.380835388586 39 (by decide) (s:=3.28497951) (a:=0.017028391) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s10 := Article169.A86N11.split_interval hn
    (by norm_num : (0.15698112645:ℝ) ≤ 0.15919872645) (by norm_num : (0.15919872645:ℝ) ≤ 0.16675)
  rw [s10.1,sum_union s10.2]
  have h10 := panel hn (a:=0.15698112645) (b:=0.15919872645) (l:=((3.24476451:ℚ):ℝ)) (u:=((3.26588451:ℚ):ℝ))
    2.442665716669 0.359126303842 1.200796032411 0.143687269975 0.014027689263
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.442665716669 0.359126303842 33 (by decide) (s:=3.24476451) (a:=0.012857646) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.442665716669 0.359126303842 36 (by decide) (s:=3.26588451) (a:=0.01498691) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s11 := Article169.A86N11.split_interval hn
    (by norm_num : (0.15919872645:ℝ) ≤ 0.16116485145) (by norm_num : (0.16116485145:ℝ) ≤ 0.16675)
  rw [s11.1,sum_union s11.2]
  have h11 := panel hn (a:=0.15919872645) (b:=0.16116485145) (l:=((3.22603951:ℚ):ℝ)) (u:=((3.24476451:ℚ):ℝ))
    2.514979932178 0.336839874338 1.214130190681 0.145810050990 0.012274489490
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.514979932178 0.336839874338 30 (by decide) (s:=3.22603951) (a:=0.011086992) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.514979932178 0.336839874338 33 (by decide) (s:=3.24476451) (a:=0.012857646) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s12 := Article169.A86N11.split_interval hn
    (by norm_num : (0.16116485145:ℝ) ≤ 0.16406337645) (by norm_num : (0.16406337645:ℝ) ≤ 0.16675)
  rw [s12.1,sum_union s12.2]
  have h12 := panel hn (a:=0.16116485145) (b:=0.16406337645) (l:=((3.19843451:ℚ):ℝ)) (u:=((3.22603951:ℚ):ℝ))
    2.602048719936 0.309850500064 1.230660349237 0.148474131538 0.017825031758
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.602048719936 0.309850500064 27 (by decide) (s:=3.19843451) (a:=0.008685792) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.602048719936 0.309850500064 30 (by decide) (s:=3.22603951) (a:=0.011086992) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s13 := Article169.A86N11.split_interval hn
    (by norm_num : (0.16406337645:ℝ) ≤ 0.16538742645) (by norm_num : (0.16538742645:ℝ) ≤ 0.16675)
  rw [s13.1,sum_union s13.2]
  have h13 := panel hn (a:=0.16406337645) (b:=0.16538742645) (l:=((3.18582451:ℚ):ℝ)) (u:=((3.19843451:ℚ):ℝ))
    2.679717597694 0.285567095944 1.245832744404 0.150963365918 0.008037965711
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.679717597694 0.285567095944 24 (by decide) (s:=3.18582451) (a:=0.007674884) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.679717597694 0.285567095944 27 (by decide) (s:=3.19843451) (a:=0.008685792) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have h14 := panel hn (a:=0.16538742645) (b:=0.16675) (l:=((3.16433451:ℚ):ℝ)) (u:=((3.18582451:ℚ):ℝ))
    2.747837101724 0.264185031798 1.256801773363 0.152777505388 0.008204924139
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [edge]) (by norm_num [edge]) (by norm_num) (by norm_num) (by norm_num)
    (vertex 2.747837101724 0.264185031798 21 (by decide) (s:=3.16433451) (a:=0.006081087) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 2.747837101724 0.264185031798 24 (by decide) (s:=3.18582451) (a:=0.007674884) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]

theorem stage_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, debit N p) ≤ 0.084813365674 * H N := by
  have hx : 0 ≤ xScale N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have h := mul_le_mul_of_nonneg_left (envelope hn) hx
  have ht := response hn he
  unfold Article169.A81N07.X at h ht
  linarith only [ht,h,Article169.A78N02.scale hn he,P13.hpos (above hn)]
end Medium

/-- Retain *all* old credit. No floor from the second partition is
added to the constant here. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.309524307657205341 * H N + Panel87.credit N + unusedError N <
      C86N02.rest N + 0.178 * Close86.gap N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hp := P13.hpos (above hn)
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  have h4 : 0 ≤ A85N12.net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  unfold Panel87.credit Balance87.credit Balance87.productSlack C86N18.retained B81N20.margin Close86.gap
  linarith only [hs,C86N02.net_identity hn,stage_price hn he,joint_price a hn he,
    C86N14.corrected a hn,A85N12.balance a hn he,A79N04.book hn,Balance78.separate hn,
    hp,div_nonneg hp.le (log_natCast_nonneg N),h4,A85N12.fee_nn a hn 4]

open Cut87
open Panel87 (remaining middle)
open Close86 (gap)

theorem cut_price (hn : threshold ≤ N) (he : Even N) :
    C86N02.rest N ≤ bill N (remaining N) + 0.0884484358864 * H N := by
  have htrim : C86N02.rest N ≤ bill N (tailRows N 39000) + 0.0224828218864 * H N := by
    have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
    norm_num [C86N05.node,C86N05.billRate] at h
    have h1 : C86N02.rest N ≤ bill N (strip N 39000) + C86N05.total N 0.45 := by
      have ht := cut N (plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
      change C86N02.rest N ≤ bill N (strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
      rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
    have hs : C86N04.peak N ⊆ B86N11.thin N :=
      Subset.trans (filter_subset _ _) (filter_subset _ _)
    have hc : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
    have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by
      norm_num; exact h
    unfold tailRows
    linarith only [h1,h2,cut N (strip N 39000) _ hs,hc]
  have hs : C86N01.first N 0.16675 0.16935 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h1 : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have h2 : bill N (C86N10.core N 0.2945) ≤ 0.055723 * H N :=
    C86N10.closed_slice hn he
  have hx : bill N (tailRows N 39000) ≤ bill N (middle N) + bill N (C86N01.first N 0.16675 0.16935) :=
    cut N _ _ hs
  unfold remaining
  linarith only [htrim,h1,h2,hx,cut N (middle N) (C86N10.core N 0.2945) (filter_subset _ _)]

theorem net (hn : threshold ≤ N) (he : Even N) :
    0.221075871770805341 * H N + unusedError N < Close87.net N + 0.178 * gap N := by
  unfold Close87.net
  linarith only [signed hn he,cut_price hn he]



section Projection
open A81N07 (stage hits)
open B86N11 (thin mixedRows)
open A86N11 (doubles)
open private Article169.BQ16.side_eq from Route60.Q16

/-- Incidences of a free row with at least two sides always miss
the thin set. On three or more sides the old return also applies. -/
private theorem table : ∀ b ∈ range 12, 3 ≤ b →
    173294 * b.choose 2 ≤ 1559185 * b / 10 + 96560 * b.choose 2 + 26000 * (b-1).choose 3 := by
  decide +kernel

private theorem projection_row (N : ℕ) (p : ℕ) (hp : p ∈ V20.survivors N) :
    0.1559 * ((Base60.b N p).choose 2:ℝ) +
    (if p ∈ stage N then 0.017394 * ((Base60.b N p).choose 2:ℝ) else 0) +
    (if p ∈ doubles N then (0.0221:ℝ) else 0) +
    (if p ∈ mixedRows N then (0.03875:ℝ) * hits N p else 0) ≤
    (if p ∈ V20.survivors N \ Unified77.free N then 0.1559 * ((Base60.b N p).choose 2:ℝ) else 0) +
    (if p ∈ (Unified77.free N).filter (fun r => 3 ≤ Base60.b N r) then
      0.09656 * ((Base60.b N p).choose 2:ℝ) + 0.026 * ((Base60.b N p-1).choose 3:ℝ) else 0) +
    (if p ∈ stage N \ thin N then 0.1559185 * (Base60.b N p:ℝ) else 0) := by
  have hb : Base60.b N p ≤ 11 := by
    rw [Article169.BQ16.side_eq hp]
    have := Clip76.cap hp
    omega
  have hd : p ∈ doubles N → Base60.b N p = 2 := fun h => (mem_filter.mp h).2
  have hm : p ∈ mixedRows N → Base60.b N p = 1 ∧ A81N07.u N p = 1 :=
    fun h => (mem_filter.mp h).2
  have ht : p ∈ thin N → Base60.b N p + A81N07.u N p ≤ 1 := fun h => (mem_filter.mp h).2
  by_cases hf : p ∈ Unified77.free N
  · have hs : p ∈ stage N := mem_filter.mpr ⟨hp,(mem_filter.mp hf).2⟩
    simp only [hs,mem_sdiff,hf,mem_filter,hp,true_and,not_true_eq_false,ite_true,ite_false]
    by_cases h : 3 ≤ Base60.b N p
    · have hn' : p ∉ thin N := fun h' => by have := ht h'; omega
      rw [ite_eq_right (show p ∉ doubles N from fun g => by have := hd g; omega),
        ite_eq_right (show p ∉ mixedRows N from fun g => by have := hm g; omega),
        ite_eq_left h,ite_eq_left hn']
      have t := table (Base60.b N p) (mem_range.mpr (by omega)) h
      have v := Nat.div_mul_le_self (1559185 * Base60.b N p) 10
      have h' : 1732940 * (Base60.b N p).choose 2 ≤ 1559185 * Base60.b N p +
          965600 * (Base60.b N p).choose 2 + 260000 * (Base60.b N p-1).choose 3 := by omega
      have w := (Nat.cast_le (α:=ℝ)).mpr h'
      push_cast at w
      linarith only [w]
    rw [ite_eq_right h]
    by_cases g : p ∈ mixedRows N
    · obtain ⟨e,f⟩ := hm g
      have hn' : p ∉ thin N := fun h' => by have := ht h'; omega
      have hd' : p ∉ doubles N := fun g' => by have := hd g'; omega
      norm_num [g,hd',hn',hits,e,f,Nat.choose]
    rw [ite_eq_right g]
    by_cases e : Base60.b N p = 2
    · have hn' : p ∉ thin N := fun h' => by have := ht h'; omega
      rw [ite_eq_left hn']
      split <;> norm_num [e,Nat.choose]
    have hd' : p ∉ doubles N := fun g' => e (hd g')
    rw [ite_eq_right hd',Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega)]
    split <;> simp; positivity
  have hd' : p ∉ doubles N := fun h => hf (mem_filter.mp (mem_filter.mp h).1).1
  have hm' : p ∉ mixedRows N := fun h => hf (mem_filter.mp (mem_filter.mp h).1).1
  have ht' : p ∉ thin N := fun h => hf (mem_filter.mp (mem_filter.mp h).1).1
  rw [ite_eq_right hd',ite_eq_right hm',ite_eq_left (mem_sdiff.mpr ⟨hp,hf⟩),
    ite_eq_right (show p ∉ (Unified77.free N).filter (fun r => 3 ≤ Base60.b N r) from
      fun h => hf (mem_filter.mp h).1)]
  simp only [mem_sdiff,ht',not_false_eq_true,and_true,add_zero]
  by_cases hs : p ∈ stage N
  · rw [ite_eq_left hs,ite_eq_left hs]
    interval_cases e : Base60.b N p <;> norm_num [Nat.choose]
  simp [hs]

theorem projection (hn : threshold ≤ N) :
    0.178 * A86N11.countPairs N + 0.017394 * C86N08.stagePairs N +
      0.03875 * (∑ p ∈ Unified77.free N, hits N p) + 0.0115 * Fine66.cube N 2 +
      0.356 * A78N17.plus00 N + C86N02.jointSpare N ≤
    C86N11.unspent N + C86N02.credit N := by
  have hf : Unified77.free N ⊆ V20.survivors N :=
    fun _ h => (mem_inter.mp (Support77.clean hn h)).1
  have hs : stage N ⊆ V20.survivors N := filter_subset _ _
  have hd : doubles N ⊆ V20.survivors N :=
    fun _ h => hf (mem_filter.mp (mem_filter.mp h).1).1
  have hm : mixedRows N ⊆ Unified77.free N := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have eq {s : Finset ℕ} (h : s ⊆ V20.survivors N) :
      (V20.survivors N).filter (fun p => p ∈ s) = s := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun g => h g))
  have h := sum_le_sum (s:=V20.survivors N) (projection_row N)
  simp only [sum_add_distrib,← sum_filter] at h
  rw [eq hs,eq hd,eq (hm.trans hf),eq sdiff_subset,eq ((filter_subset _ _).trans hf),
    eq (sdiff_subset.trans hs)] at h
  simp only [← mul_sum,sum_const,nsmul_eq_mul] at h
  have hu : 0.0221 * (A86N11.countPairs N - ((doubles N).card:ℝ)) ≤ A86N11.unused N 0.0221 :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)
  have hb : 0.1559185 * (∑ p ∈ stage N \ thin N, (Base60.b N p:ℝ)) ≤ C86N11.unspent N :=
    le_add_of_nonneg_left (sum_nonneg fun p _ => A80N07.mark_nn N p)
  have ha := A85N11.returned_floor hn
  simp only [sum_add_distrib,← mul_sum] at ha
  unfold C86N02.credit C86N02.idle C86N08.stagePairs
  linarith only [h,ha,hb,hu,A86N11.pair_count N,sum_sdiff (f:=hits N) hm]

theorem left_upper (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + reserve N + 0.178 * A79N13.anchorErr N + C86N02.bill N +
    C86N02.jointSpare N + C86N11.discount N + 0.0115 * Fine66.cube N 2 +
    0.356 * A78N17.plus00 N ≤ 1.28122768955480425 * H N := by
  have h : C86N02.rest N + C86N02.bill N = B86N11.due N := sum_sdiff (filter_subset _ _)
  unfold Close87.left Panel87.credit
  linarith only [h,C86N11.absolute hn he,projection hn,credit hn,A86N11.incidence hn he,
    C86N08.pairs_lower hn he,C86N08.stage_lower hn he]
end Projection

theorem density (hn : threshold ≤ N) (he : Even N) :
    1.242780089857838994 * H N + (500/89) * (C86N02.credit N + reserve N + unusedError N) +
      A79N13.anchorErr N < ((remaining N).card:ℝ) + gap N := by
  have h := net hn he
  unfold Close87.net Panel87.credit at h
  linarith only [h,credit hn,Panel87.cap hn,P13.hpos (above hn)]

/-- Combined return, including the part of the older absolute
sieve price not spent on thin rows. -/
theorem combined (hn : threshold ≤ N) (he : Even N) :
    0.06695831044519575 * H N + reserve N + 0.178 * A79N13.anchorErr N +
      C86N02.jointSpare N + 0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N ≤
    C86N11.unspent N + Panel87.credit N := by
  unfold Panel87.credit
  linarith only [projection hn,credit hn,A86N11.incidence hn he,
    C86N08.pairs_lower hn he,C86N08.stage_lower hn he]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + bill N (B86N11.thin N \ remaining N) + reserve N +
      0.178 * A79N13.anchorErr N + C86N02.jointSpare N + C86N11.discount N +
      0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N ≤ 1.28122768955480425 * H N := by
  have hs : remaining N ⊆ B86N11.thin N := by
    intro p hp
    exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1).1).1).1
  have h : bill N (B86N11.thin N \ remaining N) + bill N (remaining N) = B86N11.due N :=
    sum_sdiff hs
  unfold Close87.net
  linarith only [h,C86N11.absolute hn he,combined hn he]

#print axioms kept_floor
#print axioms credit
#print axioms direct
#print axioms stage_price
#print axioms net
#print axioms density
#print axioms projection
#print axioms left_upper
#print axioms combined
#print axioms absolute
end Article169.A88N14
