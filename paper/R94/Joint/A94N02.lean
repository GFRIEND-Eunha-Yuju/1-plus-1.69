import R66A18
import Rows93
import Quartic93
import R70A10

/-! Rank seven in Rows93.ranked. Localize the ten pair errors and the
triple errors, keep the R70A10 refunds, and remove one superfluous maximal
payment per tagged row. Independently use the pure fourth moment to bound
the outer rows and the part of the inner set with at least four anchors.
The final cap takes a minimum, so no estimate is paid twice. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A94N02
open Finset Real Sift Angle Tables Pricing
variable {N p : ℕ}
open R66A20
open private Article169.R66A20.cost Article169.R66A20.encode Article169.R66A20.stripCode
  Article169.R66A20.label Article169.R66A20.subset_pool from R66A20
open private Article169.BG12.fast from Route57.G12
open private Article169.R70A10.envelope
  Article169.R70A10.low_eq from R70A10

open private Article169.U17.separated from Article169.U17
open private Article169.R70A10.facts from R70A10

/-- Seven distinct rough prime factors leave space for at most two
in the charged region, even when the two tariffs are different. -/
theorem two_marks (hn : threshold ≤ N) (hp : p ∈ R66A20.pool N) :
    (V17.factors N (N-p)).card ≤ 2 := by
  obtain ⟨hl,hk⟩ := mem_filter.mp hp
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
  have hsq := (Exceptions.conditions hc hr).2.2.2.2
  let F := (N-p).primeFactors
  let S := U17.largeFactors N (N-p)
  have hf : F.card = 7 :=
    (List.toFinset_card_of_nodup hsq.nodup_primeFactorsList).trans hk
  have hs : S ⊆ F := filter_subset _ _
  have hb : (∑ q ∈ F, ((0.087:ℝ) + if q ∈ S then 0.17575 else 0)) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (BG02.sum_size (above hn) (Nat.sub_le N p))
    intro q hq
    split
    · rename_i he
      unfold V04.size
      linarith only [(mem_filter.mp he).2]
    · unfold V04.size
      linarith only [hr.2 q hq]
  have hS : S.card ≤ 2 := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hf,Nat.cast_ofNat,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul] at hb
    have hlt : (S.card:ℝ) < 3 := by linarith only [hb]
    have : S.card < 3 := by exact_mod_cast hlt
    omega
  have hd : (↑(range 19) : Set ℕ).PairwiseDisjoint (U17.segment N (N-p)) := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact Article169.U17.separated N (N-p) h (mem_range.mp hj)
    · exact (Article169.U17.separated N (N-p) h (mem_range.mp hi)).symm
  rw [V17.factors,card_sigma,← card_biUnion hd]
  refine (card_le_card ?_).trans hS
  intro q hq
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hq
  exact U17.segment_subset N (N-p) ((mem_range.mp hi).trans (by decide : 19 < 20)) hi'

theorem two_fees (hn : threshold ≤ N) (hp : p ∈ R66A20.pool N) :
    pay (charge N) (N-p) ≤ 3.1698112 := by
  have ht : ∀ i : Fin 19, penalties.getD i.val 0 ≤ 15849056 := by decide +kernel
  rw [V17.pay_eq_sum]
  have h : ((V17.factors N (N-p)).card:ℝ) ≤ 2 := by exact_mod_cast two_marks hn hp
  refine le_trans (sum_le_sum (g := fun _ => (1.5849056:ℝ)) ?_) ?_
  · intro t ht'
    have hh : (penalties.getD t.1 0 : ℝ) ≤ 15849056 := by
      exact_mod_cast ht ⟨_,mem_range.mp (mem_sigma.mp ht').1⟩
    unfold V17.fee
    linarith only [hh]
  · rw [sum_const,nsmul_eq_mul]
    linarith only [h]

def tagged (N : ℕ) := (R66A20.pool N).filter fun p => 13 ∈ word N p

/-- The original envelope reserved three maximal fees on every tagged row.
The upper bound covers both positive raw weight and actual payment. -/
theorem tag_cap (hn : threshold ≤ N) (hp : p ∈ tagged N) :
    U20.residual N (N-p) + pay (charge N) (N-p) ≤ 3.1698112 := by
  obtain ⟨h,ht⟩ := mem_filter.mp hp
  have hu : Article169.BG12.fast (word N p) ≤ 27169809 := by
    by_cases hv : 0 < Article169.BG12.fast (word N p)
    · rcases (Article169.R70A10.facts h).2.1 ht hv with ⟨_,ha⟩ | ⟨_,ha⟩ <;> omega
    omega
  have hh : (Article169.BG12.fast (word N p):ℝ) ≤ 27169809 := by exact_mod_cast hu
  rw [U20.residual,← le_sub_iff_add_le]
  exact max_le (by linarith only [Article169.R70A10.envelope h,hh])
    (sub_nonneg.mpr (two_fees hn h))

theorem extra_point (hn : threshold ≤ N) (hp : p ∈ R66A20.pool N) :
    U20.residual N (N-p) + pay (charge N) (N-p) +
      (R70A10.rebate (word N p):ℝ) / 10^7 + (if 13 ∈ word N p then 1.5849056 else 0) ≤
      (R70A10.price (word N p):ℝ) / 10^7 := by
  split
  · rename_i ht
    have hb := (add_le_add_left (le_max_right _ _) _).trans (Article169.R70A10.facts hp).1
    rw [ite_eq_left ht] at hb
    have hr : (47547168:ℝ) + (R70A10.rebate (word N p):ℝ) ≤ (R70A10.price (word N p):ℝ) := by
      exact_mod_cast hb
    linarith only [hr,tag_cap hn (mem_filter.mpr ⟨hp,ht⟩)]
  · rw [add_zero]
    exact R70A10.point hp

open private Article169.R64A13.realize Article169.R64A13.fits from R64A13
/-- The new credit is genuinely positive for arbitrarily large even targets. -/
theorem tag_witness (B : ℕ) :
    ∃ N ≥ max threshold B, Even N ∧ 0 < (tagged N).card := by
  let s : List (ℕ × ℕ) := [(1100,1),(1120,1),(1150,1),(1220,2),(1300,2),(1310,2),(2800,15)]
  have hf : ∀ x ∈ s, Article169.R64A13.fits x := by
    unfold s Article169.R64A13.fits
    decide +kernel
  obtain ⟨N,hn,he,hp,hk,hm⟩ := Article169.R64A13.realize (max threshold B) (le_max_left _ _)
    s (by unfold s; decide) (by unfold s; decide) (by unfold s; decide)
      (by unfold s; decide) (by unfold s; decide) hf
  refine ⟨N,hn,he,card_pos.mpr ⟨3,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hk⟩,?_⟩⟩⟩
  rw [word,V20.low,hm]
  unfold s
  decide


/-- Keep the entire R70 refund and also return one maximal fee per
tagged rank-seven complement. This remains true for a tag with zero payment. -/
theorem reprice (hn : threshold ≤ N) :
    reduced N (charge N) 7 + R70A10.refunds N + 1.5849056 * (tagged N).card ≤
      tariff R70A10.rates (10^7) N + R70A10.extra N := by
  have h := sum_le_sum (s := R66A20.pool N) fun _ hp ↦ extra_point hn hp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  rw [← R70A10.transpose,← sum_sdiff (Article169.R66A20.subset_pool hn)]
  change (∑ p ∈ R66A20.pool N, U20.residual N (N-p)) + _ + _ ≤ _
  unfold R70A10.refunds tagged
  linarith only [h]

/- Replace the totalErr in R66A20's ten rectangular estimates by the
   error for eligible pairs, localized before the numerical comparison. -/
open Charge55 GoldbachBelowTwo.Sieve BQ16
open private Article169.R64A09.in_strip Article169.R64A09.support
  Article169.R64A09.budget Article169.R64A09.main from R64A09
open private Article169.BQ12.fits from Route60.Q12
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.acts from Route60.Q16
open private Article169.R66A20.diag_eq Article169.R66A20.cross_eq
  Article169.R66A20.ordered Article169.R66A20.cmp Article169.R66A20.box
  Article169.R66A20.cell from R66A20
attribute [local irreducible] Mertens52.eps
variable {i j : ℕ}
local notation "inS" => Article169.R64A09.in_strip
local notation "acts" => Article169.BQ16.acts
local notation "keys" => Article169.BQ16.keys
local notation "budget" => Article169.R64A09.budget

private theorem improved_product (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤ 12.902353 * (0.999998956765 * H N) := by
  have hl : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from above hn))
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num [ordinary] : 0.01 ≤ ordinary) (by norm_num [ordinary]))
  have hm := mul_le_mul (R66A03.mass_le hn) hd (positive_density he ordinary).le
    ((BL01.mass_nonneg N).trans (R66A03.mass_le hn))
  refine hm.trans ?_
  refine le_trans (b := (1.000000000001 * (1.12291902 / ordinary)) * H N)
    (le_of_eq (by unfold H; ring)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [ordinary]) (P13.hpos (above hn)).le


private theorem compare_set (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ BQ12.pairs N) :
    (∑ t ∈ S, acts N t) ≤ (∑ t ∈ S, Article169.R64A09.main N t) + 6.033e-12 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  have h := A85N12.localized a (s := S) (D := BE07.radius N) (k := 2) hn he
    (by norm_num [ordinary]) (le_refl ordinary)
    (fun _ ht ↦ Article169.BQ12.fits hn (hs ht))
    (fun _ ht => (mem_powersetCard.mp (hs ht)).2)
    (fun _ ht ↦ Article169.R64A09.support hn (hs ht)) true
  have hh : 1.00000000000001 * A85N12.fee a 2 ≤ 6.033e-12 * H N := by
    unfold A85N12.fee
    linarith only [ha,A85N12.split_net a,hx 1,hx 3,hx 4,P13.hpos (above hn)]
  refine le_trans ?_ (add_le_add le_rfl (h.trans hh))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (Test53.tests hn he
    (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private theorem diag_upper (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 3 7)
    {B : ℚ} (hb : 0 ≤ budget i i ∧ 12.902353 * budget i i ≤ 2 * B) :
    BQ16.diag N i ≤ (B:ℝ) * (0.999998956765 * H N) + 6.033e-12 * H N := by
  rw [Article169.R66A20.diag_eq N hi]
  have ht : (J12a.band N i).powersetCard 2 ⊆ BQ12.pairs N := by
    intro t h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨fun _ hq ↦ inS hi (hs hq),hc⟩
  refine (compare_set hn he ht).trans (add_le_add ?_ le_rfl)
  have hh := (Article169.R66A20.ordered hn he hi).trans (mul_le_mul_of_nonneg_right
    (improved_product hn he) (Rat.cast_nonneg.mpr hb.1))
  have hu := (Rat.cast_le (K := ℝ)).mpr hb.2
  push_cast at hu
  linarith only [hh,mul_le_mul_of_nonneg_right hu (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.999998956765) (P13.hpos (above hn)).le)]

private theorem cross_upper (hn : threshold ≤ N) (he : Even N)
    (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7) (hne : i ≠ j)
    {B : ℚ} (hb : 0 ≤ budget i j ∧ 12.902353 * budget i j ≤ B) :
    cross N i j ≤ (B:ℝ) * (0.999998956765 * H N) + 6.033e-12 * H N := by
  rw [Article169.R66A20.cross_eq hi hj hne]
  have ht : keys N i j ⊆ BQ12.pairs N := by
    intro t h
    obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr
      ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    change r ∈ ({p,q} : Finset ℕ) at hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact inS hi hp
    · exact inS hj hq
  refine (compare_set hn he ht).trans (add_le_add ?_ le_rfl)
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
  have hh := (Article169.R66A20.box hn he hi hj).trans (mul_le_mul_of_nonneg_right
    (improved_product hn he) (Rat.cast_nonneg.mpr hb.1))
  have hu := (Rat.cast_le (K := ℝ)).mpr hb.2
  push_cast at hu
  refine le_trans ?_ (show (∑ x ∈ J12a.band N i ×ˢ J12a.band N j, Article169.R66A20.cell N x) ≤ (B:ℝ) * (0.999998956765 * H N) by
    linarith only [hh,mul_le_mul_of_nonneg_right hu (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.999998956765) (P13.hpos (above hn)).le)])
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  exact Article169.R66A20.cmp hn he hi hj hp hq (Article169.BQ16.apart hne hp hq)

open private Article169.R66A18.transpose Article169.R66A18.main_cube
  Article169.R66A18.middle_eq Article169.R66A18.numeric_middle from R66A18
open private Article169.BP12.sub from Route59.P12
open private Article169.BQ14.other_cover Article169.BQ14.integrated from Route60.Q14
open private Article169.R70A16.loss from R70A16
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri10_local
  Article169.Side75A17.tri12_local Article169.Side75A17.tri20_local from Side75A17

private theorem err3 (hn : threshold ≤ N) (he : Even N) :
    Next75A17.tripleErr N ≤ 4.902e-12 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [ha,hm,B90N11.joint_error a hn he,h1,h2,P13.hpos (above hn)]

private theorem component (hn : threshold ≤ N) (he : Even N)
    (P : ℕ → Prop) [DecidablePred P] :
    Article169.R70A16.loss N P ≤ 4.902e-12 * H N := by
  refine le_trans (sum_le_sum fun t _ ↦ ?_) (err3 hn he)
  split
  · exact le_rfl
  · exact abs_nonneg _

private theorem early3 (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.0251639368090137895 * (T09.X N * Q11.density (small N ordinary)) +
      4.902e-12 * H N := by
  rw [BG17.moments_eq hn]
  refine le_trans ?_ (add_le_add (A93N03.main_bound hn he) (A92N11.error hn he))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (A92N11.rad N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private theorem middle3 (hn : threshold ≤ N) (he : Even N) :
    BP12.third N (BP12.middle N) ≤
      (0.99987571 * 0.00557049374129) * (T09.X N * Q11.density (small N ordinary)) +
      4.902e-12 * H N := by
  rw [Article169.R66A18.transpose (Article169.BP12.sub N)]
  have hm := Article169.R66A18.main_cube hn he (Article169.BP12.sub N)
    (K := 0.00557049374129) (by
      rw [Article169.R66A18.middle_eq]
      have hc := Article169.BQ14.other_cover hn
      refine (Article169.BQ14.integrated hn hc hc).trans ?_
      have h := (Rat.cast_le (K := ℝ)).mpr Article169.R66A18.numeric_middle
      norm_num at h ⊢
      exact h)
  have hh : (∑ t ∈ (BP12.middle N).powersetCard 3, BG17.err N t) ≤ 4.902e-12 * H N := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)) (err3 hn he)
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hs.trans (Article169.BP12.sub N),hc⟩
  refine le_trans ?_ (add_le_add hm hh)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

theorem finite (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 7 + R70A10.refunds N + 1.5849056 * (tagged N).card <
      9.430279662308 * H N := by
  refine lt_of_le_of_lt (reprice hn) ?_
  have h33 := diag_upper hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441765) (by decide +kernel)
  have h34 := cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516964) (by decide +kernel)
  have h35 := cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112170260) (by decide +kernel)
  have h36 := cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244716388) (by decide +kernel)
  have h44 := diag_upper hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364167218) (by decide +kernel)
  have h45 := cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193396319) (by decide +kernel)
  have h46 := cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340895512) (by decide +kernel)
  have h55 := diag_upper hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981722493) (by decide +kernel)
  have h56 := cross_upper hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220105652) (by decide +kernel)
  have h66 := diag_upper hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267596899) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  have hs := Article169.Side75A17.side_explicit_local hn he
  have ht := Article169.Side75A17.tri10_local hn he
  have hu := Article169.Side75A17.tri12_local hn he
  have hv := Article169.Side75A17.tri20_local hn he
  norm_num [tariff,R70A10.rates,R70A10.extra]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,early3 hn he,middle3 hn he,
    hs,ht,hu,hv,component hn he (fun k => 4 ≤ k ∧ k ≤ 6),component hn he (fun k => k = 9),
    component hn he (fun k => k = 1),component hn he (fun k => k = 8),
    improved_product hn he,P13.hpos (above hn)]


/- For the rank-seven word, retain the full four-anchor multiplicity.
   The high digit 14 was removed when constructing R66A20.word. -/
private def property (s : List ℕ) : Prop :=
  let z := s.count 0
  (s.length < 7 ∨ 13 ∈ s → Article169.BG12.fast s ≤ 26637732 * (z.choose 4 : ℤ)) ∧
  (4 ≤ z → Article169.BG12.fast s ≤ 118335847 * (z.choose 4 : ℤ))

private instance (s : List ℕ) : Decidable (property s) := by unfold property; infer_instance

private def checkWord (t : List ℕ) : Bool := decide (property (t.filter (· < 14)))

set_option maxHeartbeats 550000000 in
private theorem checked :
    (X01.enum Article169.R66A20.cost 7 1000000 0).all checkWord = true := by
  decide +kernel

private theorem word_bounds (hp : p ∈ R66A20.pool N) : property (word N p) := by
  obtain ⟨hl,hr⟩ := mem_filter.mp hp
  have hx := List.all_eq_true.mp checked _ (Article169.R66A20.encode hl hr)
  simp only [checkWord, Article169.R66A20.stripCode, decide_eq_true_eq] at hx
  exact hx

private theorem four (hn : threshold ≤ N) (hp : p ∈ R66A20.pool N) :
    (word N p).count 0 = (Anchor57.start N p).card :=
  Article169.R66A20.label (Article169.R66A20.subset_pool hn hp) (by decide : 0 < 8)

def weight (N p : ℕ) : ℝ := ((Anchor57.start N p).card.choose 4 : ℝ)
def outer (N : ℕ) := R66A20.pool N \ R70A10.inner N

theorem outer_point (hn : threshold ≤ N) (hp : p ∈ outer N) :
    U20.residual N (N-p) ≤ 2.6637732 * weight N p := by
  obtain ⟨h,ho⟩ := mem_sdiff.mp hp
  have tag : (word N p).length < 7 ∨ 13 ∈ word N p := by
    refine or_iff_not_imp_left.mpr fun hl ↦ ?_
    by_contra ht
    apply ho
    refine mem_filter.mpr ⟨h,fun i hi ↦ ?_⟩
    rw [← Article169.R70A10.low_eq h (le_of_not_gt hl)] at hi
    have hb : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    by_contra hh
    have he : i = 15 := by omega
    subst i
    exact ht (List.mem_map.mpr ⟨15,hi,by decide⟩)
  have h0 := (word_bounds h).1 tag
  rw [four hn h] at h0
  have hu : (Article169.BG12.fast (word N p):ℝ) ≤ 26637732 * weight N p := by
    unfold weight
    exact_mod_cast h0
  have hc : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun i _ ↦ charge_nonneg N i _
  exact max_le (by linarith only [hu,hc,Article169.R70A10.envelope h])
    (by unfold weight; positivity)

/-- A charged survivor has five anchors as soon as its residual is positive.
Each such row contributes five quartets, and pays at least 0.7924528. -/
theorem charged_point (hn : threshold ≤ N) (hp : p ∈ R70A10.charged N) :
    U20.residual N (N-p) ≤ 0.38490562 * weight N p := by
  obtain ⟨h,hc⟩ := mem_filter.mp hp
  by_cases hr : 0 < U20.residual N (N-p)
  · obtain ⟨hs,hv⟩ := R70A10.charged_shape h hc hr
    rw [weight, ← four hn h, hs, show ([0,0,0,0,0,12,13] : List ℕ).count 0 = 5 by decide,
      show Nat.choose 5 4 = 5 by decide,Nat.cast_ofNat]
    linarith only [hv,R70A10.pay_floor hc]
  exact (le_of_not_gt hr).trans (by unfold weight; positivity)

private theorem estimate (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ} {c : ℝ}
    (hs : s ⊆ R66A20.pool N) (hc : 0 ≤ c)
    (hp : ∀ p ∈ s, U20.residual N (N-p) ≤ c * weight N p) :
    (∑ p ∈ s, U20.residual N (N-p)) + c *
      (∑ p ∈ V20.survivors N \ s, weight N p) ≤ c * (0.001790463146385 * H N) := by
  have ha := hs.trans (Article169.R66A20.subset_pool hn)
  have h := sum_le_sum hp
  rw [← mul_sum] at h
  refine le_trans (add_le_add_left h _) ?_
  rw [← mul_add, add_comm, sum_sdiff ha]
  exact mul_le_mul_of_nonneg_left (Quartic93.fourth hn he) hc

theorem outer_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ outer N, U20.residual N (N-p)) ≤ 0.00476938774492804 * H N := by
  have h := estimate hn he (s:=outer N) sdiff_subset (by norm_num : (0:ℝ) ≤ 2.6637732)
    (fun _ hp => outer_point hn hp)
  have h0 : 0 ≤ ∑ p ∈ V20.survivors N \ outer N, weight N p :=
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [h,h0,P13.hpos (above hn)]

theorem charged_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ R70A10.charged N, U20.residual N (N-p)) ≤ 0.00068915932744647 * H N := by
  have h := estimate hn he (s:=R70A10.charged N) (filter_subset _ _)
    (by norm_num : (0:ℝ) ≤ 0.38490562) (fun _ hp => charged_point hn hp)
  have h0 : 0 ≤ ∑ p ∈ V20.survivors N \ R70A10.charged N, weight N p :=
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [h,h0,P13.hpos (above hn)]


/-- Inside the low word there is no tariff. Keep the rows with at most
three first-band factors as the remaining untreated set. -/
def core (N : ℕ) :=
  (R70A10.inner N).filter fun p => (Anchor57.start N p).card < 4

def load7 (N : ℕ) (s : Finset ℕ) := ∑ p ∈ s, V17.positive N (N-p)
def quarts (N : ℕ) (s : Finset ℕ) := ∑ p ∈ s, weight N p

private theorem nonneg (N : ℕ) (s : Finset ℕ) : 0 ≤ quarts N s :=
  sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private theorem no_fee (hp : p ∈ R70A10.inner N) : pay (charge N) (N-p) = 0 :=
  Z16.pay_eq_zero_of_no15 (fun h ↦ lt_irrefl _ ((mem_filter.mp hp).2 15 h))

private theorem charged_sub (N : ℕ) : R70A10.charged N ⊆ outer N := by
  intro p hp
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨hp, fun h ↦ hc.ne' (no_fee h)⟩

/-- On the outer part count each quartet once. A quartet from a charged
row is priced at 0.38490562 instead of the outer maximum 2.6637732. -/
theorem outer_split (hn : threshold ≤ N) :
    reduced N (charge N) 7 + 2.27886758 * quarts N (R70A10.charged N) ≤
      load7 N (R70A10.inner N) + 2.6637732 * quarts N (outer N) := by
  have hi : (∑ p ∈ R70A10.inner N, U20.residual N (N-p)) = load7 N (R70A10.inner N) := by
    refine sum_congr rfl fun p hp ↦ ?_
    rw [U20.residual,no_fee hp,sub_zero]
    rfl
  have hh := sum_le_sum (s:=outer N \ R70A10.charged N)
    fun p hp ↦ outer_point hn (mem_sdiff.mp hp).1
  have hc := sum_le_sum (s:=R70A10.charged N) fun p hp ↦ charged_point hn hp
  rw [← mul_sum,sum_sdiff_eq_sub (charged_sub N),sum_sdiff_eq_sub (charged_sub N)] at hh
  rw [← mul_sum] at hc
  change (∑ p ∈ R66A20.pool N, U20.residual N (N-p)) + _ ≤ _
  rw [← sum_sdiff (show R70A10.inner N ⊆ R66A20.pool N from filter_subset _ _),hi]
  unfold quarts
  unfold outer at hh ⊢
  linarith only [hh,hc]

theorem inner_bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 7 ≤ load7 N (R70A10.inner N) + 0.00476938774492804 * H N := by
  have hq : quarts N (outer N) ≤ 0.001790463146385 * H N :=
    le_trans (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset.trans (Article169.R66A20.subset_pool hn)) (fun _ _ _ => Nat.cast_nonneg _))
        (Quartic93.fourth hn he)
  linarith only [outer_split hn,hq,nonneg N (R70A10.charged N),P13.hpos (above hn)]

private theorem inner_excess (hn : threshold ≤ N) :
    load7 N (R70A10.inner N) ≤ load7 N (core N) + 11.8335847 * quarts N (R70A10.inner N) := by
  have h : core N ⊆ R70A10.inner N := filter_subset _ _
  unfold load7 quarts
  rw [← sum_sdiff h, add_comm _ (∑ p ∈ core N, V17.positive N (N-p))]
  apply add_le_add le_rfl
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show R70A10.inner N \ core N ⊆ R70A10.inner N from sdiff_subset)
    (fun _ _ _ => by unfold weight; positivity))
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hi,hout⟩ := mem_sdiff.mp hp
  have hh := (mem_filter.mp hi).1
  have hz : 4 ≤ (Anchor57.start N p).card :=
    le_of_not_gt fun ht => hout (mem_filter.mpr ⟨hi,ht⟩)
  have huv := (word_bounds hh).2 (by rw [four hn hh]; exact hz)
  rw [four hn hh] at huv
  have hu : (Article169.BG12.fast (word N p):ℝ) ≤ 118335847 * weight N p := by
    unfold weight
    exact_mod_cast huv
  exact max_le (by linarith only [hu,Article169.R70A10.envelope hh])
    (by unfold weight; positivity)

/-- Use a single budget for the entire outer set and the inner rows
with at least four anchors. Neither subpopulation spends it twice. -/
theorem core_bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 7 + 9.1698115 * quarts N (outer N) +
      2.27886758 * quarts N (R70A10.charged N) ≤
      load7 N (core N) + 0.021187597294975397 * H N := by
  have hx : quarts N (outer N) + quarts N (R70A10.inner N) ≤ 0.001790463146385 * H N := by
    unfold quarts outer
    rw [sum_sdiff (show R70A10.inner N ⊆ R66A20.pool N from filter_subset _ _)]
    exact le_trans (sum_le_sum_of_subset_of_nonneg
      (Article169.R66A20.subset_pool hn) (fun _ _ _ => Nat.cast_nonneg _)) (Quartic93.fourth hn he)
  linarith only [hx,outer_split hn,inner_excess hn,P13.hpos (above hn)]

def cap7 (N : ℕ) := min
  (9.430279662308 * H N - R70A10.refunds N - 1.5849056 * (tagged N).card)
  (min (load7 N (R70A10.inner N) + 2.6637732 * quarts N (outer N) -
         2.27886758 * quarts N (R70A10.charged N))
       (load7 N (core N) + 0.021187597294975397 * H N -
         9.1698115 * quarts N (outer N) - 2.27886758 * quarts N (R70A10.charged N)))

theorem rank_seven (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 7 ≤ cap7 N := by
  refine le_min ?_ (le_min ?_ ?_)
  · linarith only [finite hn he]
  · linarith only [outer_split hn]
  · linarith only [core_bound hn he]

def firstFour (N : ℕ) := ∑ i ∈ Ico 3 7, reduced N (charge N) i

theorem ranked (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Rows93.limit N - (firstFour N + cap7 N)) / 18 < (D b170 N:ℝ) := by
  have h := Rows93.ranked hn he
  have eq : Rows93.ranks N = firstFour N + reduced N (charge N) 7 := by
    unfold Rows93.ranks firstFour
    rw [show Ico 3 8 = insert 7 (Ico 3 7 : Finset ℕ) by decide,
      sum_insert (by decide : 7 ∉ (Ico 3 7 : Finset ℕ)), add_comm]
  rw [eq] at h
  linarith only [h,rank_seven hn he]


/-- A failure with the original seventh-rank allowance still available
needs substantial contributions from both the low set and its sparse part. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    Rows93.limit N - firstFour N < Angle.p 7 * H N ∨
    (0.024441054566305765 * H N < load7 N (R70A10.inner N) ∧
     0.008022845016258408 * H N + 9.1698115 * quarts N (outer N) +
       2.27886758 * quarts N (R70A10.charged N) < load7 N (core N)) := by
  by_cases hd : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ)
  · exact Or.inl hd
  right
  rcases lt_or_ge (Rows93.limit N - firstFour N) (Angle.p 7 * H N) with h|h
  · exact Or.inl h
  right
  have hp : 0.029210442311233805 ≤ Angle.p 7 := by
    norm_num [Angle.p,Angle.numerators,Angle.common,List.getD]
  have hu : 0.029210442311233805 * H N < cap7 N := by
    linarith only [ranked hn he,le_of_not_gt hd,h,
      mul_le_mul_of_nonneg_right hp (P13.hpos (above hn)).le]
  unfold cap7 at hu
  obtain ⟨hi,hc⟩ := lt_min_iff.mp (lt_min_iff.mp hu).2
  have hq : quarts N (outer N) ≤ 0.001790463146385 * H N :=
    le_trans (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset.trans (Article169.R66A20.subset_pool hn)) (fun _ _ _ => Nat.cast_nonneg _))
        (Quartic93.fourth hn he)
  exact ⟨by linarith only [hi,hq,nonneg N (R70A10.charged N),P13.hpos (above hn)],
    by linarith only [hc]⟩

#print axioms obstruction
#print axioms two_marks
#print axioms two_fees
#print axioms tag_cap
#print axioms extra_point
#print axioms tag_witness
#print axioms reprice
#print axioms finite
#print axioms outer_point
#print axioms charged_point
#print axioms outer_bound
#print axioms charged_bound
#print axioms outer_split
#print axioms inner_bound
#print axioms core_bound
#print axioms rank_seven
#print axioms ranked
end Article169.A94N02
