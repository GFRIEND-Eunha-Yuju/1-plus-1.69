import Close90
import A90N06
import A86N17
import A88N12

/-! Reprice the original combined row sum with one full account.
The late singleton test retains its wide support. The marked part of
the root pays for the same marked moduli in the mixed sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.B90N11
open Finset Real Sift Charge55
open A85N12 (Account)
variable {N : ℕ}

section Mixed
open Kernel53 Scheme53 Ideal53 Ux17 Duo55
open private Article169.Mixed79.mixed_tail Article169.Mixed79.mixed_base from Mixed79
variable {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}
private theorem transport (a : Account N) (hn : threshold ≤ N) (he : Even N)
    (hw : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ))
    (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ 0.00000000000001) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      1.00000000000001 * A85N12.hard a + 0.000000000004901 * H N := by
  let K := 29/10^15 * (T09.X N * Q11.density (small N ordinary))
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : (∑ t ∈ s, K * (1 / (modulus t).totient)) ≤ 0.000000000004901 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Marks79.sum hn hs) hK).trans ?_
    unfold K
    linarith only [Bias79.upper hn he]
  have ht := Article169.Mixed79.mixed_tail a.B a.Y hn hne hs D hw up
  have hc := Article169.Mixed79.mixed_base a.B a.Y hne hs hu
  have h : (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (∑ t ∈ s, |Bias79.change N (modulus a.B) a.Y (up t) (D t) (modulus t)|) +
      (∑ t ∈ s, K * (1 / (modulus t).totient)) +
      0.00000000000001 * ∑ t ∈ s, |Bias79.rest N (modulus a.B) a.Y (modulus t)| := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun t hmem => ?_
    obtain ⟨_,hte⟩ := hs t hmem
    refine (abs_sub_le _ (Ux17.center (up t) N (modulus t) ordinary (D t)) _).trans
      (add_le_add (A85N12.estimate a hn he (by norm_num [ordinary]) le_rfl
        (T02.eligible_separated hte) (up t) _) ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    have hz : Bias79.rest N (modulus a.B) a.Y (modulus t) = Ux17.E N (modulus t) := by
      rcases a.spec with h|⟨h,_⟩
      · simp [Bias79.rest,Bias79.bias,h]
      exact Bias79.zero_base h (T02.eligible_separated hte)
    rw [hz]
    exact mul_le_mul_of_nonneg_right (hb t hmem) (abs_nonneg _)
  unfold A85N12.hard Bias79.hard
  linarith only [h,hx,ht,hc]

open B76N17 (singleErr)
open Next75A17 (rows pairErr tripleErr)
open private Article169.Next75A17.two Article169.Next75A17.base
  Article169.Next75A17.base_pos Article169.Next75A17.base_id from Next75A17
open private Article169.BE15.level_lt from Route56.E15
open private Article169.BG17.fits from Route57.G17
open private Article169.A80N17.expanded Article169.A80N17.degree Article169.A80N17.included from A80N17

open A80N17 (wideErr)
local notation "expanded" => Article169.A80N17.expanded
local notation "degree" => Article169.A80N17.degree
local notation "included" => Article169.A80N17.included
theorem joint_error (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    singleErr N + (wideErr N + tripleErr N) ≤
      1.00000000000001 * A85N12.hard a + 0.000000000004901 * H N := by
  let T := (early N).powersetCard 3
  let U := expanded N ∪ T
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let D := fun t : Finset ℕ ↦ if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t
  let up := fun t : Finset ℕ ↦ decide (t.card ≠ 2)
  have hd : Disjoint (expanded N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := degree hn hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [degree hn h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      swap
      · exact (included hn h).2
      rcases mem_union.mp h with h|h
      · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
      have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
      exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with h|h
    · rw [degree hn h]; decide
    · rw [(mem_powersetCard.mp h).2]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have allInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
      (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_, ?_⟩
      · simpa [D,modulus] using R70A12.supported hn hq
      · rw [show modulus {q} = q by simp [modulus]]
        exact (Prime55.facts hn hq).2.2.2.le.trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
    obtain ⟨hc,he',hu⟩ := info t h
    rw [show D t = BE07.radius N t by simp [D, nd t h]]
    refine ⟨hc,he',width_le hn hu,?_⟩
    have hl : 1 ≤ level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (up t) N ordinary (D t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := transport (s := A ∪ U) (D := D) a hn he (fun t ht ↦ (allInfo t ht).2.2.1)
    (fun t ht ↦ (allInfo t ht).1) (fun t ht ↦ (allInfo t ht).2.1)
    (fun t ht ↦ (allInfo t ht).2.2.2) up hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ h
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_)
      (add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_))
    · rw [show up {q} = true by simp [up],show D {q} = R70A12.wide N q by simp [D,modulus],
        show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · rw [show up t = false by simp [up,degree hn ht],
        show D t = BE07.radius N t by simp [D,degree hn ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
      exact le_rfl

end Mixed
open A86N17 (rest pairCredit splitSaving saved)
open private Article169.A86N17.reserve_price Article169.A86N17.local_loss from A86N17
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

open A79N17 (singleCredit singleCredit_nonneg single_price)
open A80N17 (wideErr)
section Root
open Kernel53 Ideal53 Ux17
open A78N17 (radius)
open A85N12 (hard change estimate)
open private Article169.Pooled79.root_tail from Pooled79
theorem root (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    0.999778930155706 * (T09.X N * Q11.density (small N ordinary)) + hard a -
      1.00000000000001 * A85N12.full a ≤ Book52.sift N ordinary := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ Bias79.error N (modulus a.B) a.Y := by
    have h0 := single_le_sum (f := fun q ↦ |Bias79.rest N (modulus a.B) a.Y q|) (fun _ _ ↦ abs_nonneg _) hi
    have hz : Bias79.rest N (modulus a.B) a.Y 1 = Ux17.E N 1 := by
      rcases a.spec with h|⟨h,_⟩
      · simp [Bias79.rest,Bias79.bias,h]
      exact Bias79.zero_base h (d:=1) (fun _ _ ↦ Nat.coprime_one_left _)
    rw [hz] at h0
    exact h0
  have hb : |T04.beta false N ordinary (radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  have h₁ := estimate a hn he (by norm_num [ordinary]) le_rfl (d:=1)
    (fun _ _ ↦ Nat.coprime_one_left _) false (radius N)
  rw [Nat.totient_one,Nat.cast_one,div_one,mul_one] at h₁
  have h := (abs_le.mp h₁).1
  rw [Ux17.center,T04.center,price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hm := mul_le_mul_of_nonneg_right (D89N01.factor_lower hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have ht : |change a ordinary false (radius N) 1| ≤
      Bias79.error N (modulus a.B) a.Y - hard a := Article169.Pooled79.root_tail a.B a.Y hn
  unfold A85N12.full
  linarith only [h,hm,ht,Bias79.upper hn he,(abs_le.mp hk).1,P13.hpos (above hn),
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]
end Root
section Tariff
open Tables Thin Kernel53 Ideal53 Ux17 Prime55
open BD15 (rate)
open R70A12 (wide mult)
open private Article169.BE15.by_level from Route56.E15
open private Article169.A79N17.delta from A79N17
theorem tariff : (∑ i ∈ range 16, rate i * (A90N06.budget i:ℝ)) ≤ 13.674554345610065197287 := by
  have h : (∑ i ∈ range 16, (Duo55.fee i : ℚ) / 10^7 * A90N06.budget i) ≤ 13.674554345610065197287 := by
    decide +kernel
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at h'
  exact le_trans h' (by norm_num)
theorem integrated (hn : threshold ≤ N) :
    (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, mult N q / ((q:ℝ)-1)) ≤ 13.674554345610065197287 := by
  refine le_trans ?_ tariff
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (A90N06.band_mass hn (mem_range.mp hi)) (BD19.rate_nonneg i)
theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, rate (level N q) *
      (scalar N (wide N q) / ((q:ℝ)-1))) ≤
      13.674554345610065197287 * (T09.X N * Q11.density (small N ordinary)) := by
  have h := integrated hn
  rw [Article169.BE15.by_level hn (fun q ↦ mult N q / ((q:ℝ)-1))] at h
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hm)
  rw [sum_mul]
  refine sum_le_sum fun q _ ↦ le_of_eq ?_
  unfold scalar mult
  ring
theorem singleton_price (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N + singleCredit N ≤
      13.674554345610065197287 * (T09.X N * Q11.density (small N ordinary)) +
      14.8301887 * singleErr N := by
  have hm := main_upper hn he
  refine le_trans ?_ (add_le_add hm le_rfl)
  simp only [Duo55.singles, Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) + singleCredit N ≤ _
  rw [Article169.BE15.by_level hn (S14.count N)]
  unfold singleCredit singleErr
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hp : Ideal53.price true N q ordinary (R70A12.wide N q) (T09.X N) =
      scalar N (R70A12.wide N q) / ((q:ℝ)-1) := by
    rw [Ideal53.price, Nat.totient_prime (Prime55.facts hn hq).1,
      Nat.cast_sub (Prime55.facts hn hq).1.one_le,Nat.cast_one,div_mul_eq_mul_div]
    rfl
  rw [Prime55.count_eq]
  unfold Article169.A79N17.delta excess
  rw [hp]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (R70A12.wide N q)).2
    (BD19.rate_nonneg (Tables.level N q))) le_rfl) (le_of_eq ?_)
  ring
end Tariff

private theorem biasedCore (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.758180248258189173989400000 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Article169.A86N17.reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root a hn he, singleton_price hn he, Article169.Next75A17.full hn he,
    Article169.A86N17.local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841536565607714400 * (H N + 0.999999999999 * (H N / log N)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore a hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, D89N01.Density.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


theorem settled (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841536565607714400 * (H N + 0.999999999999 * (H N / log N)) + saved N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [biased a hn he,joint_error a hn he,P13.hpos (above hn)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    66.841536565495886736 * H N + 66.841536565540872863 * (H N / log N) +
      saved N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := settled a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold A85N12.full at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.841536565495886736 * H N < Budget64.S N := by
  linarith only [signed hn he,A86N17.saved_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.528047928021373745 ∧ Budget64.rowFee N < 1.528047928021373745 := by
  have hp := P13.hpos (above hn)
  have hs : Budget64.rowFee N < 1.528047928021373745 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩


/-- Return the delay and signed savings before the off-diagonal split. -/
def allowance (N : ℕ) : ℝ :=
  66.841536565540872863 * (H N / log N) + saved N

theorem count_lower (hn : threshold ≤ N) (he : Even N) :
    66.841474658851886735 * H N + allowance N <
      Close83.rowBill N + 18 * Close86.gap N := by
  unfold allowance Close83.rowBill Close86.gap
  linarith only [signed hn he,Ledger77.account hn,P13.hpos (above hn)]

open A90N09 (refund edge)
open A90N09.Coupled (pairWave)
open A90N13 (leftover)

/-- The two charges bound the same off-diagonal count, hence take a
maximum of the returns. The complement of the off-diagonal rows is
returned in both cases, exactly once. -/
def returns (N : ℕ) : ℝ :=
  allowance N + 18 * ((leftover N).card:ℝ) +
    max (9 * refund N edge)
      (38.521202517252485604 * H N - 2.25 * pairWave N 4)

theorem returns_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ returns N := by
  unfold returns allowance
  linarith only [A86N17.saved_nn hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) (leftover N).card,A90N09.refund_nn hn edge,
    le_max_left (9 * refund N edge) (38.521202517252485604 * H N - 2.25 * pairWave N 4)]

theorem other_bound (hn : threshold ≤ N) (he : Even N) :
    15.479871302515239263 * H N + returns N < A85N05.other N + 18 * Close86.gap N := by
  have hc := count_lower hn he
  rw [A85N05.bill_eq hn] at hc
  have hs := congrArg (fun n : ℕ => (n:ℝ)) (A90N13.bad_split N)
  simp only [Nat.cast_add] at hs
  unfold returns
  rcases le_total (9 * refund N edge) (38.521202517252485604 * H N - 2.25 * pairWave N 4) with h|h
  · rw [max_eq_right h]
    linarith only [hc,hs,Ledger90.wave hn he]
  · rw [max_eq_left h]
    linarith only [hc,hs,A90N09.bad_bound hn he]

theorem target (hn : threshold ≤ N) (he : Even N)
    (h : A85N05.other N ≤ 15.479871302515239263 * H N + returns N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have ht := other_bound hn he
  unfold Close86.gap at ht
  linarith only [ht,h]


/-- Pointwise tariff on the original rows. -/
theorem rows_signed (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (1.528047928021373745 - allowance N / H N / 18) ∧
    Budget64.rowFee N < 1.528047928021373745 - allowance N / H N / 18 := by
  have hp := P13.hpos (above hn)
  have h : 66.841536565495886736 < (Budget64.S N - allowance N) / H N := by
    rw [lt_div_iff₀ hp]
    unfold allowance
    linarith only [signed hn he]
  rw [sub_div] at h
  have hs : Budget64.rowFee N < 1.528047928021373745 - allowance N / H N / 18 := by
    unfold Budget64.rowFee R
    linarith only [h]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

#print axioms rows_signed
#print axioms tariff
#print axioms count_lower
#print axioms returns_nn
#print axioms other_bound
#print axioms target
#print axioms joint_error
#print axioms signed
#print axioms rows
end Article169.B90N11
