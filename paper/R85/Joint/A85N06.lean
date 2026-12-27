import Close84
import A81N06

/-! A single lower sieve account for the marked and high-rank costs.
The exceptional branch uses the corrected discrepancy on the actual
union of the singleton, double and triple tests. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 210000000
open scoped Classical
namespace Article169.A85N06
open Finset Real Sift Tables Book52 Angle Pricing Charge55 BQ16
open Next75A17 (pairErr tripleErr pureErr)
open B76N17 (singleErr)
open A79N10 (rest remaining avoids shortCount deductions)
open A80N06 (cellCredit mixedError tripleCredit)
open A80N06.Early (bandSlack)
open A78N06 (common tripleSlack upperSaving rankSaving room oneErr)
open A79N06 (rowCredit pricedErr)
open Fine66 (tri cube)
open private Article169.B76N06.pr Article169.B76N06.cross_eq Article169.B76N06.fits
  Article169.B76N06.support Article169.B76N06.hd Article169.B76N06.mixed_eq
  Article169.B76N06.coeff Article169.B76N06.mulFee Article169.B76N06.prices
  Article169.B76N06.fee Article169.B76N06.unitsDue
  Article169.B76N06.point from B76N06
open private Article169.BQ12.counts from Route60.Q12
open private Article169.BQ12.single Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
open R66A20

open private Article169.R66A20.label from R66A20
open private Article169.A78N06.block_cross Article169.A78N06.fee_nonneg Article169.A78N06.one_nn
  Article169.A78N06.local_pool Article169.A78N06.singleton_cost Article169.A78N06.prefix_le
  Article169.A78N06.log_upper Article169.A78N06.reprice Article169.A78N06.net from A78N06
open B76N06

open private Article169.A77N06.boundQ Article169.A77N06.blocks Article169.A77N06.doubles
  Article169.A77N06.triples Article169.A77N06.separate Article169.A77N06.loss_mono
  Article169.A77N06.unique_cell Article169.A77N06.grid Article169.A77N06.fibers
  Article169.A77N06.cross_charge Article169.A77N06.support_dynamic Article169.A77N06.diag_charge
  Article169.A77N06.mid_charge Article169.A77N06.sectionLoss Article169.A77N06.middle_sum from A77N06
open private Article169.BG17.fits from Route57.G17
open private Article169.BQ12.fits from Route60.Q12
open private Article169.R64A09.support from R64A09
open private Article169.BE15.level_lt from Route56.E15

open A78N06 (pairSaving splitSaving pairSaving_lower)
open A81N06 (saved)
open A81N06.Split (allocated outside)
open private Article169.A81N06.Split.actual Article169.A81N06.mixed from A81N06
open private Article169.A80N06.reprice from A80N06
open private Article169.Mixed79.mixed_abs_sum from Mixed79
open private Article169.A78N06.pool from A78N06
variable {N p i j : ℕ} {L : Finset ℕ} {Y : ℝ}

def highLoss (N : ℕ) := oneErr N + (Article169.A77N06.loss N (Article169.A77N06.doubles N) +
  Article169.A77N06.loss N (BQ12.pairs N) + tripleErr N)

private theorem top_corrected (hn : threshold ≤ N) (he : Even N) (hM : Bias79.Model N L Y) :
    highLoss N ≤ 1.00000000000001 * Bias79.hard N (modulus L) Y + 0.00000169 * H N := by
  unfold highLoss
  have ok : ∀ t ∈ Article169.A77N06.doubles N, t.card = 2 ∧ (∃ k, t ∈ Scheme53.eligible N k) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨⟨i,j⟩,hz,ht'⟩ := mem_biUnion.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      have hs := (Article169.B76N06.support hn hi hj ht').1
      exact ⟨(mem_powersetCard.mp hs).2,Article169.B76N06.fits hn hs,Article169.A77N06.support_dynamic hn hi hj ht'⟩
    · exact ⟨(mem_powersetCard.mp h).2,BD08.fits_some hn h,BE07.support hn h⟩
  have ok2 : ∀ t ∈ Article169.A77N06.doubles N ∪ BQ12.pairs N, t.card = 2 ∧ (∃ k, t ∈ Scheme53.eligible N k) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact ok t h
    · exact ⟨(mem_powersetCard.mp h).2,Article169.BQ12.fits hn h,Article169.R64A09.support hn h⟩
  have hd : Disjoint (Article169.A77N06.doubles N ∪ BQ12.pairs N) (Article169.A77N06.triples N) := by
    refine disjoint_left.mpr fun t ht hu ↦ ?_
    exact (by decide : (2:ℕ) ≠ 3) ((ok2 t ht).1.symm.trans (mem_powersetCard.mp hu).2)

  let U := (Article169.A77N06.doubles N ∪ BQ12.pairs N) ∪ Article169.A77N06.triples N
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  have ha : Disjoint A U := by
    refine disjoint_left.mpr fun t h h' ↦ ?_
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    rcases mem_union.mp h' with h|h
    · have := (ok2 _ h).1
      simp at this
    · have := (mem_powersetCard.mp h).2
      simp at this
  have info (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ Scheme53.eligible N l) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      simpa only [BE07.radius,modulus,prod_singleton,BL18.radius] using BD19.admissible hn q hq
    rcases mem_union.mp h with h|h
    · exact ⟨by rw [(ok2 t h).1]; decide,(ok2 t h).2⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,⟨l,hl⟩,BG17.support hn h⟩
  have hu (t : Finset ℕ) (ht : t ∈ A ∪ U) : (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hl : 1 ≤ Kernel53.level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((info t ht).2.2.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta true N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := Article169.Mixed79.mixed_abs_sum (s := A ∪ U) (D := BE07.radius N) hn he hM
    (fun t ht ↦ Ux17.width_le hn (info t ht).2.2)
    (fun t ht ↦ (info t ht).1) (fun t ht ↦ (info t ht).2.1) hu
    (fun _ ↦ true) (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_union (Article169.A77N06.separate N),
    sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_) le_rfl
    rw [show BE07.radius N {q} = BL18.radius N q by simp [BE07.radius,BL18.radius,modulus],
      show modulus {q} = q by simp [modulus]]
    exact le_rfl
  · unfold Bias79.hard
    ring

/-- The portion of the hard discrepancy that can be used against the root. -/
def offset (N : ℕ) := min (0.000186005 * H N)
  (Book52.sift N ordinary - 0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) +
    0.00018614 * H N)


open B81N10 (extraErr)
private theorem extra_nonneg (N : ℕ) : 0 ≤ extraErr N := sum_nonneg fun _ _ ↦ abs_nonneg _

section Extended
open private Article169.B81N10.two Article169.B81N10.both Article169.B81N10.disj
    Article169.B81N10.subset Article169.B81N10.extra Article169.B81N10.grid from B81N10
open Duo55 Kernel53 Scheme53 Ideal53 Ux17
/-- Correct also the six pairs in the level-eight and level-nine grid.
The support is disjoint from the original lower pairs. -/
private theorem extended_corrected (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) :
    singleErr N + ((pairErr N + extraErr N) + tripleErr N) ≤
      1.00000000000001 * Bias79.hard N (modulus L) Y + 0.00000169 * H N := by
  let T := (Duo55.early N).powersetCard 3
  let U := Article169.B81N10.both N ∪ T
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let D := fun t : Finset ℕ ↦ if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t
  let up := fun t : Finset ℕ ↦ decide (t.card ≠ 2)
  have hd : Disjoint (Article169.B81N10.both N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := Article169.B81N10.two hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [Article169.B81N10.two h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
        obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
        have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
        exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
      obtain ⟨⟨i,j⟩,hz,ht⟩ := mem_biUnion.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp (Article169.B81N10.subset hz)
      exact ⟨Article169.B76N06.fits hn (Article169.B76N06.support hn hi hj ht).1,
        Article169.A77N06.support_dynamic hn hi hj ht⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with h|h
    · rw [Article169.B81N10.two h]; decide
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
    have hl : 1 ≤ Kernel53.level N ordinary (BE07.radius N t) :=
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
  have h := Article169.Mixed79.mixed_abs_sum (s := A ∪ U) (D := D) hn he hM (fun t ht ↦ (allInfo t ht).2.2.1)
    (fun t ht ↦ (allInfo t ht).1) (fun t ht ↦ (allInfo t ht).2.1)
    (fun t ht ↦ (allInfo t ht).2.2.2) up (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_image (by intro a _ b _ hab; simpa using hab)] at h
  rw [pairErr,extraErr,← sum_union (Article169.B81N10.disj N)]
  change singleErr N + ((∑ t ∈ Article169.B81N10.both N, BG08.loss N (BE07.radius N) t) + tripleErr N) ≤ _
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_)
      (add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_))
    · rw [show up {q} = true by simp [up],show D {q} = R70A12.wide N q by simp [D,modulus],
        show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · rw [show up t = false by simp [up,Article169.B81N10.two ht],
        show D t = BE07.radius N t by simp [D,Article169.B81N10.two ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
      exact le_rfl
  · unfold Bias79.hard
    ring

end Extended

private def Caps (N : ℕ) : Prop :=
  highLoss N ≤ 1.00000000000001 * offset N + 0.00000169 * H N ∧
  singleErr N + ((pairErr N + extraErr N) + tripleErr N) ≤ 1.00000000000001 * offset N + 0.00000169 * H N

private theorem regular (hn : threshold ≤ N) (he : Even N)
    (ht : totalErr N ≤ 0.000186005 * H N) : Caps N := by
  have hp := P13.hpos (above hn)
  have hu : A77N10.restErr N ≤ offset N := by
    have hs := A77N10.partition N
    have hw := A77N10.window_nonneg N
    apply le_min
    · linarith only [hs,hw,ht,R70A12.marked_le N]
    · linarith only [hs,hw,hp,ht,A78N17.root_lower hn he]
  have h : highLoss N ≤ 1.00000000000001 * A77N10.restErr N := Article169.A78N06.pool hn he
  exact ⟨by linarith only [h,hu,hp],by linarith only [hu,hp,B81N10.joint_error hn he]⟩

private theorem corrected (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) (hb : Bias79.error N (modulus L) Y ≤ 0.000186 * H N) :
    Caps N := by
  have hp := P13.hpos (above hn)
  have hu : Bias79.hard N (modulus L) Y ≤ offset N := by
    have hh : Bias79.hard N (modulus L) Y ≤ Bias79.error N (modulus L) Y :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
    apply le_min
    · linarith only [hh,hb,hp]
    · linarith only [Pooled79.root_lower hM hn he,hb,hp]
  exact ⟨by linarith only [top_corrected hn he hM,hu],
    by linarith only [extended_corrected hn he hM,hu]⟩

private theorem inputs (hn : threshold ≤ N) (he : Even N) : Caps N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    by_cases hs : p.1.primeFactors ⊆ small N ordinary
    · have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
      have hM : Bias79.Model N p.1.primeFactors Y := ⟨hs,by rwa [hq],hy⟩
      exact corrected hn he hM (by rwa [hq])
    apply regular hn he
    linarith only [hb,Conductor79.outside hn he hs Y,P13.hpos (above hn)]
  apply regular hn he
  linarith only [Floor82.plain_error hn he (.inl ⟨h,rfl⟩),P13.hpos (above hn)]

theorem high_loss (hn : threshold ≤ N) (he : Even N) : highLoss N ≤ 0.000187696 * H N := by
  have hc : offset N ≤ 0.000186005 * H N := min_le_left _ _
  linarith only [(inputs hn he).1,hc,P13.hpos (above hn)]
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.fee
  Article169.Next75A17.price00 Article169.Next75A17.full
  from Next75A17
open private Article169.A77N17.new04 Article169.A77N17.new05 Article169.A77N17.new06
  Article169.A77N17.new07 Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22
  Article169.A77N17.root_lower from A77N17

private theorem root (N : ℕ) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) + offset N -
      0.00018614 * H N ≤ Book52.sift N ordinary := by
  have h : offset N ≤ Book52.sift N ordinary -
      0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) + 0.00018614 * H N :=
    min_le_right _ _
  linarith only [h]

private theorem rebuild (hn : threshold ≤ N) (he : Even N) :
    8.9391567900117044360978 * Article169.Next75A17.base N +
      (12.547281915403112943945827176 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 18 * offset N - 14.8301887 * singleErr N +
      35.7946184 * (Next75A17.cap N - Base58.triples N) + 12.4425897 * pureErr N -
      0.00335052 * H N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N + 21.0283466 * A78N17.plus00 N +
      A79N17.singleCredit N + tripleCredit N + A80N06.Reserve.payment N ≤
        Budget64.S N - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * A78N17.plus00 N - Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    A78N17.price00 hn he
  unfold Next75A17.cap Budget64.S pairSaving tripleSlack tripleCredit
  rw [← BP16.ledger hn, R64A01.price hn]
  have hTail := A80N06.Reserve.moments hn
  unfold Tail74.reserve at hTail
  unfold A78N06.common
  rw [← BQ07.identity hn,BQ16.mixed_eq,BQ16.sidePairs_eq,
    ← Article169.A78N06.block_cross (by decide : 4 ∈ Ico 3 12),← Article169.A78N06.block_cross (by decide : 5 ∈ Ico 3 12),
    ← Article169.A78N06.block_cross (by decide : 6 ∈ Ico 3 12),← Article169.A78N06.block_cross (by decide : 7 ∈ Ico 3 12)]
  linarith only [hTail,Article169.A77N17.new04 hn he,Article169.A77N17.new05 hn he,Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,h00,
    Article169.A78N06.fee_nonneg N 0,Article169.A78N06.fee_nonneg N 1,Article169.A78N06.fee_nonneg N 2,Article169.A78N06.fee_nonneg N 4,Article169.A78N06.fee_nonneg N 5,
    Article169.A78N06.fee_nonneg N 8,Article169.A78N06.fee_nonneg N 14,Article169.A78N06.fee_nonneg N 15,Article169.A78N06.fee_nonneg N 16,Article169.A78N06.fee_nonneg N 17,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root N, A79N17.single_price hn he, Article169.Next75A17.full hn he]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
private theorem directional (hn : threshold ≤ N) (he : Even N) :
    62.90225152929802553 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 18 * offset N - 14.8301887 * singleErr N +
      35.7946184 * (Next75A17.cap N - Base58.triples N) + 12.4425897 * pureErr N -
      0.00335052 * H N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N + 21.0283466 * A78N17.plus00 N +
      A79N17.singleCredit N + tripleCredit N + A80N06.Reserve.payment N ≤
        Budget64.S N - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N := by
  have h := rebuild hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]
open B76N06

/-- Includes the two disjoint returned amounts. It is compared with the
signed price by a maximum, never by summing lower bounds for S. -/
def priced (N : ℕ) := 40.5040524 * extraErr N +
    62.90225152929802553 * (H N + 0.999999999999 * (H N / Real.log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
      pairSaving N + 4.709434 * tripleSlack N + splitSaving N + 21.0283466 * A78N17.plus00 N +
      A79N17.singleCredit N + tripleCredit N + A80N06.Reserve.payment N +
      common N + A79N06.Reserve.returned N + A80N06.Reserve.returned N - 0.007606 * H N

def uplift (N : ℕ) := max 0 (Sieve84.main N - priced N)

theorem joint (hn : threshold ≤ N) (he : Even N) :
    priced N + uplift N ≤ Budget64.S N := by
  have hu : priced N ≤ Budget64.S N := by
    have hc : offset N ≤ 0.000186005 * H N := min_le_left _ _
    unfold priced splitSaving
    linarith only [directional hn he,(inputs hn he).2,hc,P13.hpos (above hn)]
  unfold uplift
  rw [add_max]
  exact max_le (by simpa using hu) (by linarith only [Sieve84.signed hn he])

/-- Rebate only on actual high-rank losses outside the triples. -/
def tightCredit (N : ℕ) := 3.7493065 * (highLoss N - tripleErr N) - pricedErr N

def rebate (N : ℕ) := 1.302648 * (highLoss N - tripleErr N) + 5.0519545 * tripleSlack N

private theorem local_loss (N : ℕ) : oneErr N +
    Article169.A77N06.loss N (Article169.A77N06.doubles N) +
    Article169.A77N06.loss N (BQ12.pairs N) ≤ highLoss N - tripleErr N := by
  unfold highLoss
  linarith

theorem rebate_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ rebate N := by
  have hd : 0 ≤ Article169.A77N06.loss N (Article169.A77N06.doubles N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ Article169.A77N06.loss N (BQ12.pairs N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold rebate
  linarith only [local_loss N,hd,hp,Article169.A78N06.one_nn N,A78N06.tripleSlack_nonneg hn he]

private theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N + 1.5849056 * oneErr N + (rebate N + tightCredit N + cellCredit N + (saved N - allocated N)) ≤
      3.658411814124192141363 * H N + 5.0519545 * highLoss N := by
  have eq : (∑ p ∈ V20.survivors N, due N p) = tariff Article169.B76N06.prices (10^7) N +
      (∑ p ∈ V20.survivors N, Article169.BQ12.single (Article169.B76N06.fee ∘ BG12.bin) (Article169.BQ12.labels N p)) +
        1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N +
        (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) := by
    rw [← sum_price,Duo55.moments,Base60.sidePairs,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
    have ha : (word N p).count 0 = Base60.a N p :=
      Article169.R66A20.label hp (by decide : 0 < 8)
    rw [due,Article169.B76N06.unitsDue,hh,ha]
    simp only [Base60.b,Base60.h,word,Article169.BQ12.single,Article169.BQ12.labels,
      List.map_map,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [eq]
  have h33 := Article169.A77N06.diag_charge hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441432791) (by decide +kernel)
  have h34 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516254061) (by decide +kernel)
  have h35 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112169099745) (by decide +kernel)
  have h36 := Article169.A77N06.mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244715089469) (by decide +kernel)
  have h44 := Article169.A77N06.diag_charge hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364166838088) (by decide +kernel)
  have h45 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193395074008) (by decide +kernel)
  have h46 := Article169.A77N06.mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340894113131) (by decide +kernel)
  have h55 := Article169.A77N06.diag_charge hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981721468833) (by decide +kernel)
  have h56 := Article169.A77N06.mid_charge hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220103335908) (by decide +kernel)
  have h66 := Article169.A77N06.diag_charge hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267595576599) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  have hn0 (i j : ℕ) : 0 ≤ Article169.A77N06.sectionLoss N i j := by
    unfold Article169.A77N06.sectionLoss Article169.A77N06.loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd : 0 ≤ Article169.A77N06.loss N (Article169.A77N06.doubles N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm := Article169.A81N06.mixed hn he
  rw [← Article169.A80N06.reprice N] at hm
  have hu := local_loss N
  unfold rebate tripleSlack tightCredit pricedErr cellCredit
  norm_num [A79N06.Reserve.returned,A79N06.Reserve.middlePart,A80N06.Reserve.returned,A80N06.Reserve.middlePart,tariff,Article169.B76N06.prices]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,hm,R66A10.scale hn he,
    Article169.A77N06.middle_sum N, hu,hd,Article169.A78N06.one_nn N,
    hn0 3 3,hn0 3 4,hn0 3 5,hn0 3 6,hn0 4 4,hn0 4 5,hn0 4 6,hn0 5 5,hn0 5 6,hn0 6 6,
     Article169.A78N06.singleton_cost hn he, P13.hpos (above hn)]

private theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N + rankSaving N +
      B76N06.unused N - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N + 1.5849056 * oneErr N + (rebate N + tightCredit N + cellCredit N + (saved N - allocated N)) ≤
      3.658411814124192141363 * H N + 5.0519545 * highLoss N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans (add_le_add (add_le_add (sub_le_sub (sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (budget hn he)
  rw [← sum_sdiff hs,add_comm (∑ p ∈ V20.survivors N \ rows N, due N p)]
  refine add_le_add ?_ le_rfl
  unfold reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ rows N, U20.residual N (N-p)) + refund N + rankSaving N ≤ _
  rw [refund,rankSaving,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← add_assoc (U20.residual N (N-p)),V17.residual_add_min,add_sub_cancel]

/-- Joint price for ranks at least five. Both reserves appear in
the lower sieve account as well, so they are spent only once. -/
theorem high_exact (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + B76N06.credits N - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N + (rebate N + tightCredit N + cellCredit N + (saved N - allocated N)) + rankSaving N ≤
      5.005410280894192141363 * H N + 5.0519545 * highLoss N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low B76N06.credits
  linarith only [ranks hn he,R70A11.all_fees_local hn he,Article169.A78N06.prefix_le hn]

private theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + B76N06.credits N - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N + (rebate N + tightCredit N + cellCredit N + (saved N - allocated N)) + rankSaving N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 5.005410280894192141363 * H N + 5.0519545 * highLoss N := by
  unfold Sharp54.bill
  linarith only [high_exact hn he]

theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + B76N06.credits N - common N - A79N06.Reserve.returned N - A80N06.Reserve.returned N + (rebate N + tightCredit N + cellCredit N + (saved N - allocated N)) + rankSaving N ≤
      5.006359 * H N := by
  linarith only [high_exact hn he,high_loss hn he,P13.hpos (above hn)]

theorem tightCredit_nonneg (N : ℕ) : 0 ≤ tightCredit N := by
  have hs (i j : ℕ) : 0 ≤ Article169.A77N06.sectionLoss N i j := by
    unfold Article169.A77N06.sectionLoss Article169.A77N06.loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd : 0 ≤ A77N06.loss N (Article169.A77N06.doubles N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold tightCredit pricedErr
  linarith only [local_loss N,Article169.A77N06.middle_sum N,
    Article169.A78N06.one_nn N,hd,hs 3 3,hs 3 4,hs 3 5,hs 3 6,hs 4 4,hs 4 5,hs 4 6,
    hs 5 5,hs 5 6,hs 6 6]


section Window
open GoldbachBelowTwo.Sieve Kernel53
open B76N10 (window major)
open A77N10 (used)
open private Article169.A77N10.facts Article169.A77N10.in_used Article169.A77N10.support
  Article169.A77N10.progression Article169.A77N10.chargeAt Article169.A77N10.integral from A77N10

private theorem weight (hn : threshold ≤ N) :
    (∑ q ∈ window N, 1 / (q.totient:ℝ)) ≤ 1 := by
  let a : ℝ := 0.2945
  let b : ℝ := 0.36935
  let T := primes (Cut.z N b) \ primes (Cut.z N a)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have cut (q : ℕ) (hp : q.Prime) (t : ℝ) :
      q < Cut.z N t ↔ V04.size N q < t := by
    rw [Cut.z,Nat.lt_ceil,V04.size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
      log_lt_log_iff (by exact_mod_cast hp.pos) (rpow_pos_of_pos (zero_lt_one.trans hN) _)]
  have sub : V04.band N a b ⊆ T := by
    intro q hq
    obtain ⟨hp,_,hl,hu⟩ := V04.mem_band.mp hq
    have pr := (mem_filter.mp hp).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((cut q pr b).mpr hu),pr⟩,
      fun e => hl.not_gt ((cut q pr a).mp (mem_range.mp (mem_filter.mp e).1))⟩
  have hu := BL09.interval_sharp hn (by norm_num [a] : 0.01 ≤ a) (by norm_num [a,b] : a ≤ b)
  refine le_trans ?_ (hu.trans ?_)
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · refine sum_le_sum fun q hq ↦ ?_
      have pr := (Article169.A77N10.facts hq).1
      rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
    · intro q hq _
      have pr := (mem_filter.mp (mem_sdiff.mp hq).1).2
      exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  · have h := log_le_sub_one_of_pos (show 0 < b / a by norm_num [a,b])
    unfold a b at *
    linarith only [h]

private theorem window_corrected (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) :
    (∑ d ∈ window N, excess N (R70A12.wide N) d) ≤
    1.00000000000001 * Bias79.hard N (modulus L) Y + 0.00000013 * H N := by
  let S := window N
  let D := R70A12.wide N
  have hw : S ⊆ window N := Subset.refl _
  have hc : 0 < ordinary := by norm_num [ordinary]
  have hB : (0:ℝ) ≤ 0.00000000000001 := by norm_num
  have hβ : ∀ d ∈ S, |T04.beta true N ordinary (D d)| ≤ 0.00000000000001 := by
    · intro q _
      unfold D
      refine (BL04.beta_small hn he le_rfl _).trans ?_
      have hpow : (10:ℝ)^16 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
  have hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d ordinary := by
    · intro q hq
      obtain ⟨hp,hc,hl,_⟩ := Article169.A77N10.facts hq
      exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl)⟩
  have hs : ∀ d ∈ S, (d:ℝ) * T04.width N ordinary (D d) ≤ (N:ℝ)^(0.4999:ℝ) :=
    fun _ hq ↦ Article169.A77N10.support hn hq
  have hmark : used N ⊆ R70A12.marked N := filter_subset _ _
  let P := (modulus (small N ordinary)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff true N ordinary (D x.1) x.2
  let F := fun x : ℕ × ℕ => Nat.lcm x.1 x.2
  let R := (S ×ˢ P).filter fun x => w x ≠ 0
  have cop {d r : ℕ} (hd : d ∈ S) (hr : r ∈ P) : d.Coprime r :=
    Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hr).1
      (Nat.coprime_prod_right_iff.mpr (hf d hd).2.2)
  have hi : Set.InjOn F (↑R : Set (ℕ × ℕ)) := by
    rintro ⟨d,q⟩ hx ⟨e,r⟩ hy h
    obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp (show (d,q) ∈ R from hx)).1
    obtain ⟨he',hr⟩ := mem_product.mp (mem_filter.mp (show (e,r) ∈ R from hy)).1
    change Nat.lcm d q = Nat.lcm e r at h
    rw [(cop hd hq).lcm_eq_mul,(cop he' hr).lcm_eq_mul] at h
    have de : d = e := Nat.dvd_antisymm
      ((cop hd hr).dvd_of_dvd_mul_right (show d ∣ e*r by rw [← h]; exact dvd_mul_right _ _))
      ((cop he' hq).dvd_of_dvd_mul_right (show e ∣ d*q by rw [h]; exact dvd_mul_right _ _))
    change d*q = e*r at h
    rw [← de] at h ⊢
    rw [Nat.mul_left_cancel (hf d hd).1 h]
  have hsub : R.image F ⊆ used N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hwc⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hdn,_⟩ := hf d ht
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    apply Article169.A77N10.in_used (hw ht) (dvd_mul_right _ _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := D d) hn hc true hq).2 hwc
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (hs d ht)
  have ht : (∑ d ∈ S, |Bias79.change N (modulus L) Y true (D d) d|) ≤
      Bias79.hard N (modulus L) Y := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * Bias79.rest N (modulus L) Y (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        unfold Bias79.change
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * Bias79.rest N (modulus L) Y (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Bias79.rest N (modulus L) Y m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hsub.trans hmark) fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ used N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    apply Article169.A77N10.in_used (hw hd) (dvd_refl _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor ?_⟩,(hf d hd).2.1⟩
    have h := (Article169.A77N10.facts (hw hd)).2.2.2
    rw [V04.size, div_lt_iff₀ (log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))),
      ← log_rpow (zero_lt_one.trans_le hN)] at h
    exact ((log_lt_log_iff (by exact_mod_cast (hf d hd).1)
      (rpow_pos_of_pos (zero_lt_one.trans_le hN) _)).mp h).le.trans
        (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ Bias79.hard N (modulus L) Y := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (hs'.trans hmark) (fun _ _ _ ↦ abs_nonneg _))
    exact sum_le_sum fun d hd ↦ le_of_eq (by rw [Bias79.zero_base hM (hf d hd).2.2])
  let K := 1/10^8 * (T09.X N * Q11.density (small N ordinary))
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : (∑ d ∈ S, K * (1 / d.totient)) ≤ 0.00000013 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (weight hn) hK).trans ?_
    unfold K
    linarith only [Bias79.upper hn he]
  refine le_trans ?_ ((add_le_add (add_le_add ht hx) (mul_le_mul_of_nonneg_left hj hB)).trans
    (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun d hd ↦ ?_
  refine (abs_sub_le _ (Ux17.center true N d ordinary (D d)) _).trans
    (add_le_add (Bias79.estimate hn he hM (hf d hd).2.2 _ _) ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hβ d hd) (abs_nonneg _)

private theorem window_paid (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) (hb : Bias79.error N (modulus L) Y ≤ 0.000186 * H N) :
    18 * ((A76N10.emptyRows N).card : ℝ) + B76N10.refund N ≤ 32.633017 * H N := by
  have hh : Bias79.hard N (modulus L) Y ≤ Bias79.error N (modulus L) Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have hm : major N ≤ H N * (∑ q ∈ window N, Article169.A77N10.chargeAt N q) +
      0.07485 * (1.00000000000001 * Bias79.hard N (modulus L) Y + 0.00000013 * H N) := by
    have h := window_corrected hn he hM
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.07485)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ hq => Article169.A77N10.progression hn he hq
  have h : (∑ p ∈ A76N10.emptyRows N, U20.residual N (N-p)) + B76N10.refund N ≤
      32.633017 * H N := by
    rw [B76N10.balance]
    linarith only [hb,hh,hm,P13.hpos (above hn),
      mul_le_mul_of_nonneg_right (Article169.A77N10.integral hn) (P13.hpos (above hn)).le]
  rw [sum_congr rfl (fun p hp ↦ A76N10.empty_price (N := N) (p := p) hp),
    sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

private theorem window_regular (hn : threshold ≤ N) (he : Even N)
    (ht : totalErr N ≤ 0.000186005 * H N) :
    18 * ((A76N10.emptyRows N).card : ℝ) + B76N10.refund N ≤ 32.633017 * H N := by
  linarith only [ht,A77N10.empty_local hn he,A77N10.window_le N,P13.hpos (above hn)]

theorem empty (hn : threshold ≤ N) (he : Even N) :
    18 * ((A76N10.emptyRows N).card : ℝ) + B76N10.refund N ≤ 32.633017 * H N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    by_cases hs : p.1.primeFactors ⊆ small N ordinary
    · have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
      have hM : Bias79.Model N p.1.primeFactors Y := ⟨hs,by rwa [hq],hy⟩
      exact window_paid hn he hM (by rwa [hq])
    apply window_regular hn he
    linarith only [hb,Conductor79.outside hn he hs Y,P13.hpos (above hn)]
  apply window_regular hn he
  linarith only [Floor82.plain_error hn he (.inl ⟨h,rfl⟩),P13.hpos (above hn)]


end Window

/-- All three error terms now use the actual tests, with a refund on
the single and pair components of the triple allowance. -/
def gain (N : ℕ) :=
  40.5040524 * extraErr N + uplift N + 65.058996053416253877946518687126 * (H N / log N) +
  5.3207547 * Third58.refund N + 28.8436751 * pairErr N + 25.6738637 * singleErr N +
  pairSaving N + splitSaving N + 4.709434 * tripleSlack N + rebate N + rankSaving N +
  tightCredit N + cellCredit N + 9.5094336 * (singleErr N + pairErr N) +
  A79N17.singleCredit N + tripleCredit N + 33.7075918 * A78N17.plus00 N +
  3.899034 * tripleSlack N +
  5.6103996 * (Next75A17.cap N - Base58.triples N + pureErr N) -
  1.5849061 * (tripleErr N - pureErr N) - 11.8867925 * singleErr N - 7.9245284 * pairErr N

theorem gain_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ gain N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨hu,hv⟩ := Next75A17.pure_bounds hn he
  have h : 0 ≤ uplift N := le_max_left _ _
  unfold gain splitSaving
  linarith only [hf,hp,hs,(le_max_right _ _).trans hu,hv,
    tightCredit_nonneg N,A80N06.cellCredit_nonneg N,A79N17.singleCredit_nonneg N,
    A80N06.tripleCredit_nonneg N,A78N17.plus_nonneg N,pairSaving_lower N,
    A78N06.tripleSlack_nonneg hn he,rebate_nonneg hn he,A78N06.rankSaving_nonneg N,
    h,extra_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

private theorem mixed_loss (hn : threshold ≤ N) (he : Even N) :
    singleErr N + ((pairErr N + extraErr N) + tripleErr N) ≤ 0.000187696 * H N := by
  have hc : offset N ≤ 0.000186005 * H N := min_le_left _ _
  linarith only [(inputs hn he).2,hc,P13.hpos (above hn)]

/-- Positive net price after paying for all high ranks and the entire
empty window, uniformly in the possible exceptional conductor. -/
theorem settled8 (hn : threshold ≤ N) (he : Even N) :
    8.68001785 * H N - A79N10.bill N - outside N + 18 * shortCount N +
      gain N + 9.5094336 * extraErr N + bandSlack N + saved N + A81N06.Split.boost N <
      18 * (Article169.D b170 N:ℝ) := by
  have h := bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  have ha := Article169.A81N06.Split.actual hn he
  unfold Sieve76.marked at ha
  have hj := joint hn he
  unfold priced at hj
  unfold gain
  linarith only [hj,empty hn he,ht,h,ha,high_loss hn he,mixed_loss hn he,
    P13.hpos (above hn),Article169.A78N06.log_upper hn]

theorem settled (hn : threshold ≤ N) (he : Even N) :
    8.68001785 * H N - A79N10.bill N - outside N + 18 * shortCount N +
      gain N + bandSlack N + saved N + A81N06.Split.boost N <
      18 * (Article169.D b170 N:ℝ) := by
  linarith only [settled8 hn he,extra_nonneg N]

open private Article169.A81N06.six_bands Article169.A81N06.move from A81N06
open private Article169.A79N10.scale from A79N10
/-- Level three is removed in addition to eight and nine. The same
deductions, full window refund and singleton discount remain available. -/
theorem cut389 (hn : threshold ≤ N) (he : Even N) :
    0.37749485 * H N -
      remaining N {3,8,9} - 18 * (OffDiagonal.count N:ℝ) +
      B76N10.refund N + deductions N + 18 * shortCount N +
      gain N + 3.1698114 * singleErr N + saved N + A81N06.Split.boost N < 18 * (Article169.D b170 N:ℝ) := by
  have h := settled hn he
  unfold A79N10.bill bandSlack at h
  have hb := Article169.A81N06.six_bands hn he
  rw [sum_insert (by decide : 3 ∉ ({8,9}:Finset ℕ))] at hb
  unfold Article169.A79N10.scale at hb
  linarith only [h,hb,Article169.A81N06.move hn,A79N10.cut_tail hn {8,9},R66A10.scale hn he,P13.hpos (above hn)]


open A81N06 (thirdGap unusedWindow)
theorem third_only (hn : threshold ≤ N) (he : Even N) :
    0.37749485 * H N -
      thirdGap N - 18 * (OffDiagonal.count N:ℝ) +
      A80N10.otherDebit N + unusedWindow N + 0.85 * (∑ p ∈ A80N10.fours N, B76N10.debit N p) +
      deductions N + 18 * shortCount N +
      gain N + 3.1698114 * singleErr N + saved N + A81N06.Split.boost N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [cut389 hn he,A81N06.settle_four hn]


open private Article169.B81N10.actual from B81N10
open private Article169.B81N19.pooled from B81N19
open private Article169.A81N10.pooled from A81N10
open private Article169.A80N10.balance_raw from A80N10

/-- The less expensive rank-three transfer is optional. Use instead
the old higher rank price with the level-eight and nine refund. -/
private theorem early8 (hn : threshold ≤ N) (he : Even N) :
    8.06141011519719 * H N - A79N10.bill N + 18 * shortCount N +
    gain N + bandSlack N + B81N10.premium N + B81N10.spare N - B81N10.outside N +
      9.5094336 * extraErr N < 18 * (Article169.D b170 N:ℝ) := by
  have h := A80N06.bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  unfold upperSaving rowCredit room at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  have ha := Article169.B81N10.actual hn he
  unfold Sieve76.marked at ha
  have hj := joint hn he
  unfold priced at hj
  unfold gain rebate tightCredit
  linarith only [hj,empty hn he,ht,h,ha,high_loss hn he,mixed_loss hn he,
    P13.hpos (above hn),Article169.A78N06.log_upper hn]

def option3 (N : ℕ) := 0.61860773480281 * H N + saved N + A81N06.Split.boost N -
  outside N + 9.5094336 * extraErr N

def returned (N : ℕ) := max (option3 N) (Merge83.uplift N)


section Local
open A76N09 (main)
open A78N09 (unitCost)
open A80N10 (pending)
open A81N10 (switchedMass allowance)
open Next75A09 (block)
open private Article169.B81N10.share_full Article169.B81N10.combined from B81N10
open private Article169.A81N10.selberg_row Article169.A81N10.pool_eq from A81N10
open private Article169.A81N19.split_count_le Article169.A81N19.splits_nonempty from A81N19
variable {r a b : ℕ}

/-- Strip off the mass supported by each test before comparing them.
Only the prime component is subdivided. The switched mass is restored
once at the root, even if the two tests partition it differently. -/
def localPrice (N r a b : ℕ) :=
  min (B81N10.tree N r 192 a b - B81N10.share N r a b)
    (B81N19.mixed N r 64 a b - B81N19.mass N r a b)

def refinePrice (N r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => localPrice N r a b
  | d+1, a, b => min (localPrice N r a b)
    ((Icc a (max a b)).inf' (Article169.A81N19.splits_nonempty a b)
      (fun c => refinePrice N r d a c + refinePrice N r d c b))

private theorem floor_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (d : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    A81N19.amount N r a b ≤ refinePrice N r d a b := by
  have h (a b : ℕ) (ha : a ≤ b) (hb : b ≤ N) : A81N19.amount N r a b ≤ localPrice N r a b :=
    le_min (le_sub_iff_add_le.mpr (B81N10.tree_bound hn he hr 192 ha hb))
      (le_sub_iff_add_le.mpr (B81N19.mixed_bound hn he hr 64 ha hb))
  induction d generalizing a b with
  | zero => rw [refinePrice]; exact h _ _ hab hb
  | succ d ih =>
    rw [refinePrice]
    refine le_min (h _ _ hab hb) ?_
    apply Finset.le_inf'
    intro c hc
    obtain ⟨hl,hu⟩ := mem_Icc.mp hc
    rw [max_eq_right hab] at hu
    exact (Article169.A81N19.split_count_le hl hu).trans
      (add_le_add (ih hl (hu.trans hb)) (ih hu hb))

def quote (N r : ℕ) := min (A78N09.eta * unitCost N r + A78N09.loss N r)
  (refinePrice N r 64 0 N + switchedMass N r)

def cost (N : ℕ) := 18 * (∑ r ∈ main N, quote N r) + 36 * (H N / 10^150)

theorem quote_le (hn : threshold ≤ N) (hr : r ∈ U15.rows N) :
    quote N r ≤ min (A78N09.eta * unitCost N r + A78N09.loss N r) (B81N10.tree N r 192 0 N) ∧
    quote N r ≤ B81N19.mixed N r 64 0 N := by
  have h : refinePrice N r 64 0 N ≤ localPrice N r 0 N := by
    rw [refinePrice]
    exact min_le_left _ _
  have h1 := h.trans (min_le_left _ _)
  have h2 := h.trans (min_le_right _ _)
  rw [Article169.B81N10.share_full hn hr] at h1
  rw [B81N19.mass_full hn hr] at h2
  unfold quote
  exact ⟨min_le_min le_rfl (le_sub_iff_add_le.mp h1),
    (min_le_right _ _).trans (le_sub_iff_add_le.mp h2)⟩

theorem cost_le (hn : threshold ≤ N) :
    cost N ≤ min (B81N10.cost N) (B81N19.book N) := by
  unfold cost B81N10.cost B81N19.book
  refine le_min (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)) le_rfl)
    (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)) le_rfl)
  · exact fun _ hr ↦ (quote_le hn (mem_filter.mp hr).1).1
  · exact fun _ hr ↦ (quote_le hn (mem_filter.mp hr).1).2

theorem pool (hn : threshold ≤ N) (he : Even N) :
    18 * ((OffDiagonal.count N:ℝ) + A81N19.survivors N) + (∑ p ∈ pending N, allowance N p) ≤
      cost N := by
  have h (r : ℕ) (hr : r ∈ main N) :
      ((Q16.Q N r).card:ℝ) + (A81N19.extra N 0 N r).card + switchedMass N r ≤ quote N r := by
    have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
    have eq : block N 0 N r = Q16.Q N r := by
      refine filter_true_of_mem fun q hq => ?_
      exact ⟨Nat.mul_pos (U15.row_prime hr').pos (mem_filter.mp (mem_filter.mp hq).1).2.pos,
        (mem_filter.mp hq).2.2.1.le⟩
    have hx := Article169.B81N10.combined hn he hr' 0 N
    have hy := floor_price hn he hr' 64 (Nat.zero_le N) le_rfl
    rw [A81N19.amount,eq,Article169.B81N10.share_full hn hr',Nat.zero_div] at hx
    rw [A81N19.amount,eq] at hy
    exact le_min (hx.trans (Article169.A81N10.selberg_row hn he hr')) (add_le_add hy le_rfl)
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib] at hs
  have hu := A76N09.covered hn
  unfold A76N09.pairs at hu
  rw [Article169.A81N10.pool_eq]
  unfold cost A81N19.survivors
  linarith only [hs,hu]

end Local

/-- Both re-pricings use the same S. In particular the ordinary error
total is absent even in the signed, switched-count formulation. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    B81N19.front N - 0.012660875263 * H N -
      cost N - B81N19.remain N +
      A81N10.excess N + 18 * A81N19.survivors N + 18 * shortCount N + gain N +
      3.1698114 * singleErr N + A80N10.reimburse N + returned N <
      18 * (Article169.D b170 N:ℝ) := by
  have hj := pool hn he
  have ht := early8 hn he
  have hs := settled8 hn he
  have hc := Article169.B81N19.pooled hn he
  have hd := Article169.A81N10.pooled hn he
  unfold Article169.A79N10.scale at hc hd
  unfold bandSlack at ht hs
  unfold B81N19.front returned option3 Merge83.uplift A80N10.reimburse
  simp only [max_def]
  split_ifs <;>
    linarith only [hj,ht,hs,hc,hd,Article169.A80N10.balance_raw hn,
      B81N19.settlement hn he,R66A10.scale hn he,
      Merge83.lower8 hn he,Merge83.transfer8 N,P13.hpos (above hn)]

theorem net (hn : threshold ≤ N) (he : Even N) :
    2.35185473 * H N - cost N - B81N19.remain N +
      A81N10.excess N + 18 * A81N19.survivors N + 18 * shortCount N + gain N <
      18 * (Article169.D b170 N:ℝ) := by
  have hf : 2.298464410981512618120146187 * H N ≤ B81N19.front N := le_max_left _ _
  have hu : 0.0660511986358618075095755932403 * H N - A80N10.otherToll N +
      6.6037733 * extraErr N ≤ returned N :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := marked hn he
  unfold A80N10.reimburse at h
  linarith only [hf,hu,hs,h,extra_nonneg N,A79N10.deductions_nonneg N,
    A80N10.returned_nn hn,A80N10.otherDebit_nn hn,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    2.35179282 * H N < cost N + B81N19.remain N +
      18 * ((Article169.D b170 N:ℝ) - 3439258 / 10^12 * H N) := by
  have hx : 0 ≤ A81N10.excess N := sum_nonneg fun _ _ ↦ le_max_left _ _
  have hy : 0 ≤ A81N19.survivors N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hs : 0 ≤ shortCount N := by unfold shortCount; positivity
  linarith only [net hn he,hx,hy,hs,gain_nonneg hn he,P13.hpos (above hn)]

#print axioms high_loss
#print axioms joint
#print axioms rebate_nonneg
#print axioms high_exact
#print axioms high
#print axioms tightCredit_nonneg
#print axioms empty
#print axioms gain_nonneg
#print axioms settled8
#print axioms settled
#print axioms cut389
#print axioms third_only
#print axioms quote_le
#print axioms cost_le
#print axioms pool
#print axioms marked
#print axioms net
#print axioms margin

end Article169.A85N06
