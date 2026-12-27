import A79N17
import A79N15

/-! Squarefree moduli in the R79 moment bound.  Keep the signed root
and the individual row prices through the passage to progressions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.A80N15
open Finset Sift Charge55 Real
open A79N15 (active activeErr live liveErr sparse sparseErr favorable signed centerTerm)
open A79N17 (singleCredit pairCredit moments single_price)
open private Article169.A79N17.local_loss from A79N17
variable {N q : ℕ}

def sqSlice (N : ℕ) := (Wider51.slice N).filter Squarefree
def sqErr (N : ℕ) := ∑ q ∈ sqSlice N, |Ux17.E N q|

theorem sparse_sub (hn : threshold ≤ N) : sparse N ⊆ sqSlice N :=
  fun _ h ↦ mem_filter.mpr (A79N15.sparse_support hn h)

theorem sparse_le (hn : threshold ≤ N) : sparseErr N ≤ sqErr N :=
  sum_le_sum_of_subset_of_nonneg (sparse_sub hn) (fun _ _ _ ↦ abs_nonneg _)

theorem squarefree_split (N : ℕ) :
    sqErr N + ∑ q ∈ (Wider51.slice N).filter (fun q ↦ ¬ Squarefree q), |Ux17.E N q|
      = totalErr N := sum_filter_add_sum_filter_not _ _ _

/- Re-evaluate both R79 ledgers at the signed root, before any
enlargement of the error set. -/
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17
open private Article169.BE15.by_level Article169.BE15.rate_upper from Route56.E15
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.reserve Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 36000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17

open private Article169.R70A16.code Article169.R70A16.loss from R70A16

def actualLoss (N : ℕ) : ℝ :=
    4.4297121 * Article169.R70A16.loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    3.5245711 * Article169.R70A16.loss N (fun k ↦ k = 6) + 11.3335897 * Article169.R70A16.loss N (fun k ↦ k = 9) +
    5.1283021 * Article169.R70A16.loss N (fun k ↦ k = 3) + 1.2301886 * Article169.R70A16.loss N (fun k ↦ k = 1) +
    5.8924511 * Article169.R70A16.loss N (fun k ↦ k = 8) + 3.3698116 * Article169.R70A16.loss N (fun k ↦ k = 2)

theorem loss_limit (N : ℕ) :
    actualLoss N + 11.3335897 * pureErr N ≤ 11.3335897 * tripleErr N :=
  Article169.A79N17.local_loss N

private theorem shared (hn : threshold ≤ N) (he : Even N) :
    10.773594877588378431124400000 * Article169.Next75A17.base N +
      (12.656683214676258474301901056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
      4.709434 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * (centerTerm N + A79N15.signed N) - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) - actualLoss N -
      11.6603773 * pairErr N - 4.709434 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold actualLoss Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, Article169.A77N17.reserve hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    A79N15.root_signed hn he, single_price hn he, Article169.Next75A17.full hn he]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    65.207200516529793855 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
      4.709434 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * (centerTerm N + A79N15.signed N) - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) - actualLoss N -
      11.6603773 * pairErr N - 4.709434 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

open A78N06 (common pairSaving tripleSlack upperSaving rankSaving)
open private Article169.A78N06.block_cross Article169.A78N06.fee_nonneg from A78N06
open private Article169.A77N17.new04 Article169.A77N17.new05 Article169.A77N17.new06
  Article169.A77N17.new07 from A77N17

private theorem common_shared (hn : threshold ≤ N) (he : Even N) :
    8.9391567900117044360978 * Article169.Next75A17.base N +
      (12.599895487024940351140202176 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + singleCredit N + 21.0283466 * plus00 N + 18 * (centerTerm N + A79N15.signed N) - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) - actualLoss N -
      11.6603773 * pairErr N - 4.709434 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N ≤ Budget64.S N - common N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold actualLoss Next75A17.cap Budget64.S pairSaving tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  have hTail := moments hn
  unfold Tail74.reserve at hTail
  unfold common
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
    A79N15.root_signed hn he, single_price hn he, Article169.Next75A17.full hn he]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem common_directional (hn : threshold ≤ N) (he : Even N) :
    63.128530907122055560 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + singleCredit N + 21.0283466 * plus00 N + 18 * (centerTerm N + A79N15.signed N) - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) - actualLoss N -
      11.6603773 * pairErr N - 4.709434 * tripleErr N +
      pairSaving N + 4.709434 * tripleSlack N ≤ Budget64.S N - common N := by
  have h := common_shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


def main (N : ℕ) := 65.207200516529793855 * (H N + 0.999999999999 * (H N / log N))
def refund (N : ℕ) :=
  5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
  4.709434 * tripleSlack N + 23.3207546 * plus00 N +
  27.4940184 * (Next75A17.cap N - Base58.triples N + pureErr N)

theorem refund_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ refund N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold refund
  linarith only [hf,hp,A79N17.singleCredit_nonneg N,A79N17.pairCredit_nonneg N,
    A78N06.tripleSlack_nonneg hn he,plus_nonneg N]

def rowBill (N : ℕ) :=
  14.8301887 * singleErr N + 11.6603773 * pairErr N +
  4.709434 * tripleErr N + 27.4940184 * pureErr N + actualLoss N

theorem row_floor (hn : threshold ≤ N) (he : Even N) :
    main N + refund N + 36 * favorable N - 18.00000000000018 * activeErr N -
      rowBill N ≤ Budget64.S N := by
  unfold main refund rowBill
  linarith only [directional hn he,A79N15.favorable_eq hn,
    (abs_le.mp (A79N15.center_bound hn he)).1]

theorem sparse_floor (hn : threshold ≤ N) (he : Even N) :
    main N + refund N + 36 * favorable N -
      18.00000000000018 * activeErr N - 32.203452400000322034524 * liveErr N ≤ Budget64.S N := by
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := row_floor hn he
  unfold rowBill at h
  linarith only [h,hp,hs,loss_limit N,(Next75A17.pure_bounds hn he).2,A79N15.live_joint hn he]

theorem floor_bound (hn : threshold ≤ N) (he : Even N) :
    65.207200516529793855 * H N - 32.203452400000322034524 * sqErr N ≤ Budget64.S N := by
  have ha : 0 ≤ activeErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := sparse_floor hn he
  unfold main at h
  linarith only [h,ha,A79N15.sparse_split hn,sparse_le hn,A79N15.favorable_nn N,
    refund_nonneg hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms directional
#print axioms common_directional
#print axioms floor_bound

section Rows
open Kernel53 Scheme53 Ideal53 Duo55
open Next75A17 (rows)
open A79N15 (keys rowLevel polarity)
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.two from Next75A17
open private Article169.BE15.level_lt from Route56.E15
open private Article169.A79N15.mixed_abs_sum from A79N15
variable {t : Finset ℕ} {m : ℕ}

def recovered (N m : ℕ) :=
  m.primeFactors.filter fun p ↦ ordinary ≤ V04.size N p

def rowValue (N : ℕ) (t : Finset ℕ) :=
  |test (polarity t) N (modulus t) ordinary (rowLevel N t) (realAP N) -
    price (polarity t) N (modulus t) ordinary (rowLevel N t) (T09.X N)|

def tripleRate (k : ℕ) : ℝ :=
  4.709434 + (if k = 12 then 27.4940184 else 0) +
    (if 4 ≤ k ∧ k ≤ 6 then 4.4297121 else 0) +
    (if k = 6 then 3.5245711 else 0) + (if k = 9 then 11.3335897 else 0) +
    (if k = 3 then 5.1283021 else 0) + (if k = 1 then 1.2301886 else 0) +
    (if k = 8 then 5.8924511 else 0) + (if k = 2 then 3.3698116 else 0)

def label (N : ℕ) (t : Finset ℕ) := Article169.R70A16.code N t

def rate (N : ℕ) (t : Finset ℕ) : ℝ :=
  if t.card = 1 then 14.8301887 else
  if t.card = 2 then 11.6603773 else if t.card = 3 then tripleRate (label N t) else 0

private theorem triple_rate_bound (k : ℕ) : 0 ≤ tripleRate k ∧
    tripleRate k ≤ if k = 12 then 32.2034524 else 16.0430237 := by
  by_cases h : k ≤ 12
  · interval_cases k <;> norm_num [tripleRate]
  · norm_num [tripleRate,show ¬(4 ≤ k ∧ k ≤ 6) by omega,show k ≠ 12 by omega,
      show k ≠ 6 by omega,show k ≠ 9 by omega,show k ≠ 3 by omega,show k ≠ 1 by omega,
      show k ≠ 8 by omega,show k ≠ 2 by omega]

theorem rate_bounds (N : ℕ) (t : Finset ℕ) :
    0 ≤ rate N t ∧ rate N t ≤
      if t.card = 3 ∧ label N t = 12 then 32.2034524 else 16.0430237 := by
  by_cases ht : t.card = 3
  · simp only [rate,ht,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,ite_false,ite_true,true_and]
    exact triple_rate_bound (label N t)
  · simp only [rate,ht,false_and,ite_false]
    split_ifs <;> norm_num

private theorem key_info (hn : threshold ≤ N) (hk : t ∈ keys N) :
    0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
    (modulus t:ℝ) * T04.width N ordinary (rowLevel N t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
    (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  rcases mem_union.mp hk with h|h
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
      (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_, ?_⟩
    · simpa [rowLevel,modulus] using R70A12.supported hn hq
    · rw [show modulus {q} = q by simp [modulus]]
      exact (Prime55.facts hn hq).2.2.2.le.trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have aux : 2 ≤ t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp h with h|h
    · refine ⟨by rw [Article169.Next75A17.two h],?_⟩
      rcases mem_union.mp h with h|h
      · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
      have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
      exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  obtain ⟨hc,he,hu⟩ := aux
  rw [rowLevel,ite_eq_right (by omega : t.card ≠ 1)]
  refine ⟨by omega,he,Ux17.width_le hn hu,?_⟩
  have hl : 1 ≤ level N ordinary (BE07.radius N t) :=
    (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
    (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))

theorem recover_row (hn : threshold ≤ N) {b : Bool} {s : Finset (Finset ℕ)}
    (hs : s ⊆ keys N) (h : m ∈ A79N15.support b N s (rowLevel N) polarity) :
    m ∈ live N ∧ recovered N m ∈ s := by
  obtain ⟨hr,hf,t,ht,q,hq,rfl,hw⟩ := mem_filter.mp h
  obtain ⟨l,he⟩ := (key_info hn (hs ht)).2.1
  have hb : modulus t * q ∈ A79N15.support b N (keys N) (rowLevel N) polarity :=
    mem_filter.mpr ⟨hr,hf,t,hs ht,q,hq,rfl,hw⟩
  refine ⟨?_,?_⟩
  · cases b
    · exact mem_union.mpr (Or.inl hb)
    · exact mem_union.mpr (Or.inr hb)
  · rw [recovered,T02.recover he (Nat.mem_divisors.mp hq).1]
    exact ht

theorem live_key (hn : threshold ≤ N) (h : m ∈ live N) :
    recovered N m ∈ keys N := by
  rcases mem_union.mp h with h|h
  · exact (recover_row hn (b := false) (Subset.refl _) h).2
  · exact (recover_row hn (b := true) (Subset.refl _) h).2

theorem fiber_bound (hn : threshold ≤ N) (he : Even N) (ht : t ∈ keys N) :
    rowValue N t ≤ 1.00000000000001 *
      ∑ m ∈ (live N).filter (fun m ↦ recovered N m = t), |Ux17.E N m| := by
  let s : Finset (Finset ℕ) := {t}
  have hs : s ⊆ keys N := singleton_subset_iff.mpr ht
  have hb (u : Finset ℕ) (_ : u ∈ s) :
      |T04.beta (polarity u) N ordinary (rowLevel N u)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have ha := Article169.A79N15.mixed_abs_sum (s := s) (D := rowLevel N) hn
    (fun u h ↦ (key_info hn (hs h)).2.2.1) (fun u h ↦ (key_info hn (hs h)).1)
    (fun u h ↦ (key_info hn (hs h)).2.1) (fun u h ↦ (key_info hn (hs h)).2.2.2)
    polarity (by norm_num) hb
  have hu (b : Bool) :
      ∑ m ∈ A79N15.support b N s (rowLevel N) polarity, |Ux17.E N m| ≤
      ∑ m ∈ (live N).filter (fun m ↦ recovered N m = t), |Ux17.E N m| := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    intro m hm
    have h := recover_row hn hs hm
    exact mem_filter.mpr ⟨h.1,mem_singleton.mp h.2⟩
  simp only [s,sum_singleton] at ha
  unfold rowValue
  linarith only [ha,hu true,hu false]

#print axioms fiber_bound

private theorem triple_bill (N : ℕ) :
    ∑ t ∈ (early N).powersetCard 3, rate N t * rowValue N t =
    4.709434 * tripleErr N + 27.4940184 * pureErr N + actualLoss N := by
  simp only [tripleErr,pureErr,actualLoss,Article169.R70A16.loss,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun t ht ↦ ?_
  have hc := (mem_powersetCard.mp ht).2
  have hr : rate N t = tripleRate (label N t) := by simp [rate,hc]
  have hv : rowValue N t = BG17.err N t := by
    rw [rowValue,show polarity t = true by simp [polarity,hc],
      show rowLevel N t = BE07.radius N t by simp [rowLevel,hc]]
    rfl
  rw [hr,hv]
  unfold label
  generalize Article169.R70A16.code N t = k
  by_cases h : k ≤ 12
  · interval_cases k <;> norm_num [tripleRate] <;> ring
  · norm_num [tripleRate,show ¬(4 ≤ k ∧ k ≤ 6) by omega,show k ≠ 12 by omega,
      show k ≠ 6 by omega,show k ≠ 9 by omega,show k ≠ 3 by omega,show k ≠ 1 by omega,
      show k ≠ 8 by omega,show k ≠ 2 by omega]

theorem rowBill_eq (N : ℕ) :
    rowBill N = ∑ t ∈ keys N, rate N t * rowValue N t := by
  let T := (early N).powersetCard 3
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  have hd : Disjoint (rows N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := Article169.Next75A17.two hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have ha : Disjoint A (rows N ∪ T) := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    rcases mem_union.mp h' with e|e
    · simpa using Article169.Next75A17.two e
    · simpa using (mem_powersetCard.mp e).2
  have hs : ∑ t ∈ A, rate N t * rowValue N t = 14.8301887 * singleErr N := by
    rw [singleErr,mul_sum,sum_image (by intro a _ b _ hab; simpa using hab)]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [show rate N {q} = 14.8301887 by simp [rate],rowValue,
      show polarity {q} = true by simp [polarity],
      show rowLevel N {q} = R70A12.wide N q by simp [rowLevel,modulus],
      show modulus {q} = q by simp [modulus]]
    rfl
  have hp : ∑ t ∈ rows N, rate N t * rowValue N t = 11.6603773 * pairErr N := by
    rw [pairErr,mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    have h := Article169.Next75A17.two ht
    rw [show rate N t = 11.6603773 by simp [rate,h],rowValue,
      show polarity t = false by simp [polarity,h],
      show rowLevel N t = BE07.radius N t by simp [rowLevel,h]]
    rfl
  rw [keys,sum_union ha,sum_union hd,hs,hp,triple_bill,rowBill]
  ring

def markedCost (N : ℕ) := ∑ m ∈ live N, rate N (recovered N m) * |Ux17.E N m|

theorem weighted_rows (hn : threshold ≤ N) (he : Even N) :
    rowBill N ≤ 1.00000000000001 * markedCost N := by
  rw [rowBill_eq,markedCost,← sum_fiberwise_of_maps_to (g := recovered N)
    (fun _ h ↦ live_key hn h),mul_sum]
  refine sum_le_sum fun t ht ↦ ?_
  have h := mul_le_mul_of_nonneg_left (fiber_bound hn he ht) (rate_bounds N t).1
  refine h.trans_eq ?_
  rw [mul_left_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun m hm ↦ by rw [(mem_filter.mp hm).2]

#print axioms rowBill_eq
#print axioms weighted_rows
end Rows

def charge (N m : ℕ) : ℝ := if m ∈ active N then 18 else rate N (recovered N m)
def priced (N : ℕ) := ∑ m ∈ sparse N, charge N m * |Ux17.E N m|

theorem priced_eq (hn : threshold ≤ N) :
    priced N = 18 * activeErr N + markedCost N := by
  rw [priced,A79N15.sparse,sum_union (A79N15.disjoint_support hn),activeErr,mul_sum,markedCost]
  congr 1
  · exact sum_congr rfl fun m hm ↦ by rw [charge,ite_eq_left hm]
  · exact sum_congr rfl fun m hm ↦ by
      rw [charge,ite_eq_right (fun h ↦ disjoint_left.mp (A79N15.disjoint_support hn) h hm)]

theorem priced_floor (hn : threshold ≤ N) (he : Even N) :
    main N + refund N + 36 * favorable N - 1.00000000000001 * priced N ≤ Budget64.S N := by
  linarith only [row_floor hn he,weighted_rows hn he,priced_eq hn]

def pureSet (N : ℕ) := (live N).filter fun m ↦
  (recovered N m).card = 3 ∧ label N (recovered N m) = 12
def pureCost (N : ℕ) := ∑ m ∈ pureSet N, |Ux17.E N m|

theorem marked_bound (N : ℕ) :
    markedCost N ≤ 16.0430237 * liveErr N + 16.1604287 * pureCost N := by
  rw [markedCost,A79N15.liveErr,pureCost,pureSet,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m _ ↦ ?_
  have h := mul_le_mul_of_nonneg_right (rate_bounds N (recovered N m)).2 (abs_nonneg (Ux17.E N m))
  split_ifs at h ⊢ <;> linarith only [h]

theorem sharp_floor (hn : threshold ≤ N) (he : Even N) :
    main N + refund N + 36 * favorable N -
      18.00000000000018 * activeErr N - 16.043023700000160430237 * liveErr N -
      16.160428700000161604287 * pureCost N ≤ Budget64.S N := by
  linarith only [priced_floor hn he,priced_eq hn,marked_bound N]

theorem pooled_signed (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (1.618844375186156682 +
      (1.00000000000001 * priced N - 65.207200516464 * (H N / Real.log N) -
        refund N - 36 * favorable N) / (18 * H N)) := by
  apply (Budget64.exact_rows hn _).mpr
  have hp := P13.hpos (above hn)
  have hs := priced_floor hn he
  unfold main at hs
  unfold Budget64.rowFee R
  have hl := div_nonneg hp.le (log_natCast_nonneg N)
  generalize H N / log N = L at hl hs ⊢
  field_simp
  linarith only [hs,hp,hl]

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (h : 1.00000000000001 * priced N ≤
      1.460765246649179739 * H N + 65.207200516464 * (H N / log N) + refund N + 36 * favorable N) :
    Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  have hs := priced_floor hn he
  unfold Budget64.S main at hs
  unfold R
  have hp := P13.hpos (above hn)
  linarith only [hs,h,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem pooled_of_sq (hn : threshold ≤ N) (he : Even N)
    (h : sqErr N ≤ 0.045360516894429522 * H N) : Joint.Pooled N 1.699998 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  have hs := floor_bound hn he
  unfold Budget64.S at hs
  unfold R
  linarith only [hs,h,P13.hpos (above hn)]

#print axioms priced_floor
#print axioms sharp_floor
#print axioms pooled_signed
#print axioms pooled_of_sq

end Article169.A80N15
namespace Article169.A80N15

/-! The independent marked-count route also tests upper rows and a
disjoint large prime window. Their error sets need a separate argument. -/
open Finset Real Sift Charge55
variable {N : ℕ}

def sqRest (N : ℕ) := (A77N10.rest N).filter Squarefree
def sqWindow (N : ℕ) := (A77N10.used N).filter Squarefree
def restErr (N : ℕ) := ∑ q ∈ sqRest N, |Ux17.E N q|
def windowErr (N : ℕ) := ∑ q ∈ sqWindow N, |Ux17.E N q|

theorem rest_sub (N : ℕ) : A79N15.live N ⊆ sqRest N :=
  fun _ h ↦ mem_filter.mpr (A79N15.live_properties h)

theorem split_support (hn : threshold ≤ N) :
    A79N15.activeErr N + restErr N + windowErr N ≤ sqErr N := by
  have disj : Disjoint (A79N15.active N) (sqRest N) := by
    refine disjoint_left.mpr fun q h hq ↦ ?_
    exact (mem_sdiff.mp (A79N15.active_sub hn h)).2
      (mem_sdiff.mp (mem_filter.mp hq).1).1
  have dw : Disjoint (A79N15.active N ∪ sqRest N) (sqWindow N) := by
    refine disjoint_left.mpr fun q h hq ↦ ?_
    have hu := (mem_filter.mp hq).1
    rcases mem_union.mp h with h|h
    · exact (mem_sdiff.mp (A79N15.active_sub hn h)).2 (mem_filter.mp hu).1
    · exact (mem_sdiff.mp (mem_filter.mp h).1).2 hu
  unfold A79N15.activeErr restErr windowErr sqErr
  rw [← sum_union disj,← sum_union dw]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
  intro q h
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · exact sparse_sub hn (mem_union.mpr (Or.inl h))
    obtain ⟨hs,hf⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hs).1).1,hf⟩
  obtain ⟨hs,hf⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hs).1).1,hf⟩

namespace Large
open GoldbachBelowTwo.Sieve
open B76N10 (window wt major)
open private Article169.A77N10.facts Article169.A77N10.in_used Article169.A77N10.support
  Article169.A77N10.chargeAt Article169.A77N10.progression Article169.A77N10.integral from A77N10
variable {q : ℕ}

private theorem window_nonneg (N : ℕ) : 0 ≤ windowErr N := sum_nonneg fun _ _ ↦ abs_nonneg _

/- Restrict the injective lcm argument of A77N10 to squarefree products,
including the base moduli in the correction. -/
open Kernel53 in
private theorem window_error (hn : threshold ≤ N) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (S : Finset ℕ) (L : ℕ → ℝ) (hw : S ⊆ window N)
    (hβ : ∀ d ∈ S, |T04.beta true N c (L d)| ≤ B)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d c)
    (hs : ∀ d ∈ S, (d:ℝ) * T04.width N c (L d) ≤ (N:ℝ)^(0.4999:ℝ)) :
    (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ideal53.price true N d c (L d) (T09.X N)|) ≤ (1+B) * windowErr N := by
  let P := (modulus (small N c)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff true N c (L x.1) x.2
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
  have hsub : R.image F ⊆ sqWindow N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hwc⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hdn,_⟩ := hf d ht
    have hpc : (modulus (small N c)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    have sq : Squarefree (modulus (small N c)) := by
      have h := Nat.squarefree_prod_primeFactors (modulus (small N c))
      rw [show (modulus (small N c)).primeFactors = small N c from
        Nat.primeFactors_prod (Sift.is_prime N c)] at h
      exact h
    refine mem_filter.mpr ⟨?_,Nat.squarefree_mul_iff.mpr ⟨cop ht hq,
      (Article169.A77N10.facts (hw ht)).1.squarefree,sq.squarefree_of_dvd (Nat.mem_divisors.mp hq).1⟩⟩
    apply Article169.A77N10.in_used (hw ht) (dvd_mul_right _ _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := L d) hn hc true hq).2 hwc
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (hs d ht)
  have ht : (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ux17.center true N d c (L d)|) ≤ windowErr N := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * Ux17.E N (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        rw [Ux17.test_eq (hf d hd).2.2]
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := L x.1) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ sqWindow N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    refine mem_filter.mpr ⟨?_,(Article169.A77N10.facts (hw hd)).1.squarefree⟩
    apply Article169.A77N10.in_used (hw hd) (dvd_refl _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor ?_⟩,(hf d hd).2.1⟩
    have h := (Article169.A77N10.facts (hw hd)).2.2.2
    rw [V04.size, div_lt_iff₀ (log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))),
      ← log_rpow (zero_lt_one.trans_le hN)] at h
    exact ((log_lt_log_iff (by exact_mod_cast (hf d hd).1)
      (rpow_pos_of_pos (zero_lt_one.trans_le hN) _)).mp h).le.trans
        (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ windowErr N :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  refine le_trans ?_ ((add_le_add ht (mul_le_mul_of_nonneg_left hj
    hB)).trans (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  refine (abs_sub_le _ (Ux17.center true N d c (L d)) _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hβ d hd) (abs_nonneg _)



private theorem sieve (hn : threshold ≤ N) (he : Even N) :
    major N ≤ H N * (∑ q ∈ window N, Article169.A77N10.chargeAt N q) +
      0.07485 * (1.00000000000001 * windowErr N) := by
  have h : (∑ q ∈ window N, excess N (R70A12.wide N) q) ≤
      1.00000000000001 * windowErr N := by
    rw [show (1.00000000000001:ℝ) = 1 + 0.00000000000001 by norm_num]
    refine window_error hn (by norm_num [ordinary] : 0 < ordinary) (by norm_num)
      (window N) (R70A12.wide N) (Subset.refl _) ?_ ?_ (fun _ hq ↦ Article169.A77N10.support hn hq)
    · intro q _
      refine (BL04.beta_small hn he le_rfl _).trans ?_
      have hpow : (10:ℝ)^16 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
    · intro q hq
      obtain ⟨hp,hc,hl,_⟩ := Article169.A77N10.facts hq
      exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl)⟩
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.07485)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hq => Article169.A77N10.progression hn he hq


private theorem budget (hn : threshold ≤ N) (he : Even N) :
    (18/0.10805) * major N ≤
      32.63069524345 * H N + 12.46922720963 * windowErr N := by
  linarith only [sieve hn he,mul_le_mul_of_nonneg_right (Article169.A77N10.integral hn) (P13.hpos (above hn)).le,
    P13.hpos (above hn),window_nonneg N]

/-- The same exact refund as the marked account, with only its local error. -/
private theorem actual_residue (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ A76N10.emptyRows N, U20.residual N (N-p)) + B76N10.refund N ≤
      32.63069524345 * H N + 12.46922720963 * windowErr N := by
  rw [B76N10.balance]
  exact budget hn he

theorem empty_local (hn : threshold ≤ N) (he : Even N) :
    18 * ((A76N10.emptyRows N).card : ℝ) + B76N10.refund N ≤
      32.63069524345 * H N + 12.46922720963 * windowErr N := by
  have h := actual_residue hn he
  rw [sum_congr rfl (fun p hp ↦ A76N10.empty_price (N := N) (p := p) hp),
    sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

#print axioms empty_local
end Large

namespace Upper
/- Use the A78N06 upper family at its original levels, including its
additional pairs. The tail and correction are independently supported
inside the squarefree complement of the large window. -/
open Filter Finset Real Sift Thin Tables Angle Pricing Charge55 GoldbachBelowTwo.Sieve BQ16
open A78N06 (oneErr rankSaving common tripleSlack)
open Next75A17 (tripleErr)
open private Article169.A78N06.reprice Article169.A78N06.mixed Article169.A78N06.one_nn
  Article169.A78N06.singleton_cost Article169.A78N06.prefix_le from A78N06
open private Article169.A79N15.mixed_abs_sum from A79N15
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.acts from Route60.Q16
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

private theorem support_le (N : ℕ) (b : Bool) (s : Finset (Finset ℕ)) :
    ∑ m ∈ A79N15.support b N s (BE07.radius N) (fun _ ↦ true), |Ux17.E N m| ≤ restErr N := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
  exact fun _ hm ↦ mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩

private theorem pool (hn : threshold ≤ N) (he : Even N) :
    oneErr N + (Article169.A77N06.loss N (Article169.A77N06.doubles N) + Article169.A77N06.loss N (BQ12.pairs N) + Article169.A77N06.loss N (Article169.A77N06.triples N)) ≤
      1.00000000000001 * restErr N := by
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
  have h := Article169.A79N15.mixed_abs_sum (s := A ∪ U) (D := BE07.radius N) hn
    (fun t ht ↦ Ux17.width_le hn (info t ht).2.2)
    (fun t ht ↦ (info t ht).1) (fun t ht ↦ (info t ht).2.1) hu
    (fun _ ↦ true) (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_union (Article169.A77N06.separate N),
    sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ (h.trans ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_) le_rfl
    rw [show BE07.radius N {q} = BL18.radius N q by simp [BE07.radius,BL18.radius,modulus],
      show modulus {q} = q by simp [modulus]]
    exact le_rfl
  · have ht := support_le N false (A ∪ U)
    have hc := support_le N true (A ∪ U)
    unfold A U at ht hc
    linarith only [ht,hc]

def room (N : ℕ) := 1.00000000000001 * restErr N - tripleErr N

private theorem local_pool (hn : threshold ≤ N) (he : Even N) :
    oneErr N + Article169.A77N06.loss N (Article169.A77N06.doubles N) +
      Article169.A77N06.loss N (BQ12.pairs N) ≤ room N := by
  have h := pool hn he
  have eq : Article169.A77N06.loss N (Article169.A77N06.triples N) = tripleErr N := rfl
  unfold room
  linarith only [h,eq]

theorem room_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ room N :=
  le_trans (add_nonneg (add_nonneg (Article169.A78N06.one_nn N) (show 0 ≤ Article169.A77N06.loss N
    (Article169.A77N06.doubles N) from sum_nonneg fun _ _ ↦ abs_nonneg _))
    (show 0 ≤ Article169.A77N06.loss N (BQ12.pairs N) from sum_nonneg fun _ _ ↦ abs_nonneg _))
    (local_pool hn he)

def upperSaving (N : ℕ) := 1.302648 * room N + 5.0519545 * tripleSlack N

private theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) - common N + 1.5849056 * oneErr N + upperSaving N ≤
      8.392906832068040195973 * H N + 5.051954500000050519545 * restErr N := by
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
  have hm := Article169.A78N06.mixed hn he
  rw [← Article169.A78N06.reprice N] at hm
  have hu := local_pool hn he
  unfold upperSaving tripleSlack room
  unfold room at hu
  norm_num [tariff,Article169.B76N06.prices]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,hm,R66A10.scale hn he,
    Article169.A77N06.middle_sum N, hu,hd,Article169.A78N06.one_nn N,
    hn0 3 3,hn0 3 4,hn0 3 5,hn0 3 6,hn0 4 4,hn0 4 5,hn0 4 6,hn0 5 5,hn0 5 6,hn0 6 6,
     Article169.A78N06.singleton_cost hn he, P13.hpos (above hn)]
private theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (Pricing.charge N) i) + B76N06.refund N + rankSaving N +
      B76N06.unused N - common N + 1.5849056 * oneErr N + upperSaving N ≤
      8.392906832068040195973 * H N + 5.051954500000050519545 * restErr N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans (add_le_add (add_le_add (sub_le_sub ?_ le_rfl) le_rfl) le_rfl) (budget hn he)
  rw [← sum_sdiff hs,add_comm (∑ p ∈ V20.survivors N \ rows N, due N p)]
  refine add_le_add ?_ le_rfl
  unfold reduced
  rw [sum_fiberwise_eq_sum_filter (Angle.live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (Pricing.charge N) (N-p)) 0)]
  change (∑ p ∈ rows N, U20.residual N (N-p)) + B76N06.refund N + rankSaving N ≤ _
  rw [B76N06.refund,rankSaving,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← add_assoc (U20.residual N (N-p)),V17.residual_add_min,add_sub_cancel]

private theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + B76N06.credits N - common N + upperSaving N + rankSaving N ≤
      9.739905298838040195973 * H N + 5.051954500000050519545 * restErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (Pricing.charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (Pricing.charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low B76N06.credits
  linarith only [ranks hn he,R70A11.all_fees_local hn he,Article169.A78N06.prefix_le hn]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + B76N06.credits N - common N + upperSaving N + rankSaving N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 9.739905298838040195973 * H N + 5.051954500000050519545 * restErr N := by
  unfold Sharp54.bill
  linarith only [high hn he]

#print axioms bill
end Upper

open A79N15 (activeErr liveErr favorable)
open A78N06 (pairSaving tripleSlack common rankSaving)
open Next75A17 (pureErr)

def countCredit (N : ℕ) :=
  63.1285309070589270 * (H N / log N) + 5.3207547 * Third58.refund N +
  A79N17.singleCredit N + 21.0283466 * A78N17.plus00 N + pairSaving N +
  27.4940184 * (Next75A17.cap N - Base58.triples N + pureErr N) +
  4.709434 * tripleSlack N + Upper.upperSaving N + rankSaving N + 36 * favorable N

theorem countCredit_nonneg (hn : threshold ≤ N) (he : Even N) :
    0 ≤ countCredit N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold countCredit Upper.upperSaving
  linarith only [hf,hp,A79N17.singleCredit_nonneg N,A78N17.plus_nonneg N,
    A78N06.pairSaving_lower N,(le_max_right _ _).trans (Next75A17.pure_bounds hn he).1,
    A78N06.tripleSlack_nonneg hn he,Upper.room_nonneg hn he,A78N06.rankSaving_nonneg N,
    A79N15.favorable_nn N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

def countCost (N : ℕ) :=
  1.00000000000001 * priced N + 5.051954500000050519545 * restErr N +
    12.46922720963 * windowErr N

/-- The extra upper rows and the large prime window are charged separately.
All three error sums in countCost now run only over squarefree moduli. -/
theorem marked_local (hn : threshold ≤ N) (he : Even N) :
    20.757930364834015363027 * H N - countCost N - Sieve76.marked N +
      Ledger77.refund N + countCredit N < 18 * (Article169.D b170 N:ℝ) := by
  have h := Upper.bill hn he
  rw [B76N06.low,A76N10.split_low] at h
  have ht := Ledger77.account hn
  unfold Pool76.bill at ht
  have hu := weighted_rows hn he
  unfold rowBill at hu
  unfold countCost countCredit Sieve76.marked
  linarith only [common_directional hn he,Large.empty_local hn he,ht,h,hu,priced_eq hn,
    A79N15.favorable_eq hn,(abs_le.mp (A79N15.center_bound hn he)).1,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem countCost_bound (hn : threshold ≤ N) :
    countCost N ≤ 21.094978200000210949782 * sqErr N +
      16.160428700000161604287 * pureCost N := by
  have ha : 0 ≤ activeErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hw : 0 ≤ windowErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hr : liveErr N ≤ restErr N :=
    sum_le_sum_of_subset_of_nonneg (rest_sub N) (fun _ _ _ ↦ abs_nonneg _)
  unfold countCost
  linarith only [ha,hw,hr,split_support hn,priced_eq hn,marked_bound N]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    20.757930364834015363027 * H N - 21.094978200000210949782 * sqErr N -
      16.160428700000161604287 * pureCost N - Sieve76.marked N +
      Ledger77.refund N + countCredit N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [marked_local hn he,countCost_bound hn]

theorem count_of_marked (hn : threshold ≤ N) (he : Even N)
    (h : Sieve76.marked N + countCost N ≤
      20.757868458190015363027 * H N + Ledger77.refund N + countCredit N) :
    (3439258:ℝ)/10^12 * H N < (Article169.D b170 N:ℝ) := by
  linarith only [h,marked_local hn he]

#print axioms split_support
#print axioms countCredit_nonneg
#print axioms marked_local
#print axioms countCost_bound
#print axioms marked
#print axioms count_of_marked

open private Article169.R70A16.code Article169.R70A16.digit Article169.R70A16.code_band from R70A16
open private Article169.Next75A17.two from Next75A17

/-- The top price is restricted to triples of primes all in the first band. -/
theorem pure_iff (hn : threshold ≤ N) {m : ℕ} :
    m ∈ pureSet N ↔ m ∈ A79N15.live N ∧
      recovered N m ∈ (J12a.band N 0).powersetCard 3 := by
  rw [pureSet,mem_filter,mem_powersetCard]
  refine and_congr_right fun hm ↦ ?_
  let t := recovered N m
  change t.card = 3 ∧ label N t = 12 ↔ t ⊆ J12a.band N 0 ∧ t.card = 3
  constructor
  · rintro ⟨hc,hv⟩
    have hk := live_key hn hm
    change t ∈ A79N15.keys N at hk
    have ht : t ⊆ Duo55.early N := by
      rcases mem_union.mp hk with h|h
      · obtain ⟨p,_,hp⟩ := mem_image.mp h
        rw [← hp,card_singleton] at hc
        omega
      rcases mem_union.mp h with h|h
      · have h2 := Article169.Next75A17.two h
        omega
      · exact (mem_powersetCard.mp h).1
    refine ⟨fun p hp ↦ mem_filter.mpr ⟨(mem_filter.mp (ht hp)).1,?_⟩,hc⟩
    by_contra hx
    have hlt : label N t < ∑ _p ∈ t, (4:ℕ) := by
      unfold label Article169.R70A16.code
      refine sum_lt_sum (fun r _ ↦ ?_) ⟨p,hp,?_⟩
      · unfold Article169.R70A16.digit
        split_ifs <;> decide
      · unfold Article169.R70A16.digit
        rw [ite_eq_right hx]
        split <;> decide
    rw [hv,sum_const,smul_eq_mul,hc] at hlt
    omega
  · rintro ⟨ht,hc⟩
    refine ⟨hc,?_⟩
    rw [label,Article169.R70A16.code_band ht,hc]
    decide

#print axioms pure_iff
end Article169.A80N15

/-! One-sided nodes.  Keep the parity sign of the root, including the
correction at 1.  Take the positive part only after summation over
progressions. The marked rows keep their label-specific rates. -/
namespace Article169.A80N15.Grid
open Finset Real Sift Charge55 Wider51 Abel54 Pool54 F20 B76N12
open A79N15 (active live sparse active_one signed_parity)
open A77N12 (middle middle_spec)
open A78N12 (mesh node cell cell_mem cell_spec)
open private Article169.Side75A12.large Article169.Side75A12.psi_mono from Side75A12
open private Article169.A77N12.log_floor Article169.A77N12.cn from A77N12
open private Article169.A78N12.root_sum Article169.A78N12.first_grid from A78N12
variable {N m q : ℕ}

def correctionAt (N q : ℕ) : ℝ :=
  if q = 1 then T04.beta false N ordinary (A78N17.radius N) else 0

def slope (N q : ℕ) : ℝ :=
  if q ∈ active N then (-18 / 32.203452400000322034524) *
    ((-1:ℝ)^q.primeFactors.card + correctionAt N q)
  else A80N15.rate N (recovered N q) / 32.2034524

def piece (N q : ℕ) (x : ℝ) :=
  slope N q * (if q ∈ active N then x else |x|)

def bill (N : ℕ) := ∑ q ∈ sparse N, piece N q (Ux17.E N q)
def prefixCost (N m : ℕ) :=
  ∑ q ∈ sparse N, piece N q (A78N12.signed N m q)
def discrepancy (N m : ℕ) := max 0 (prefixCost N m)

theorem bill_eq (hn : threshold ≤ N) :
    32.203452400000322034524 * bill N =
      1.00000000000001 * markedCost N - 18 * (A79N15.signed N + A79N15.centerTerm N) := by
  have hroot : ∑ q ∈ active N, correctionAt N q * Ux17.E N q = A79N15.centerTerm N := by
    rw [sum_eq_single_of_mem 1 (active_one hn)]
    · rw [correctionAt,ite_eq_left rfl,A79N15.centerTerm]
    · intro q _ hq
      rw [correctionAt,ite_eq_right hq,zero_mul]
  rw [bill,A79N15.sparse,sum_union (A79N15.disjoint_support hn),mul_add,sub_eq_add_neg,add_comm,
    signed_parity hn,← hroot,← sum_add_distrib,markedCost,mul_sum,mul_sum,mul_sum,mul_sum,← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun q hq ↦ ?_
    have h := fun h ↦ disjoint_left.mp (A79N15.disjoint_support hn) h hq
    rw [piece,slope,ite_eq_right h,ite_eq_right h]
    ring
  · refine sum_congr rfl fun q hq ↦ ?_
    rw [piece,slope,ite_eq_left hq,ite_eq_left hq]
    ring

theorem signed_floor (hn : threshold ≤ N) (he : Even N) :
    main N + refund N - 32.203452400000322034524 * bill N ≤ Budget64.S N := by
  rw [bill_eq hn]
  have h := weighted_rows hn he
  unfold rowBill at h
  unfold main refund
  linarith only [h,directional hn he]

private theorem bounds (hn : threshold ≤ N) (he : Even N) (q : ℕ) :
    |slope N q| ≤ 1 := by
  unfold slope
  split
  · have hb : |correctionAt N q| ≤ 1 / 10^14 := by
      unfold correctionAt
      split
      · refine (Ux04.beta_small hn he le_rfl _).trans ?_
        exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
          (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
      · norm_num
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add le_rfl hb)) (abs_nonneg _)).trans ?_
    rw [abs_pow,abs_neg,abs_one,one_pow]
    norm_num
  · obtain ⟨h,h'⟩ := rate_bounds N (recovered N q)
    rw [abs_of_nonneg (div_nonneg h (by norm_num)),div_le_iff₀ (by norm_num)]
    split at h' <;> linarith only [h']

private theorem pos_off (h : q ∉ active N) : 0 ≤ slope N q := by
  rw [slope,ite_eq_right h]
  exact div_nonneg (rate_bounds _ _).1 (by norm_num)

private theorem sub (hn : threshold ≤ N) : sparse N ⊆ slice N :=
  fun _ h ↦ (A79N15.sparse_support hn h).1

private theorem lip (hn : threshold ≤ N) (he : Even N) (q : ℕ) (x y : ℝ) :
    piece N q x ≤ piece N q y + |x-y| := by
  let f := fun z : ℝ ↦ if q ∈ active N then z else |z|
  have hf : |f x - f y| ≤ |x-y| := by
    unfold f
    split
    · exact le_rfl
    · exact abs_abs_sub_abs_le _ _
  rw [← sub_le_iff_le_add']
  change slope N q * f x - slope N q * f y ≤ _
  rw [← mul_sub]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (bounds hn he q)).trans hf)

private theorem disc_nonneg (N m : ℕ) : 0 ≤ discrepancy N m := le_max_left _ _

theorem disc_le (hn : threshold ≤ N) (he : Even N) (m : ℕ) :
    discrepancy N m ≤ Side75A12.discrepancy N m := by
  refine max_le (sum_nonneg fun _ _ ↦ abs_nonneg _) ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Prefix54.err N m)
    (sub hn) (fun _ _ _ ↦ abs_nonneg _))
  refine sum_le_sum fun q _ ↦ ?_
  have h := lip hn he q (A78N12.signed N m q) 0
  simp only [piece,abs_zero,ite_self,mul_zero,zero_add,sub_zero] at h
  exact h

private theorem correction (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2) :
    ∑ q ∈ sparse N, piece N q (poolLog N m q - (m:ℝ) / q.totient) ≤
      discrepancy N m + H N / 10^150 := by
  have hc : ∀ q ∈ sparse N, |(1:ℝ)| ≤ 54 * Weighted.tau q ^ 3 := by
    intro q hq
    have hp := (mem_Icc.mp (mem_filter.mp (sub hn hq)).1).1
    have hv : 1 ≤ Weighted.tau q := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ q.divisors.card from
        card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hp⟩⟩)
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hv)
  have h := Wider51.combined (c := fun _ ↦ 1) hn ((sub hn).trans (filter_subset _ _)) hc
    (fun _ ↦ N) (fun _ ↦ (m:ℝ)) (fun _ _ ↦ Nat.cast_le.mpr (hm.trans (Nat.sub_le N 2)))
  simp only [sum_mul,abs_one,one_mul] at h
  refine le_trans ?_ (add_le_add (show prefixCost N m ≤ discrepancy N m from le_max_right _ _) h)
  rw [prefixCost, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hh := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
  rw [abs_of_nonneg hlo] at hh
  refine (lip hn he q _ _).trans (add_le_add le_rfl ?_)
  rw [A78N12.signed,sub_sub_sub_cancel_right,abs_sub_comm]
  exact hh.trans (add_le_add le_rfl hhi)

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ (∑ m ∈ cuts N, diff N m * discrepancy N m) + 2 * (H N / 10^150) := by
  have hp := P13.hpos (above hn)
  have hh := sum_le_sum (s := cuts N) fun m hm ↦ mul_le_mul_of_nonneg_left
    (correction hn he (cut_bounds hm).2) (Abel54.pos hm)
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hh
  refine le_trans ?_ (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (small_mass N) (by positivity))))
  simp only [bill,Ux17.E,T04.err,← Sharp54.mass_eq (Article169.Side75A12.large hn),deviation,mul_sum]
  rw [sum_comm (s := cuts N)]
  refine sum_le_sum fun q _ ↦ ?_
  by_cases h : q ∈ active N
  · simp only [piece,ite_eq_left h,mul_sum]
    exact sum_le_sum fun _ _ ↦ (mul_left_comm _ _ _).le
  simp only [piece,ite_eq_right h]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pos_off h)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm ↦ ?_
  rw [abs_mul,abs_of_nonneg (Abel54.pos hm),mul_left_comm]

#print axioms signed_floor
#print axioms transfer
def harmonicError (N : ℕ) := ∑ m ∈ middle N 0.000001, discrepancy N m / m
def terminal (N : ℕ) := discrepancy N (N-2) / log (N-2:ℕ)

theorem split_bound (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ 1.0000001 / log N ^ 2 * harmonicError N + terminal N +
      0.87046 * 0.000001 * H N + 4 * (H N / 10^150) := by
  let S := front N (A77N12.cutoff N 0.000001)
  have hs : S ⊆ cuts N := filter_subset _ _
  have hb : 4 ≤ N := Article169.Side75A12.large hn
  have ht : N-2 ∈ cuts N \ S := Finset.mem_sdiff.mpr
    ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun h ↦ (mem_filter.mp h).2.1.false⟩
  have hf : ∑ m ∈ S, diff N m * discrepancy N m ≤
      0.87046 * 0.000001 * H N + 2 * (H N / 10^150) :=
    le_trans (sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (disc_le hn he m) (Abel54.pos (hs hm)))
      (A77N12.front_estimate hn he (by norm_num))
  have hend : diff N (N-2) * discrepancy N (N-2) = terminal N := by
    rw [terminal,diff,invLog,invLog,ite_eq_left le_rfl,ite_eq_right (by omega),sub_zero]
    ring
  have hi : ∑ m ∈ middle N 0.000001, diff N m * discrepancy N m ≤
      1.0000001 / log N ^ 2 * harmonicError N := by
    have hl : 0 < log N := by linarith only [Sector.at_tower hn]
    rw [harmonicError,mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    obtain ⟨h1,h2,h3⟩ := (middle_spec 0.000001).mp hm
    have h0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    have ht' : m ∈ cuts N := mem_Ico.mpr ⟨h1,by omega⟩
    have hlog := Article169.A77N12.log_floor hn
      ((Article169.A78N12.first_grid hn le_rfl).trans h3.le)
    have h4 : diff N m * m ≤ 1.0000001 / log N ^ 2 := by
      refine (B76N12.interior ht' h2).trans ?_
      refine le_trans (b := 1 / (0.99999999 * log N)^2) (by gcongr) ?_
      field_simp
      norm_num
    have hh := mul_le_mul_of_nonneg_right h4 (div_nonneg (disc_nonneg N m) h0.le)
    refine le_trans (le_of_eq ?_) hh
    field_simp
  have h := transfer hn he
  rw [← sum_sdiff hs, ← add_sum_erase _ _ ht, hend] at h
  unfold middle at hi
  unfold S at h hf
  linarith only [h,hf,hi]

open A78N12 (cells cellMass)

/-- At root moduli the sign determines the endpoint. No absolute value is
needed there. At marked moduli the two available deviations may overlap. -/
def edge (N a b q : ℕ) :=
  if q ∈ active N then
    slope N q * (if 0 ≤ slope N q then A78N12.signed N b q else A78N12.signed N a q)
  else slope N q * max 0 (max (-A78N12.signed N a q) (A78N12.signed N b q))

def sample (N k : ℕ) :=
  max 0 (∑ q ∈ sparse N, edge N (node N k) (node N (k+1)) q)

private theorem edge_bound (hn : threshold ≤ N) (he : Even N) {a b : ℕ} (ha : a ≤ m) (hb : m ≤ b)
    (q : ℕ) :
    piece N q (A78N12.signed N m q) ≤ edge N a b q +
      ((b:ℝ) - a) * (q.totient:ℝ)⁻¹ := by
  have hu := abs_le.mp (bounds hn he q)
  have hz : 0 ≤ ((b:ℝ) - a) * (q.totient:ℝ)⁻¹ :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (ha.trans hb))) (by positivity)
  by_cases h : q ∈ active N
  · have h1 := Article169.Side75A12.psi_mono (q := q) (N := N) ha
    have h2 := Article169.Side75A12.psi_mono (q := q) (N := N) hb
    have h3 := div_le_div_of_nonneg_right (Nat.cast_le.mpr ha : (a:ℝ) ≤ m)
      (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)
    have h4 := div_le_div_of_nonneg_right (Nat.cast_le.mpr hb : (m:ℝ) ≤ b)
      (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)
    rw [piece,edge,ite_eq_left h,ite_eq_left h]
    by_cases hs : 0 ≤ slope N q
    · rw [ite_eq_left hs]
      have hd : A78N12.signed N m q ≤ A78N12.signed N b q +
          ((b:ℝ) - a) * (q.totient:ℝ)⁻¹ := by
        rw [← div_eq_mul_inv,sub_div]
        unfold A78N12.signed
        linarith only [h2,h3]
      refine (mul_le_mul_of_nonneg_left hd hs).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_left hz hu.2)
    · rw [ite_eq_right hs]
      have hd : A78N12.signed N a q - ((b:ℝ) - a) * (q.totient:ℝ)⁻¹ ≤
          A78N12.signed N m q := by
        rw [← div_eq_mul_inv,sub_div]
        unfold A78N12.signed
        linarith only [h1,h4]
      refine (mul_le_mul_of_nonpos_left hd (le_of_not_ge hs)).trans ?_
      have h5 := mul_le_mul_of_nonneg_right hu.1 hz
      linarith only [h5]
  rw [piece,edge,ite_eq_right h,ite_eq_right h]
  have h1 := mul_le_mul_of_nonneg_left (A78N12.interpolate ha hb N q) (pos_off h)
  rw [mul_add] at h1
  exact h1.trans (add_le_add le_rfl (mul_le_of_le_one_left hz hu.2))

def grid (N : ℕ) := ∑ k ∈ cells N, cellMass N k * sample N k

theorem grid_eq (hn : threshold ≤ N) :
    grid N = ∑ m ∈ middle N 0.000001, sample N (cell N m) / m := by
  rw [← sum_fiberwise_of_maps_to (g := cell N) (fun _ h ↦ cell_mem hn h), grid]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cellMass,sum_mul]
  refine sum_congr rfl fun m h ↦ ?_
  rw [(mem_filter.mp h).2,mul_comm,div_eq_mul_inv]

theorem interpolate (hn : threshold ≤ N) (he : Even N) (hm : m ∈ middle N 0.000001) :
    discrepancy N m / m ≤ sample N (cell N m) / m +
      4 * mesh N * (0.324021 * log N) * (√(m:ℝ))⁻¹ := by
  obtain ⟨ha,hb,hc⟩ := cell_spec hn hm
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec 0.000001).mp hm).1)
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    (sub hn) (fun _ _ _ ↦ by positivity)).trans (A77N12.phi_sum hn he)
  have h : discrepancy N m ≤ sample N (cell N m) +
      ((node N (cell N m + 1):ℝ) - node N (cell N m)) * ∑ q ∈ sparse N, (q.totient:ℝ)⁻¹ := by
    have h1 := sum_le_sum (s := sparse N) fun q _ ↦ edge_bound hn he ha hb q
    rw [sum_add_distrib,← mul_sum] at h1
    refine max_le ?_ (h1.trans (add_le_add (le_max_right _ _) le_rfl))
    exact add_nonneg (le_max_left _ _) (mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (ha.trans hb))) (sum_nonneg fun _ _ ↦ by positivity))
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hu := mul_le_mul hc hh (sum_nonneg (fun _ _ ↦ by positivity)) (by positivity)
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add le_rfl hu)) hp.le).trans_eq ?_
  rw [add_div]
  congr 1
  have hr := Real.sqrt_pos.mpr hp
  rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hr.ne']
  linarith only [congrArg (fun x : ℝ ↦ 4 * mesh N * (0.324021 * log N) * x)
    (sq_sqrt hp.le)]

theorem harmonic_grid (hn : threshold ≤ N) (he : Even N) :
    harmonicError N ≤ grid N + 0.000632853515625 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hw : 4 * mesh N * (0.324021 * log N) * (2 * √(N:ℝ)) =
      0.000632853515625 * N := by
    rw [mesh]
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg N)]
  have h := sum_le_sum (s := middle N 0.000001) fun m hm ↦ interpolate hn he hm
  rw [sum_add_distrib,← mul_sum,← grid_eq hn] at h
  have h1 := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 4 * mesh N * (0.324021 * log N))
  rw [hw] at h1
  exact h.trans (add_le_add le_rfl h1)

def residual (N : ℕ) := 1.0000001 / log N ^ 2 * grid N + terminal N

theorem total (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ residual N + 0.00096 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := mul_le_mul_of_nonneg_left (harmonic_grid hn he)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have hc : 1.0000001 / log N ^ 2 * (0.000632853515625 * N) ≤ 0.000959 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  unfold residual
  linarith only [split_bound hn he,h,hc,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * 1.699998) * H N + 1.460765246649179739 * H N +
      65.207200516464 * (H N / log N) + refund N -
      32.203452400000322034524 * (residual N + 0.00096 * H N) ≤
      Bonferroni.lower N ordinary (small N ordinary).card (Joint.combined N) := by
  rw [Joint.full_lower]
  have h := signed_floor hn he
  unfold Budget64.S main at h
  unfold R
  have hp := P13.hpos (above hn)
  linarith only [h,total hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (h : residual N ≤ 0.044400516894429522 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hs : Joint.Pooled N 1.699998 := by
    refine ⟨(small N ordinary).card,?_⟩
    have hp := P13.hpos (above hn)
    linarith only [margin hn he,h,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),refund_nonneg hn he]
  exact ⟨hs,(Budget64.exact_rows hn _).mp hs⟩

#print axioms total
#print axioms margin
#print axioms pooled

open Nodes78 (indices)

def exposure (N m : ℕ) :=
  ∑ q ∈ sparse N, |slope N q| * Prefix54.err N m q

theorem exposure_le (hn : threshold ≤ N) (he : Even N) (m : ℕ) :
    exposure N m ≤ ∑ q ∈ sqSlice N, Prefix54.err N m q := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Prefix54.err N m)
    (sparse_sub hn) (fun _ _ _ ↦ abs_nonneg _))
  exact sum_le_sum fun q _ ↦ mul_le_of_le_one_left (abs_nonneg _) (bounds hn he q)

theorem prefix_le (N m : ℕ) : prefixCost N m ≤ exposure N m := by
  refine sum_le_sum fun q _ ↦ (le_abs_self _).trans_eq ?_
  rw [piece,abs_mul,Prefix54.err,A78N12.signed]
  split <;> simp

theorem sample_le (N k : ℕ) :
    sample N k ≤ exposure N (node N k) + exposure N (node N (k+1)) := by
  rw [sample,exposure,exposure,← sum_add_distrib]
  refine max_le (sum_nonneg fun _ _ ↦ add_nonneg
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) ?_
  refine sum_le_sum fun q _ ↦ ?_
  generalize node N k = a
  generalize node N (k+1) = b
  rw [← mul_add]
  change edge N a b q ≤ |slope N q| * (|A78N12.signed N a q| + |A78N12.signed N b q|)
  rw [edge]
  split
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_right (abs_nonneg _)
  · refine mul_le_mul (le_abs_self _) ?_ (le_max_left _ _) (abs_nonneg _)
    refine max_le (by positivity) (max_le ?_ ?_)
    · exact (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))

private theorem tiny_scale (hn : threshold ≤ N) : Nodes78.scale N ≤ 0.0000000001 * log N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := log_le_sub_one_of_pos (show 0 < log N / 10^12 by positivity)
  rw [log_div hl.ne' (by norm_num),log_pow] at h
  have hi := log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)
  rw [Nodes78.scale,show (1000000:ℝ) = 10^6 by norm_num,log_mul (by norm_num) hl.ne',log_pow]
  push_cast at h ⊢
  linarith only [hi,h,K15.huge hn]

/-- At the explicit threshold the harmonic part can use a much weaker
tolerance than the terminal progression sum. -/
theorem nodes (hn : threshold ≤ N) (he : Even N)
    (ht : prefixCost N (N-2) ≤ 0.0293061 * N / log N)
    (hi : ∀ k ∈ cells N, sample N k ≤ 0.00000001 * N / Nodes78.scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx := (A77N12.cutoff_lt hn (a:=0.000001) (by norm_num)).le
  have hl' := Article169.A77N12.log_floor hn ((Article169.A78N12.first_grid hn le_rfl).trans hx)
  have ht' : discrepancy N (N-2) ≤ 0.0293061 * N / log N := max_le (by positivity) ht
  have hy : terminal N ≤ 0.029306101 * N / log N ^ 2 := by
    have hv : 0 < log (N-2:ℕ) := by linarith
    unfold terminal
    refine (div_le_div_of_nonneg_right ht' hv.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg N),
      mul_nonneg (Nat.cast_nonneg N) hl.le]
  have hp := Nodes78.scale_pos hn
  have hg : grid N ≤ 0.00000001 * N := by
    have h := mul_le_mul_of_nonneg_left (Nodes78.mass hn)
      (by positivity : 0 ≤ 0.00000001 * N / Nodes78.scale N)
    rw [div_mul_cancel₀ _ hp.ne',mul_sum] at h
    rw [grid_eq hn]
    refine le_trans (sum_le_sum fun m hm ↦ ?_) h
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hi _ (cell_mem hn hm)) (by positivity)
  refine pooled hn he ?_
  unfold residual
  refine (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) hy).trans ?_
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

theorem locate (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.699998 ∨ ∃ k ∈ indices N,
      0.0293061 * N / log N < exposure N (node N k) := by
  by_contra! h
  have ht := h.2 (⌊4096 * log N⌋₊ + 1) (mem_range.mpr (Nat.lt_succ_self _))
  rw [Nodes78.last_node hn] at ht
  apply h.1
  refine (nodes hn he ((prefix_le _ _).trans ht) ?_).1
  intro k hk
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hk' := mem_range.mp hk
  have hx := h.2 k (mem_range.mpr (by omega))
  have hy := h.2 (k+1) (mem_range.mpr (by omega))
  refine ((sample_le N k).trans (add_le_add hx hy)).trans ?_
  rw [← add_div,div_le_div_iff₀ hl (Nodes78.scale_pos hn)]
  linarith only [mul_le_mul_of_nonneg_right (tiny_scale hn) (Nat.cast_nonneg N),
    mul_nonneg (Nat.cast_nonneg N) hl.le]

#print axioms exposure_le
#print axioms nodes
#print axioms locate
end Article169.A80N15.Grid

#print axioms Article169.A80N15.squarefree_split
#print axioms Article169.A80N15.sparse_sub
#print axioms Article169.A80N15.refund_nonneg
#print axioms Article169.A80N15.rate_bounds
#print axioms Article169.A80N15.pooled
#print axioms Article169.A80N15.Grid.bill_eq
