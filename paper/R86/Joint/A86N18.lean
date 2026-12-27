import Close85
import A85N18
import A85N04
import A85N01

/-! A corrected estimate for the rough and boundary rows. The Page
alternative is handled inside the sieve bounds, before counting the rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A86N18
open Finset Real Sift Base59 Anchor57 Charge55
open A81N14 (rough edge residual row)
open A85N18 (live otherSingles outside edgeCost roughCost relief gap rate base)
open R66A11 (cap)
open private Article169.A85N18.locate Article169.A85N18.live_single Article169.A85N18.span
  Article169.A85N18.chord Article169.A85N18.base_pos from A85N18
open private Article169.A85N04.widened from A85N04
open private Article169.A79N03.first Article169.A79N03.pair_loss from A79N03
open private Article169.Next75A17.fee from Next75A17
open private Article169.R66A13.factor from R66A13
variable {N p : ℕ} {T : Finset ℕ}

/-- Counting once on the whole first band lets us use its integrated
multiplier. All unused singles and the double-diagonal credit survive. -/
theorem population (hn : threshold ≤ N) (he : Even N) :
    ((live N).card:ℝ) + (otherSingles N).card + 4 * A78N17.plus00 N +
      0.3638 * (H N / log N) ≤ 2.069751065 * H N := by
  have hs : live N ⊆ V20.survivors N := fun _ hp =>
    (Article169.A85N18.locate (Article169.A85N18.live_single N hp)).1
  have hct : ((live N).card:ℝ) + outside N = J12a.bandCount N 0 := by
    have h : ∑ p ∈ live N, ((start N p).card:ℝ) = (live N).card := by
      calc
        _ = ∑ _p ∈ live N, (1:ℝ) := sum_congr rfl fun p hp => by
          rw [(mem_filter.mp (Article169.A85N18.live_single N hp)).2,Nat.cast_one]
        _ = _ := by simp
    rw [← h,outside,add_comm,sum_sdiff hs,Band55.count_band]
    simp only [start,S14.count,← sum_boole]
    rw [sum_comm]
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have hf (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [hct,A85N18.outside_lower N,Article169.A79N03.first hn he,
    ht,(Next75A17.pure_bounds hn he).2,A78N17.price00 hn he,Article169.A79N03.pair_loss N,
    h1,h2,hf 1,hf 4,hf 16,hf 17,Article169.A85N04.widened N,A85N04.error_budget hn he,
    R71A08.base_tight hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

/-- Upper tests on a prefix of the first band, including the exceptional branch. -/
private theorem prefix_error (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ)
    (hs : S ⊆ J12a.band N 0) :
    (∑ r ∈ S, excess N (BE08.radius N) r) ≤ 0.000186000025 * H N := by
  obtain ⟨acc⟩ := A85N12.exists_account hn he
  let F := fun r : ℕ => ({r} : Finset ℕ)
  let D := fun t : Finset ℕ => BE08.radius N (modulus t)
  have h : (∑ t ∈ S.image F, excess N (BE08.radius N) (modulus t)) ≤
      1.00000000000001 * A85N12.fee acc 1 := by
    refine A85N12.localized acc (s := S.image F) (D := D) hn he (by norm_num [ordinary]) le_rfl
      ?_ ?_ ?_ true
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
      exact ⟨[0],(BL03.singleton_mem hn (by decide : 0 < 16)).mpr (hs hr)⟩
    · intro t ht
      obtain ⟨r,_,rfl⟩ := mem_image.mp ht
      exact card_singleton _
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
      have hr' : r ∈ G19.late N := (mem_filter.mp (hs hr)).1
      simpa only [D,F,modulus,prod_singleton] using BE08.admissible hn r hr'
  have hi : Set.InjOn F ↑S := fun _ _ _ _ e => singleton_injective e
  rw [sum_image hi] at h
  simp only [F,modulus,prod_singleton] at h
  linarith only [h,A85N12.split_fee acc,A85N12.fee_nn acc hn 2,A85N12.fee_nn acc hn 3,
    A85N12.fee_nn acc hn 4,P13.hpos (above hn)]

private lemma tangent {x : ℝ} (hx : 0 < x) :
    log x ≤ x / 1.08 - 1 + 0.07696105 := by
  have h : log 1.08 ≤ 0.07696105 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [sum_range_succ,Nat.factorial]
  have hu := log_le_sub_one_of_pos (by positivity : 0 < x / 1.08)
  rw [log_div hx.ne' (by norm_num)] at hu
  linarith only [hu,h]

/-- An interior tangent for the logarithmic interval length. The slope
uses the first-band sieve; its intercept includes the corrected error. -/
theorem prefix_count (hn : threshold ≤ N) (he : Even N) (ht : T ⊆ single N)
    {a : ℝ} (ha : 0 ≤ a) :
    ((T.filter fun p => gap N p ≤ a).card : ℝ) ≤
      138.094 * H N * a + (0.03766 * H N) := by
  let b := ordinary + a + 1 / 10^16
  let S := (J12a.band N 0).filter fun r => V04.size N r < b
  have hs : S ⊆ G19.late N := fun _ hr => (mem_filter.mp (mem_filter.mp hr).1).1
  have hx : 0 < ordinary := by norm_num [ordinary]
  have hb : ordinary ≤ b := by unfold b; linarith only [ha]
  have hm : (∑ r ∈ S, 1 / ((r:ℝ)-1)) ≤ 10.638889 * a + 0.002886976 := by
    have h := BE08.reciprocal hn hx hb hs (by
      intro r hr
      have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have h0 := zero_lt_one.trans hn'
      have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (hs hr)).1.pos
      obtain ⟨hrb,hu⟩ := mem_filter.mp hr
      rw [Cut.z,Cut.z,Nat.ceil_le,Nat.lt_ceil,
        ← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) hr',
        ← Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos h0 _), Real.log_rpow h0,
        Real.log_rpow h0]
      exact ⟨(le_div_iff₀ (Real.log_pos hn')).mp (BM19.band_size hrb).1,
        (div_lt_iff₀ (Real.log_pos hn')).mp hu⟩)
    have hlog := tangent (div_pos (hx.trans_le hb) hx)
    refine h.trans ?_
    refine (add_le_add_left hlog _).trans ?_
    unfold b ordinary
    rw [show (1.08:ℝ) = 27/25 by norm_num]
    linarith only [ha]
  have hrow : ((T.filter fun p => gap N p ≤ a).card : ℝ) ≤ ∑ r ∈ S, S14.count N r := by
    have eq : (∑ r ∈ S, S14.count N r) =
        ∑ p ∈ V20.survivors N, ((S.filter fun r => r ∣ N-p).card : ℝ) := by
      simp only [S14.count, ← sum_boole]
      rw [sum_comm]
    rw [eq]
    let s := T.filter fun p => gap N p ≤ a
    have hsub : s ⊆ V20.survivors N := fun _ h => (Article169.A85N18.locate (ht (mem_filter.mp h).1)).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      Nat.cast_nonneg (α:=ℝ) (S.filter fun r => r ∣ N-i).card))
    rw [show (s.card:ℝ) = ∑ _p ∈ s, (1:ℝ) by simp]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpt,hpa⟩ := mem_filter.mp hp
    obtain ⟨r,hr,hd,hg⟩ := (Article169.A85N18.locate (ht hpt)).2
    have hrS : r ∈ S := mem_filter.mpr ⟨hr,by unfold b; linarith only [hpa,hg]⟩
    exact_mod_cast (card_pos.mpr ⟨r,mem_filter.mpr ⟨hrS,hd⟩⟩ :
      1 ≤ (S.filter fun r => r ∣ N-p).card)
  refine hrow.trans ((BE08.count_with hn he hs (by norm_num : (0:ℝ) ≤ 1.006022)
    (fun _ hr => Article169.R66A13.factor hn (mem_filter.mp hr).1) hm).trans ?_)
  have hx1 := mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by positivity : 0 ≤ (1.006022:ℝ) * (10.638889*a + 0.002886976))
  have hh := (P13.hpos (above hn)).le
  linarith only [hx1,prefix_error hn he S (filter_subset _ _),hh,mul_nonneg hh ha]

/-- The endpoint concentration estimate forces a quadratic first moment.
Removing one maximal element at a time also handles arbitrary tied exponents. -/
theorem first_moment (hn : threshold ≤ N) (he : Even N) (T : Finset ℕ) (ht : T ⊆ single N) :
    (max 0 ((T.card:ℝ) - (0.03766 * H N)))^2 ≤
      276.188 * H N * ∑ p ∈ T, gap N p := by
  have hh := P13.hpos (above hn)
  have hs : 0 ≤ (0.03766 * H N) := by positivity
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero,max_eq_left (by linarith only [hs] : 0 - (0.03766 * H N) ≤ 0)]
      simp
    obtain ⟨p,hp,hmax⟩ := T.exists_max_image (gap N) h
    have hg := (Article169.A85N18.span (ht hp)).1
    have hx := prefix_count hn he ht hg
    rw [filter_eq_self.mpr hmax] at hx
    have hprev := ih (T.erase p) (erase_ssubset hp) ((erase_subset _ _).trans ht)
    have hcard : (T.card : ℝ) = ((T.erase p).card:ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hp).symm
    have hle : (T.card:ℝ) - (0.03766 * H N) - 1 ≤ max 0 (((T.erase p).card:ℝ) - (0.03766 * H N)) := by
      rw [hcard]
      linarith only [le_max_right 0 (((T.erase p).card:ℝ) - (0.03766 * H N))]
    have hu := le_max_left (0:ℝ) (((T.erase p).card:ℝ) - (0.03766 * H N))
    have hw : max 0 ((T.card:ℝ) - (0.03766 * H N)) ≤ 138.094 * H N * gap N p :=
      max_le (by positivity) (by linarith only [hx])
    have hd : max 0 ((T.card:ℝ) - (0.03766 * H N)) - max 0 (((T.erase p).card:ℝ) - (0.03766 * H N)) ≤ 1 := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith only [hu]) (by linarith only [hle])
    have hmono : max 0 (((T.erase p).card:ℝ) - (0.03766 * H N)) ≤ max 0 ((T.card:ℝ) - (0.03766 * H N)) :=
      max_le_max le_rfl (by linarith only [hcard])
    rw [← add_sum_erase T (gap N) hp]
    linarith only [hprev,hw,hmono,mul_le_mul_of_nonneg_right hd
      (add_nonneg (le_max_left (0:ℝ) ((T.card:ℝ)-(0.03766 * H N))) hu)]

/-- Tangent form, priced using only the singleton error. -/
theorem linear_moment (hn : threshold ≤ N) (he : Even N) (ht : T ⊆ single N)
    {a : ℝ} (ha : 0 ≤ a) :
    a * T.card ≤ (∑ p ∈ T, gap N p) + 69.047 * a^2 * H N + a * (0.03766 * H N) := by
  have hh := P13.hpos (above hn)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 276.188 * H N)
  have h := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) ((T.card:ℝ) - (0.03766 * H N)))
    (by positivity : 0 ≤ 276.188 * H N * a)
  linarith only [h,first_moment hn he T ht,
    sq_nonneg (max 0 ((T.card:ℝ)-(0.03766 * H N)) - 138.094 * H N * a)]

theorem stop_loss (hn : threshold ≤ N) (he : Even N) (ht : T ⊆ single N)
    {a : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ T, max 0 (a - gap N p) ≤ 69.047 * a^2 * H N + a * (0.03766 * H N) := by
  let S := T.filter fun p => gap N p < a
  have h : (∑ p ∈ T, max 0 (a - gap N p)) = ∑ p ∈ S, (a - gap N p) := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · rename_i h
      exact max_eq_right (sub_nonneg.mpr h.le)
    rename_i h
    exact max_eq_left (sub_nonpos.mpr (le_of_not_gt h))
  rw [h,sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [linear_moment hn he ((filter_subset _ _).trans ht :
    S ⊆ single N) ha]

/-- The extra endpoint weight of every unused single is returned.
The earlier envelope charged only the live population. -/
def unused (N : ℕ) (a : ℝ) : ℝ := ∑ p ∈ otherSingles N, max 0 (a - gap N p)

theorem unused_nn (N : ℕ) (a : ℝ) : 0 ≤ unused N a :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem envelope (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : 0 ≤ a) :
    edgeCost N + relief N + rate a / base * unused N a ≤ rate a * (live N).card +
      (rate a / base) * ((69.047 * a^2 + 0.03766 * a) * H N) := by
  have hb := Article169.A85N18.base_pos
  have hr : 0 ≤ rate a / base := by unfold rate; positivity
  have hv := stop_loss hn he (Subset.refl (single N)) ha
  rw [← sum_sdiff (Article169.A85N18.live_single N)] at hv
  have hu : unused N a + (∑ p ∈ live N, max 0 (a-gap N p)) ≤
      (69.047 * a^2 + 0.03766 * a) * H N := by
    unfold unused otherSingles
    linarith only [hv]
  rw [A85N18.edge_identity]
  have hrow : (∑ p ∈ live N, (589/6000) / cap N p) ≤
      ∑ p ∈ live N, (rate a + rate a / base * max 0 (a - gap N p)) := by
    refine sum_le_sum fun p hp => ?_
    have heq : (589/6000) / cap N p = rate (gap N p) := by
      rw [rate,base,gap,add_sub_cancel]
    rw [heq]
    exact Article169.A85N18.chord ha
      (Article169.A85N18.span (Article169.A85N18.live_single N hp)).1
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hrow
  linarith only [hrow,mul_le_mul_of_nonneg_left hu hr]

def retained (N : ℕ) := relief N + 1.3279 * unused N 0.013895 +
  0.351943682 * (((otherSingles N).card:ℝ) - roughCost N)

theorem retained_ge (N : ℕ) : relief N ≤ retained N := by
  unfold retained
  linarith only [unused_nn N 0.013895,A85N18.rough_other N]

theorem edge_corrected (hn : threshold ≤ N) (he : Even N) :
    edgeCost N + relief N + 1.3279 * unused N 0.013895 +
      0.351943682 * (otherSingles N).card + 1.407774728 * A78N17.plus00 N +
      0.128 * (H N / log N) ≤ 0.746833274 * H N := by
  have h := envelope hn he (by norm_num : (0:ℝ) ≤ 0.013895)
  unfold rate base ordinary at h
  have hh := P13.hpos (above hn)
  linarith only [h,population hn he,hh,div_nonneg hh.le (log_natCast_nonneg N),
    A78N17.plus_nonneg N,unused_nn N 0.013895,Nat.cast_nonneg (α:=ℝ) (otherSingles N).card]

/-- The original rough coefficient, now with no totalErr term in either
Page branch and with the unused-single credit retained. -/
theorem residual_corrected (hn : threshold ≤ N) (he : Even N) :
    residual N + retained N + 1.407774728 * A78N17.plus00 N + 0.128 * (H N / log N) ≤
      0.648056318 * roughCost N + 0.746833274 * H N := by
  change roughCost N + edgeCost N + _ + _ + _ ≤ _
  unfold retained
  linarith only [edge_corrected hn he]

/-! Secants of the exact reciprocal price on eight equal intervals. -/
private lemma curve {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.105 - ordinary) :
    rate x + 1.23 * max 0 (x - 0.013895) ≤
    0.351943683 + 0.0179628216 * max 0 (0.001736875 - x) +
    0.0176164756 * max 0 (0.00347375 - x) +
    0.0172789767 * max 0 (0.005210625 - x) +
    0.0169500443 * max 0 (0.0069475 - x) +
    0.0166294082 * max 0 (0.008684375 - x) +
    0.0163168085 * max 0 (0.01042125 - x) +
    0.0160119950 * max 0 (0.012158125 - x) +
    1.2696824117 * max 0 (0.013895 - x) := by
  have hb := Article169.A85N18.base_pos
  have hp : 0 < base + x := by positivity
  rw [rate,← le_sub_iff_add_le,div_le_iff₀ hp]
  rcases le_total x 0.001736875 with hu0|hl0
  · rw [max_eq_left (by linarith only [hu0] : x - 0.013895 ≤ 0),
      max_eq_right (by linarith only [hu0] : 0 ≤ 0.001736875 - x),
      max_eq_right (by linarith only [hu0] : 0 ≤ 0.00347375 - x),
      max_eq_right (by linarith only [hu0] : 0 ≤ 0.005210625 - x),
      max_eq_right (by linarith only [hu0] : 0 ≤ 0.0069475 - x),
      max_eq_right (by linarith only [hu0] : 0 ≤ 0.008684375 - x),
      max_eq_right (by linarith only [hu0] : 0 ≤ 0.01042125 - x),
      max_eq_right (by linarith only [hu0] : 0 ≤ 0.012158125 - x),
      max_eq_right (by linarith only [hu0] : 0 ≤ 0.013895 - x)]
    unfold base ordinary
    linarith only [hx,hu0,mul_nonneg hx (sub_nonneg.mpr hu0)]
  rw [max_eq_left (sub_nonpos.mpr hl0)]
  rcases le_total x 0.00347375 with hu1|hl1
  · rw [max_eq_left (by linarith only [hu1] : x - 0.013895 ≤ 0),
      max_eq_right (by linarith only [hu1] : 0 ≤ 0.00347375 - x),
      max_eq_right (by linarith only [hu1] : 0 ≤ 0.005210625 - x),
      max_eq_right (by linarith only [hu1] : 0 ≤ 0.0069475 - x),
      max_eq_right (by linarith only [hu1] : 0 ≤ 0.008684375 - x),
      max_eq_right (by linarith only [hu1] : 0 ≤ 0.01042125 - x),
      max_eq_right (by linarith only [hu1] : 0 ≤ 0.012158125 - x),
      max_eq_right (by linarith only [hu1] : 0 ≤ 0.013895 - x)]
    unfold base ordinary
    linarith only [hl0,hu1,mul_nonneg (sub_nonneg.mpr hl0) (sub_nonneg.mpr hu1)]
  rw [max_eq_left (sub_nonpos.mpr hl1)]
  rcases le_total x 0.005210625 with hu2|hl2
  · rw [max_eq_left (by linarith only [hu2] : x - 0.013895 ≤ 0),
      max_eq_right (by linarith only [hu2] : 0 ≤ 0.005210625 - x),
      max_eq_right (by linarith only [hu2] : 0 ≤ 0.0069475 - x),
      max_eq_right (by linarith only [hu2] : 0 ≤ 0.008684375 - x),
      max_eq_right (by linarith only [hu2] : 0 ≤ 0.01042125 - x),
      max_eq_right (by linarith only [hu2] : 0 ≤ 0.012158125 - x),
      max_eq_right (by linarith only [hu2] : 0 ≤ 0.013895 - x)]
    unfold base ordinary
    linarith only [hl1,hu2,mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hu2)]
  rw [max_eq_left (sub_nonpos.mpr hl2)]
  rcases le_total x 0.0069475 with hu3|hl3
  · rw [max_eq_left (by linarith only [hu3] : x - 0.013895 ≤ 0),
      max_eq_right (by linarith only [hu3] : 0 ≤ 0.0069475 - x),
      max_eq_right (by linarith only [hu3] : 0 ≤ 0.008684375 - x),
      max_eq_right (by linarith only [hu3] : 0 ≤ 0.01042125 - x),
      max_eq_right (by linarith only [hu3] : 0 ≤ 0.012158125 - x),
      max_eq_right (by linarith only [hu3] : 0 ≤ 0.013895 - x)]
    unfold base ordinary
    linarith only [hl2,hu3,mul_nonneg (sub_nonneg.mpr hl2) (sub_nonneg.mpr hu3)]
  rw [max_eq_left (sub_nonpos.mpr hl3)]
  rcases le_total x 0.008684375 with hu4|hl4
  · rw [max_eq_left (by linarith only [hu4] : x - 0.013895 ≤ 0),
      max_eq_right (by linarith only [hu4] : 0 ≤ 0.008684375 - x),
      max_eq_right (by linarith only [hu4] : 0 ≤ 0.01042125 - x),
      max_eq_right (by linarith only [hu4] : 0 ≤ 0.012158125 - x),
      max_eq_right (by linarith only [hu4] : 0 ≤ 0.013895 - x)]
    unfold base ordinary
    linarith only [hl3,hu4,mul_nonneg (sub_nonneg.mpr hl3) (sub_nonneg.mpr hu4)]
  rw [max_eq_left (sub_nonpos.mpr hl4)]
  rcases le_total x 0.01042125 with hu5|hl5
  · rw [max_eq_left (by linarith only [hu5] : x - 0.013895 ≤ 0),
      max_eq_right (by linarith only [hu5] : 0 ≤ 0.01042125 - x),
      max_eq_right (by linarith only [hu5] : 0 ≤ 0.012158125 - x),
      max_eq_right (by linarith only [hu5] : 0 ≤ 0.013895 - x)]
    unfold base ordinary
    linarith only [hl4,hu5,mul_nonneg (sub_nonneg.mpr hl4) (sub_nonneg.mpr hu5)]
  rw [max_eq_left (sub_nonpos.mpr hl5)]
  rcases le_total x 0.012158125 with hu6|hl6
  · rw [max_eq_left (by linarith only [hu6] : x - 0.013895 ≤ 0),
      max_eq_right (by linarith only [hu6] : 0 ≤ 0.012158125 - x),
      max_eq_right (by linarith only [hu6] : 0 ≤ 0.013895 - x)]
    unfold base ordinary
    linarith only [hl5,hu6,mul_nonneg (sub_nonneg.mpr hl5) (sub_nonneg.mpr hu6)]
  rw [max_eq_left (sub_nonpos.mpr hl6)]
  rcases le_total x 0.013895 with hu7|hl7
  · rw [max_eq_left (by linarith only [hu7] : x - 0.013895 ≤ 0),
      max_eq_right (by linarith only [hu7] : 0 ≤ 0.013895 - x)]
    unfold base ordinary
    linarith only [hl6,hu7,mul_nonneg (sub_nonneg.mpr hl6) (sub_nonneg.mpr hu7)]
  rw [max_eq_left (sub_nonpos.mpr hl7)]
  rw [max_eq_right (sub_nonneg.mpr hl7)]
  have hsq := mul_nonneg (sub_nonneg.mpr hl7) (sub_nonneg.mpr hu)
  unfold base ordinary
  unfold ordinary at hu hsq
  linarith only [hl7,hu,hsq]

def lateCredit (N : ℕ) : ℝ := ∑ p ∈ live N, max 0 (gap N p - 0.013895)
def cutCredit (N : ℕ) : ℝ := relief N + 1.23 * lateCredit N +
    0.0179628216 * unused N 0.001736875 +
    0.0176164756 * unused N 0.00347375 +
    0.0172789767 * unused N 0.005210625 +
    0.0169500443 * unused N 0.0069475 +
    0.0166294082 * unused N 0.008684375 +
    0.0163168085 * unused N 0.01042125 +
    0.0160119950 * unused N 0.012158125 +
    1.2696824117 * unused N 0.013895

theorem cutCredit_ge (N : ℕ) : relief N ≤ cutCredit N := by
  have h : 0 ≤ lateCredit N := sum_nonneg fun _ _ => le_max_left _ _
  unfold cutCredit
  linarith only [h,unused_nn N 0.001736875,
    unused_nn N 0.00347375,
    unused_nn N 0.005210625,
    unused_nn N 0.0069475,
    unused_nn N 0.008684375,
    unused_nn N 0.01042125,
    unused_nn N 0.012158125,
    unused_nn N 0.013895]

private lemma stop_all (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : 0 ≤ a) :
    unused N a + (∑ p ∈ live N, max 0 (a-gap N p)) ≤
      (69.047 * a^2 + 0.03766 * a) * H N := by
  have hv := stop_loss hn he (Subset.refl (single N)) ha
  rw [← sum_sdiff (Article169.A85N18.live_single N)] at hv
  unfold unused otherSingles
  linarith only [hv]

theorem cut_price (hn : threshold ≤ N) (he : Even N) :
    edgeCost N + cutCredit N ≤ 0.351943683 * (live N).card + 0.018100670 * H N := by
  have h := sum_le_sum (s := live N) fun p hp =>
    let b := Article169.A85N18.span (Article169.A85N18.live_single N hp)
    curve b.1 b.2
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  have heq : edgeCost N + relief N = ∑ p ∈ live N, rate (gap N p) := by
    rw [A85N18.edge_identity]
    exact sum_congr rfl fun p _ => by rw [rate,base,gap,add_sub_cancel]
  unfold cutCredit lateCredit
  linarith only [heq,h,P13.hpos (above hn),
    stop_all hn he (by norm_num : (0:ℝ) ≤ 0.001736875),
    stop_all hn he (by norm_num : (0:ℝ) ≤ 0.00347375),
    stop_all hn he (by norm_num : (0:ℝ) ≤ 0.005210625),
    stop_all hn he (by norm_num : (0:ℝ) ≤ 0.0069475),
    stop_all hn he (by norm_num : (0:ℝ) ≤ 0.008684375),
    stop_all hn he (by norm_num : (0:ℝ) ≤ 0.01042125),
    stop_all hn he (by norm_num : (0:ℝ) ≤ 0.012158125),
    stop_all hn he (by norm_num : (0:ℝ) ≤ 0.013895)]

def credit (N : ℕ) := cutCredit N + 0.351943682 * (((otherSingles N).card:ℝ) - roughCost N)

theorem credit_ge (N : ℕ) : relief N ≤ credit N := by
  unfold credit
  linarith only [A85N18.rough_other N,cutCredit_ge N]

theorem residual_cut (hn : threshold ≤ N) (he : Even N) :
    residual N + credit N + 1.407774728 * A78N17.plus00 N + 0.128 * (H N / log N) ≤
      0.648056318 * roughCost N + 0.746536483 * H N := by
  have hh := P13.hpos (above hn)
  change roughCost N + edgeCost N + _ + _ + _ ≤ _
  unfold credit
  linarith only [cut_price hn he,population hn he,hh,div_nonneg hh.le (log_natCast_nonneg N),
    A78N17.plus_nonneg N,Nat.cast_nonneg (α:=ℝ) (otherSingles N).card]

/-! The independent moment estimate from the two lowest side labels,
with the entire pair/triple error now charged to the corrected bound. -/
open private Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.A79N03.mixed_upper Article169.A79N03.triple_loss from A79N03
open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.R70A16.loss from R70A16

theorem budget (hn : threshold ≤ N) (he : Even N) :
    A85N01.budget N + A85N01.recovery N +
      3 * (A80N17.wideErr N - Next75A17.pairErr N) +
      0.629604757 * BQ14.correction N + 4 * A78N17.plus00 N +
      0.542650818185425 * (H N / Real.log N) ≤ 1.890980913494033 * H N := by
  have h := A85N01.moments hn
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  unfold A85N01.recovery
  linarith only [h,Article169.Next75A17.base_id N,
    Article169.A79N03.first hn he,hp,A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,
    Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    A85N04.error_budget hn he,R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

/-! Optimize the side-label moment together with the anchor location.
In particular the price at multiplicity one is now the price at the
interior cut, rather than the extremal price at the left endpoint. -/
open private Article169.A85N01.small_card Article169.A85N01.rough_le
  Article169.A85N01.cp_nn from A85N01

def tariff (b : ℕ) : ℝ := 1 + 0.298007390 * (b.choose 2 : ℝ) - 0.631340723 * b

theorem tariff_nn (b : ℕ) : 0 ≤ tariff b := by
  by_cases h : b < 4
  · interval_cases b <;> norm_num [tariff,Nat.choose]
  have hb : (4:ℝ) ≤ b := by exact_mod_cast (le_of_not_gt h)
  rw [tariff,Nat.cast_choose_two]
  nlinarith only [hb,sq_nonneg ((b:ℝ) - 4)]

def pool (N : ℕ) : ℝ := ∑ p ∈ single N, tariff (Base60.b N p)
def spare (N : ℕ) : ℝ :=
  (∑ p ∈ single N \ A85N01.support N, tariff (Base60.b N p)) +
    (∑ p ∈ A85N01.positiveRough N, A85N01.coPay N p) +
    0.631340723 * (A85N01.late N).card

theorem spare_nn (N : ℕ) : 0 ≤ spare N :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => tariff_nn _)
    (sum_nonneg fun _ _ => Article169.A85N01.cp_nn _ _)) (by positivity)

theorem cost_split (N : ℕ) :
    roughCost N + 0.368659277 * (live N).card + spare N ≤ pool N := by
  have eq : live N = A85N01.live N := by
    ext p
    constructor
    · intro hp
      have he := (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨he,(A85N18.live_iff he).mp hp⟩
    · intro hp
      exact (A85N18.live_iff (mem_filter.mp hp).1).mpr (mem_filter.mp hp).2
  have hd : Disjoint (A85N01.positiveRough N) (A85N01.live N) := by
    refine disjoint_left.mpr fun p hp hq => Nat.zero_ne_one ?_
    exact (mem_filter.mp (mem_filter.mp hp).1).2.symm.trans
      (mem_filter.mp (mem_filter.mp hq).1).2.1
  have hs : A85N01.support N ⊆ single N := by
    intro p hp
    rcases mem_union.mp hp with h|h <;>
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have pos : roughCost N = ∑ p ∈ A85N01.positiveRough N, row N p := by
    rw [roughCost,A85N01.positiveRough,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact max_eq_right (by assumption : 0 < row N p).le
    exact max_eq_left (le_of_not_gt (by assumption))
  have hr := sum_le_sum (s := A85N01.positiveRough N) fun p hp =>
    show row N p + A85N01.coPay N p ≤ tariff (Base60.b N p) from by
      obtain ⟨hc,h0⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hb := Article169.A85N01.small_card hc
      have hx : Base60.b N p = 0 := by omega
      simpa only [hx,A85N01.weight,ite_true,tariff,Nat.choose,Nat.cast_zero,mul_zero,
        add_zero,sub_zero] using Article169.A85N01.rough_le hp
  have hl := sum_le_sum (s := A85N01.live N) fun p hp =>
    show 0.368659277 + (if Base60.b N p = 0 then (0.631340723:ℝ) else 0) ≤
        tariff (Base60.b N p) from by
      obtain ⟨hc,h1,_⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hb := Article169.A85N01.small_card hc
      rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 by omega) with h|h <;>
        norm_num [tariff,h,Nat.choose]
  rw [sum_add_distrib] at hr
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hl
  rw [pos,eq,spare,sum_sdiff_eq_sub hs,pool,A85N01.support,sum_union hd,A85N01.late]
  linarith only [hr,hl]

theorem pool_moments (hn : threshold ≤ N) :
    pool N + 2 * BQ16.diag N 0 + 0.631340723 * (Base60.mixed N + BQ14.correction N) ≤
      J12a.bandCount N 0 + 3 * Base58.triples N +
      1.262681446 * Base60.missed N + 0.298007390 * BQ14.sideTriples N +
      14 * (H N / 10^150) := by
  have hs : (∑ p ∈ single N, ((Base60.b N p).choose 2:ℝ)) ≤ BQ14.sideTriples N := by
    have sub : single N ⊆ V20.survivors N :=
      fun p hp => (mem_inter.mp (mem_filter.mp hp).1).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity)
    exact sum_le_sum fun p hp => by rw [Base60.a,(mem_filter.mp hp).2,Nat.cast_one,one_mul]
  have hh := BQ14.corrected hn
  unfold Base60.hitsOne at hh
  rw [show BQ16.diag N 0 = (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) by rfl]
  unfold pool tariff
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,← mul_sum]
  linarith only [hs,hh,Window59.isolate hn,P13.hpos (above hn)]

def refund (N : ℕ) := 2 * B76N17.singleErr N + Next75A17.pairErr N +
    3 * (A80N17.wideErr N - Next75A17.pairErr N) +
    0.631340723 * BQ14.correction N + 4 * A78N17.plus00 N +
    0.5428 * (H N / log N)

theorem pool_price (hn : threshold ≤ N) (he : Even N) :
    pool N + refund N ≤ 1.890616321 * H N := by
  have h := pool_moments hn
  rw [BQ16.mixed_eq] at h
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have hf (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  have hl (f : ℕ → Prop) [DecidablePred f] : 0 ≤ Article169.R70A16.loss N f :=
    sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl
  unfold refund
  linarith only [h,Article169.Next75A17.base_id N,
    Article169.A79N03.first hn he,hp,A78N17.price00 hn he,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,
    Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    hf 1,hf 4,hf 16,hf 17,hl (fun k => 8 ≤ k ∧ k ≤ 9),hl (fun k => 4 ≤ k ∧ k ≤ 6),
    A85N04.error_budget hn he,R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    Article169.Side75A17.side_explicit_local hn he,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem residual_absolute (hn : threshold ≤ N) (he : Even N) :
    residual N + relief N + 1.39099 * unused N 0.001248 + spare N + refund N ≤
      1.890831287 * H N := by
  have h := envelope hn he (by norm_num : (0:ℝ) ≤ 0.001248)
  unfold rate base ordinary at h
  change roughCost N + edgeCost N + _ + _ + _ + _ ≤ _
  linarith only [h,cost_split N,pool_price hn he,P13.hpos (above hn),
    unused_nn N 0.001248,Nat.cast_nonneg (α:=ℝ) (live N).card]

#print axioms residual_cut
#print axioms residual_absolute
end Article169.A86N18
