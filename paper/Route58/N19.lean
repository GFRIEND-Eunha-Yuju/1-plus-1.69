import Route58.Base58
import Route57.M16

/-! The gain from a logarithmic anchor is charged only up to the new
positive weight. The rest survives in the difference of the two totals. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
open scoped Classical
namespace Article169.BN19
open Finset Anchor57 Base57 Base58 BM19
variable {N p q r : ℕ}

private theorem below (hp : p ∈ V20.survivors N) : p < N := by
  have h := (mem_filter.mp hp).2.1
  omega

theorem approx (hn : threshold ≤ N) : Anchor57.survivors N ⊆ Base58.hot N := by
  intro p hp
  obtain ⟨r,hr,_⟩ := BM18.exists_good hp
  obtain ⟨hc,hw⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hc,hw.trans
    (weight_lt_boosted (Disjoint57.properties hn hp).2.1 ⟨r,hr⟩)⟩

/-- The lower bound on the number of anchors excludes the empty selection. -/
theorem hot_iff : p ∈ hot N ↔ p ∈ clean N ∧ 1 ≤ (start N p).card ∧
    (start N p).card ≤ 2 ∧ cost N p < 0.4725 := by
  rw [hot,mem_filter]
  constructor
  · rintro ⟨hc,hb⟩
    have hp := below (mem_inter.mp hc).1
    have h : (start N p).card ≠ 0 := by
      intro he
      simp [boosted,he] at hb
    exact ⟨hc,by omega,le_of_not_gt (fun he => hb.not_ge (boosted_negative hp he).le),
      sub_pos.mp (pos_of_mul_pos_right hb (Nat.cast_nonneg _))⟩
  · rintro ⟨hc,h,_,hb⟩
    exact ⟨hc,mul_pos (Nat.cast_pos.mpr h) (sub_pos.mpr hb)⟩

theorem removed_eq (hn : threshold ≤ N) :
    removed N = (Angle.live N).filter fun p => 0 < boosted N p := by
  ext p
  simp only [removed,hot,mem_filter]
  constructor
  · rintro ⟨⟨hc,hb⟩,hr⟩
    obtain ⟨hv,he⟩ := mem_inter.mp hc
    refine ⟨mem_filter.mpr ⟨he,(mem_filter.mp hv).2,?_⟩,hb⟩
    rintro (hm | ⟨a,b,ha,hb',_,heq⟩)
    · rw [Nat.primeFactorsList_prime hm] at hr
      simp at hr
    · rw [heq,(Nat.perm_primeFactorsList_mul ha.ne_zero hb'.ne_zero).length_eq,
        Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb'] at hr
      simp at hr
  · rintro ⟨hl,hb⟩
    exact ⟨⟨BM16.live_clean hl,hb⟩,(Pricing.live_rank hn hl).1⟩

theorem removed_rank (hp : p ∈ removed N) :
    (N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4 := by
  obtain ⟨hh,hr⟩ := mem_filter.mp hp
  obtain ⟨hc,_,_,hb⟩ := hot_iff.mp hh
  have hlt := below (mem_inter.mp hc).1
  have hm := (mem_filter.mp (mem_inter.mp hc).1).2.1
  have hpr := (mem_filter.mp (mem_filter.mp (mem_inter.mp hc).1).1).1
  have hs : V04.size N (N-p) < 1 := by
    rw [V04.size,div_lt_one (Real.log_pos (by exact_mod_cast hm.trans_le (Nat.sub_le N p)))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hm)
      (by exact_mod_cast Nat.sub_lt (by omega : 0 < N) (mem_filter.mp hpr).2.pos)
  by_contra! h
  have ha : (5:ℝ) ≤ (N-p).primeFactorsList.length := by
    exact_mod_cast (show 5 ≤ (N-p).primeFactorsList.length by omega)
  have he := BG19.cost_rank hc
  unfold y at he
  linarith only [he,hs,ha,hb]

/-- The full boosted total uses the original ordered pair payments. -/
theorem bonus_eq (hn : threshold ≤ N) :
    bonus N = (∑ r ∈ J12a.band N 0, (0.178 + V04.size N r) * S14.count N r) -
      ∑ i ∈ range 16, paid N i := by
  rw [bonus,boosted_mass,BM01.mass hn,Band55.count_band,mul_sum,
    sub_add_eq_add_sub,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  ring

def gain (N p : ℕ) := ∑ r ∈ start N p, (V04.size N r - 0.087)

/-- Compare the original charges on exactly the support of the new bill. -/
theorem charge_eq (hn : threshold ≤ N) :
    charge N 3 + charge N 4 = ∑ p ∈ removed N, max (weight N p) 0 := by
  rw [BM16.charge_eq hn,removed_eq hn]
  symm
  refine sum_filter_of_ne fun p hp h => ?_
  have hw : 0 < weight N p := lt_of_not_ge fun he => h (max_eq_right he)
  exact (mem_filter.mp (approx hn (mem_filter.mpr ⟨BM16.live_clean hp,hw⟩))).2

private theorem removed_surv (N : ℕ) : removed N ⊆ V20.survivors N :=
  fun _ hp => (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

/-- On each removed prime the increment is the smaller of the total gain
and the new weight. This also covers previously nonpositive weights. -/
theorem increment (hp : p ∈ removed N) :
    boosted N p = max (weight N p) 0 + min (gain N p) (boosted N p) := by
  have h : boosted N p = weight N p + gain N p := boosted_gain (below (removed_surv N hp))
  rw [max_def,min_def]
  split_ifs <;> linarith

theorem bill_eq (hn : threshold ≤ N) :
    bill N = charge N 3 + charge N 4 +
      ∑ p ∈ removed N, min (gain N p) (boosted N p) := by
  rw [bill,charge_eq hn,← sum_add_distrib]
  exact sum_congr rfl fun _ hp => increment hp

/-- The retained gain includes the exact shortfall on newly positive primes. -/
theorem net_eq (hn : threshold ≤ N) :
    bonus N - bill N = mass N - (charge N 3 + charge N 4) +
      (∑ p ∈ V20.survivors N \ removed N, gain N p) +
      ∑ p ∈ removed N, max (-weight N p) 0 := by
  have hb : bonus N = mass N + ∑ p ∈ V20.survivors N, gain N p := by
    rw [bonus,mass,← sum_add_distrib]
    exact sum_congr rfl fun _ hp => boosted_gain (below hp)
  have hc : bill N + (∑ p ∈ removed N, max (-weight N p) 0) =
      charge N 3 + charge N 4 + ∑ p ∈ removed N, gain N p := by
    rw [bill,charge_eq hn,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have h : boosted N p = weight N p + gain N p := boosted_gain (below (removed_surv N hp))
    rw [max_def,max_def]
    split_ifs <;> linarith
  rw [hb,sum_sdiff_eq_sub (removed_surv N)]
  linarith only [hc]

theorem net_lower (hn : threshold ≤ N) :
    mass N - (charge N 3 + charge N 4) + (100/1149 - 0.087) *
      (∑ p ∈ V20.survivors N \ removed N, ((start N p).card:ℝ)) ≤ bonus N - bill N := by
  rw [net_eq hn,mul_sum]
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _))
  apply add_le_add_right
  refine sum_le_sum fun p _ => ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const,gain]
  gcongr with r hr
  exact (start_size hr).1

/-- Sum of the normalized logarithms of the actual anchor primes. -/
def anchorSum (N p : ℕ) := ∑ r ∈ start N p, V04.size N r

theorem two_bounds (hk : (start N p).card = 2) :
    0.174 < anchorSum N p ∧ anchorSum N p < 0.210 := by
  have hl : (∑ _r ∈ start N p, Sift.ordinary) ≤ anchorSum N p :=
    sum_le_sum fun _ hr => (start_size hr).1
  have hu : anchorSum N p < ∑ _r ∈ start N p, (0.105:ℝ) :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun _ hr => (start_size hr).2
  rw [sum_const,nsmul_eq_mul,hk] at hl hu
  norm_num [Sift.ordinary] at hl hu
  constructor <;> linarith only [hl,hu]

/-- The two anchors share the debit on the remaining factors. This equality
does not assume that either the original or the new weight is positive. -/
theorem two_price (hp : p ∈ clean N) (hk : (start N p).card = 2) :
    weight N p = anchorSum N p - 0.059 - 2 * BM18.debit N p ∧
    boosted N p = 2 * (anchorSum N p - 0.1165 - BM18.debit N p) ∧
    gain N p = anchorSum N p - 0.174 := by
  have hlt := below (mem_inter.mp hp).1
  have hs : (∑ r ∈ start N p, pay N r) = 0.589 - anchorSum N p := by
    rw [sum_congr rfl (fun _ hr => start_pay hr),sum_sub_distrib,sum_const,nsmul_eq_mul,hk]
    unfold anchorSum
    norm_num
  have hd : BM18.debit N p = cost N p - (0.589 - anchorSum N p) := by
    rw [BM18.debit,BM18.rest,sum_sdiff_eq_sub (start_subset hlt),hs]
    rfl
  rw [weight_eq hlt,boosted,hs,hd,gain,sum_sub_distrib,sum_const,nsmul_eq_mul,hk]
  unfold anchorSum
  push_cast
  constructor
  · ring
  constructor <;> ring

/-- Exact additional bill at a two-anchor point, including new entrants. -/
theorem two_increment (hp : p ∈ removed N) (hk : (start N p).card = 2) :
    boosted N p - max (weight N p) 0 =
      min (anchorSum N p - 0.174) (2 * (anchorSum N p - 0.1165 - BM18.debit N p)) := by
  obtain ⟨_,hb,hg⟩ := two_price (hot_iff.mp (mem_filter.mp hp).1).1 hk
  rw [sub_eq_iff_eq_add',← hg,← hb]
  exact increment hp

private theorem rest_sizes (hp : p ∈ clean N) :
    (BM18.rest N p).card = (N-p).primeFactorsList.length - (start N p).card ∧
      (∑ q ∈ BM18.rest N p, V04.size N q) = V04.size N (N-p) - anchorSum N p := by
  have hs := start_subset (below (mem_inter.mp hp).1)
  obtain ⟨hc,he⟩ := BG19.clean_sizes hp
  rw [BM18.rest,card_sdiff_of_subset hs,hc,sum_sdiff_eq_sub hs,he]
  exact ⟨rfl,rfl⟩

/-- With two anchors a positive outside debit comes from a unique third
small prime. The fourth prime has logarithmic size greater than 0.4954. -/
theorem paid_rest (hn : threshold ≤ N) (hp : p ∈ removed N)
    (hk : (start N p).card = 2) (hd : 0 < BM18.debit N p) :
    (N-p).primeFactorsList.length = 4 ∧
    ∃ q s : ℕ, q ≠ s ∧ BM18.rest N p = {q,s} ∧ V04.size N q < 0.2945 ∧
      0.4954 < V04.size N s ∧ BM18.debit N p = 0.2945 - V04.size N q := by
  have hc := (hot_iff.mp (mem_filter.mp hp).1).1
  obtain ⟨hl,hs⟩ := rest_sizes hc
  have hz := (two_bounds hk).2
  have hlarge := Disjoint57.large hn hc
  obtain ⟨a,ha,hu⟩ : ∃ a ∈ BM18.rest N p, 0 < pay N a := by
    by_contra! h
    exact hd.not_ge (sum_nonpos h)
  have hq : V04.size N a < 0.2945 := by
    by_contra! h
    exact hu.not_ge (max_le le_rfl (sub_nonpos.mpr h))
  have hr : (N-p).primeFactorsList.length = 4 := by
    rcases removed_rank hp with h | h
    · have he : {a} = BM18.rest N p :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by rw [card_singleton]; omega)
      rw [← he,sum_singleton] at hs
      linarith only [hs,hq,hz,hlarge]
    exact h
  have he : ((BM18.rest N p).erase a).card = 1 := by rw [card_erase_of_mem ha]; omega
  obtain ⟨b,hb⟩ := card_eq_one.mp he
  have hne : a ≠ b := by
    have h : b ∈ (BM18.rest N p).erase a := by rw [hb]; simp
    exact (mem_erase.mp h).1.symm
  have hab : BM18.rest N p = {a,b} := by rw [← hb,insert_erase ha]
  rw [hab,sum_pair hne] at hs
  have ht : 0.4954 < V04.size N b := by linarith only [hs,hq,hz,hlarge]
  refine ⟨hr,a,b,hne,hab,hq,ht,?_⟩
  rw [BM18.debit,hab,sum_pair hne,pay,pay,y,max_eq_right (sub_nonneg.mpr hq.le),
    max_eq_left (by linarith only [ht] : 0.2945 - V04.size N b ≤ 0),add_zero]

/-- Every two-anchor point of rank three already paid the original charge.
Its entire logarithmic gain returns to the bill. -/
theorem two_three (hn : threshold ≤ N) (hp : p ∈ removed N)
    (hk : (start N p).card = 2) (hr : (N-p).primeFactorsList.length = 3) :
    p ∈ bad N 3 ∧ weight N p = anchorSum N p - 0.059 ∧
      boosted N p = 2 * (anchorSum N p - 0.1165) := by
  have hc := (hot_iff.mp (mem_filter.mp hp).1).1
  have hd : BM18.debit N p = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (sum_nonneg fun _ _ => le_max_left _ _)
    have := (paid_rest hn hp hk h).1
    omega
  obtain ⟨hw,hb,_⟩ := two_price hc hk
  rw [hd,mul_zero,sub_zero] at hw
  rw [hd,sub_zero] at hb
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hw,(two_bounds hk).1]⟩,hr⟩,hw,hb⟩

/-- A newly billed two-anchor point is confined to a narrow interval
for the third prime and has a fourth prime above the 0.5709 edge. -/
theorem new_two (hn : threshold ≤ N) (hp : p ∈ removed N)
    (hk : (start N p).card = 2) (hold : p ∉ Anchor57.survivors N) :
    (N-p).primeFactorsList.length = 4 ∧
    ∃ q s : ℕ, q ≠ s ∧ BM18.rest N p = {q,s} ∧
      0.411 - anchorSum N p < V04.size N q ∧
      V04.size N q ≤ 0.324 - anchorSum N p / 2 ∧
      0.5709 < V04.size N s ∧
      boosted N p = 2 * (anchorSum N p + V04.size N q - 0.411) := by
  obtain ⟨hc,hpos⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hw : weight N p ≤ 0 := le_of_not_gt fun h => hold (mem_filter.mpr ⟨hc,h⟩)
  obtain ⟨ha,hb,_⟩ := two_price hc hk
  have hd : 0 < BM18.debit N p := by linarith only [hw,ha,(two_bounds hk).1]
  obtain ⟨hr,a,b,hne,he,_,_,hd'⟩ := paid_rest hn hp hk hd
  have hs := (rest_sizes hc).2
  rw [he,sum_pair hne] at hs
  refine ⟨hr,a,b,hne,he,?_,?_,?_,?_⟩
  · linarith only [hb,hpos,hd']
  · linarith only [ha,hw,hd']
  · linarith only [ha,hw,hd',hs,Disjoint57.large hn hc,(two_bounds hk).2]
  · linarith only [hb,hd']

end Article169.BN19
