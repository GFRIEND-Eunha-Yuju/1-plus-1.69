import Close84

/-! Rank-three and rank-four edge rows. A common local upper sieve on the
anchor controls the concentration at the worst endpoint of the tariff. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A85N18
open Finset Real Sift Base59 Anchor57 Charge55 A81N14
open R66A11 (cap)
open private Article169.R66A13.factor from R66A13
open private Article169.A81N14.cap_pos Article169.A81N14.toll_nn from A81N14

variable {N p q : ℕ} {T : Finset ℕ}

/-- Anchor exponent above the lower endpoint on a single-anchor row. -/
def gap (N p : ℕ) : ℝ := cap N p - (0.178 + ordinary)

private lemma locate (hp : p ∈ single N) :
    p ∈ V20.survivors N ∧ ∃ r ∈ J12a.band N 0, r ∣ N-p ∧ gap N p = V04.size N r - ordinary := by
  obtain ⟨hc,hk⟩ := mem_filter.mp hp
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hm : r ∈ start N p := by simp [hr]
  refine ⟨(mem_inter.mp hc).1, r, (mem_filter.mp hm).1,(mem_filter.mp hm).2,?_⟩
  rw [gap,cap,hr,sum_singleton]
  ring

private lemma span (hp : p ∈ single N) :
    0 ≤ gap N p ∧ gap N p ≤ 0.105 - ordinary := by
  obtain ⟨r,hr,_,hg⟩ := (locate hp).2
  rw [hg]
  exact ⟨sub_nonneg.mpr (BM19.band_size hr).1,by linarith only [(BM19.band_size hr).2]⟩

private lemma localized (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ)
    (hs : S ⊆ J12a.band N 0) :
    (∑ r ∈ S, excess N (BE08.radius N) r) ≤ 1.00000000000001 * A79N16.fee N 1 := by
  let F := fun r : ℕ => ({r} : Finset ℕ)
  let D := fun t : Finset ℕ => BE08.radius N (modulus t)
  have h : (∑ t ∈ S.image F, excess N (BE08.radius N) (modulus t)) ≤
      1.00000000000001 * A79N16.fee N 1 := by
    refine A79N16.localized (s := S.image F) (D := D) hn he (by norm_num [ordinary]) le_rfl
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
  simpa only [F,modulus,prod_singleton] using h

def slack (N : ℕ) := 0.000000000014 * H N + 1.00000000000001 * A79N16.fee N 1

/-- Uniform distribution bound for *any* subset of single-anchor rows.
Ties at the upper endpoint are included. -/
theorem prefix_count (hn : threshold ≤ N) (he : Even N) (ht : T ⊆ single N)
    {a : ℝ} (ha : 0 ≤ a) :
    ((T.filter fun p => gap N p ≤ a).card : ℝ) ≤
      149.141 * H N * a + slack N := by
  let b := ordinary + a + 1 / 10^16
  let S := (J12a.band N 0).filter fun r => V04.size N r < b
  have hs : S ⊆ G19.late N := fun _ hr => (mem_filter.mp (mem_filter.mp hr).1).1
  have hx : 0 < ordinary := by norm_num [ordinary]
  have hb : ordinary ≤ b := by unfold b; linarith only [ha]
  have hm : (∑ r ∈ S, 1 / ((r:ℝ)-1)) ≤ 11.49 * a + 0.00000000000101 := by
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
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hx.trans_le hb) hx)
    refine h.trans ?_
    refine (add_le_add_left hlog _).trans ?_
    unfold b ordinary
    linarith only [ha]
  have hrow : ((T.filter fun p => gap N p ≤ a).card : ℝ) ≤ ∑ r ∈ S, S14.count N r := by
    have eq : (∑ r ∈ S, S14.count N r) =
        ∑ p ∈ V20.survivors N, ((S.filter fun r => r ∣ N-p).card : ℝ) := by
      simp only [S14.count, ← sum_boole]
      rw [sum_comm]
    rw [eq]
    let s := T.filter fun p => gap N p ≤ a
    have hsub : s ⊆ V20.survivors N := fun _ h => (locate (ht (mem_filter.mp h).1)).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
      Nat.cast_nonneg (α:=ℝ) (S.filter fun r => r ∣ N-i).card))
    rw [show (s.card:ℝ) = ∑ _p ∈ s, (1:ℝ) by simp]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpt,hpa⟩ := mem_filter.mp hp
    obtain ⟨r,hr,hd,hg⟩ := (locate (ht hpt)).2
    have hrS : r ∈ S := mem_filter.mpr ⟨hr,by unfold b; linarith only [hpa,hg]⟩
    exact_mod_cast (card_pos.mpr ⟨r,mem_filter.mpr ⟨hrS,hd⟩⟩ :
      1 ≤ (S.filter fun r => r ∣ N-p).card)
  refine hrow.trans ((BE08.count_with hn he hs (by norm_num : (0:ℝ) ≤ 1.006022)
    (fun _ hr => Article169.R66A13.factor hn (mem_filter.mp hr).1) hm).trans ?_)
  have hx1 := mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by positivity : 0 ≤ (1.006022:ℝ) * (11.49*a + 0.00000000000101))
  have hh := (P13.hpos (above hn)).le
  unfold slack
  linarith only [hx1,localized hn he S (filter_subset _ _),hh,mul_nonneg hh ha]

/-- The endpoint concentration estimate forces a quadratic first moment.
Removing one maximal element at a time also handles arbitrary tied exponents. -/
theorem first_moment (hn : threshold ≤ N) (he : Even N) (T : Finset ℕ) (ht : T ⊆ single N) :
    (max 0 ((T.card:ℝ) - slack N))^2 ≤
      298.282 * H N * ∑ p ∈ T, gap N p := by
  have hh := P13.hpos (above hn)
  have hs : 0 ≤ slack N := by
    unfold slack
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (A79N16.fee_nn N 1))
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero,max_eq_left (by linarith only [hs] : 0 - slack N ≤ 0)]
      simp
    obtain ⟨p,hp,hmax⟩ := T.exists_max_image (gap N) h
    have hg := (span (ht hp)).1
    have hx := prefix_count hn he ht hg
    rw [filter_eq_self.mpr hmax] at hx
    have hprev := ih (T.erase p) (erase_ssubset hp) ((erase_subset _ _).trans ht)
    have hcard : (T.card : ℝ) = ((T.erase p).card:ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hp).symm
    have hle : (T.card:ℝ) - slack N - 1 ≤ max 0 (((T.erase p).card:ℝ) - slack N) := by
      rw [hcard]
      linarith only [le_max_right 0 (((T.erase p).card:ℝ) - slack N)]
    have hu := le_max_left (0:ℝ) (((T.erase p).card:ℝ) - slack N)
    have hw : max 0 ((T.card:ℝ) - slack N) ≤ 149.141 * H N * gap N p :=
      max_le (by positivity) (by linarith only [hx])
    have hd : max 0 ((T.card:ℝ) - slack N) - max 0 (((T.erase p).card:ℝ) - slack N) ≤ 1 := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith only [hu]) (by linarith only [hle])
    have hmono : max 0 (((T.erase p).card:ℝ) - slack N) ≤ max 0 ((T.card:ℝ) - slack N) :=
      max_le_max le_rfl (by linarith only [hcard])
    rw [← add_sum_erase T (gap N) hp]
    linarith only [hprev,hw,hmono,mul_le_mul_of_nonneg_right hd
      (add_nonneg (le_max_left (0:ℝ) ((T.card:ℝ)-slack N)) hu)]

/-- Tangent form, priced using only the singleton error. -/
theorem linear_moment (hn : threshold ≤ N) (he : Even N) (ht : T ⊆ single N)
    {a : ℝ} (ha : 0 ≤ a) :
    a * T.card ≤ (∑ p ∈ T, gap N p) + 74.5705 * a^2 * H N + a * slack N := by
  have hh := P13.hpos (above hn)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 298.282 * H N)
  have h := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) ((T.card:ℝ) - slack N))
    (by positivity : 0 ≤ 298.282 * H N * a)
  linarith only [h,first_moment hn he T ht,
    sq_nonneg (max 0 ((T.card:ℝ)-slack N) - 149.141 * H N * a)]

/-! The unique small side and the other one or two sides all contribute.
Any row whose other payments exhaust 589/6000 disappears entirely. -/

def payment (N p q : ℕ) : ℝ :=
  if V04.size N q < 0.222 then max 0 (Base57.pay N q + 589/6000 - cap N p)
  else Base57.pay N q

def paid (N p : ℕ) : ℝ := ∑ q ∈ rest N p, payment N p q
def live (N : ℕ) := (edge N).filter fun p => paid N p < 589/6000
def relief (N : ℕ) : ℝ := ∑ p ∈ live N, paid N p / cap N p
def edgeCost (N : ℕ) : ℝ := ∑ p ∈ edge N, max 0 (row N p)

private lemma pay_nn (N p q : ℕ) : 0 ≤ payment N p q := by
  unfold payment
  split
  · exact le_max_left _ _
  exact BG01.pay_nonneg _ _

theorem relief_nn (N : ℕ) : 0 ≤ relief N :=
  sum_nonneg fun p _ => div_nonneg (sum_nonneg fun q _ => pay_nn N p q)
    (Article169.A81N14.cap_pos N p).le

private lemma per_side (hp : p ∈ edge N) (hq : q ∈ rest N p) :
    toll N p q = (if V04.size N q < 0.222 then 1 - (589/6000) / cap N p else 0) +
      payment N p q / cap N p := by
  have hc := Article169.A81N14.cap_pos N p
  by_cases hs : V04.size N q < 0.222
  · have ht := (mem_filter.mp hp).2.2 q (mem_filter.mpr ⟨hq,hs⟩)
    rw [toll,payment,ite_eq_left ht,ite_eq_left hs,ite_eq_left hs]
    have h : max 0 (Base57.pay N q + 589/6000 - cap N p) / cap N p =
        max 0 ((Base57.pay N q + 589/6000 - cap N p) / cap N p) := by
      rcases le_total 0 (Base57.pay N q + 589/6000 - cap N p) with h|h
      · rw [max_eq_right h,max_eq_right (div_nonneg h hc.le)]
      rw [max_eq_left h,zero_div,max_eq_left (div_nonpos_of_nonpos_of_nonneg h hc.le)]
    rw [h,add_max,add_zero,max_comm]
    congr 1
    field_simp
    ring
  rw [toll,payment,ite_eq_right (by linarith only [hs] : ¬ V04.size N q < 0.1953125),
    ite_eq_right hs,ite_eq_right hs,ite_eq_right hs,zero_add]

theorem edge_eq (hp : p ∈ edge N) :
    row N p = (589/6000 - paid N p) / cap N p := by
  rw [row, sum_congr rfl (fun q hq => per_side hp hq),sum_add_distrib,
    ← sum_filter,sum_const,nsmul_eq_mul,← sum_div]
  change 1 - (((A81N14.small N p).card:ℝ) * _ + paid N p / cap N p) = _
  rw [(mem_filter.mp hp).2.1,Nat.cast_one]
  ring

theorem live_iff (hp : p ∈ edge N) : p ∈ live N ↔ 0 < row N p := by
  rw [live,mem_filter,and_iff_right hp,edge_eq hp,
    div_pos_iff_of_pos_right (Article169.A81N14.cap_pos N p),sub_pos]

theorem edge_identity (N : ℕ) :
    edgeCost N + relief N = ∑ p ∈ live N, (589/6000) / cap N p := by
  have h : edgeCost N = ∑ p ∈ live N, max 0 (row N p) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro p hp hn
    exact max_eq_left (le_of_not_gt fun hr => hn ((live_iff hp).mpr hr))
  rw [h,relief,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hpe := (mem_filter.mp hp).1
  rw [max_eq_right ((live_iff hpe).mp hp).le,edge_eq hpe,sub_div,sub_add_cancel]

private lemma live_single (N : ℕ) : live N ⊆ single N :=
  fun _ hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

/-- All large sides pay their actual prices. Two remaining sides cannot
both lie near the bottom of the large range. -/
theorem two_sides (hp : p ∈ live N) {r : ℕ}
    (hq : q ∈ rest N p) (hr : r ∈ rest N p) (hne : q ≠ r)
    (hq' : 0.222 ≤ V04.size N q) (hr' : 0.222 ≤ V04.size N r) :
    589/1200 < V04.size N q + V04.size N r := by
  have h := sum_le_sum_of_subset_of_nonneg
    (show ({q,r} : Finset ℕ) ⊆ rest N p by
      intro i hi
      rcases mem_insert.mp hi with hi|hi
      · exact hi.symm ▸ hq
      exact (mem_singleton.mp hi).symm ▸ hr) (fun i _ _ => pay_nn N p i)
  rw [sum_pair hne,payment,payment,ite_eq_right hq'.not_gt,ite_eq_right hr'.not_gt] at h
  have hx : 0.2945 - V04.size N q ≤ Base57.pay N q := le_max_right _ _
  have hy : 0.2945 - V04.size N r ≤ Base57.pay N r := le_max_right _ _
  have hc := (mem_filter.mp hp).2
  unfold paid at hc
  linarith only [h,hx,hy,hc]

/-! Convex chord below a tunable cut and constant tariff above it. -/
def base : ℝ := 0.178 + ordinary
def rate (a : ℝ) : ℝ := (589/6000) / (base + a)

private lemma base_pos : 0 < base := by norm_num [base,ordinary]

private lemma chord {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    rate x ≤ rate a + (rate a / base) * max 0 (a-x) := by
  have hb := base_pos
  have h1 : 0 < base + a := by positivity
  have h2 : 0 < base + x := by positivity
  rcases le_total x a with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),rate,rate]
    field_simp
    linarith only [mul_nonneg hx (sub_nonneg.mpr h)]
  rw [max_eq_left (sub_nonpos.mpr h),mul_zero,add_zero]
  exact div_le_div_of_nonneg_left (by norm_num) h1 (by linarith only [h])

theorem stop_loss (hn : threshold ≤ N) (he : Even N) (ht : T ⊆ single N)
    {a : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ T, max 0 (a - gap N p) ≤ 74.5705 * a^2 * H N + a * slack N := by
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

/-- For every choice of cut a. Thus one may optimize after seeing the
number of surviving edges without any new sieve errors. -/
theorem envelope (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : 0 ≤ a) :
    edgeCost N + relief N ≤ rate a * (live N).card +
      (rate a / base) * (74.5705 * a^2 * H N + a * slack N) := by
  have hb := base_pos
  have hr : 0 ≤ rate a / base := by unfold rate; positivity
  rw [edge_identity]
  calc
    _ ≤ ∑ p ∈ live N, (rate a + rate a / base * max 0 (a - gap N p)) := by
      refine sum_le_sum fun p hp => ?_
      have heq : (589/6000) / cap N p = rate (gap N p) := by
        rw [rate,base,gap,add_sub_cancel]
      rw [heq]
      exact chord ha (span (live_single N hp)).1
    _ = rate a * (live N).card + (rate a / base) * ∑ p ∈ live N, max 0 (a - gap N p) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_comm (rate a)]
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (stop_loss hn he (live_single N) ha) hr)

/-- A numerical tangent chosen near 0.54 H live rows. -/
theorem edge_bound (hn : threshold ≤ N) (he : Even N) :
    edgeCost N + relief N ≤ 0.365431494 * (live N).card +
      0.001332537331 * H N + 0.00496375 * A79N16.fee N 1 := by
  have h := envelope hn he (by norm_num : (0:ℝ) ≤ 0.0036)
  unfold rate base ordinary slack at h
  linarith only [h,P13.hpos (above hn),A79N16.fee_nn N 1,Nat.cast_nonneg (α:=ℝ) (live N).card]

/-- Endpoint rows exceeding the total singleton-error allowance. -/
def spread (N : ℕ) : ℝ := max 0 (((live N).card:ℝ) - slack N)

/-- Adaptive cut. The singleton error enters only inside the positive
part. In particular no new multiple of totalErr is added. -/
theorem adaptive (hn : threshold ≤ N) (he : Even N) :
    edgeCost N + relief N + rate 0 / 2 * (spread N)^2 /
      (149.141 * base * H N + spread N) ≤ rate 0 * (live N).card := by
  have hh := P13.hpos (above hn)
  have hb := base_pos
  have hs : 0 ≤ spread N := le_max_left _ _
  let a := spread N / (149.141 * H N)
  have ha : 0 ≤ a := by unfold a; positivity
  have hid : spread N = 149.141 * H N * a := by
    unfold a
    rw [mul_div_cancel₀ _ (by positivity : 149.141 * H N ≠ 0)]
  have hbase : rate 0 = rate a + rate a / base * a := by
    rw [rate,rate,add_zero]
    have hba : 0 < base + a := by positivity
    field_simp
  have ht : a * ((live N).card:ℝ) = 149.141 * H N * a^2 + a * slack N := by
    by_cases h : 0 ≤ ((live N).card:ℝ) - slack N
    · have h' := hid
      rw [spread,max_eq_right h] at h'
      linarith only [congrArg (fun x : ℝ => x * a) h']
    · have hz : a = 0 := by unfold a spread; rw [max_eq_left (le_of_not_ge h),zero_div]
      rw [hz]; ring
  have heq : rate 0 / 2 * (spread N)^2 / (149.141 * base * H N + spread N) =
      rate a / base * (74.5705 * a^2 * H N) := by
    rw [hid,rate,rate,add_zero,show 149.141 * base * H N + 149.141 * H N * a =
      149.141 * H N * (base+a) by ring]
    have hba : 0 < base + a := by positivity
    field_simp
    ring
  rw [heq,hbase]
  linarith only [envelope hn he ha,congrArg (fun x : ℝ => rate a / base * x) ht]

def saving (N : ℕ) : ℝ :=
  0.185197621 * (spread N)^2 / (39.527168 * H N + spread N)

theorem saving_nn (hn : threshold ≤ N) : 0 ≤ saving N := by
  have hh := P13.hpos (above hn)
  have hs : 0 ≤ spread N := le_max_left _ _
  unfold saving
  positivity

theorem quadratic (hn : threshold ≤ N) (he : Even N) :
    edgeCost N + relief N + saving N ≤ 0.37039524238 * (live N).card := by
  have hh := P13.hpos (above hn)
  have hs : 0 ≤ spread N := le_max_left _ _
  have hb := base_pos
  have h0 : rate 0 ≤ 0.37039524238 := by norm_num [rate,base,ordinary]
  have h1 : 0.185197621 ≤ rate 0 / 2 := by norm_num [rate,base,ordinary]
  have h2 : 149.141 * base ≤ 39.527168 := by norm_num [base,ordinary]
  have h : saving N ≤ rate 0 / 2 * (spread N)^2 / (149.141 * base * H N + spread N) := by
    unfold saving
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_right h2 hh.le) (le_refl (spread N)))).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      (by positivity)
  exact (add_le_add le_rfl h).trans ((adaptive hn he).trans
    (mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg _)))

/-- Minimum of the two upper bounds. The second branch may use only
the displayed fraction of the singleton budget in B81N14.refund. -/
def bill (N : ℕ) := min
  (0.37039524238 * (live N).card - saving N)
  (0.365431494 * (live N).card + 0.001332537331 * H N + 0.00496375 * A79N16.fee N 1)

theorem bill_bound (hn : threshold ≤ N) (he : Even N) :
    edgeCost N + relief N ≤ bill N :=
  le_min (le_sub_iff_add_le.mpr (quadratic hn he)) (edge_bound hn he)

/-- This is at least as strong as the former edge estimate for every N. -/
theorem improves (N : ℕ) :
    bill N - relief N + saving N ≤ 0.37039524238 * (edge N).card := by
  have h : (live N).card ≤ (edge N).card := card_le_card (filter_subset _ _)
  have h' : ((live N).card:ℝ) ≤ (edge N).card := by exact_mod_cast h
  have hb : bill N ≤ 0.37039524238 * (live N).card - saving N := min_le_left _ _
  linarith only [hb,h',relief_nn N]

/-- Every unused anchor incidence, including multiplicities on multi-anchor
rows. This is disjoint from the live singleton projection. -/
def outside (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N \ live N, ((start N p).card : ℝ)

theorem outside_nn (N : ℕ) : 0 ≤ outside N :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem anchor_total (hn : threshold ≤ N) (he : Even N) :
    ((live N).card : ℝ) + outside N ≤
      2.436124054835982 * H N + 1.00000000000001 * A79N16.fee N 1 := by
  have hs : live N ⊆ V20.survivors N := fun _ hp => (locate (live_single N hp)).1
  have heq : ((live N).card : ℝ) + outside N = ∑ r ∈ J12a.band N 0, S14.count N r := by
    have h : ∑ p ∈ live N, ((start N p).card:ℝ) = (live N).card := by
      calc
        _ = ∑ _p ∈ live N, (1:ℝ) := sum_congr rfl fun p hp => by
          rw [(mem_filter.mp (live_single N hp)).2,Nat.cast_one]
        _ = _ := by simp
    rw [← h,outside,add_comm,sum_sdiff hs]
    simp only [start,S14.count,← sum_boole]
    rw [sum_comm]
  rw [heq]
  have ht : J12a.band N 0 ⊆ G19.late N := fun _ hr => (mem_filter.mp hr).1
  have hm := BL09.band_numeric hn (by decide : 0 < 16)
  rw [show (BL09.width 0 : ℝ) = 0.187682164 by norm_num [BL09.width, List.getD]] at hm
  refine (BE08.count_with hn he ht (by norm_num : (0:ℝ) ≤ 1.006022)
    (fun _ hr => Article169.R66A13.factor hn hr) hm).trans ?_
  exact add_le_add (by linarith only [Integrated56.product hn he,P13.hpos (above hn)])
    (localized hn he _ (Subset.refl _))

/-- An independent cap with no edge count on the right. -/
theorem absolute (hn : threshold ≤ N) (he : Even N) :
    edgeCost N + relief N + 0.348897847 * outside N ≤
      0.876136597 * H N + 0.370395243 * A79N16.fee N 1 := by
  have h := envelope hn he (by norm_num : (0:ℝ) ≤ 0.01633)
  unfold rate base ordinary slack at h
  linarith only [h,anchor_total hn he,P13.hpos (above hn),A79N16.fee_nn N 1,outside_nn N]

/-- All three choices respect precisely the same remaining credit. -/
def debit (N : ℕ) : ℝ := min (bill N)
  (0.876136597 * H N + 0.370395243 * A79N16.fee N 1 - 0.348897847 * outside N)

theorem debit_le (hn : threshold ≤ N) (he : Even N) :
    edgeCost N + relief N ≤ debit N :=
  le_min (bill_bound hn he) (le_sub_iff_add_le.mpr (absolute hn he))

/-- Preserve the actual positive rough charge instead of replacing it by
the cardinality of the rough family. -/
def roughCost (N : ℕ) := ∑ p ∈ rough N, max 0 (row N p)

theorem residual_net (hn : threshold ≤ N) (he : Even N) :
    residual N + relief N ≤ roughCost N + debit N := by
  change roughCost N + edgeCost N + _ ≤ _
  rw [add_assoc]
  exact add_le_add le_rfl (debit_le hn he)

/-! Integration at the scale where Balance78.charge has coefficient one. -/

def edgeNet (N : ℕ) : ℝ := 0.178 * (debit N - relief N)

theorem edgeNet_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ edgeNet N := by
  have h : 0 ≤ edgeCost N := sum_nonneg fun _ _ => le_max_left _ _
  exact mul_nonneg (by norm_num) (h.trans (le_sub_iff_add_le.mpr (debit_le hn he)))

theorem scaled (N : ℕ) :
    edgeNet N + 0.178 * (relief N + saving N) ≤ 0.065930353143818 * (live N).card ∧
    edgeNet N + 0.178 * relief N ≤ 0.065046805932 * (live N).card +
      0.000237191644918 * H N + 0.0008835475 * A79N16.fee N 1 ∧
    edgeNet N + 0.178 * (relief N + 0.348897847 * outside N) ≤
      0.178 * (0.876136597 * H N + 0.370395243 * A79N16.fee N 1) := by
  have h : debit N ≤ bill N := min_le_left _ _
  have h₁ : bill N ≤ 0.37039524238 * (live N).card - saving N := min_le_left _ _
  have h₂ : bill N ≤ 0.365431494 * (live N).card +
      0.001332537331 * H N + 0.00496375 * A79N16.fee N 1 := min_le_right _ _
  have h₃ : debit N ≤ 0.876136597 * H N + 0.370395243 * A79N16.fee N 1 -
      0.348897847 * outside N := min_le_right _ _
  unfold edgeNet
  exact ⟨by linarith only [h,h₁],by linarith only [h,h₂],by linarith only [h₃]⟩

theorem dominates (N : ℕ) :
    edgeNet N + 0.178 * (relief N + saving N) +
      0.065930353143818 * ((edge N \ live N).card : ℝ) ≤ 0.065930353254 * (edge N).card := by
  have h : live N ⊆ edge N := filter_subset _ _
  have hc : ((edge N \ live N).card:ℝ) + (live N).card = (edge N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card h
  linarith only [hc,(scaled N).1,Nat.cast_nonneg (α:=ℝ) (edge N).card]

open private Article169.A77N16.shared_nn from A77N16

/-- The singleton payment is already present inside the rank refund. -/
theorem retained (hn : threshold ≤ N) (he : Even N) :
    A79N16.fee N 1 ≤ B81N14.kept N := by
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  unfold B81N14.kept B81N14.refund
  linarith only [ht,B81N14.common_ge hn he,Article169.A77N16.shared_nn N,
    A81N18.Reserve.spare_nn N,A81N18.Reserve.third_nn N]

/-- The net debit after using that payment. It is independent of the
first-layer distribution error, even with the fixed numerical cut. -/
theorem fixed_net (hn : threshold ≤ N) (he : Even N) :
    edgeNet N - 0.178 * B81N14.kept N + 0.178 * relief N +
      0.1771164525 * A79N16.fee N 1 ≤
      0.065046805932 * (live N).card + 0.000237191644918 * H N := by
  linarith only [(scaled N).2.1,retained hn he]

def other (N : ℕ) : ℝ :=
  0.178 * roughCost N + Balance78.charge N - Balance78.rebate N -
    0.356 * A78N17.plus00 N - 0.178 * (A80N19.offGain80 N + Rank83.net N)

theorem rank_net (hn : threshold ≤ N) (he : Even N) :
    0.178 * (B81N14.remaining N - Rank83.net N) ≤ other N + edgeNet N := by
  unfold B81N14.remaining other edgeNet A79N08.higher
  linarith only [residual_net hn he]

/-- Unconditional pointwise margin against the printed count. -/
theorem rank (hn : threshold ≤ N) (he : Even N) :
    0.03570039162616065399 * H N + 1.10164459224805724641 * (H N / log N) -
      0.53400000000000712 * totalErr N - other N - edgeNet N <
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [rank_net hn he,Rank83.joint hn he]

theorem island (hn : threshold ≤ N) (he : Even N) :
    Close83.islandLimit N + relief N - roughCost N - debit N -
      4.00000000000004 * totalErr N < (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  unfold Close83.islandLimit
  linarith only [residual_net hn he,Island83.island_short hn he]

/-! Eliminate the entire edge cardinality by paying for the other singles
and the incidences of rows with two or more anchors before projection. -/
open private Article169.A79N13.pure00 Article169.A79N13.price00 Article169.A79N13.joint
  Article169.A79N13.codes Article169.A79N13.anchor_upper from A79N13
open private Article169.A78N13.codeErr Article169.A78N13.code_nn from A78N13
open private Article169.A77N04.tail_nn Article169.A77N04.tailFee from A77N04

private lemma pair_three (k : ℕ) : 2 * k.choose 2 ≤ k + 3 * k.choose 3 := by
  have h (n : ℕ) (hn : 2 ≤ n) : 2 * n ≤ 1 + 3 * n.choose 2 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [Nat.choose,Nat.choose_one_right]
      omega
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> decide
    have hk' := h k (by omega)
    have e2 : (k+1).choose 2 = k + k.choose 2 := by rw [Nat.choose,Nat.choose_one_right]
    have e3 : (k+1).choose 3 = k.choose 2 + k.choose 3 := by rw [Nat.choose]
    rw [e2,e3]
    omega

def otherSingles (N : ℕ) := single N \ live N

theorem outside_lower (N : ℕ) :
    (otherSingles N).card + 2 * BQ16.diag N 0 ≤ outside N + 3 * Base58.triples N := by
  let T := V20.survivors N \ live N
  have hs : otherSingles N ⊆ T :=
    fun _ h => mem_sdiff.mpr ⟨(locate (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
  have hc : ((otherSingles N).card : ℝ) =
      ∑ p ∈ T, if p ∈ otherSingles N then (1:ℝ) else 0 := by
    rw [sum_boole,show T.filter (· ∈ otherSingles N) = otherSingles N from
      Finset.ext (fun p => by simp only [mem_filter,and_iff_right_of_imp (show p ∈ otherSingles N → p ∈ T from fun h => hs h)])]
  have hd : BQ16.diag N 0 = ∑ p ∈ T, ((start N p).card.choose 2 : ℝ) := by
    symm
    change _ = ∑ p ∈ V20.survivors N, ((start N p).card.choose 2 : ℝ)
    refine sum_subset sdiff_subset ?_
    intro p hp hn
    have h : p ∈ live N := by_contra fun hl => hn (mem_sdiff.mpr ⟨hp,hl⟩)
    simp [(mem_filter.mp (live_single N h)).2]
  have ht : (∑ p ∈ T, ((start N p).card.choose 3 : ℝ)) ≤ Base58.triples N :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  refine le_trans ?_ (add_le_add (le_refl (outside N)) (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)))
  rw [hc,hd,mul_sum,mul_sum,← sum_add_distrib]
  change _ ≤ (∑ p ∈ T, ((start N p).card : ℝ)) + _
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split
  · rename_i h
    simp [(mem_filter.mp (mem_sdiff.mp h).1).2,Nat.choose]
  rw [zero_add]
  exact_mod_cast pair_three (start N p).card

theorem outside_numeric (hn : threshold ≤ N) (he : Even N) :
    (otherSingles N).card + 0.3638805025972166 * H N + 4 * A78N17.plus00 N ≤
      outside N + 3.00000000000003 * totalErr N := by
  have ha : 0 ≤ A78N17.singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ Article169.A79N13.pure00 N := sum_nonneg fun _ _ => abs_nonneg _
  have hh := P13.hpos (above hn)
  linarith only [outside_lower N,Article169.A79N13.price00 hn he,
    Article169.A79N13.anchor_upper hn he,R71A08.base_tight hn he,
    Article169.A79N13.joint hn he,Article169.A79N13.codes N,ha,hb,A79N13.sideErr_nonneg N,
    Article169.A77N04.tail_nn N,Article169.A78N13.code_nn N 0,Article169.A78N13.code_nn N 1,
    Article169.A78N13.code_nn N 2,R70A12.marked_le N,hh,div_nonneg hh.le (log_natCast_nonneg N)]

theorem eliminated (hn : threshold ≤ N) (he : Even N) :
    debit N + 0.348897847 * (otherSingles N).card + 1.395591388 * A78N17.plus00 N ≤
      0.749179474 * H N + 1.417088785 * totalErr N := by
  have hd : debit N ≤ 0.876136597 * H N + 0.370395243 * A79N16.fee N 1 -
      0.348897847 * outside N := min_le_right _ _
  linarith only [hd,outside_numeric hn he,P13.hpos (above hn),A79N16.split_error N,
    A79N16.fee_nn N 1,A79N16.fee_nn N 2,A79N16.fee_nn N 3,A79N16.fee_nn N 4]

/-- Retune the cut to the available anchor mass after the double and
triple corrections. Here the right side has no edge or anchor count. -/
theorem edge_absolute (hn : threshold ≤ N) (he : Even N) :
    edgeCost N + relief N + 0.351943682 * (otherSingles N).card +
      1.407774728 * A78N17.plus00 N ≤
    0.748431742 * H N + 1.426226291 * totalErr N := by
  have h := envelope hn he (by norm_num : (0:ℝ) ≤ 0.013895)
  unfold rate base ordinary slack at h
  have hp : 0 ≤ A78N17.plus00 N := sum_nonneg fun _ _ => le_max_left _ _
  linarith only [h,hp,anchor_total hn he,outside_numeric hn he,P13.hpos (above hn),
    Nat.cast_nonneg (α:=ℝ) (otherSingles N).card,A79N16.split_error N,
    A79N16.fee_nn N 1,A79N16.fee_nn N 2,A79N16.fee_nn N 3,A79N16.fee_nn N 4]

theorem rough_other (N : ℕ) : roughCost N ≤ (otherSingles N).card := by
  have hsub : rough N ⊆ otherSingles N := by
    intro p hp
    obtain ⟨hc,he⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨(mem_filter.mp hc).1,fun hl => ?_⟩
    have hu := (mem_filter.mp (mem_filter.mp hl).1).2.1
    omega
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
  have h := sum_le_sum (s := rough N) fun p _ => show max 0 (row N p) ≤ 1 from
    max_le zero_le_one (sub_le_self _ (sum_nonneg fun q _ => Article169.A81N14.toll_nn N p q))
  simpa only [roughCost,sum_const,nsmul_eq_mul,mul_one] using h

theorem residual_eliminated (hn : threshold ≤ N) (he : Even N) :
    residual N + relief N + 1.407774728 * A78N17.plus00 N ≤
      0.648056318 * roughCost N + 0.748431742 * H N + 1.426226291 * totalErr N := by
  change roughCost N + edgeCost N + _ + _ ≤ _
  linarith only [rough_other N,edge_absolute hn he]

/-- Signed price for the old scaled edge term, with no edge-cardinality input. -/
theorem scaled_eliminated (hn : threshold ≤ N) (he : Even N) :
    edgeNet N + 0.178 * relief N + 0.062103816766 * (otherSingles N).card +
      0.248415267064 * A78N17.plus00 N ≤
      0.133353946372 * H N + 0.25224180373 * totalErr N := by
  unfold edgeNet
  linarith only [eliminated hn he]

#print axioms prefix_count
#print axioms first_moment
#print axioms linear_moment
#print axioms relief_nn
#print axioms edge_eq
#print axioms live_iff
#print axioms edge_identity
#print axioms two_sides
#print axioms stop_loss
#print axioms envelope
#print axioms edge_bound
#print axioms adaptive
#print axioms saving_nn
#print axioms quadratic
#print axioms bill_bound
#print axioms improves
#print axioms outside_nn
#print axioms anchor_total
#print axioms absolute
#print axioms debit_le
#print axioms residual_net
#print axioms edgeNet_nn
#print axioms scaled
#print axioms dominates
#print axioms retained
#print axioms fixed_net
#print axioms rank_net
#print axioms rank
#print axioms island
#print axioms outside_lower
#print axioms outside_numeric
#print axioms eliminated
#print axioms edge_absolute
#print axioms rough_other
#print axioms residual_eliminated
#print axioms scaled_eliminated
end Article169.A85N18
