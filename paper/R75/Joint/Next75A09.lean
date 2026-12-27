import Article169.P19
import Side75A09
import Route57.G13
import Route54.T18
import Article169.G18
import Article169.V16
import Article169.V17
import Article169.U18

/-! Strict b170 pairs with product in (k,m]. The two-form sieve is applied
on each actual interval. The coefficient comes from the full BG13 moment. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Next75A09
open Finset Real OffDiagonal Quadratic BE13
open private Article169.BG13.row_price Article169.BG13.strip Article169.BG13.cut
  Article169.BG13.cut_mem Article169.BG13.logs Article169.BG13.strip_mem
  Article169.BG13.integrated Article169.BG13.full Article169.BG13.endpoints
  Article169.BG13.w Article169.BG13.poly Article169.BG13.x from Route57.G13
open private Article169.L17.level_sq from Route52.L17
variable {N k m r q D : ℕ}

def segment (N k m : ℕ) :=
  (Side75A09.actual N).filter fun p ↦ k < N-p ∧ N-p ≤ m

def block (N k m r : ℕ) :=
  (Q16.Q N r).filter fun q ↦ k < r*q ∧ r*q ≤ m

theorem count (N k m : ℕ) :
    (segment N k m).card = ∑ r ∈ U15.rows N, (block N k m r).card := by
  rw [segment,Side75A09.actual,card_filter,← V15.sum_remainders]
  symm
  refine Eq.trans ?_ (sum_subset (show U15.rows N ⊆ outer N from filter_subset _ _) ?_)
  · refine sum_congr rfl fun r _ ↦ ?_
    rw [block,card_filter]
    refine sum_congr rfl fun q hq ↦ ?_
    rw [Nat.sub_sub_self (mem_filter.mp hq).2.2.1.le]
  · intro r hr h
    exact sum_eq_zero fun q hq ↦ (h (mem_filter.mpr ⟨hr,U15.r_sq_lt hq⟩)).elim

/-- The V17 fee cannot cancel even a single actual off-diagonal term. -/
theorem no_fee (hn : threshold ≤ N) (h : Sector.high m N) :
    Angle.pay (Pricing.charge N) m = 0 ∧ V17.positive N m = 18 ∧
    U20.residual N m = 18 := by
  have hn4 : 4 ≤ N := tower_facts.2.1.trans hn
  have h0 : U18.band N m 0 20 = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    obtain ⟨hm,_,hu⟩ := mem_filter.mp hp
    have hl := V16.level24_iff.mp (Q13.high_level N m hn4 h p hm)
    have hb : U18.endpoint 20 < 1647/4000 := by
      change ((515872275:ℕ):ℝ) / 1838400000 < 1647/4000
      norm_num
    exact hu.not_ge (hb.le.trans hl)
  have hb := U18.sum_charge_le N m
  rw [h0,card_empty,Nat.cast_zero,mul_zero] at hb
  have he : Angle.pay (Pricing.charge N) m = 0 :=
    le_antisymm hb (sum_nonneg fun i _ ↦ Pricing.charge_nonneg N i m)
  refine ⟨he,?_⟩
  norm_num [U20.residual,V17.positive,Q13.full N m hn4 h,he]

theorem weight_eq (hn : threshold ≤ N) (k m : ℕ) :
    (∑ p ∈ segment N k m, U20.residual N (N-p)) = 18 * ((segment N k m).card:ℝ) := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp ↦
    (no_fee hn (mem_filter.mp (mem_filter.mp hp).1).2.1).2.2

private theorem block_upper (he : Even N) (hd : 1 ≤ D) (hr : r ∈ U15.rows N)
    (k m : ℕ) :
    ((block N k m r).card:ℝ) ≤ ((m/r - k/r : ℕ):ℝ) / Selberg.G N r D +
      Selberg.norm N D r ^ 2 + 1 := by
  have pr := U15.row_prime hr
  let S := (block N k m r).filter fun q ↦ r < N-r*q
  have hs : S ⊆ Ioc (k/r) (m/r) := by
    intro q hq
    obtain ⟨_,hl,hu⟩ := mem_filter.mp (mem_filter.mp hq).1
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul pr.pos,Nat.le_div_iff_mul_le pr.pos,mul_comm q r]
    exact ⟨hl,hu⟩
  have hex : (block N k m r).card ≤ S.card + 1 := by
    have sub : block N k m r ⊆ S ∪ {(N-1)/r} := by
      intro q hq
      by_cases h : r < N-r*q
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
      have hx := (mem_filter.mp (mem_filter.mp hq).1).2.2.1
      apply mem_union_right
      rw [mem_singleton]
      apply le_antisymm
      · rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]
        omega
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul pr.pos,mul_comm,Nat.mul_succ]
        omega
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_singleton]))
  have ht := G18.test_Ioc_error r he hd r (k/r) (m/r) (by
    intro a ha h
    exact (mem_range.mp (mem_filter.mp ha).1).ne
      ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp ha).2 pr).mp h))
  have hc := Nat.cast_le (α := ℝ) |>.mpr hex
  rw [Nat.cast_add,Nat.cast_one] at hc
  refine hc.trans (add_le_add (le_trans ?_
    (sub_le_iff_le_add'.mp (le_of_abs_le ht))) le_rfl)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sq_nonneg _))
  rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨hm,hp⟩ := mem_filter.mp hq
  have hq' := (mem_filter.mp hm).1
  have hf := (mem_filter.mp ((U13.mem_sifted_iff (mem_filter.mp hr).1
    (Subset.refl _) hq').mpr (fun h ↦ hp.asymm (mem_range.mp (mem_filter.mp h).1)))).2
  let v := Selberg.plan he hd r
  change 1 ≤ test N r q v.family v.weight ^ 2
  rw [test,sum_eq_single_of_mem ∅ v.empty]
  · simp [hit,v.unit]
  intro t ht' hne
  obtain ⟨p,hp'⟩ := nonempty_iff_ne_empty.mpr hne
  have hx := hf p (v.allowed t ht' hp')
  exact ite_eq_right (fun h ↦ (h p hp').elim
    (fun hd' ↦ hx.1 (Nat.modEq_zero_iff_dvd.mpr hd')) hx.2)

private theorem scale_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ active N, ((N:ℝ)/r) / Selberg.G N r (L17.D N r 1)) ≤
      10.506876817370775 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hs : active N ⊆ Article169.BG13.strip N := by
    intro r hr
    obtain ⟨hr,h⟩ := mem_filter.mp hr
    have hp := U15.row_prime hr
    exact mem_sdiff.mpr ⟨(Article169.BG13.cut_mem hp).mpr
      (by linarith only [(Article169.BG13.logs hr).2]),
      fun hm ↦ h ((div_le_iff₀ hl).mpr ((Article169.BG13.cut_mem hp).mp hm))⟩
  have hb : (∑ r ∈ Article169.BG13.strip N, Article169.BG13.full N r) ≤
      10.506876817370775 * H N := by
    unfold Article169.BG13.full
    rw [← mul_sum]
    have hh := P13.hpos (above hn)
    linarith only [mul_le_mul_of_nonneg_left (Article169.BG13.integrated hn) hh.le,hh]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs (fun r hr _ ↦
    (Article169.BG13.endpoints hn hr).1.trans (Article169.BG13.endpoints hn hr).2)).trans hb)
  exact sum_le_sum fun r hr ↦ Article169.BG13.row_price hn he (mem_filter.mp hr).1 (hs hr)

private theorem width (hk : k ≤ m) (hr : 0 < r) :
    ((m/r-k/r : ℕ):ℝ) ≤ ((m-k:ℕ):ℝ)/r + 1 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h : k < (k/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  have hu := (Nat.le_div_iff_mul_le hr).mp (le_refl (m/r))
  have h1 : (k:ℝ) < ((k/r:ℕ):ℝ)*r + r := by
    rw [Nat.add_mul,one_mul] at h
    exact_mod_cast h
  have h2 : ((m/r:ℕ):ℝ)*r ≤ m := by exact_mod_cast hu
  rw [Nat.cast_sub (Nat.div_le_div_right hk),Nat.cast_sub hk,
    ← sub_le_iff_le_add,le_div_iff₀ hr']
  linarith only [h1,h2]

private theorem row_scaled (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hk : k ≤ m) :
    ((block N k m r).card:ℝ) ≤
      (((m-k:ℕ):ℝ) / N) * (((N:ℝ)/r) / Selberg.G N r (L17.D N r 1)) +
        L17.budget N 1 * (1/(r:ℝ)) + 2 := by
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hd := L17.pos hn hr le_rfl hl
  have hg : 1 ≤ Selberg.G N r (L17.D N r 1) := by
    have h := single_le_sum (f := Y05.g (Y15.a N))
      (fun s hs ↦ (Y05.g_pos (Y15.a_bounds he r _ s hs)).le) (Y15.empty_mem r hd)
    simpa only [Selberg.G,Y05.g,prod_empty] using h
  have hg0 := zero_lt_one.trans_le hg
  have heps : Selberg.norm N (L17.D N r 1) r ^ 2 ≤ L17.budget N 1 * (1/(r:ℝ)) := by
    refine le_trans ?_ (Article169.L17.level_sq hn hr le_rfl)
    refine pow_le_pow_left₀ (by unfold Selberg.norm; exact sum_nonneg fun _ _ ↦ by positivity)
      ((T18.norm_bound hn he hr).trans ?_) 2
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
      (zero_le_one.trans hl)
  have hw := div_le_div_of_nonneg_right (width hk (U15.row_prime hr).pos) hg0.le
  rw [add_div] at hw
  have eq : (((m-k:ℕ):ℝ) / N) * (((N:ℝ)/r) / Selberg.G N r (L17.D N r 1)) =
      ((m-k:ℕ):ℝ) / r / Selberg.G N r (L17.D N r 1) := by
    rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ hn0.ne']
  rw [eq]
  linarith only [hw,heps,one_div_le_one_div_of_le zero_lt_one hg,
    block_upper he hd hr k m]

/-- A uniform bound for every segment, with no distribution input. -/
theorem segment_bound (hn : threshold ≤ N) (he : Even N) (hk : k ≤ m) :
    ((segment N k m).card:ℝ) ≤
      (((m-k:ℕ):ℝ) / N) * (10.506876817370775 * H N) + 4 * (H N / 10^100) := by
  have hs : active N ⊆ U15.rows N := filter_subset _ _
  have hu := sum_le_sum (s := active N) fun r hr ↦ row_scaled hn he (hs hr) hk
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at hu
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hb : 0 ≤ L17.budget N 1 := by unfold L17.budget; positivity
  have heps : L17.budget N 1 ≤ H N / 10^100 := by
    rw [L17.budget,H]
    field_simp
    linarith only [mul_le_mul (Sector.cn N).le (K15.huge hn) (by positivity)
      (show 0 ≤ CN N by linarith only [Sector.cn N])]
  have hc : ((active N).card:ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (Quadratic.rows_card hn)
  have hm : (∑ r ∈ active N, 1 / (r:ℝ)) ≤ 0.19421 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)).trans (J18a.row_mass hn)
  have hsmall : (∑ r ∈ smallRows N, ((block N k m r).card:ℝ)) ≤ H N / 10^100 :=
    (sum_le_sum fun r _ ↦ Nat.cast_le.mpr (card_filter_le (Q16.Q N r) _)).trans
      (short_pairs hn)
  have ht := sum_filter_add_sum_filter_not (U15.rows N)
    (fun r : ℕ ↦ log r / log N ≤ 0.411764013840016)
    (fun r ↦ ((block N k m r).card:ℝ))
  change (∑ r ∈ smallRows N, ((block N k m r).card:ℝ)) +
    (∑ r ∈ active N, ((block N k m r).card:ℝ)) = _ at ht
  rw [count,Nat.cast_sum,← ht]
  linarith only [hsmall,hu,hc,heps,hb,mul_le_mul_of_nonneg_left hm hb,
    mul_le_mul_of_nonneg_left (scale_sum hn he) (show 0 ≤ ((m-k:ℕ):ℝ)/N by positivity)]

theorem weighted_segment (hn : threshold ≤ N) (he : Even N) (hk : k ≤ m) :
    (∑ p ∈ segment N k m, U20.residual N (N-p)) ≤
      18 * ((((m-k:ℕ):ℝ) / N) * (10.506876817370775 * H N) + 4 * (H N / 10^100)) := by
  rw [weight_eq hn]
  exact mul_le_mul_of_nonneg_left (segment_bound hn he hk) (by norm_num)

/-- Each prime contributes to precisely (N-p)*p intervals with endpoints below N. -/
theorem double_layer (N : ℕ) :
    (∑ m ∈ range N, ∑ k ∈ range m, ((segment N k m).card:ℝ)) =
      ∑ p ∈ Side75A09.actual N, ((N-p:ℕ):ℝ) * p := by
  have inner (m : ℕ) :
      (∑ k ∈ range m, ((segment N k m).card:ℝ)) =
        ∑ p ∈ Side75A09.actual N, if N-p ≤ m then ((N-p:ℕ):ℝ) else 0 := by
    simp_rw [segment,← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases h : N-p ≤ m
    · have e : (range m).filter (fun k ↦ k < N-p ∧ N-p ≤ m) = range (N-p) := by
        ext k
        simp only [mem_filter,mem_range]
        omega
      rw [sum_boole,e,card_range,ite_eq_left h]
    · simp [h]
  simp_rw [inner]
  rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpn := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have e : (range N).filter (fun m ↦ N-p ≤ m) = Ico (N-p) N := by
    ext m
    simp only [mem_filter,mem_range,mem_Ico,and_comm]
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.sub_sub_self hpn.le,mul_comm]

private theorem arithmetic (m : ℕ) :
    (∑ k ∈ range m, ((m-k:ℕ):ℝ)) = (m:ℝ)*(m+1)/2 := by
  have h : (∑ k ∈ range m, (k:ℝ)) = (m:ℝ)*(m-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  rw [sum_congr (s₁ := range m) rfl (fun k hk ↦ Nat.cast_sub (R := ℝ) (show k ≤ m from (mem_range.mp hk).le)),
    sum_sub_distrib,h,sum_const,card_range,nsmul_eq_mul]
  ring

private theorem cubic (N : ℕ) :
    (∑ m ∈ range N, (m:ℝ)*(m+1)/2) = ((N:ℝ)^3-N)/6 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

/-- Average all product intervals to gain the factor 1/6 in the quadratic moment. -/
theorem quadratic (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ Side75A09.actual N, ((N-p:ℕ):ℝ) * p) ≤
      (N:ℝ)^2 * (1.751146136228463 * H N) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have h := sum_le_sum (s := range N) fun m _ ↦ sum_le_sum (s := range m) fun k hk ↦
    segment_bound hn he (mem_range.mp hk).le
  rw [double_layer] at h
  simp only [sum_add_distrib,← sum_mul,← sum_div,arithmetic,sum_const,card_range,
    nsmul_eq_mul] at h
  have hle : (∑ m ∈ range N, (m:ℝ)) ≤ (N:ℝ)^2 := by
    refine le_trans (sum_le_sum fun m hm ↦ (Nat.cast_le (α := ℝ)).mpr (mem_range.mp hm).le) ?_
    rw [sum_const,nsmul_eq_mul,card_range,sq]
  have hh := P13.hpos (above hn)
  have eq : ((N:ℝ)^3-N)/6 / N = ((N:ℝ)^2-1)/6 := by field_simp
  have hc := cubic N
  rw [← sum_div] at hc
  rw [hc,eq] at h
  linarith only [h,mul_le_mul_of_nonneg_right hle hh.le,hh,
    mul_nonneg (sq_nonneg (N:ℝ)) hh.le]

theorem weighted_quadratic (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ Side75A09.actual N, U20.residual N (N-p) * (((N-p:ℕ):ℝ) * p / (N:ℝ)^2)) ≤
      31.520630452112334 * H N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have h := (div_le_iff₀ (sq_pos_of_pos hN)).mpr
    ((quadratic hn he).trans_eq (mul_comm _ _))
  calc
    _ = 18 * ((∑ p ∈ Side75A09.actual N, ((N-p:ℕ):ℝ)*p) / (N:ℝ)^2) := by
      rw [sum_div,mul_sum]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [(no_fee hn (mem_filter.mp hp).2.1).2.2]
    _ ≤ _ := by linarith only [h]

private theorem actual_quad (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ Side75A09.actual N, P19.quadW N p) ≤ 1.751146136228463 * (log N * H N) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := (div_le_iff₀ (sq_pos_of_pos hN)).mpr
    ((quadratic hn he).trans_eq (mul_comm _ _))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h hl.le).trans_eq (by ring))
  rw [sum_div,mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hpr,hp'⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hpN := (mem_range.mp hpr).le
  have hle := log_le_log (show 0 < (p:ℝ) by exact_mod_cast hp'.pos)
    (show (p:ℝ) ≤ N by exact_mod_cast hpN)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (by positivity :
    0 ≤ ((N-p:ℕ):ℝ) * p / (N:ℝ)^2))
  rw [P19.quadW,← Nat.cast_sub hpN]
  exact le_of_eq (by ring)

/-- Extend the estimate to the full b170 wedge, including the part below the high sector. -/
theorem extend_wedge (hn : threshold ≤ N) (w : ℕ → ℝ)
    (hq : ∀ p ∈ primes N, 0 ≤ w p ∧ w p ≤ log N) :
    wedgeSum b170 N w ≤ (∑ p ∈ Side75A09.actual N, w p) + (H N / 10^150) * log N := by
  let s := (primes N).filter fun p ↦ wedge b170 (N-p)
  let t := s.filter fun p ↦ Side75A09.cutoff N < N-p
  let u := s.filter fun p ↦ ¬ Side75A09.cutoff N < N-p
  have ht : t ⊆ Side75A09.actual N := by
    intro p hp
    obtain ⟨hm,hk⟩ := mem_filter.mp hp
    obtain ⟨hpm,hw⟩ := mem_filter.mp hm
    have hc : p ∈ Side75A09.core N (Side75A09.cutoff N) 0 := by
      rw [Side75A09.core_eq hn]
      exact mem_filter.mpr ⟨hpm,hw,hk,(mem_filter.mp hpm).2.pos⟩
    exact (mem_filter.mp hc).1
  have hb := (sum_le_sum_of_subset_of_nonneg ht (fun p hp _ ↦
      (hq p (mem_filter.mp hp).1).1))
  have hu : u ⊆ Ico (N - Side75A09.cutoff N) N := by
    intro p hp
    obtain ⟨hm,h⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨by omega,mem_range.mp (mem_filter.mp (mem_filter.mp hm).1).1⟩
  have hc : u.card ≤ Side75A09.cutoff N := by
    have h := card_le_card hu
    rw [Nat.card_Ico] at h
    omega
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h0 : 0 ≤ Sector.tiny N := by unfold Sector.tiny; positivity
  have hx := (Nat.cast_le (α := ℝ) |>.mpr hc).trans
    ((Nat.floor_le h0).trans (Sector.tiny_bound hn))
  have hy : (∑ p ∈ u, w p) ≤ (H N / 10^150) * log N := by
    refine le_trans (sum_le_sum (fun p hp ↦
      (hq p (mem_filter.mp (mem_filter.mp hp).1).1).2)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have h := sum_filter_add_sum_filter_not s (fun p ↦ Side75A09.cutoff N < N-p) (w)
  change (∑ p ∈ t, w p) + (∑ p ∈ u, w p) =
    wedgeSum b170 N (w) at h
  rw [← h]
  exact add_le_add hb hy

theorem wedge_quad (hn : threshold ≤ N) (he : Even N) :
    wedgeSum b170 N (P19.quadW N) ≤ 1.751146136228464 * (log N * H N) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h := extend_wedge hn (P19.quadW N) (fun p hp ↦ by
    obtain ⟨a,b⟩ := P19.quad (tower_facts.2.1.trans hn) p hp
    exact ⟨a,by linarith only [b,hl]⟩)
  linarith only [h,actual_quad hn he,mul_pos hl (P13.hpos (above hn))]

#print axioms no_fee
#print axioms segment_bound
#print axioms weighted_segment
#print axioms quadratic
#print axioms weighted_quadratic
#print axioms wedge_quad

/-- The upper endpoint N-1 is exact, so rounding costs no additional first moment. -/
theorem triangle (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ Side75A09.actual N, ((N-p:ℕ):ℝ)) ≤
      (N:ℝ) * (5.2534384086853876 * H N) := by
  have hn1 : 1 ≤ N := le_trans (by decide) (above hn)
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn1
  have h := sum_le_sum (s := range N) fun k hk ↦ segment_bound hn he
    (show k ≤ N-1 by have := mem_range.mp hk; omega)
  have hl : (∑ k ∈ range N, ((segment N k (N-1)).card:ℝ)) =
      ∑ p ∈ Side75A09.actual N, ((N-p:ℕ):ℝ) := by
    simp_rw [segment,← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun p hp ↦ ?_
    have hpos := (mem_filter.mp (mem_filter.mp hp).1).2.pos
    have e : (range N).filter (fun k ↦ k < N-p ∧ N-p ≤ N-1) = range (N-p) := by
      ext k
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole,e,card_range]
  have hw : (∑ k ∈ range N, ((N-1-k:ℕ):ℝ)) = (N:ℝ)*(N-1)/2 := by
    have e := sum_range_succ (fun k ↦ ((N-1-k:ℕ):ℝ)) (N-1)
    rw [Nat.sub_add_cancel hn1,Nat.sub_self,Nat.cast_zero,add_zero,arithmetic,
      Nat.cast_sub hn1,Nat.cast_one] at e
    rw [e]
    ring
  rw [hl,sum_add_distrib,← sum_mul,← sum_div,hw,sum_const,card_range,nsmul_eq_mul,
    show (N:ℝ)*(N-1)/2/N = ((N:ℝ)-1)/2 by field_simp] at h
  linarith only [h,P13.hpos (above hn),mul_pos hN (P13.hpos (above hn))]

theorem wedge_tri (hn : threshold ≤ N) (he : Even N) :
    wedgeSum b170 N (P19.triW N) ≤ 5.253438408685388 * (log N * H N) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have h := extend_wedge hn (P19.triW N) (P19.weight (tower_facts.2.1.trans hn))
  have hu : (∑ p ∈ Side75A09.actual N, P19.triW N p) ≤
      log N / N * ∑ p ∈ Side75A09.actual N, ((N-p:ℕ):ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hr,hp'⟩ := mem_filter.mp (mem_filter.mp hp).1
    have hpN := (mem_range.mp hr).le
    have hle := log_le_log (show 0 < (p:ℝ) by exact_mod_cast hp'.pos)
      (show (p:ℝ) ≤ N by exact_mod_cast hpN)
    rw [P19.triW,← Nat.cast_sub hpN,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) hN.le
  have ht := mul_le_mul_of_nonneg_left (triangle hn he) (div_pos hl hN).le
  rw [← mul_assoc,div_mul_cancel₀ _ hN.ne'] at ht
  linarith only [h,hu,ht,mul_pos hl (P13.hpos (above hn))]

#print axioms wedge_tri
end Article169.Next75A09
