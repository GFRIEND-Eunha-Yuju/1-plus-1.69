import A101N20

/-! Ordered anchor pairs with pointwise sieve prices. We sum the logarithmic
distance from each of the three upper endpoints before charging a panel.
A101N20 supplies the disjoint row accounting and the localized error bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
open scoped Classical
namespace Article169.A102N20
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.first Article169.BQ14.side_sub Article169.BQ14.support
  Article169.BQ14.row_hits from Route60.Q14
open private Article169.Next75A19.mass Article169.Next75A19.strip_mass Article169.Next75A19.sub
  Article169.Next75A19.dis from Next75A19
open private Article169.BD11.inside from Route55.D11
open private Article169.BG17.fits Article169.BG17.early_facts from Route57.G17
open private Article169.R66A01.constant_lower from R66A01
attribute [local irreducible] Mertens52.eps
variable {N p r : ℕ} {t : Finset ℕ} {S : Finset ℕ}
local notation "anchors" => J12a.band
private def scale (N : ℕ) := T09.X N * Q11.density (small N ordinary)
local notation "rows" => Article169.BQ14.rows
local notation "pack" => Article169.BQ14.pack

open private Article169.Next75A19.strip from Next75A19
local notation "strip" => Article169.Next75A19.strip

local notation "mu" => Article169.Next75A19.mass

open A101N20 (Panel low left right side pairs triples mass3 slack volume actual raw extra
  low_sub side_sub bin piece)
open private Article169.A101N20.inc
  Article169.A101N20.support
  Article169.A101N20.prime0
  Article169.A101N20.side_early
  Article169.A101N20.low_early
  Article169.A101N20.dis
  Article169.A101N20.apart
  Article169.A101N20.left_sub
  Article169.A101N20.right_sub
  Article169.A101N20.pair_sub
  Article169.A101N20.inj
  Article169.A101N20.duo
  Article169.A101N20.rows_sub from A101N20
open private Article169.A101N20.prod_le
  Article169.A101N20.at_least
  Article169.A101N20.s_upper
  Article169.A101N20.charge
  Article169.A101N20.links
  Article169.A101N20.extend
  Article169.A101N20.localCount
  Article169.A101N20.local_le
  Article169.A101N20.tagged
  Article169.A101N20.extra_ge
  Article169.A101N20.smallCount
  Article169.A101N20.sideCount from A101N20
open private Article169.A101N20.piece_mono
  Article169.A101N20.sweep
  Article169.A101N20.zero_tally
  Article169.A101N20.zero_bin from A101N20

variable (d : Panel)

private def w (r : ℕ) : ℝ := 1 / ((r:ℝ)-1)
private def gap (N : ℕ) (b : ℝ) (r : ℕ) := b - log (r:ℝ) / log (N:ℝ)
private def moment (N : ℕ) (a b : ℝ) := ∑ r ∈ strip N a b, w r * gap N b r

private theorem pos_gap (hn : threshold ≤ N) {a b : ℝ} (hr : r ∈ strip N a b) :
    0 ≤ w r ∧ 0 ≤ gap N b r := by
  have hp := Article169.BD11.inside (mem_filter.mp hr).1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hr0 : (1:ℝ) < r := by exact_mod_cast hp.1.one_lt
  constructor
  · exact div_nonneg zero_le_one (sub_nonneg.mpr hr0.le)
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
  exact log_le_log (zero_lt_one.trans hr0) (Nat.lt_ceil.mp hp.2.2).le

private theorem moment_step (hn : threshold ≤ N) {a u v : ℝ} (huv : u ≤ v) :
    moment N a u + (v-u) * Z10.mass (strip N a u) ≤ moment N a v := by
  have sub : strip N a u ⊆ strip N a v := by
    intro r hr
    obtain ⟨h,h'⟩ := mem_filter.mp hr
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨Article169.A101N20.inc hn huv ha,hb⟩,h'⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun r ↦ w r * gap N v r)
    sub (fun r h _ ↦ mul_nonneg (pos_gap hn h).1 (pos_gap hn h).2))
  rw [moment,Z10.mass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  unfold gap w
  exact le_of_eq (by ring)

private theorem part_mass (hn : threshold ≤ N) {a b u z : ℝ} (ha : 0.01 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hu : u = a + z*(b-a)) :
    z * mu a b - 2/10^12 ≤ Z10.mass (strip N a u) := by
  have hau : a ≤ u := by rw [hu]; exact le_add_of_nonneg_right (mul_nonneg hz (sub_nonneg.mpr hab))
  have hub : u ≤ b := by linarith only [hu,mul_le_mul_of_nonneg_right hz' (sub_nonneg.mpr hab)]
  refine le_trans ?_ (Article169.Next75A19.strip_mass hn ha hau (hub.trans hb))
  unfold Article169.Next75A19.mass
  have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hau)
    (by linarith only [ha,hau] : 0 < u+a) (add_le_add_left hub a)
  rw [show u-a = z*(b-a) by linarith only [hu],mul_div_assoc,mul_div_assoc] at h
  rw [show u-a = z*(b-a) by linarith only [hu],mul_div_assoc]
  linarith only [hz,h]

/-- A uniform lower Riemann sum. The induction has no dependence on the size of N. -/
theorem moment_lower (hn : threshold ≤ N) {a b : ℝ} (ha : 0.01 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hm : 0.0000001 ≤ mu a b) :
    mu a b * (0.49997 * (b-a)) ≤ moment N a b := by
  let u (j : ℕ) := a + ((j:ℝ)/100000)*(b-a)
  let f (x : ℝ) := ((b-a)/100000) * (mu a b * x*(x-1)/200000 - x*(2/10^12))
  have step (j : ℕ) (hj : j ≤ 100000) : f j ≤ moment N a (u j) := by
    induction j with
    | zero =>
      rw [show f (0:ℕ) = 0 by simp [f]]
      exact sum_nonneg fun _ h ↦ mul_nonneg (pos_gap hn h).1 (pos_gap hn h).2
    | succ j ih =>
      have hj' : j ≤ 100000 := Nat.le_of_succ_le hj
      have hz : (j:ℝ)/100000 ≤ 1 := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 100000),one_mul]
        exact_mod_cast hj'
      have he : u (j+1) - u j = (b-a)/100000 := by unfold u; push_cast; ring
      have hh : u j ≤ u (j+1) := sub_nonneg.mp (he.ge.trans' (div_nonneg (sub_nonneg.mpr hab) (by norm_num)))
      have hl := part_mass hn ha hab hb (by positivity) hz (show u j = _ from rfl)
      refine le_trans ?_ (moment_step (a:=a) hn hh)
      refine le_trans ?_ (add_le_add (ih hj') (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hh)))
      rw [he]
      unfold f
      push_cast
      exact le_of_eq (by ring)
  have h := step 100000 le_rfl
  rw [show u 100000 = b by unfold u; norm_num] at h
  unfold f at h
  push_cast at h
  linarith only [h,hab,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hm)]

private theorem affine (hn : threshold ≤ N) {a b c m : ℝ} (ha : 0.01 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hm : 0.0000001 ≤ mu a b) (hc : 0 ≤ c) (hs : 0 ≤ m) :
    mu a b * (c + m * (0.49997 * (b-a))) ≤
      ∑ r ∈ strip N a b, w r * (c + m * gap N b r) := by
  have h := mul_le_mul_of_nonneg_left (Article169.Next75A19.strip_mass hn ha hab hb) hc
  have h' := mul_le_mul_of_nonneg_left (moment_lower hn ha hab hb hm) hs
  refine le_trans (by linarith only [h,h'] :
    mu a b * (c + m * (0.49997 * (b-a))) ≤ c * Z10.mass (strip N a b) + m * moment N a b) ?_
  rw [Z10.mass,moment,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun r _ ↦ le_of_eq ?_
  unfold w
  ring


open A101N20 (support prime0 side_early low_early dis apart left_sub right_sub pair_sub inj duo
  rows_sub prod_le at_least s_upper charge links extend localCount local_le tagged extra_ge
  smallCount sideCount piece_mono sweep zero_tally zero_bin)

/-- The available exponent is computed at the actual modulus. -/
def room (N : ℕ) (t : Finset ℕ) := gap N 0.2897 (modulus t)

private theorem room_bound (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    0 ≤ room N t ∧ room N t ≤ 0.0107 ∧
    (modulus t:ℝ) ≤ (N:ℝ)^(0.2897-room N t:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hm := lt_of_lt_of_le (by positivity) (at_least d hn ht)
  have hl := log_le_log (by positivity) (at_least d hn ht)
  have hu := log_le_log hm (prod_le d hn ht)
  rw [log_rpow h0] at hl hu
  have h1 := (le_div_iff₀ (log_pos hN)).mpr hl
  have h2 := (div_le_iff₀ (log_pos hN)).mpr hu
  unfold room gap
  have hd : 0 ≤ slack d := sub_nonneg.mpr d.cap
  refine ⟨by linarith only [h2,hd],by linarith only [h1],?_⟩
  rw [←log_le_log_iff hm (by positivity), log_rpow h0,sub_sub_cancel,
    div_mul_cancel₀ _ (log_pos hN).ne']

private theorem lower_factor (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    0.5121 + 8.59 * room N t ≤ Kernel53.factor false N ordinary (BE07.radius N t) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
  have hu : s ≤ 2.539 := s_upper d hn ht
  have hm : (0:ℝ) < modulus t := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
      (BD05.early_prime N p ((mem_powersetCard.mp (support d hn ht)).1 h)).pos)
  have hr : (N:ℝ)^(0.210199+room N t:ℝ) ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left ((room_bound d hn ht).2.2) (by positivity)).trans ?_
    rw [← rpow_add h0]

    apply le_of_eq
    congr 1
    ring
  have hl' : 2.41518 + 11.49 * room N t ≤ s := by
    have h := log_le_log (by positivity) hr
    rw [log_rpow h0] at h
    unfold s Core53.z
    rw [log_rpow h0,le_div_iff₀ (mul_pos (by norm_num [ordinary]) (log_pos hN))]
    unfold ordinary at h ⊢
    linarith only [h,log_pos hN]

  have hl : 2.41518 ≤ s := by linarith only [hl',(room_bound d hn ht).1]
  have ht2 : 2 ≤ s := by linarith only [hl]
  have hk : (0.512101 + 8.59 * room N t) * s ≤ cBuchstab * log (s-1) := by
    have hh : 0.347256 ≤ log (s-1) := by
      have h := Real.sum_range_le_log_div (x:=0.41518/2.41518) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      exact le_trans (by linarith only [h] : 0.347256 ≤ log (1.41518:ℝ))
        (log_le_log (by norm_num) (by linarith only [hl]))

    let y := (s-2.41518)/(s+0.41518)
    have hp : 0 < s+0.41518 := by linarith only [hl]
    have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hp.le
    have hy1 : y < 1 := by unfold y; rw [div_lt_iff₀ hp]; linarith
    have hd := Real.sum_range_le_log_div hy hy1 1
    rw [show (1+y)/(1-y) = (s-1)/1.41518 by
      rw [div_eq_div_iff (by linarith : 1-y ≠ 0) (by norm_num : (1.41518:ℝ) ≠ 0)]
      unfold y
      field_simp
      ring, log_div (by linarith only [hl]) (by norm_num)] at hd
    norm_num [sum_range_succ] at hd
    have hstep : 0.677*(s-2.41518) ≤ 2*y := by
      unfold y
      rw [← mul_div_assoc,le_div_iff₀ hp]
      nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    have hconst : 0.347256 ≤ log (1.41518:ℝ) := by
      have h := Real.sum_range_le_log_div (x:=0.41518/2.41518) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      linarith only [h]
    linarith only [hl',(room_bound d hn ht).1,mul_le_mul_of_nonneg_left hu ((room_bound d hn ht).1),hd,hstep,hconst,mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower (by linarith only [hh] : 0 ≤ log (s-1))]
  have hs : 0 < s := by linarith only [hl]
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
  rw [buchstabf_eq_on_2_4 _ ht2 (by linarith only [hu])]
  linarith only [(le_div_iff₀ hs).mpr hk,Positive54.eps_small]

private theorem level4 (hn : threshold ≤ N) (ht : t ∈ triples d N)
    (hr : r ∈ anchors N 0) (ho : r ∉ t) {u₀ K : ℝ} (hx : u₀ ≤ 0.105)
    (hp : (r:ℝ) ≤ (N:ℝ)^u₀) (hk : 2.49 ≤ K)
    (hk' : 3.5621452 ≤ (K-0.000001) * ((0.210199-u₀)*11.49)) (hslope : (15*K - 19.1)*(0.220899-u₀) ≤ K-0.000001) :
    (modulus (insert r t):ℝ) * Kernel53.level N ordinary (BE07.radius N (insert r t)) ≤
        (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N (insert r t)) ≤ K - (15*K-19.1) * room N t := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlog := log_pos hN
  let u := insert r t
  have hm : (0:ℝ) < modulus u := by
    exact_mod_cast (show 0 < modulus u from prod_pos fun p h ↦
      (BD05.early_prime N p ((insert_subset (Article169.BQ14.first N hr)
        (mem_powersetCard.mp (support d hn ht)).1) h)).pos)
  have hprod : (modulus u:ℝ) ≤ (N:ℝ)^(u₀ + (0.2897-room N t):ℝ) := by
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    refine (mul_le_mul hp ((room_bound d hn ht).2.2) (by positivity) (by positivity)).trans ?_
    rw [← rpow_add h0]
  have hradius : (N:ℝ)^(0.210199+room N t-u₀:ℝ) ≤ BE07.radius N u := by
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
    rw [← rpow_add h0]
    apply le_of_eq
    congr 1
    ring
  have eq : Kernel53.level N ordinary (BE07.radius N u) = BE07.radius N u :=
    max_eq_right ((rpow_le_rpow_of_exponent_le hN.le
      (by unfold ordinary; linarith only [hx,(room_bound d hn ht).1] : ordinary ≤ 0.210199+room N t-u₀)).trans hradius)
  constructor
  · rw [eq,BE07.radius,mul_div_cancel₀ _ hm.ne']
  have hsmall : BE07.radius N u ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    have ht0 : (0:ℝ) < modulus t := by
      exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
        (BD05.early_prime N p ((mem_powersetCard.mp (support d hn ht)).1 h)).pos)
    refine div_le_div_of_nonneg_left (by positivity) ht0 ?_
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    exact le_mul_of_one_le_left ht0.le (by exact_mod_cast (prime0 hr).one_le)
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z,log_rpow h0]
    exact mul_pos (by norm_num [ordinary]) hlog
  let s := log (Kernel53.level N ordinary (BE07.radius N u)) / log (Core53.z N ordinary)
  have hl : (0.210199+room N t-u₀)*11.49 ≤ s := by
    have h := log_le_log (by positivity) hradius
    rw [log_rpow h0] at h
    unfold s
    rw [eq,le_div_iff₀ hz,Core53.z,log_rpow h0]
    unfold ordinary
    linarith only [h,hlog]
  have hs : 0 < s := by linarith only [hl,hx,(room_bound d hn ht).1]
  have hu : s ≤ 3 := by
    have hv := s_upper d hn ht
    unfold s
    rw [eq]
    exact (div_le_div_of_nonneg_right (log_le_log (lt_of_lt_of_le (by positivity) hradius)
      hsmall) hz.le).trans (hv.trans (by norm_num))
  simp only [Kernel53.factor,ite_true]
  rw [buchstabF_on_zero_three _ hs hu]



  have hku : 0 ≤ 15*K - 19.1 := by linarith only [hk]
  have hk0 : 0 ≤ K - (15*K-19.1)*room N t - 0.000001 := by
    linarith only [hk,mul_le_mul_of_nonneg_left (room_bound d hn ht).2.1 hku]
  have hk1 : 3.5621452 ≤ (K - (15*K-19.1)*room N t - 0.000001) *
      ((0.210199+room N t-u₀)*11.49) := by
    have hf : 0 ≤ K - 0.000001 - (15*K-19.1)*(0.210199 + room N t - u₀) := by
      linarith only [hslope,mul_le_mul_of_nonneg_left (room_bound d hn ht).2.1 hku]
    linarith only [hk',mul_nonneg hf (room_bound d hn ht).1]
  have hh : cBuchstab / s ≤ K - (15*K-19.1) * room N t - 0.000001 :=
    (div_le_iff₀ hs).mpr (BP15.constant_upper.trans (hk1.trans
      (mul_le_mul_of_nonneg_left hl hk0)))
  linarith only [hh,Positive54.eps_small]

private theorem scale_pos (hn : threshold ≤ N) (he : Even N) : 0 ≤ scale N :=
  (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (BG08.base_lower hn he)


private def seg (N : ℕ) (u : ℝ) := strip N ordinary u
private theorem subseg (hn : threshold ≤ N) {u v : ℝ} (h : u ≤ v) : seg N u ⊆ seg N v := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N u ≤ Cut.z N v := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  obtain ⟨hu,hp'⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp'⟩,g⟩,hd⟩

private theorem seg0 (hn : threshold ≤ N) : seg N 0.105 = anchors N 0 := by
  rw [BD11.band_eq hn (by decide)]
  rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD], show Range52.edge 0 = ordinary by norm_num [Range52.edge,Tables.edges,List.getD,ordinary]]
  rfl


private def density (t : Finset ℕ) : ℝ := 1 / ((modulus t).totient:ℝ)
private def cost (N : ℕ) (t S : Finset ℕ) :=
  ∑ r ∈ S, if r ∉ t then BG17.main N (insert r t) else 0
private def tariff (N : ℕ) (t : Finset ℕ) (K : ℝ) :=
  K - (15*K-19.1) * room N t

private theorem tariff_nonneg (hn : threshold ≤ N) (ht : t ∈ triples d N)
    {K : ℝ} (hk : 2.49 ≤ K) : 0 ≤ tariff N t K := by
  unfold tariff
  linarith only [hk,mul_le_mul_of_nonneg_left (room_bound d hn ht).2.1
    (show 0 ≤ 15*K-19.1 by linarith only [hk])]

private theorem limit {u K : ℝ} (hn : threshold ≤ N) (he : Even N)
    (ht : t ∈ triples d N) (hu : u ≤ 0.105) (hsub : S ⊆ seg N u)
    (hk : 2.49 ≤ K) (hk' : 3.5621452 ≤ (K-0.000001) * ((0.210199-u)*11.49))
    (hslope : (15*K-19.1)*(0.220899-u) ≤ K-0.000001) :
    cost N t S ≤ tariff N t K * scale N * density t * Z10.mass S := by
  have hS := hsub.trans ((subseg hn hu).trans (seg0 hn).subset)
  have hk0 := tariff_nonneg d hn ht hk
  unfold cost Z10.mass density
  rw [mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have hpr := prime0 (hS hr)
  have h0 : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
  have hx := scale_pos hn he
  by_cases ho : r ∈ t
  · rw [ite_eq_right (not_not.mpr ho)]
    positivity
  rw [ite_eq_left ho]
  have hc : r.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    exact (Nat.coprime_primes hpr (BD05.early_prime N q
      ((mem_powersetCard.mp (support d hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have hp : (r:ℝ) ≤ (N:ℝ)^u := (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hsub hr)).1).2.2).le
  have h := mul_le_mul_of_nonneg_left (level4 d hn ht (hS hr) ho hu hp hk hk' hslope).2
    (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus (insert r t)).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  change BG17.main N (insert r t) ≤ _
  unfold BG17.main Ideal53.price
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [show modulus (insert r t) = r * modulus t from prod_insert ho,
    Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,Nat.cast_one,scale]
  unfold tariff
  simp only [div_eq_mul_inv,mul_inv]
  ring


private def priced (N : ℕ) (t : Finset ℕ) (u K D : ℝ) : Prop :=
  cost N t (seg N u) ≤ tariff N t K * scale N * density t * Z10.mass (seg N u) -
    D * (1 - 15 * room N t) * scale N * density t

private theorem advance {u v K L D E : ℝ} (hn : threshold ≤ N) (he : Even N)
    (ht : t ∈ triples d N) (h : priced N t u K D) (hu : ordinary ≤ u)
    (huv : u ≤ v) (hv : v ≤ 0.105) (hkl : K ≤ L) (hl : 2.49 ≤ L)
    (hl' : 3.5621452 ≤ (L-0.000001) * ((0.210199-v)*11.49))
    (hslope : (15*L-19.1)*(0.220899-v) ≤ L-0.000001)
    (hd : E ≤ D + (L-K) * Article169.Next75A19.mass ordinary u) : priced N t v L E := by
  have sub := subseg hn huv
  have hdiff := limit d hn he ht hv (show seg N v \ seg N u ⊆ seg N v from sdiff_subset) hl hl' hslope
  have hm : mu ordinary u ≤ Z10.mass (seg N u) :=
    Article169.Next75A19.strip_mass hn (by norm_num [ordinary]) hu (by linarith only [huv,hv])
  have hx : 0 ≤ (1 - 15 * room N t) * (scale N * density t) :=
    mul_nonneg (by linarith only [(room_bound d hn ht).2.1])
      (mul_nonneg (scale_pos hn he) (by unfold density; positivity))
  have hy := mul_le_mul_of_nonneg_right (hd.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hkl)))) hx
  unfold priced at h ⊢
  unfold cost Z10.mass at hdiff
  rw [sum_sdiff_eq_sub sub,sum_sdiff_eq_sub sub] at hdiff
  unfold cost Z10.mass tariff at h ⊢
  unfold tariff at hdiff
  unfold Z10.mass at hy
  linarith only [hy,hdiff,h]

theorem fourth (hn : threshold ≤ N) (he : Even N) (ht : t ∈ triples d N) :
    cost N t (anchors N 0) ≤ (0.509898 - 4.063 * room N t) * scale N * density t := by
  have h1 : priced N t 0.0872 2.5205202 0.000000000 := by
    unfold priced
    rw [show (0.000000000:ℝ) = 0 by norm_num,zero_mul,zero_mul,zero_mul,sub_zero]
    exact limit d hn he ht (by norm_num) (Subset.refl _) (by norm_num) (by norm_num) (by norm_num)
  have h2 : priced N t 0.0874 2.5246254 0.000007907 := by
    apply advance d hn he ht h1 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h3 : priced N t 0.0876 2.5287439 0.000025275 := by
    apply advance d hn he ht h2 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h4 : priced N t 0.0878 2.5328758 0.000052143 := by
    apply advance d hn he ht h3 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h5 : priced N t 0.088 2.5370213 0.000088553 := by
    apply advance d hn he ht h4 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h6 : priced N t 0.0882 2.5411804 0.000134546 := by
    apply advance d hn he ht h5 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h7 : priced N t 0.0884 2.5453531 0.000190162 := by
    apply advance d hn he ht h6 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h8 : priced N t 0.0886 2.5495396 0.000255444 := by
    apply advance d hn he ht h7 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h9 : priced N t 0.0888 2.5537399 0.000330432 := by
    apply advance d hn he ht h8 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h10 : priced N t 0.089 2.5579540 0.000415168 := by
    apply advance d hn he ht h9 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h11 : priced N t 0.0892 2.5621821 0.000509696 := by
    apply advance d hn he ht h10 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h12 : priced N t 0.0894 2.5664241 0.000614056 := by
    apply advance d hn he ht h11 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h13 : priced N t 0.0896 2.5706802 0.000728293 := by
    apply advance d hn he ht h12 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h14 : priced N t 0.0898 2.5749505 0.000852452 := by
    apply advance d hn he ht h13 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h15 : priced N t 0.09 2.5792350 0.000986574 := by
    apply advance d hn he ht h14 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h16 : priced N t 0.0902 2.5835337 0.001130702 := by
    apply advance d hn he ht h15 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h17 : priced N t 0.0904 2.5878469 0.001284887 := by
    apply advance d hn he ht h16 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h18 : priced N t 0.0906 2.5921744 0.001449165 := by
    apply advance d hn he ht h17 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h19 : priced N t 0.0908 2.5965164 0.001623585 := by
    apply advance d hn he ht h18 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h20 : priced N t 0.091 2.6008730 0.001808194 := by
    apply advance d hn he ht h19 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h21 : priced N t 0.0912 2.6052443 0.002003040 := by
    apply advance d hn he ht h20 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h22 : priced N t 0.0914 2.6096303 0.002208165 := by
    apply advance d hn he ht h21 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h23 : priced N t 0.0916 2.6140310 0.002423612 := by
    apply advance d hn he ht h22 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h24 : priced N t 0.0918 2.6184466 0.002649434 := by
    apply advance d hn he ht h23 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h25 : priced N t 0.092 2.6228772 0.002885680 := by
    apply advance d hn he ht h24 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h26 : priced N t 0.0922 2.6273228 0.003132393 := by
    apply advance d hn he ht h25 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h27 : priced N t 0.0924 2.6317835 0.003389623 := by
    apply advance d hn he ht h26 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h28 : priced N t 0.0926 2.6362594 0.003657420 := by
    apply advance d hn he ht h27 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h29 : priced N t 0.0928 2.6407505 0.003935828 := by
    apply advance d hn he ht h28 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h30 : priced N t 0.093 2.6452569 0.004224897 := by
    apply advance d hn he ht h29 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h31 : priced N t 0.0932 2.6497787 0.004524678 := by
    apply advance d hn he ht h30 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h32 : priced N t 0.0934 2.6543161 0.004835230 := by
    apply advance d hn he ht h31 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h33 : priced N t 0.0936 2.6588690 0.005156591 := by
    apply advance d hn he ht h32 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h34 : priced N t 0.0938 2.6634375 0.005488812 := by
    apply advance d hn he ht h33 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h35 : priced N t 0.094 2.6680218 0.005831954 := by
    apply advance d hn he ht h34 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h36 : priced N t 0.0942 2.6726219 0.006186063 := by
    apply advance d hn he ht h35 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h37 : priced N t 0.0944 2.6772378 0.006551183 := by
    apply advance d hn he ht h36 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h38 : priced N t 0.0946 2.6818698 0.006927385 := by
    apply advance d hn he ht h37 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h39 : priced N t 0.0948 2.6865177 0.007314699 := by
    apply advance d hn he ht h38 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h40 : priced N t 0.095 2.6911819 0.007713204 := by
    apply advance d hn he ht h39 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h41 : priced N t 0.0952 2.6958622 0.008122930 := by
    apply advance d hn he ht h40 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h42 : priced N t 0.0954 2.7005589 0.008543949 := by
    apply advance d hn he ht h41 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h43 : priced N t 0.0956 2.7052720 0.008976309 := by
    apply advance d hn he ht h42 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h44 : priced N t 0.0958 2.7100015 0.009420057 := by
    apply advance d hn he ht h43 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h45 : priced N t 0.096 2.7147476 0.009875259 := by
    apply advance d hn he ht h44 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h46 : priced N t 0.0962 2.7195103 0.010341963 := by
    apply advance d hn he ht h45 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h47 : priced N t 0.0964 2.7242898 0.010820235 := by
    apply advance d hn he ht h46 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h48 : priced N t 0.0966 2.7290862 0.011310134 := by
    apply advance d hn he ht h47 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h49 : priced N t 0.0968 2.7338994 0.011811698 := by
    apply advance d hn he ht h48 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h50 : priced N t 0.097 2.7387297 0.012325007 := by
    apply advance d hn he ht h49 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h51 : priced N t 0.0972 2.7435770 0.012850098 := by
    apply advance d hn he ht h50 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h52 : priced N t 0.0974 2.7484416 0.013387053 := by
    apply advance d hn he ht h51 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h53 : priced N t 0.0976 2.7533234 0.013935910 := by
    apply advance d hn he ht h52 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h54 : priced N t 0.0978 2.7582226 0.014496741 := by
    apply advance d hn he ht h53 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h55 : priced N t 0.098 2.7631392 0.015069595 := by
    apply advance d hn he ht h54 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h56 : priced N t 0.0982 2.7680734 0.015654545 := by
    apply advance d hn he ht h55 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h57 : priced N t 0.0984 2.7730253 0.016251653 := by
    apply advance d hn he ht h56 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h58 : priced N t 0.0986 2.7779949 0.016860969 := by
    apply advance d hn he ht h57 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h59 : priced N t 0.0988 2.7829824 0.017482567 := by
    apply advance d hn he ht h58 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h60 : priced N t 0.099 2.7879878 0.018116499 := by
    apply advance d hn he ht h59 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h61 : priced N t 0.0992 2.7930113 0.018762841 := by
    apply advance d hn he ht h60 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h62 : priced N t 0.0994 2.7980528 0.019421630 := by
    apply advance d hn he ht h61 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h63 : priced N t 0.0996 2.8031127 0.020092971 := by
    apply advance d hn he ht h62 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h64 : priced N t 0.0998 2.8081908 0.020776888 := by
    apply advance d hn he ht h63 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h65 : priced N t 0.1 2.8132874 0.021473474 := by
    apply advance d hn he ht h64 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h66 : priced N t 0.1002 2.8184025 0.022182780 := by
    apply advance d hn he ht h65 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h67 : priced N t 0.1004 2.8235362 0.022904872 := by
    apply advance d hn he ht h66 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h68 : priced N t 0.1006 2.8286887 0.023639831 := by
    apply advance d hn he ht h67 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h69 : priced N t 0.1008 2.8338600 0.024387710 := by
    apply advance d hn he ht h68 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h70 : priced N t 0.101 2.8390503 0.025148591 := by
    apply advance d hn he ht h69 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h71 : priced N t 0.1012 2.8442596 0.025922527 := by
    apply advance d hn he ht h70 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h72 : priced N t 0.1014 2.8494881 0.026709600 := by
    apply advance d hn he ht h71 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h73 : priced N t 0.1016 2.8547358 0.027509865 := by
    apply advance d hn he ht h72 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h74 : priced N t 0.1018 2.8600029 0.028323406 := by
    apply advance d hn he ht h73 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h75 : priced N t 0.102 2.8652895 0.029150292 := by
    apply advance d hn he ht h74 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h76 : priced N t 0.1022 2.8705956 0.029990578 := by
    apply advance d hn he ht h75 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h77 : priced N t 0.1024 2.8759214 0.030844350 := by
    apply advance d hn he ht h76 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h78 : priced N t 0.1026 2.8812670 0.031711679 := by
    apply advance d hn he ht h77 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h79 : priced N t 0.1028 2.8866326 0.032592653 := by
    apply advance d hn he ht h78 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h80 : priced N t 0.103 2.8920181 0.033487311 := by
    apply advance d hn he ht h79 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h81 : priced N t 0.1032 2.8974238 0.034395758 := by
    apply advance d hn he ht h80 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h82 : priced N t 0.1034 2.9028498 0.035318067 := by
    apply advance d hn he ht h81 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h83 : priced N t 0.1036 2.9082961 0.036254294 := by
    apply advance d hn he ht h82 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h84 : priced N t 0.1038 2.9137628 0.037204513 := by
    apply advance d hn he ht h83 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h85 : priced N t 0.104 2.9192502 0.038168832 := by
    apply advance d hn he ht h84 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h86 : priced N t 0.1042 2.9247583 0.039147309 := by
    apply advance d hn he ht h85 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h87 : priced N t 0.1044 2.9302872 0.040140018 := by
    apply advance d hn he ht h86 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h88 : priced N t 0.1046 2.9358370 0.041147035 := by
    apply advance d hn he ht h87 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h89 : priced N t 0.1048 2.9414079 0.042168454 := by
    apply advance d hn he ht h88 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h90 : priced N t 0.105 2.9470000 0.043204352 := by
    apply advance d hn he ht h89 <;> norm_num [ordinary,Article169.Next75A19.mass]

  unfold priced at h90
  rw [seg0 hn] at h90
  have hm : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hx : 0 ≤ scale N * density t := mul_nonneg (scale_pos hn he)
    (by unfold density; positivity)
  have hy := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (tariff_nonneg d hn ht (K:=2.9470000) (by norm_num)) hx)
  unfold tariff at h90 hy
  linarith only [h90,hy,hx,mul_nonneg (room_bound d hn ht).1 hx]


private def avg (a b : ℝ) := 0.49997 * (b-a)
private def rate (x : ℝ) := 0.002202 + 12.653*x

private theorem avgnn {a b : ℝ} (h : a ≤ b) : 0 ≤ avg a b :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr h)

private theorem mean_rate (hn : threshold ≤ N) {a b z : ℝ} (ha : 0.01 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hm : 0.0000001 ≤ mu a b) (hz : 0 ≤ z) :
    mu a b * rate (z + avg a b) ≤ ∑ r ∈ strip N a b, w r * rate (z + gap N b r) := by
  have h := affine hn ha hab hb hm (c:=0.002202 + 12.653*z) (by positivity)
    (show (0:ℝ) ≤ 12.653 by norm_num)
  unfold rate avg
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · ring
  exact sum_congr rfl fun _ _ ↦ by ring

private def score (N : ℕ) (t : Finset ℕ) := density t * rate (room N t)
private def base (d : Panel) := volume d * rate
  (slack d + avg d.lo d.hi + avg ordinary d.x + avg d.a d.b)

private theorem factorize (hn : threshold ≤ N) {q r s : ℕ} (hq : q ∈ side d N)
    (hr : r ∈ left d N) (hs : s ∈ right d N) :
    score N (insert q (duo (r,s))) =
      w q * (w r * (w s * rate (slack d + gap N d.hi q + gap N d.x r + gap N d.b s))) := by
  have pq := BD05.early_prime N q (side_early d hn hq)
  have pr := prime0 (low_sub d hn (left_sub d hn hr))
  have ps := prime0 (low_sub d hn (right_sub d hn hs))
  have ne := apart d hn hr hs
  have nq : q ∉ duo (r,s) := by
    have h1 : q ≠ r := fun e ↦ disjoint_left.mp (dis d hn) hq (e.symm ▸ left_sub d hn hr)
    have h2 : q ≠ s := fun e ↦ disjoint_left.mp (dis d hn) hq (e.symm ▸ right_sub d hn hs)
    simp [Article169.A101N20.duo,h1,h2]
  have co : Nat.Coprime q (r*s) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes pq pr).mpr (by intro h; apply nq; simp [Article169.A101N20.duo,h]),
     (Nat.coprime_primes pq ps).mpr (by intro h; apply nq; simp [Article169.A101N20.duo,h])⟩
  have eq : modulus (insert q (duo (r,s))) = q*(r*s) := by
    rw [show modulus (insert q (duo (r,s))) = q*modulus (duo (r,s)) from prod_insert nq]
    simp [Article169.A101N20.duo,modulus,ne]
  have hpq : (0:ℝ) < q := by exact_mod_cast pq.pos
  have hpr : (0:ℝ) < r := by exact_mod_cast pr.pos
  have hps : (0:ℝ) < s := by exact_mod_cast ps.pos
  have hroom : room N (insert q (duo (r,s))) =
      slack d + gap N d.hi q + gap N d.x r + gap N d.b s := by
    unfold room gap slack
    rw [eq,Nat.cast_mul,Nat.cast_mul,log_mul hpq.ne' (mul_pos hpr hps).ne',log_mul hpr.ne' hps.ne']
    ring
  unfold score density w
  rw [hroom,eq,Nat.totient_mul co,Nat.totient_mul ((Nat.coprime_primes pr ps).mpr ne),
    Nat.totient_prime pq,Nat.totient_prime pr,Nat.totient_prime ps,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub pq.one_le,Nat.cast_sub pr.one_le,Nat.cast_sub ps.one_le,Nat.cast_one]
  simp only [one_div,mul_inv,mul_assoc]


/-- Integrate the affine tariff successively over the three prime intervals. -/
theorem average (hn : threshold ≤ N) (hx : 0.0000001 ≤ mu ordinary d.x)
    (hm : 0.0000001 ≤ mu d.a d.b) (hy : 0.0000001 ≤ mu d.lo d.hi) :
    base d ≤ ∑ t ∈ triples d N, score N t := by
  have hs : 0 ≤ slack d := sub_nonneg.mpr d.cap
  have hy' := mean_rate hn (le_trans (by norm_num) d.al) d.ab d.be hy
    (add_nonneg (add_nonneg hs (avgnn d.xl)) (avgnn d.ab'))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hy' (mul_nonneg d.xp d.mp)).trans ?_)
  · unfold base volume
    rw [show slack d + avg d.lo d.hi + avg ordinary d.x + avg d.a d.b =
       slack d + avg ordinary d.x + avg d.a d.b + avg d.lo d.hi by ring]
    ring
  rw [triples,sum_image ((Article169.BQ14.unique (dis d hn)).mono
    (fun _ h ↦ rows_sub d hn h)),sum_product,mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  have pq := pos_gap hn hq
  have hz := add_nonneg hs pq.2
  have hx' := mean_rate hn (by norm_num [ordinary]) d.xl
    (d.xa.trans (d.ab'.trans (d.xu.trans (by norm_num)))) hx (add_nonneg hz (avgnn d.ab'))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hx'
    (mul_nonneg pq.1 d.mp)).trans ?_)
  · rw [show slack d + avg ordinary d.x + avg d.a d.b + gap N d.hi q =
      slack d + gap N d.hi q + avg d.a d.b + avg ordinary d.x by ring]
    ring
  rw [pairs,sum_image (inj d hn),sum_product,mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have pr := pos_gap hn hr
  have hm' := mean_rate hn (le_trans (by norm_num [ordinary]) (d.xl.trans d.xa))
    d.ab' (d.xu.trans (by norm_num)) hm (add_nonneg hz pr.2)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hm'
    (mul_nonneg pq.1 pr.1)).trans ?_)
  · rw [show slack d + gap N d.hi q + avg d.a d.b + gap N d.x r =
      slack d + gap N d.hi q + gap N d.x r + avg d.a d.b by ring]
    ring
  rw [mul_sum]
  refine sum_le_sum fun s h ↦ ?_
  change _ ≤ score N (insert q (duo (r,s)))
  rw [factorize d hn hq hr h]
  exact le_of_eq (by ring)


private theorem row_bound (hn : threshold ≤ N) (he : Even N) (ht : t ∈ triples d N) :
    scale N * score N t ≤ Dual69.lowerPrice N t - cost N t (anchors N 0) := by
  have hl : (0.5121 + 8.59 * room N t) * scale N * density t ≤ Dual69.lowerPrice N t := by
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    unfold Dual69.lowerPrice Ideal53.price scale density
    convert mul_le_mul_of_nonneg_left (lower_factor d hn ht) hc using 1 <;> ring
  unfold score rate
  linarith only [hl,fourth d hn he ht]

private theorem screened (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ triples d N, Dual69.lowerPrice N t) - 1.00000000000001 * A85N12.fee a 3 ≤ raw d N := by
  have herr := A85N12.localized a (s:=triples d N) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun _ ht ↦ by obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (support d hn ht); exact ⟨l,hl⟩)
    (fun _ ht ↦ (mem_powersetCard.mp (support d hn ht)).2)
    (fun _ ht ↦ BG17.support hn (support d hn ht)) false

  refine (sub_le_sub le_rfl herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold Dual69.lowerPrice
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _



def credit := 12.9023388 * base d - 0.000000000031

theorem lower (hn : threshold ≤ N) (he : Even N)
    (hx : 0.0000001 ≤ mu ordinary d.x) (hm : 0.0000001 ≤ mu d.a d.b)
    (hy : 0.0000001 ≤ mu d.lo d.hi) :
    credit d * H N < raw d N - extra d N (anchors N 0) := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := screened d a hn he
  have h₂ := charge d a hn he (Subset.refl (anchors N 0))
  rw [links,sum_filter,sum_product] at h₂
  change extra d N _ ≤ (∑ t ∈ triples d N, cost N t (anchors N 0)) + _ at h₂
  have hb : 0 ≤ base d := by
    have hz : 0 ≤ slack d := sub_nonneg.mpr d.cap
    unfold base volume rate
    exact mul_nonneg (mul_nonneg d.yp (mul_nonneg d.xp d.mp)) (add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg hz
        (avgnn d.ab)) (avgnn d.xl)) (avgnn d.ab'))))
  have hs := mul_le_mul (BG08.base_lower hn he) (average d hn hx hm hy) hb (scale_pos hn he)
  change 12.9023388 * H N * base d ≤ scale N * ∑ t ∈ triples d N, score N t at hs
  rw [mul_sum] at hs
  have h₃ := hs.trans (sum_le_sum fun _ h ↦ row_bound d hn he h)
  rw [sum_sub_distrib] at h₃
  have hnet (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h₁ h₂
  unfold credit
  linarith only [h₁,h₂,h₃,ha,hnet 1,hnet 2,hnet 3,hnet 4,
    A85N12.split_net a,P13.hpos (above hn)]

open Anchor57 (start)
theorem bin_lower (hn : threshold ≤ N) (he : Even N)
    (hx : 0.0000001 ≤ mu ordinary d.x) (hm : 0.0000001 ≤ mu d.a d.b)
    (hy : 0.0000001 ≤ mu d.lo d.hi) :
    credit d * H N < bin N d.lo d.hi d.b - bin N d.lo d.hi d.a := by
  have h : raw d N = ∑ p ∈ V20.survivors N, (localCount d N p:ℝ) := by
    simp only [raw,actual,← Prime55.count_eq,S14.count,localCount,← sum_boole]
    rw [sum_comm]
  refine (lower d hn he hx hm hy).trans_le ((sub_le_sub h.le (extra_ge d hn)).trans ?_)
  rw [← sum_sub_distrib,bin,bin,← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have sub : smallCount d N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (low_sub d hn))
  have nn := sub_nonneg.mpr (piece_mono d hn p)
  by_cases hzero : localCount d N p = 0
  · simpa only [hzero,Nat.cast_zero,mul_zero,sub_zero] using nn
  by_cases ha : (start N p).card = 2
  · obtain ⟨hb,hc⟩ := tagged d hn p ha hzero
    have ht : localCount d N p ≤ sideCount d N p := by
      refine (local_le d hn p).trans ?_
      apply le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (sub.trans_eq ha)))
      simp
    change start N p ⊆ strip N ordinary d.b at hb
    simp only [piece,ha,hb,hc,true_and,ite_true,ite_false,Nat.cast_ofNat,sub_self,
      zero_mul,sub_zero]
    exact_mod_cast ht
  refine le_trans ?_ nn
  have hh : (3:ℝ) ≤ (start N p).card := by
    have h₂ : 2 ≤ (start N p).card := by
      by_contra! h₁
      have hle := local_le d hn p
      rw [Nat.choose_eq_zero_of_lt (sub.trans_lt h₁),mul_zero] at hle
      exact hzero (Nat.eq_zero_of_le_zero hle)
    exact_mod_cast (by omega : 3 ≤ (start N p).card)
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (localCount d N p))]

open A100N20 (tally)
private theorem step (hn : threshold ≤ N) (he : Even N) {a b : ℝ}
    (hx : 0.0000001 ≤ mu ordinary d.x) (hm : 0.0000001 ≤ mu d.a d.b)
    (hy : 0.0000001 ≤ mu d.lo d.hi)
    (h : a * H N ≤ bin N d.lo d.hi d.a) (h' : b ≤ a + credit d) :
    b * H N < bin N d.lo d.hi d.b := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h' (P13.hpos (above hn)).le) ?_
  rw [add_mul]
  linarith only [h,bin_lower d hn he hx hm hy]

/- Each band sweeps the ordered larger anchor from left to right.
   The smaller anchor is capped by the lower endpoint and the product constraint. -/
set_option maxHeartbeats 1600000

private def p1_1 : Panel := by
  refine ⟨0.08712871, 0.08712871, 0.08722523, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000018449451 * H N < bin N 0.105 0.10596 0.08722523 := by
  refine step p1_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_1,Article169.Next75A19.mass,ordinary]

private def p1_2 : Panel := by
  refine ⟨0.08722523, 0.08722523, 0.08732174, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000054789480 * H N < bin N 0.105 0.10596 0.08732174 := by
  refine step p1_2 hn he (a:=0.000000018449451) ?_ ?_ ?_ ((bound1_1 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_2,Article169.Next75A19.mass,ordinary]

private def p1_3 : Panel := by
  refine ⟨0.08732174, 0.08732174, 0.08741826, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000108440235 * H N < bin N 0.105 0.10596 0.08741826 := by
  refine step p1_3 hn he (a:=0.000000054789480) ?_ ?_ ?_ ((bound1_2 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_3,Article169.Next75A19.mass,ordinary]

private def p1_4 : Panel := by
  refine ⟨0.08741826, 0.08741826, 0.08751477, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000178809794 * H N < bin N 0.105 0.10596 0.08751477 := by
  refine step p1_4 hn he (a:=0.000000108440235) ?_ ?_ ?_ ((bound1_3 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_4,Article169.Next75A19.mass,ordinary]

private def p1_5 : Panel := by
  refine ⟨0.08751477, 0.08751477, 0.08761128, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000265322194 * H N < bin N 0.105 0.10596 0.08761128 := by
  refine step p1_5 hn he (a:=0.000000178809794) ?_ ?_ ?_ ((bound1_4 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_5,Article169.Next75A19.mass,ordinary]

private def p1_6 : Panel := by
  refine ⟨0.08761128, 0.08761128, 0.08770780, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000367411036 * H N < bin N 0.105 0.10596 0.08770780 := by
  refine step p1_6 hn he (a:=0.000000265322194) ?_ ?_ ?_ ((bound1_5 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_6,Article169.Next75A19.mass,ordinary]

private def p1_7 : Panel := by
  refine ⟨0.08770780, 0.08770780, 0.08780431, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000484482684 * H N < bin N 0.105 0.10596 0.08780431 := by
  refine step p1_7 hn he (a:=0.000000367411036) ?_ ?_ ?_ ((bound1_6 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_7,Article169.Next75A19.mass,ordinary]

private def p1_8 : Panel := by
  refine ⟨0.08780431, 0.08780431, 0.08790083, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000615988290 * H N < bin N 0.105 0.10596 0.08790083 := by
  refine step p1_8 hn he (a:=0.000000484482684) ?_ ?_ ?_ ((bound1_7 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_8,Article169.Next75A19.mass,ordinary]

private def p1_9 : Panel := by
  refine ⟨0.08790083, 0.08790083, 0.08802147, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000797412339 * H N < bin N 0.105 0.10596 0.08802147 := by
  refine step p1_9 hn he (a:=0.000000615988290) ?_ ?_ ?_ ((bound1_8 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_9,Article169.Next75A19.mass,ordinary]

private def p1_10 : Panel := by
  refine ⟨0.08802147, 0.08802147, 0.08814212, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_10 (hn : threshold ≤ N) (he : Even N) :
    0.000000999466960 * H N < bin N 0.105 0.10596 0.08814212 := by
  refine step p1_10 hn he (a:=0.000000797412339) ?_ ?_ ?_ ((bound1_9 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_10,Article169.Next75A19.mass,ordinary]

private def p1_11 : Panel := by
  refine ⟨0.08814212, 0.08814212, 0.08826276, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001221022308 * H N < bin N 0.105 0.10596 0.08826276 := by
  refine step p1_11 hn he (a:=0.000000999466960) ?_ ?_ ?_ ((bound1_10 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_11,Article169.Next75A19.mass,ordinary]

private def p1_12 : Panel := by
  refine ⟨0.08826276, 0.08826276, 0.08838340, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001461001820 * H N < bin N 0.105 0.10596 0.08838340 := by
  refine step p1_12 hn he (a:=0.000001221022308) ?_ ?_ ?_ ((bound1_11 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_12,Article169.Next75A19.mass,ordinary]

private def p1_13 : Panel := by
  refine ⟨0.08838340, 0.08838340, 0.08850405, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_13 (hn : threshold ≤ N) (he : Even N) :
    0.000001718341741 * H N < bin N 0.105 0.10596 0.08850405 := by
  refine step p1_13 hn he (a:=0.000001461001820) ?_ ?_ ?_ ((bound1_12 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_13,Article169.Next75A19.mass,ordinary]

private def p1_14 : Panel := by
  refine ⟨0.08850405, 0.08850405, 0.08862469, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_14 (hn : threshold ≤ N) (he : Even N) :
    0.000001991922698 * H N < bin N 0.105 0.10596 0.08862469 := by
  refine step p1_14 hn he (a:=0.000001718341741) ?_ ?_ ?_ ((bound1_13 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_14,Article169.Next75A19.mass,ordinary]

private def p1_15 : Panel := by
  refine ⟨0.08862469, 0.08862469, 0.08874533, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_15 (hn : threshold ≤ N) (he : Even N) :
    0.000002280692629 * H N < bin N 0.105 0.10596 0.08874533 := by
  refine step p1_15 hn he (a:=0.000001991922698) ?_ ?_ ?_ ((bound1_14 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_15,Article169.Next75A19.mass,ordinary]

private def p1_16 : Panel := by
  refine ⟨0.08874533, 0.08874533, 0.08886598, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_16 (hn : threshold ≤ N) (he : Even N) :
    0.000002583611081 * H N < bin N 0.105 0.10596 0.08886598 := by
  refine step p1_16 hn he (a:=0.000002280692629) ?_ ?_ ?_ ((bound1_15 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_16,Article169.Next75A19.mass,ordinary]

private def p1_17 : Panel := by
  refine ⟨0.08886598, 0.08886598, 0.08898662, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_17 (hn : threshold ≤ N) (he : Even N) :
    0.000002899570392 * H N < bin N 0.105 0.10596 0.08898662 := by
  refine step p1_17 hn he (a:=0.000002583611081) ?_ ?_ ?_ ((bound1_16 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_17,Article169.Next75A19.mass,ordinary]

private def p1_18 : Panel := by
  refine ⟨0.08898662, 0.08898662, 0.08910726, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_18 (hn : threshold ≤ N) (he : Even N) :
    0.000003227541822 * H N < bin N 0.105 0.10596 0.08910726 := by
  refine step p1_18 hn he (a:=0.000002899570392) ?_ ?_ ?_ ((bound1_17 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_18,Article169.Next75A19.mass,ordinary]

private def p1_19 : Panel := by
  refine ⟨0.08910726, 0.08910726, 0.08922791, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_19 (hn : threshold ≤ N) (he : Even N) :
    0.000003566507062 * H N < bin N 0.105 0.10596 0.08922791 := by
  refine step p1_19 hn he (a:=0.000003227541822) ?_ ?_ ?_ ((bound1_18 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_19,Article169.Next75A19.mass,ordinary]

private def p1_20 : Panel := by
  refine ⟨0.08922791, 0.08922791, 0.08937268, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_20 (hn : threshold ≤ N) (he : Even N) :
    0.000003984375569 * H N < bin N 0.105 0.10596 0.08937268 := by
  refine step p1_20 hn he (a:=0.000003566507062) ?_ ?_ ?_ ((bound1_19 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_20,Article169.Next75A19.mass,ordinary]

private def p1_21 : Panel := by
  refine ⟨0.08937268, 0.08937268, 0.08951745, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_21 (hn : threshold ≤ N) (he : Even N) :
    0.000004414853966 * H N < bin N 0.105 0.10596 0.08951745 := by
  refine step p1_21 hn he (a:=0.000003984375569) ?_ ?_ ?_ ((bound1_20 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_21,Article169.Next75A19.mass,ordinary]

private def p1_22 : Panel := by
  refine ⟨0.08951745, 0.08951745, 0.08966222, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_22 (hn : threshold ≤ N) (he : Even N) :
    0.000004856169600 * H N < bin N 0.105 0.10596 0.08966222 := by
  refine step p1_22 hn he (a:=0.000004414853966) ?_ ?_ ?_ ((bound1_21 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_22,Article169.Next75A19.mass,ordinary]

private def p1_23 : Panel := by
  refine ⟨0.08966222, 0.08966222, 0.08980699, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_23 (hn : threshold ≤ N) (he : Even N) :
    0.000005306562648 * H N < bin N 0.105 0.10596 0.08980699 := by
  refine step p1_23 hn he (a:=0.000004856169600) ?_ ?_ ?_ ((bound1_22 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_23,Article169.Next75A19.mass,ordinary]

private def p1_24 : Panel := by
  refine ⟨0.08980699, 0.08980699, 0.08995177, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_24 (hn : threshold ≤ N) (he : Even N) :
    0.000005764317238 * H N < bin N 0.105 0.10596 0.08995177 := by
  refine step p1_24 hn he (a:=0.000005306562648) ?_ ?_ ?_ ((bound1_23 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_24,Article169.Next75A19.mass,ordinary]

private def p1_25 : Panel := by
  refine ⟨0.08995177, 0.08995177, 0.09012067, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_25 (hn : threshold ≤ N) (he : Even N) :
    0.000006303685256 * H N < bin N 0.105 0.10596 0.09012067 := by
  refine step p1_25 hn he (a:=0.000005764317238) ?_ ?_ ?_ ((bound1_24 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_25,Article169.Next75A19.mass,ordinary]

private def p1_26 : Panel := by
  refine ⟨0.09012067, 0.09012067, 0.09028957, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_26 (hn : threshold ≤ N) (he : Even N) :
    0.000006848070384 * H N < bin N 0.105 0.10596 0.09028957 := by
  refine step p1_26 hn he (a:=0.000006303685256) ?_ ?_ ?_ ((bound1_25 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_26,Article169.Next75A19.mass,ordinary]

private def p1_27 : Panel := by
  refine ⟨0.09028957, 0.09028957, 0.09045847, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_27 (hn : threshold ≤ N) (he : Even N) :
    0.000007394761968 * H N < bin N 0.105 0.10596 0.09045847 := by
  refine step p1_27 hn he (a:=0.000006848070384) ?_ ?_ ?_ ((bound1_26 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_27,Article169.Next75A19.mass,ordinary]

private def p1_28 : Panel := by
  refine ⟨0.09045847, 0.09045847, 0.09062737, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_28 (hn : threshold ≤ N) (he : Even N) :
    0.000007941072194 * H N < bin N 0.105 0.10596 0.09062737 := by
  refine step p1_28 hn he (a:=0.000007394761968) ?_ ?_ ?_ ((bound1_27 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_28,Article169.Next75A19.mass,ordinary]

private def p1_29 : Panel := by
  refine ⟨0.09062737, 0.09062737, 0.09082040, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_29 (hn : threshold ≤ N) (he : Even N) :
    0.000008560327677 * H N < bin N 0.105 0.10596 0.09082040 := by
  refine step p1_29 hn he (a:=0.000007941072194) ?_ ?_ ?_ ((bound1_28 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_29,Article169.Next75A19.mass,ordinary]

private def p1_30 : Panel := by
  refine ⟨0.09082040, 0.09082040, 0.09103756, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_30 (hn : threshold ≤ N) (he : Even N) :
    0.000009246361151 * H N < bin N 0.105 0.10596 0.09103756 := by
  refine step p1_30 hn he (a:=0.000008560327677) ?_ ?_ ?_ ((bound1_29 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_30,Article169.Next75A19.mass,ordinary]

private def p1_31 : Panel := by
  refine ⟨0.09103756, 0.09103756, 0.09125471, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_31 (hn : threshold ≤ N) (he : Even N) :
    0.000009917206790 * H N < bin N 0.105 0.10596 0.09125471 := by
  refine step p1_31 hn he (a:=0.000009246361151) ?_ ?_ ?_ ((bound1_30 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_31,Article169.Next75A19.mass,ordinary]

private def p1_32 : Panel := by
  refine ⟨0.09125471, 0.09125471, 0.09152013, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_32 (hn : threshold ≤ N) (he : Even N) :
    0.000010706789989 * H N < bin N 0.105 0.10596 0.09152013 := by
  refine step p1_32 hn he (a:=0.000009917206790) ?_ ?_ ?_ ((bound1_31 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_32,Article169.Next75A19.mass,ordinary]

private def p1_33 : Panel := by
  refine ⟨0.09152013, 0.09152013, 0.09221986, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_33 (hn : threshold ≤ N) (he : Even N) :
    0.000012554342390 * H N < bin N 0.105 0.10596 0.09221986 := by
  refine step p1_33 hn he (a:=0.000010706789989) ?_ ?_ ?_ ((bound1_32 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_33,Article169.Next75A19.mass,ordinary]

private def p1_34 : Panel := by
  refine ⟨0.09115821, 0.09221986, 0.09258179, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_34 (hn : threshold ≤ N) (he : Even N) :
    0.000013335329777 * H N < bin N 0.105 0.10596 0.09258179 := by
  refine step p1_34 hn he (a:=0.000012554342390) ?_ ?_ ?_ ((bound1_33 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_34,Article169.Next75A19.mass,ordinary]

private def p1_35 : Panel := by
  refine ⟨0.09079628, 0.09258179, 0.09294372, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_35 (hn : threshold ≤ N) (he : Even N) :
    0.000014002062517 * H N < bin N 0.105 0.10596 0.09294372 := by
  refine step p1_35 hn he (a:=0.000013335329777) ?_ ?_ ?_ ((bound1_34 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_35,Article169.Next75A19.mass,ordinary]

private def p1_36 : Panel := by
  refine ⟨0.09043435, 0.09294372, 0.09330565, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_36 (hn : threshold ≤ N) (he : Even N) :
    0.000014563501192 * H N < bin N 0.105 0.10596 0.09330565 := by
  refine step p1_36 hn he (a:=0.000014002062517) ?_ ?_ ?_ ((bound1_35 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_36,Article169.Next75A19.mass,ordinary]

private def p1_37 : Panel := by
  refine ⟨0.09007242, 0.09330565, 0.09366758, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_37 (hn : threshold ≤ N) (he : Even N) :
    0.000015028551611 * H N < bin N 0.105 0.10596 0.09366758 := by
  refine step p1_37 hn he (a:=0.000014563501192) ?_ ?_ ?_ ((bound1_36 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_37,Article169.Next75A19.mass,ordinary]

private def p1_38 : Panel := by
  refine ⟨0.08973462, 0.09366758, 0.09400538, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_38 (hn : threshold ≤ N) (he : Even N) :
    0.000015384066855 * H N < bin N 0.105 0.10596 0.09400538 := by
  refine step p1_38 hn he (a:=0.000015028551611) ?_ ?_ ?_ ((bound1_37 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_38,Article169.Next75A19.mass,ordinary]

private def p1_39 : Panel := by
  refine ⟨0.08939682, 0.09400538, 0.09434318, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_39 (hn : threshold ≤ N) (he : Even N) :
    0.000015670489069 * H N < bin N 0.105 0.10596 0.09434318 := by
  refine step p1_39 hn he (a:=0.000015384066855) ?_ ?_ ?_ ((bound1_38 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_39,Article169.Next75A19.mass,ordinary]

private def p1_40 : Panel := by
  refine ⟨0.08905902, 0.09434318, 0.09468098, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_40 (hn : threshold ≤ N) (he : Even N) :
    0.000015894934987 * H N < bin N 0.105 0.10596 0.09468098 := by
  refine step p1_40 hn he (a:=0.000015670489069) ?_ ?_ ?_ ((bound1_39 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_40,Article169.Next75A19.mass,ordinary]

private def p1_41 : Panel := by
  refine ⟨0.08872121, 0.09468098, 0.09501879, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_41 (hn : threshold ≤ N) (he : Even N) :
    0.000016064487374 * H N < bin N 0.105 0.10596 0.09501879 := by
  refine step p1_41 hn he (a:=0.000015894934987) ?_ ?_ ?_ ((bound1_40 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_41,Article169.Next75A19.mass,ordinary]

private def p1_42 : Panel := by
  refine ⟨0.08838341, 0.09501879, 0.09535659, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_42 (hn : threshold ≤ N) (he : Even N) :
    0.000016186178477 * H N < bin N 0.105 0.10596 0.09535659 := by
  refine step p1_42 hn he (a:=0.000016064487374) ?_ ?_ ?_ ((bound1_41 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_42,Article169.Next75A19.mass,ordinary]

private def p1_43 : Panel := by
  refine ⟨0.08804561, 0.09535659, 0.09569439, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_43 (hn : threshold ≤ N) (he : Even N) :
    0.000016267019091 * H N < bin N 0.105 0.10596 0.09569439 := by
  refine step p1_43 hn he (a:=0.000016186178477) ?_ ?_ ?_ ((bound1_42 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_43,Article169.Next75A19.mass,ordinary]

private def p1_44 : Panel := by
  refine ⟨0.08770781, 0.09569439, 0.09603219, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_44 (hn : threshold ≤ N) (he : Even N) :
    0.000016313978947 * H N < bin N 0.105 0.10596 0.09603219 := by
  refine step p1_44 hn he (a:=0.000016267019091) ?_ ?_ ?_ ((bound1_43 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_44,Article169.Next75A19.mass,ordinary]

private def p1_45 : Panel := by
  refine ⟨0.08737001, 0.09603219, 0.09636999, 0.105, 0.10596, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1_45 (hn : threshold ≤ N) (he : Even N) :
    0.000016333993046 * H N < bin N 0.105 0.10596 0.09636999 := by
  refine step p1_45 hn he (a:=0.000016313978947) ?_ ?_ ?_ ((bound1_44 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p1_45,Article169.Next75A19.mass,ordinary]

private theorem band1 (hn : threshold ≤ N) (he : Even N) :
    0.000016333993046 * H N < tally N 0.10596 :=
  sweep p1_45 hn (a:=0) (zero_tally N) (bound1_45 hn he) (by norm_num)

private def p2_1 : Panel := by
  refine ⟨0.08714087, 0.08714087, 0.08724954, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000020925772 * H N < bin N 0.10596 0.10692 0.08724954 := by
  refine step p2_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_1,Article169.Next75A19.mass,ordinary]

private def p2_2 : Panel := by
  refine ⟨0.08724954, 0.08724954, 0.08735822, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000061989046 * H N < bin N 0.10596 0.10692 0.08735822 := by
  refine step p2_2 hn he (a:=0.000000020925772) ?_ ?_ ?_ ((bound2_1 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_2,Article169.Next75A19.mass,ordinary]

private def p2_3 : Panel := by
  refine ⟨0.08735822, 0.08735822, 0.08746689, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000122365157 * H N < bin N 0.10596 0.10692 0.08746689 := by
  refine step p2_3 hn he (a:=0.000000061989046) ?_ ?_ ?_ ((bound2_2 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_3,Article169.Next75A19.mass,ordinary]

private def p2_4 : Panel := by
  refine ⟨0.08746689, 0.08746689, 0.08757556, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000201241638 * H N < bin N 0.10596 0.10692 0.08757556 := by
  refine step p2_4 hn he (a:=0.000000122365157) ?_ ?_ ?_ ((bound2_3 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_4,Article169.Next75A19.mass,ordinary]

private def p2_5 : Panel := by
  refine ⟨0.08757556, 0.08757556, 0.08768424, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000297817367 * H N < bin N 0.10596 0.10692 0.08768424 := by
  refine step p2_5 hn he (a:=0.000000201241638) ?_ ?_ ?_ ((bound2_4 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_5,Article169.Next75A19.mass,ordinary]

private def p2_6 : Panel := by
  refine ⟨0.08768424, 0.08768424, 0.08779291, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000411270693 * H N < bin N 0.10596 0.10692 0.08779291 := by
  refine step p2_6 hn he (a:=0.000000297817367) ?_ ?_ ?_ ((bound2_5 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_6,Article169.Next75A19.mass,ordinary]

private def p2_7 : Panel := by
  refine ⟨0.08779291, 0.08779291, 0.08790158, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000540807744 * H N < bin N 0.10596 0.10692 0.08790158 := by
  refine step p2_7 hn he (a:=0.000000411270693) ?_ ?_ ?_ ((bound2_6 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_7,Article169.Next75A19.mass,ordinary]

private def p2_8 : Panel := by
  refine ⟨0.08790158, 0.08790158, 0.08801026, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000685645027 * H N < bin N 0.10596 0.10692 0.08801026 := by
  refine step p2_8 hn he (a:=0.000000540807744) ?_ ?_ ?_ ((bound2_7 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_8,Article169.Next75A19.mass,ordinary]

private def p2_9 : Panel := by
  refine ⟨0.08801026, 0.08801026, 0.08811893, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000844965010 * H N < bin N 0.10596 0.10692 0.08811893 := by
  refine step p2_9 hn he (a:=0.000000685645027) ?_ ?_ ?_ ((bound2_8 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_9,Article169.Next75A19.mass,ordinary]

private def p2_10 : Panel := by
  refine ⟨0.08811893, 0.08811893, 0.08824934, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_10 (hn : threshold ≤ N) (he : Even N) :
    0.000001052293254 * H N < bin N 0.10596 0.10692 0.08824934 := by
  refine step p2_10 hn he (a:=0.000000844965010) ?_ ?_ ?_ ((bound2_9 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_10,Article169.Next75A19.mass,ordinary]

private def p2_11 : Panel := by
  refine ⟨0.08824934, 0.08824934, 0.08837975, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001278082843 * H N < bin N 0.10596 0.10692 0.08837975 := by
  refine step p2_11 hn he (a:=0.000001052293254) ?_ ?_ ?_ ((bound2_10 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_11,Article169.Next75A19.mass,ordinary]

private def p2_12 : Panel := by
  refine ⟨0.08837975, 0.08837975, 0.08851015, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001520970066 * H N < bin N 0.10596 0.10692 0.08851015 := by
  refine step p2_12 hn he (a:=0.000001278082843) ?_ ?_ ?_ ((bound2_11 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_12,Article169.Next75A19.mass,ordinary]

private def p2_13 : Panel := by
  refine ⟨0.08851015, 0.08851015, 0.08864056, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_13 (hn : threshold ≤ N) (he : Even N) :
    0.000001779654211 * H N < bin N 0.10596 0.10692 0.08864056 := by
  refine step p2_13 hn he (a:=0.000001520970066) ?_ ?_ ?_ ((bound2_12 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_13,Article169.Next75A19.mass,ordinary]

private def p2_14 : Panel := by
  refine ⟨0.08864056, 0.08864056, 0.08877097, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_14 (hn : threshold ≤ N) (he : Even N) :
    0.000002052790396 * H N < bin N 0.10596 0.10692 0.08877097 := by
  refine step p2_14 hn he (a:=0.000001779654211) ?_ ?_ ?_ ((bound2_13 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_14,Article169.Next75A19.mass,ordinary]

private def p2_15 : Panel := by
  refine ⟨0.08877097, 0.08877097, 0.08890138, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_15 (hn : threshold ≤ N) (he : Even N) :
    0.000002339059621 * H N < bin N 0.10596 0.10692 0.08890138 := by
  refine step p2_15 hn he (a:=0.000002052790396) ?_ ?_ ?_ ((bound2_14 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_15,Article169.Next75A19.mass,ordinary]

private def p2_16 : Panel := by
  refine ⟨0.08890138, 0.08890138, 0.08903179, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_16 (hn : threshold ≤ N) (he : Even N) :
    0.000002637151519 * H N < bin N 0.10596 0.10692 0.08903179 := by
  refine step p2_16 hn he (a:=0.000002339059621) ?_ ?_ ?_ ((bound2_15 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_16,Article169.Next75A19.mass,ordinary]

private def p2_17 : Panel := by
  refine ⟨0.08903179, 0.08903179, 0.08918393, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_17 (hn : threshold ≤ N) (he : Even N) :
    0.000002996528736 * H N < bin N 0.10596 0.10692 0.08918393 := by
  refine step p2_17 hn he (a:=0.000002637151519) ?_ ?_ ?_ ((bound2_16 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_17,Article169.Next75A19.mass,ordinary]

private def p2_18 : Panel := by
  refine ⟨0.08918393, 0.08918393, 0.08933607, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_18 (hn : threshold ≤ N) (he : Even N) :
    0.000003368272046 * H N < bin N 0.10596 0.10692 0.08933607 := by
  refine step p2_18 hn he (a:=0.000002996528736) ?_ ?_ ?_ ((bound2_17 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_18,Article169.Next75A19.mass,ordinary]

private def p2_19 : Panel := by
  refine ⟨0.08933607, 0.08933607, 0.08948821, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_19 (hn : threshold ≤ N) (he : Even N) :
    0.000003750344129 * H N < bin N 0.10596 0.10692 0.08948821 := by
  refine step p2_19 hn he (a:=0.000003368272046) ?_ ?_ ?_ ((bound2_18 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_19,Article169.Next75A19.mass,ordinary]

private def p2_20 : Panel := by
  refine ⟨0.08948821, 0.08948821, 0.08964036, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_20 (hn : threshold ≤ N) (he : Even N) :
    0.000004140748488 * H N < bin N 0.10596 0.10692 0.08964036 := by
  refine step p2_20 hn he (a:=0.000003750344129) ?_ ?_ ?_ ((bound2_19 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_20,Article169.Next75A19.mass,ordinary]

private def p2_21 : Panel := by
  refine ⟨0.08964036, 0.08964036, 0.08979250, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_21 (hn : threshold ≤ N) (he : Even N) :
    0.000004537428510 * H N < bin N 0.10596 0.10692 0.08979250 := by
  refine step p2_21 hn he (a:=0.000004140748488) ?_ ?_ ?_ ((bound2_20 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_21,Article169.Next75A19.mass,ordinary]

private def p2_22 : Panel := by
  refine ⟨0.08979250, 0.08979250, 0.08996638, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_22 (hn : threshold ≤ N) (he : Even N) :
    0.000004994699423 * H N < bin N 0.10596 0.10692 0.08996638 := by
  refine step p2_22 hn he (a:=0.000004537428510) ?_ ?_ ?_ ((bound2_21 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_22,Article169.Next75A19.mass,ordinary]

private def p2_23 : Panel := by
  refine ⟨0.08996638, 0.08996638, 0.09014025, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_23 (hn : threshold ≤ N) (he : Even N) :
    0.000005454750811 * H N < bin N 0.10596 0.10692 0.09014025 := by
  refine step p2_23 hn he (a:=0.000004994699423) ?_ ?_ ?_ ((bound2_22 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_23,Article169.Next75A19.mass,ordinary]

private def p2_24 : Panel := by
  refine ⟨0.09014025, 0.09014025, 0.09033586, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_24 (hn : threshold ≤ N) (he : Even N) :
    0.000005970917899 * H N < bin N 0.10596 0.10692 0.09033586 := by
  refine step p2_24 hn he (a:=0.000005454750811) ?_ ?_ ?_ ((bound2_23 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_24,Article169.Next75A19.mass,ordinary]

private def p2_25 : Panel := by
  refine ⟨0.09033586, 0.09033586, 0.09055321, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_25 (hn : threshold ≤ N) (he : Even N) :
    0.000006538381444 * H N < bin N 0.10596 0.10692 0.09055321 := by
  refine step p2_25 hn he (a:=0.000005970917899) ?_ ?_ ?_ ((bound2_24 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_25,Article169.Next75A19.mass,ordinary]

private def p2_26 : Panel := by
  refine ⟨0.09055321, 0.09055321, 0.09079229, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_26 (hn : threshold ≤ N) (he : Even N) :
    0.000007149297369 * H N < bin N 0.10596 0.10692 0.09079229 := by
  refine step p2_26 hn he (a:=0.000006538381444) ?_ ?_ ?_ ((bound2_25 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_26,Article169.Next75A19.mass,ordinary]

private def p2_27 : Panel := by
  refine ⟨0.09079229, 0.09079229, 0.09105311, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_27 (hn : threshold ≤ N) (he : Even N) :
    0.000007792112837 * H N < bin N 0.10596 0.10692 0.09105311 := by
  refine step p2_27 hn he (a:=0.000007149297369) ?_ ?_ ?_ ((bound2_26 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_27,Article169.Next75A19.mass,ordinary]

private def p2_28 : Panel := by
  refine ⟨0.09105311, 0.09105311, 0.09172688, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_28 (hn : threshold ≤ N) (he : Even N) :
    0.000009263254522 * H N < bin N 0.10596 0.10692 0.09172688 := by
  refine step p2_28 hn he (a:=0.000007792112837) ?_ ?_ ?_ ((bound2_27 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_28,Article169.Next75A19.mass,ordinary]

private def p2_29 : Panel := by
  refine ⟨0.09070536, 0.09172688, 0.09207464, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_29 (hn : threshold ≤ N) (he : Even N) :
    0.000009876800136 * H N < bin N 0.10596 0.10692 0.09207464 := by
  refine step p2_29 hn he (a:=0.000009263254522) ?_ ?_ ?_ ((bound2_28 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_29,Article169.Next75A19.mass,ordinary]

private def p2_30 : Panel := by
  refine ⟨0.09035761, 0.09207464, 0.09242239, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_30 (hn : threshold ≤ N) (he : Even N) :
    0.000010395048172 * H N < bin N 0.10596 0.10692 0.09242239 := by
  refine step p2_30 hn he (a:=0.000009876800136) ?_ ?_ ?_ ((bound2_29 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_30,Article169.Next75A19.mass,ordinary]

private def p2_31 : Panel := by
  refine ⟨0.09000985, 0.09242239, 0.09277015, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_31 (hn : threshold ≤ N) (he : Even N) :
    0.000010825933982 * H N < bin N 0.10596 0.10692 0.09277015 := by
  refine step p2_31 hn he (a:=0.000010395048172) ?_ ?_ ?_ ((bound2_30 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_31,Article169.Next75A19.mass,ordinary]

private def p2_32 : Panel := by
  refine ⟨0.08966210, 0.09277015, 0.09311790, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_32 (hn : threshold ≤ N) (he : Even N) :
    0.000011177292636 * H N < bin N 0.10596 0.10692 0.09311790 := by
  refine step p2_32 hn he (a:=0.000010825933982) ?_ ?_ ?_ ((bound2_31 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_32,Article169.Next75A19.mass,ordinary]

private def p2_33 : Panel := by
  refine ⟨0.08931435, 0.09311790, 0.09346565, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_33 (hn : threshold ≤ N) (he : Even N) :
    0.000011456951194 * H N < bin N 0.10596 0.10692 0.09346565 := by
  refine step p2_33 hn he (a:=0.000011177292636) ?_ ?_ ?_ ((bound2_32 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_33,Article169.Next75A19.mass,ordinary]

private def p2_34 : Panel := by
  refine ⟨0.08898833, 0.09346565, 0.09379167, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_34 (hn : threshold ≤ N) (he : Even N) :
    0.000011661467501 * H N < bin N 0.10596 0.10692 0.09379167 := by
  refine step p2_34 hn he (a:=0.000011456951194) ?_ ?_ ?_ ((bound2_33 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_34,Article169.Next75A19.mass,ordinary]

private def p2_35 : Panel := by
  refine ⟨0.08866231, 0.09379167, 0.09411769, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_35 (hn : threshold ≤ N) (he : Even N) :
    0.000011816162824 * H N < bin N 0.10596 0.10692 0.09411769 := by
  refine step p2_35 hn he (a:=0.000011661467501) ?_ ?_ ?_ ((bound2_34 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_35,Article169.Next75A19.mass,ordinary]

private def p2_36 : Panel := by
  refine ⟨0.08833629, 0.09411769, 0.09444371, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_36 (hn : threshold ≤ N) (he : Even N) :
    0.000011927371251 * H N < bin N 0.10596 0.10692 0.09444371 := by
  refine step p2_36 hn he (a:=0.000011816162824) ?_ ?_ ?_ ((bound2_35 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_36,Article169.Next75A19.mass,ordinary]

private def p2_37 : Panel := by
  refine ⟨0.08801027, 0.09444371, 0.09476973, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_37 (hn : threshold ≤ N) (he : Even N) :
    0.000012001394739 * H N < bin N 0.10596 0.10692 0.09476973 := by
  refine step p2_37 hn he (a:=0.000011927371251) ?_ ?_ ?_ ((bound2_36 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_37,Article169.Next75A19.mass,ordinary]

private def p2_38 : Panel := by
  refine ⟨0.08768425, 0.09476973, 0.09509575, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_38 (hn : threshold ≤ N) (he : Even N) :
    0.000012044503802 * H N < bin N 0.10596 0.10692 0.09509575 := by
  refine step p2_38 hn he (a:=0.000012001394739) ?_ ?_ ?_ ((bound2_37 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_38,Article169.Next75A19.mass,ordinary]

private def p2_39 : Panel := by
  refine ⟨0.08735823, 0.09509575, 0.09542177, 0.10596, 0.10692, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2_39 (hn : threshold ≤ N) (he : Even N) :
    0.000012062938192 * H N < bin N 0.10596 0.10692 0.09542177 := by
  refine step p2_39 hn he (a:=0.000012044503802) ?_ ?_ ?_ ((bound2_38 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p2_39,Article169.Next75A19.mass,ordinary]

private theorem band2 (hn : threshold ≤ N) (he : Even N) :
    0.000028396931238 * H N < tally N 0.10692 :=
  sweep p2_39 hn (a:=0.000016333993046) ((band1 hn he).le) (bound2_39 hn he) (by norm_num)

private def p3_1 : Panel := by
  refine ⟨0.08714824, 0.08714824, 0.08726428, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000021125379 * H N < bin N 0.10692 0.10788 0.08726428 := by
  refine step p3_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_1,Article169.Next75A19.mass,ordinary]

private def p3_2 : Panel := by
  refine ⟨0.08726428, 0.08726428, 0.08738033, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000062427794 * H N < bin N 0.10692 0.10788 0.08738033 := by
  refine step p3_2 hn he (a:=0.000000021125379) ?_ ?_ ?_ ((bound3_1 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_2,Article169.Next75A19.mass,ordinary]

private def p3_3 : Panel := by
  refine ⟨0.08738033, 0.08738033, 0.08749637, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000122924318 * H N < bin N 0.10692 0.10788 0.08749637 := by
  refine step p3_3 hn he (a:=0.000000062427794) ?_ ?_ ?_ ((bound3_2 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_3,Article169.Next75A19.mass,ordinary]

private def p3_4 : Panel := by
  refine ⟨0.08749637, 0.08749637, 0.08761242, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000201651774 * H N < bin N 0.10692 0.10788 0.08761242 := by
  refine step p3_4 hn he (a:=0.000000122924318) ?_ ?_ ?_ ((bound3_3 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_4,Article169.Next75A19.mass,ordinary]

private def p3_5 : Panel := by
  refine ⟨0.08761242, 0.08761242, 0.08772846, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000297632092 * H N < bin N 0.10692 0.10788 0.08772846 := by
  refine step p3_5 hn he (a:=0.000000201651774) ?_ ?_ ?_ ((bound3_4 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_5,Article169.Next75A19.mass,ordinary]

private def p3_6 : Panel := by
  refine ⟨0.08772846, 0.08772846, 0.08784450, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000409910078 * H N < bin N 0.10692 0.10788 0.08784450 := by
  refine step p3_6 hn he (a:=0.000000297632092) ?_ ?_ ?_ ((bound3_5 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_6,Article169.Next75A19.mass,ordinary]

private def p3_7 : Panel := by
  refine ⟨0.08784450, 0.08784450, 0.08796055, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000537541861 * H N < bin N 0.10692 0.10788 0.08796055 := by
  refine step p3_7 hn he (a:=0.000000409910078) ?_ ?_ ?_ ((bound3_6 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_7,Article169.Next75A19.mass,ordinary]

private def p3_8 : Panel := by
  refine ⟨0.08796055, 0.08796055, 0.08807659, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000679557646 * H N < bin N 0.10692 0.10788 0.08807659 := by
  refine step p3_8 hn he (a:=0.000000537541861) ?_ ?_ ?_ ((bound3_7 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_8,Article169.Next75A19.mass,ordinary]

private def p3_9 : Panel := by
  refine ⟨0.08807659, 0.08807659, 0.08821198, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000860674348 * H N < bin N 0.10692 0.10788 0.08821198 := by
  refine step p3_9 hn he (a:=0.000000679557646) ?_ ?_ ?_ ((bound3_8 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_9,Article169.Next75A19.mass,ordinary]

private def p3_10 : Panel := by
  refine ⟨0.08821198, 0.08821198, 0.08834736, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_10 (hn : threshold ≤ N) (he : Even N) :
    0.000001058668444 * H N < bin N 0.10692 0.10788 0.08834736 := by
  refine step p3_10 hn he (a:=0.000000860674348) ?_ ?_ ?_ ((bound3_9 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_10,Article169.Next75A19.mass,ordinary]

private def p3_11 : Panel := by
  refine ⟨0.08834736, 0.08834736, 0.08848274, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001272072654 * H N < bin N 0.10692 0.10788 0.08848274 := by
  refine step p3_11 hn he (a:=0.000001058668444) ?_ ?_ ?_ ((bound3_10 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_11,Article169.Next75A19.mass,ordinary]

private def p3_12 : Panel := by
  refine ⟨0.08848274, 0.08848274, 0.08861813, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001499434445 * H N < bin N 0.10692 0.10788 0.08861813 := by
  refine step p3_12 hn he (a:=0.000001272072654) ?_ ?_ ?_ ((bound3_11 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_12,Article169.Next75A19.mass,ordinary]

private def p3_13 : Panel := by
  refine ⟨0.08861813, 0.08861813, 0.08875351, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_13 (hn : threshold ≤ N) (he : Even N) :
    0.000001739262370 * H N < bin N 0.10692 0.10788 0.08875351 := by
  refine step p3_13 hn he (a:=0.000001499434445) ?_ ?_ ?_ ((bound3_12 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_13,Article169.Next75A19.mass,ordinary]

private def p3_14 : Panel := by
  refine ⟨0.08875351, 0.08875351, 0.08888890, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_14 (hn : threshold ≤ N) (he : Even N) :
    0.000001990141171 * H N < bin N 0.10692 0.10788 0.08888890 := by
  refine step p3_14 hn he (a:=0.000001739262370) ?_ ?_ ?_ ((bound3_13 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_14,Article169.Next75A19.mass,ordinary]

private def p3_15 : Panel := by
  refine ⟨0.08888890, 0.08888890, 0.08904362, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_15 (hn : threshold ≤ N) (he : Even N) :
    0.000002287257408 * H N < bin N 0.10692 0.10788 0.08904362 := by
  refine step p3_15 hn he (a:=0.000001990141171) ?_ ?_ ?_ ((bound3_14 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_15,Article169.Next75A19.mass,ordinary]

private def p3_16 : Panel := by
  refine ⟨0.08904362, 0.08904362, 0.08919835, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_16 (hn : threshold ≤ N) (he : Even N) :
    0.000002594880444 * H N < bin N 0.10692 0.10788 0.08919835 := by
  refine step p3_16 hn he (a:=0.000002287257408) ?_ ?_ ?_ ((bound3_15 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_16,Article169.Next75A19.mass,ordinary]

private def p3_17 : Panel := by
  refine ⟨0.08919835, 0.08919835, 0.08935307, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_17 (hn : threshold ≤ N) (he : Even N) :
    0.000002910854792 * H N < bin N 0.10692 0.10788 0.08935307 := by
  refine step p3_17 hn he (a:=0.000002594880444) ?_ ?_ ?_ ((bound3_16 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_17,Article169.Next75A19.mass,ordinary]

private def p3_18 : Panel := by
  refine ⟨0.08935307, 0.08935307, 0.08952714, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_18 (hn : threshold ≤ N) (he : Even N) :
    0.000003272641955 * H N < bin N 0.10692 0.10788 0.08952714 := by
  refine step p3_18 hn he (a:=0.000002910854792) ?_ ?_ ?_ ((bound3_17 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_18,Article169.Next75A19.mass,ordinary]

private def p3_19 : Panel := by
  refine ⟨0.08952714, 0.08952714, 0.08970121, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_19 (hn : threshold ≤ N) (he : Even N) :
    0.000003639511011 * H N < bin N 0.10692 0.10788 0.08970121 := by
  refine step p3_19 hn he (a:=0.000003272641955) ?_ ?_ ?_ ((bound3_18 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_19,Article169.Next75A19.mass,ordinary]

private def p3_20 : Panel := by
  refine ⟨0.08970121, 0.08970121, 0.08989461, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_20 (hn : threshold ≤ N) (he : Even N) :
    0.000004048540014 * H N < bin N 0.10692 0.10788 0.08989461 := by
  refine step p3_20 hn he (a:=0.000003639511011) ?_ ?_ ?_ ((bound3_19 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_20,Article169.Next75A19.mass,ordinary]

private def p3_21 : Panel := by
  refine ⟨0.08989461, 0.08989461, 0.09008802, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_21 (hn : threshold ≤ N) (he : Even N) :
    0.000004456371243 * H N < bin N 0.10692 0.10788 0.09008802 := by
  refine step p3_21 hn he (a:=0.000004048540014) ?_ ?_ ?_ ((bound3_20 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_21,Article169.Next75A19.mass,ordinary]

private def p3_22 : Panel := by
  refine ⟨0.09008802, 0.09008802, 0.09032011, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_22 (hn : threshold ≤ N) (he : Even N) :
    0.000004936947643 * H N < bin N 0.10692 0.10788 0.09032011 := by
  refine step p3_22 hn he (a:=0.000004456371243) ?_ ?_ ?_ ((bound3_21 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_22,Article169.Next75A19.mass,ordinary]

private def p3_23 : Panel := by
  refine ⟨0.09032011, 0.09032011, 0.09057153, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_23 (hn : threshold ≤ N) (he : Even N) :
    0.000005441051281 * H N < bin N 0.10692 0.10788 0.09057153 := by
  refine step p3_23 hn he (a:=0.000004936947643) ?_ ?_ ?_ ((bound3_22 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_23,Article169.Next75A19.mass,ordinary]

private def p3_24 : Panel := by
  refine ⟨0.09057153, 0.09057153, 0.09124846, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_24 (hn : threshold ≤ N) (he : Even N) :
    0.000006637170093 * H N < bin N 0.10692 0.10788 0.09124846 := by
  refine step p3_24 hn he (a:=0.000005441051281) ?_ ?_ ?_ ((bound3_23 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_24,Article169.Next75A19.mass,ordinary]

private def p3_25 : Panel := by
  refine ⟨0.09020407, 0.09124846, 0.09161593, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_25 (hn : threshold ≤ N) (he : Even N) :
    0.000007145882309 * H N < bin N 0.10692 0.10788 0.09161593 := by
  refine step p3_25 hn he (a:=0.000006637170093) ?_ ?_ ?_ ((bound3_24 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_25,Article169.Next75A19.mass,ordinary]

private def p3_26 : Panel := by
  refine ⟨0.08983660, 0.09161593, 0.09198340, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_26 (hn : threshold ≤ N) (he : Even N) :
    0.000007560752904 * H N < bin N 0.10692 0.10788 0.09198340 := by
  refine step p3_26 hn he (a:=0.000007145882309) ?_ ?_ ?_ ((bound3_25 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_26,Article169.Next75A19.mass,ordinary]

private def p3_27 : Panel := by
  refine ⟨0.08946913, 0.09198340, 0.09235087, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_27 (hn : threshold ≤ N) (he : Even N) :
    0.000007891051155 * H N < bin N 0.10692 0.10788 0.09235087 := by
  refine step p3_27 hn he (a:=0.000007560752904) ?_ ?_ ?_ ((bound3_26 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_27,Article169.Next75A19.mass,ordinary]

private def p3_28 : Panel := by
  refine ⟨0.08912100, 0.09235087, 0.09269900, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_28 (hn : threshold ≤ N) (he : Even N) :
    0.000008134826079 * H N < bin N 0.10692 0.10788 0.09269900 := by
  refine step p3_28 hn he (a:=0.000007891051155) ?_ ?_ ?_ ((bound3_27 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_28,Article169.Next75A19.mass,ordinary]

private def p3_29 : Panel := by
  refine ⟨0.08877286, 0.09269900, 0.09304714, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_29 (hn : threshold ≤ N) (he : Even N) :
    0.000008318757493 * H N < bin N 0.10692 0.10788 0.09304714 := by
  refine step p3_29 hn he (a:=0.000008134826079) ?_ ?_ ?_ ((bound3_28 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_29,Article169.Next75A19.mass,ordinary]

private def p3_30 : Panel := by
  refine ⟨0.08842473, 0.09304714, 0.09339527, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_30 (hn : threshold ≤ N) (he : Even N) :
    0.000008450577428 * H N < bin N 0.10692 0.10788 0.09339527 := by
  refine step p3_30 hn he (a:=0.000008318757493) ?_ ?_ ?_ ((bound3_29 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_30,Article169.Next75A19.mass,ordinary]

private def p3_31 : Panel := by
  refine ⟨0.08807660, 0.09339527, 0.09374340, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_31 (hn : threshold ≤ N) (he : Even N) :
    0.000008537990525 * H N < bin N 0.10692 0.10788 0.09374340 := by
  refine step p3_31 hn he (a:=0.000008450577428) ?_ ?_ ?_ ((bound3_30 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_31,Article169.Next75A19.mass,ordinary]

private def p3_32 : Panel := by
  refine ⟨0.08772847, 0.09374340, 0.09409153, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_32 (hn : threshold ≤ N) (he : Even N) :
    0.000008588653507 * H N < bin N 0.10692 0.10788 0.09409153 := by
  refine step p3_32 hn he (a:=0.000008537990525) ?_ ?_ ?_ ((bound3_31 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_32,Article169.Next75A19.mass,ordinary]

private def p3_33 : Panel := by
  refine ⟨0.08738034, 0.09409153, 0.09443966, 0.10692, 0.10788, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3_33 (hn : threshold ≤ N) (he : Even N) :
    0.000008610181981 * H N < bin N 0.10692 0.10788 0.09443966 := by
  refine step p3_33 hn he (a:=0.000008588653507) ?_ ?_ ?_ ((bound3_32 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p3_33,Article169.Next75A19.mass,ordinary]

private theorem band3 (hn : threshold ≤ N) (he : Even N) :
    0.000037007113219 * H N < tally N 0.10788 :=
  sweep p3_33 hn (a:=0.000028396931238) ((band2 hn he).le) (bound3_33 hn he) (by norm_num)

private def p4_1 : Panel := by
  refine ⟨0.08715082, 0.08715082, 0.08726945, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000019295067 * H N < bin N 0.10788 0.10884 0.08726945 := by
  refine step p4_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_1,Article169.Next75A19.mass,ordinary]

private def p4_2 : Panel := by
  refine ⟨0.08726945, 0.08726945, 0.08738808, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000056887603 * H N < bin N 0.10788 0.10884 0.08738808 := by
  refine step p4_2 hn he (a:=0.000000019295067) ?_ ?_ ?_ ((bound4_1 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_2,Article169.Next75A19.mass,ordinary]

private def p4_3 : Panel := by
  refine ⟨0.08738808, 0.08738808, 0.08750670, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000111748619 * H N < bin N 0.10788 0.10884 0.08750670 := by
  refine step p4_3 hn he (a:=0.000000056887603) ?_ ?_ ?_ ((bound4_2 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_3,Article169.Next75A19.mass,ordinary]

private def p4_4 : Panel := by
  refine ⟨0.08750670, 0.08750670, 0.08762533, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000182867700 * H N < bin N 0.10788 0.10884 0.08762533 := by
  refine step p4_4 hn he (a:=0.000000111748619) ?_ ?_ ?_ ((bound4_3 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_4,Article169.Next75A19.mass,ordinary]

private def p4_5 : Panel := by
  refine ⟨0.08762533, 0.08762533, 0.08774396, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000269229526 * H N < bin N 0.10788 0.10884 0.08774396 := by
  refine step p4_5 hn he (a:=0.000000182867700) ?_ ?_ ?_ ((bound4_4 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_5,Article169.Next75A19.mass,ordinary]

private def p4_6 : Panel := by
  refine ⟨0.08774396, 0.08774396, 0.08787953, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000384032462 * H N < bin N 0.10788 0.10884 0.08787953 := by
  refine step p4_6 hn he (a:=0.000000269229526) ?_ ?_ ?_ ((bound4_5 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_6,Article169.Next75A19.mass,ordinary]

private def p4_7 : Panel := by
  refine ⟨0.08787953, 0.08787953, 0.08801510, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000515998824 * H N < bin N 0.10788 0.10884 0.08801510 := by
  refine step p4_7 hn he (a:=0.000000384032462) ?_ ?_ ?_ ((bound4_6 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_7,Article169.Next75A19.mass,ordinary]

private def p4_8 : Panel := by
  refine ⟨0.08801510, 0.08801510, 0.08815067, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000663646575 * H N < bin N 0.10788 0.10884 0.08815067 := by
  refine step p4_8 hn he (a:=0.000000515998824) ?_ ?_ ?_ ((bound4_7 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_8,Article169.Next75A19.mass,ordinary]

private def p4_9 : Panel := by
  refine ⟨0.08815067, 0.08815067, 0.08828625, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000825515611 * H N < bin N 0.10788 0.10884 0.08828625 := by
  refine step p4_9 hn he (a:=0.000000663646575) ?_ ?_ ?_ ((bound4_8 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_9,Article169.Next75A19.mass,ordinary]

private def p4_10 : Panel := by
  refine ⟨0.08828625, 0.08828625, 0.08843877, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_10 (hn : threshold ≤ N) (he : Even N) :
    0.000001021634312 * H N < bin N 0.10788 0.10884 0.08843877 := by
  refine step p4_10 hn he (a:=0.000000825515611) ?_ ?_ ?_ ((bound4_9 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_10,Article169.Next75A19.mass,ordinary]

private def p4_11 : Panel := by
  refine ⟨0.08843877, 0.08843877, 0.08859129, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001231898324 * H N < bin N 0.10788 0.10884 0.08859129 := by
  refine step p4_11 hn he (a:=0.000001021634312) ?_ ?_ ?_ ((bound4_10 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_11,Article169.Next75A19.mass,ordinary]

private def p4_12 : Panel := by
  refine ⟨0.08859129, 0.08859129, 0.08874381, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001454256641 * H N < bin N 0.10788 0.10884 0.08874381 := by
  refine step p4_12 hn he (a:=0.000001231898324) ?_ ?_ ?_ ((bound4_11 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_12,Article169.Next75A19.mass,ordinary]

private def p4_13 : Panel := by
  refine ⟨0.08874381, 0.08874381, 0.08889633, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_13 (hn : threshold ≤ N) (he : Even N) :
    0.000001686674026 * H N < bin N 0.10788 0.10884 0.08889633 := by
  refine step p4_13 hn he (a:=0.000001454256641) ?_ ?_ ?_ ((bound4_12 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_13,Article169.Next75A19.mass,ordinary]

private def p4_14 : Panel := by
  refine ⟨0.08889633, 0.08889633, 0.08906579, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_14 (hn : threshold ≤ N) (he : Even N) :
    0.000001953321373 * H N < bin N 0.10788 0.10884 0.08906579 := by
  refine step p4_14 hn he (a:=0.000001686674026) ?_ ?_ ?_ ((bound4_13 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_14,Article169.Next75A19.mass,ordinary]

private def p4_15 : Panel := by
  refine ⟨0.08906579, 0.08906579, 0.08923526, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_15 (hn : threshold ≤ N) (he : Even N) :
    0.000002227254379 * H N < bin N 0.10788 0.10884 0.08923526 := by
  refine step p4_15 hn he (a:=0.000001953321373) ?_ ?_ ?_ ((bound4_14 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_15,Article169.Next75A19.mass,ordinary]

private def p4_16 : Panel := by
  refine ⟨0.08923526, 0.08923526, 0.08942167, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_16 (hn : threshold ≤ N) (he : Even N) :
    0.000002532904190 * H N < bin N 0.10788 0.10884 0.08942167 := by
  refine step p4_16 hn he (a:=0.000002227254379) ?_ ?_ ?_ ((bound4_15 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_16,Article169.Next75A19.mass,ordinary]

private def p4_17 : Panel := by
  refine ⟨0.08942167, 0.08942167, 0.08962503, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_17 (hn : threshold ≤ N) (he : Even N) :
    0.000002867762432 * H N < bin N 0.10788 0.10884 0.08962503 := by
  refine step p4_17 hn he (a:=0.000002532904190) ?_ ?_ ?_ ((bound4_16 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_17,Article169.Next75A19.mass,ordinary]

private def p4_18 : Panel := by
  refine ⟨0.08962503, 0.08962503, 0.08984534, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_18 (hn : threshold ≤ N) (he : Even N) :
    0.000003227349573 * H N < bin N 0.10788 0.10884 0.08984534 := by
  refine step p4_18 hn he (a:=0.000002867762432) ?_ ?_ ?_ ((bound4_17 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_18,Article169.Next75A19.mass,ordinary]

private def p4_19 : Panel := by
  refine ⟨0.08984534, 0.08984534, 0.09009954, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_19 (hn : threshold ≤ N) (he : Even N) :
    0.000003630609177 * H N < bin N 0.10788 0.10884 0.09009954 := by
  refine step p4_19 hn he (a:=0.000003227349573) ?_ ?_ ?_ ((bound4_18 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_19,Article169.Next75A19.mass,ordinary]

private def p4_20 : Panel := by
  refine ⟨0.09009954, 0.09009954, 0.09076045, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_20 (hn : threshold ≤ N) (he : Even N) :
    0.000004552404255 * H N < bin N 0.10788 0.10884 0.09076045 := by
  refine step p4_20 hn he (a:=0.000003630609177) ?_ ?_ ?_ ((bound4_19 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_20,Article169.Next75A19.mass,ordinary]

private def p4_21 : Panel := by
  refine ⟨0.08974367, 0.09076045, 0.09111633, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_21 (hn : threshold ≤ N) (he : Even N) :
    0.000004932209644 * H N < bin N 0.10788 0.10884 0.09111633 := by
  refine step p4_21 hn he (a:=0.000004552404255) ?_ ?_ ?_ ((bound4_20 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_21,Article169.Next75A19.mass,ordinary]

private def p4_22 : Panel := by
  refine ⟨0.08940473, 0.09111633, 0.09145527, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_22 (hn : threshold ≤ N) (he : Even N) :
    0.000005222418391 * H N < bin N 0.10788 0.10884 0.09145527 := by
  refine step p4_22 hn he (a:=0.000004932209644) ?_ ?_ ?_ ((bound4_21 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_22,Article169.Next75A19.mass,ordinary]

private def p4_23 : Panel := by
  refine ⟨0.08906580, 0.09145527, 0.09179420, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_23 (hn : threshold ≤ N) (he : Even N) :
    0.000005449774454 * H N < bin N 0.10788 0.10884 0.09179420 := by
  refine step p4_23 hn he (a:=0.000005222418391) ?_ ?_ ?_ ((bound4_22 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_23,Article169.Next75A19.mass,ordinary]

private def p4_24 : Panel := by
  refine ⟨0.08872687, 0.09179420, 0.09213313, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_24 (hn : threshold ≤ N) (he : Even N) :
    0.000005621480290 * H N < bin N 0.10788 0.10884 0.09213313 := by
  refine step p4_24 hn he (a:=0.000005449774454) ?_ ?_ ?_ ((bound4_23 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_24,Article169.Next75A19.mass,ordinary]

private def p4_25 : Panel := by
  refine ⟨0.08838794, 0.09213313, 0.09247206, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_25 (hn : threshold ≤ N) (he : Even N) :
    0.000005744688683 * H N < bin N 0.10788 0.10884 0.09247206 := by
  refine step p4_25 hn he (a:=0.000005621480290) ?_ ?_ ?_ ((bound4_24 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_25,Article169.Next75A19.mass,ordinary]

private def p4_26 : Panel := by
  refine ⟨0.08804900, 0.09247206, 0.09281100, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_26 (hn : threshold ≤ N) (he : Even N) :
    0.000005826514545 * H N < bin N 0.10788 0.10884 0.09281100 := by
  refine step p4_26 hn he (a:=0.000005744688683) ?_ ?_ ?_ ((bound4_25 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_26,Article169.Next75A19.mass,ordinary]

private def p4_27 : Panel := by
  refine ⟨0.08771007, 0.09281100, 0.09314993, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_27 (hn : threshold ≤ N) (he : Even N) :
    0.000005874028443 * H N < bin N 0.10788 0.10884 0.09314993 := by
  refine step p4_27 hn he (a:=0.000005826514545) ?_ ?_ ?_ ((bound4_26 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_27,Article169.Next75A19.mass,ordinary]

private def p4_28 : Panel := by
  refine ⟨0.08737114, 0.09314993, 0.09348886, 0.10788, 0.10884, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4_28 (hn : threshold ≤ N) (he : Even N) :
    0.000005894270059 * H N < bin N 0.10788 0.10884 0.09348886 := by
  refine step p4_28 hn he (a:=0.000005874028443) ?_ ?_ ?_ ((bound4_27 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p4_28,Article169.Next75A19.mass,ordinary]

private theorem band4 (hn : threshold ≤ N) (he : Even N) :
    0.000042901383278 * H N < tally N 0.10884 :=
  sweep p4_28 hn (a:=0.000037007113219) ((band3 hn he).le) (bound4_28 hn he) (by norm_num)

private def p5_1 : Panel := by
  refine ⟨0.08714862, 0.08714862, 0.08727959, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000017954083 * H N < bin N 0.10884 0.1098 0.08727959 := by
  refine step p5_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_1,Article169.Next75A19.mass,ordinary]

private def p5_2 : Panel := by
  refine ⟨0.08727959, 0.08727959, 0.08741056, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000054856626 * H N < bin N 0.10884 0.1098 0.08741056 := by
  refine step p5_2 hn he (a:=0.000000017954083) ?_ ?_ ?_ ((bound5_1 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_2,Article169.Next75A19.mass,ordinary]

private def p5_3 : Panel := by
  refine ⟨0.08741056, 0.08741056, 0.08754154, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000109360165 * H N < bin N 0.10884 0.1098 0.08754154 := by
  refine step p5_3 hn he (a:=0.000000054856626) ?_ ?_ ?_ ((bound5_2 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_3,Article169.Next75A19.mass,ordinary]

private def p5_4 : Panel := by
  refine ⟨0.08754154, 0.08754154, 0.08767251, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000180115054 * H N < bin N 0.10884 0.1098 0.08767251 := by
  refine step p5_4 hn he (a:=0.000000109360165) ?_ ?_ ?_ ((bound5_3 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_4,Article169.Next75A19.mass,ordinary]

private def p5_5 : Panel := by
  refine ⟨0.08767251, 0.08767251, 0.08781804, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000275183645 * H N < bin N 0.10884 0.1098 0.08781804 := by
  refine step p5_5 hn he (a:=0.000000180115054) ?_ ?_ ?_ ((bound5_4 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_5,Article169.Next75A19.mass,ordinary]

private def p5_6 : Panel := by
  refine ⟨0.08781804, 0.08781804, 0.08796356, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000386910864 * H N < bin N 0.10884 0.1098 0.08796356 := by
  refine step p5_6 hn he (a:=0.000000275183645) ?_ ?_ ?_ ((bound5_5 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_6,Article169.Next75A19.mass,ordinary]

private def p5_7 : Panel := by
  refine ⟨0.08796356, 0.08796356, 0.08810909, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000513506926 * H N < bin N 0.10884 0.1098 0.08810909 := by
  refine step p5_7 hn he (a:=0.000000386910864) ?_ ?_ ?_ ((bound5_6 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_7,Article169.Next75A19.mass,ordinary]

private def p5_8 : Panel := by
  refine ⟨0.08810909, 0.08810909, 0.08825462, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000653174669 * H N < bin N 0.10884 0.1098 0.08825462 := by
  refine step p5_8 hn he (a:=0.000000513506926) ?_ ?_ ?_ ((bound5_7 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_8,Article169.Next75A19.mass,ordinary]

private def p5_9 : Panel := by
  refine ⟨0.08825462, 0.08825462, 0.08841469, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000818945301 * H N < bin N 0.10884 0.1098 0.08841469 := by
  refine step p5_9 hn he (a:=0.000000653174669) ?_ ?_ ?_ ((bound5_8 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_9,Article169.Next75A19.mass,ordinary]

private def p5_10 : Panel := by
  refine ⟨0.08841469, 0.08841469, 0.08857477, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_10 (hn : threshold ≤ N) (he : Even N) :
    0.000000996115256 * H N < bin N 0.10884 0.1098 0.08857477 := by
  refine step p5_10 hn he (a:=0.000000818945301) ?_ ?_ ?_ ((bound5_9 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_10,Article169.Next75A19.mass,ordinary]

private def p5_11 : Panel := by
  refine ⟨0.08857477, 0.08857477, 0.08874940, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001198898363 * H N < bin N 0.10884 0.1098 0.08874940 := by
  refine step p5_11 hn he (a:=0.000000996115256) ?_ ?_ ?_ ((bound5_10 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_11,Article169.Next75A19.mass,ordinary]

private def p5_12 : Panel := by
  refine ⟨0.08874940, 0.08874940, 0.08893859, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001426663895 * H N < bin N 0.10884 0.1098 0.08893859 := by
  refine step p5_12 hn he (a:=0.000001198898363) ?_ ?_ ?_ ((bound5_11 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_12,Article169.Next75A19.mass,ordinary]

private def p5_13 : Panel := by
  refine ⟨0.08893859, 0.08893859, 0.08914233, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_13 (hn : threshold ≤ N) (he : Even N) :
    0.000001677394958 * H N < bin N 0.10884 0.1098 0.08914233 := by
  refine step p5_13 hn he (a:=0.000001426663895) ?_ ?_ ?_ ((bound5_12 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_13,Article169.Next75A19.mass,ordinary]

private def p5_14 : Panel := by
  refine ⟨0.08914233, 0.08914233, 0.08936061, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_14 (hn : threshold ≤ N) (he : Even N) :
    0.000001947408351 * H N < bin N 0.10884 0.1098 0.08936061 := by
  refine step p5_14 hn he (a:=0.000001677394958) ?_ ?_ ?_ ((bound5_13 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_14,Article169.Next75A19.mass,ordinary]

private def p5_15 : Panel := by
  refine ⟨0.08936061, 0.08936061, 0.08960801, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_15 (hn : threshold ≤ N) (he : Even N) :
    0.000002248027631 * H N < bin N 0.10884 0.1098 0.08960801 := by
  refine step p5_15 hn he (a:=0.000001947408351) ?_ ?_ ?_ ((bound5_14 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_15,Article169.Next75A19.mass,ordinary]

private def p5_16 : Panel := by
  refine ⟨0.08960801, 0.08960801, 0.09029198, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_16 (hn : threshold ≤ N) (he : Even N) :
    0.000002974072327 * H N < bin N 0.10884 0.1098 0.09029198 := by
  refine step p5_16 hn he (a:=0.000002248027631) ?_ ?_ ?_ ((bound5_15 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_16,Article169.Next75A19.mass,ordinary]

private def p5_17 : Panel := by
  refine ⟨0.08922965, 0.09029198, 0.09067035, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_17 (hn : threshold ≤ N) (he : Even N) :
    0.000003264306012 * H N < bin N 0.10884 0.1098 0.09067035 := by
  refine step p5_17 hn he (a:=0.000002974072327) ?_ ?_ ?_ ((bound5_16 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_17,Article169.Next75A19.mass,ordinary]

private def p5_18 : Panel := by
  refine ⟨0.08885128, 0.09067035, 0.09104872, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_18 (hn : threshold ≤ N) (he : Even N) :
    0.000003480713006 * H N < bin N 0.10884 0.1098 0.09104872 := by
  refine step p5_18 hn he (a:=0.000003264306012) ?_ ?_ ?_ ((bound5_17 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_18,Article169.Next75A19.mass,ordinary]

private def p5_19 : Panel := by
  refine ⟨0.08848747, 0.09104872, 0.09141253, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_19 (hn : threshold ≤ N) (he : Even N) :
    0.000003628902621 * H N < bin N 0.10884 0.1098 0.09141253 := by
  refine step p5_19 hn he (a:=0.000003480713006) ?_ ?_ ?_ ((bound5_18 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_19,Article169.Next75A19.mass,ordinary]

private def p5_20 : Panel := by
  refine ⟨0.08812365, 0.09141253, 0.09177635, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_20 (hn : threshold ≤ N) (he : Even N) :
    0.000003726919697 * H N < bin N 0.10884 0.1098 0.09177635 := by
  refine step p5_20 hn he (a:=0.000003628902621) ?_ ?_ ?_ ((bound5_19 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_20,Article169.Next75A19.mass,ordinary]

private def p5_21 : Panel := by
  refine ⟨0.08775984, 0.09177635, 0.09214016, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_21 (hn : threshold ≤ N) (he : Even N) :
    0.000003783540159 * H N < bin N 0.10884 0.1098 0.09214016 := by
  refine step p5_21 hn he (a:=0.000003726919697) ?_ ?_ ?_ ((bound5_20 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_21,Article169.Next75A19.mass,ordinary]

private def p5_22 : Panel := by
  refine ⟨0.08739602, 0.09214016, 0.09250398, 0.10884, 0.1098, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5_22 (hn : threshold ≤ N) (he : Even N) :
    0.000003807496042 * H N < bin N 0.10884 0.1098 0.09250398 := by
  refine step p5_22 hn he (a:=0.000003783540159) ?_ ?_ ?_ ((bound5_21 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p5_22,Article169.Next75A19.mass,ordinary]

private theorem band5 (hn : threshold ≤ N) (he : Even N) :
    0.000046708879320 * H N < tally N 0.1098 :=
  sweep p5_22 hn (a:=0.000042901383278) ((band4 hn he).le) (bound5_22 hn he) (by norm_num)

private def p6_1 : Panel := by
  refine ⟨0.08716594, 0.08716594, 0.08729969, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000017574629 * H N < bin N 0.1098 0.11076 0.08729969 := by
  refine step p6_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_1,Article169.Next75A19.mass,ordinary]

private def p6_2 : Panel := by
  refine ⟨0.08729969, 0.08729969, 0.08744559, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000054359035 * H N < bin N 0.1098 0.11076 0.08744559 := by
  refine step p6_2 hn he (a:=0.000000017574629) ?_ ?_ ?_ ((bound6_1 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_2,Article169.Next75A19.mass,ordinary]

private def p6_3 : Panel := by
  refine ⟨0.08744559, 0.08744559, 0.08759149, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000108624927 * H N < bin N 0.1098 0.11076 0.08759149 := by
  refine step p6_3 hn he (a:=0.000000054359035) ?_ ?_ ?_ ((bound6_2 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_3,Article169.Next75A19.mass,ordinary]

private def p6_4 : Panel := by
  refine ⟨0.08759149, 0.08759149, 0.08774955, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000184280723 * H N < bin N 0.1098 0.11076 0.08774955 := by
  refine step p6_4 hn he (a:=0.000000108624927) ?_ ?_ ?_ ((bound6_3 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_4,Article169.Next75A19.mass,ordinary]

private def p6_5 : Panel := by
  refine ⟨0.08774955, 0.08774955, 0.08790762, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000276092209 * H N < bin N 0.1098 0.11076 0.08790762 := by
  refine step p6_5 hn he (a:=0.000000184280723) ?_ ?_ ?_ ((bound6_4 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_5,Article169.Next75A19.mass,ordinary]

private def p6_6 : Panel := by
  refine ⟨0.08790762, 0.08790762, 0.08807784, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000389731455 * H N < bin N 0.1098 0.11076 0.08807784 := by
  refine step p6_6 hn he (a:=0.000000276092209) ?_ ?_ ?_ ((bound6_5 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_6,Article169.Next75A19.mass,ordinary]

private def p6_7 : Panel := by
  refine ⟨0.08807784, 0.08807784, 0.08826021, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000525555544 * H N < bin N 0.1098 0.11076 0.08826021 := by
  refine step p6_7 hn he (a:=0.000000389731455) ?_ ?_ ?_ ((bound6_6 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_7,Article169.Next75A19.mass,ordinary]

private def p6_8 : Panel := by
  refine ⟨0.08826021, 0.08826021, 0.08845475, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000682921932 * H N < bin N 0.1098 0.11076 0.08845475 := by
  refine step p6_8 hn he (a:=0.000000525555544) ?_ ?_ ?_ ((bound6_7 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_8,Article169.Next75A19.mass,ordinary]

private def p6_9 : Panel := by
  refine ⟨0.08845475, 0.08845475, 0.08866145, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000859946744 * H N < bin N 0.1098 0.11076 0.08866145 := by
  refine step p6_9 hn he (a:=0.000000682921932) ?_ ?_ ?_ ((bound6_8 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_9,Article169.Next75A19.mass,ordinary]

private def p6_10 : Panel := by
  refine ⟨0.08866145, 0.08866145, 0.08888030, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_10 (hn : threshold ≤ N) (he : Even N) :
    0.000001053309411 * H N < bin N 0.1098 0.11076 0.08888030 := by
  refine step p6_10 hn he (a:=0.000000859946744) ?_ ?_ ?_ ((bound6_9 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_10,Article169.Next75A19.mass,ordinary]

private def p6_11 : Panel := by
  refine ⟨0.08888030, 0.08888030, 0.08913563, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001278535021 * H N < bin N 0.1098 0.11076 0.08913563 := by
  refine step p6_11 hn he (a:=0.000001053309411) ?_ ?_ ?_ ((bound6_10 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_11,Article169.Next75A19.mass,ordinary]

private def p6_12 : Panel := by
  refine ⟨0.08913563, 0.08913563, 0.08980436, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001795958940 * H N < bin N 0.1098 0.11076 0.08980436 := by
  refine step p6_12 hn he (a:=0.000001278535021) ?_ ?_ ?_ ((bound6_11 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_12,Article169.Next75A19.mass,ordinary]

private def p6_13 : Panel := by
  refine ⟨0.08878304, 0.08980436, 0.09015696, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_13 (hn : threshold ≤ N) (he : Even N) :
    0.000001985110334 * H N < bin N 0.1098 0.11076 0.09015696 := by
  refine step p6_13 hn he (a:=0.000001795958940) ?_ ?_ ?_ ((bound6_12 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_13,Article169.Next75A19.mass,ordinary]

private def p6_14 : Panel := by
  refine ⟨0.08843045, 0.09015696, 0.09050955, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_14 (hn : threshold ≤ N) (he : Even N) :
    0.000002120286645 * H N < bin N 0.1098 0.11076 0.09050955 := by
  refine step p6_14 hn he (a:=0.000001985110334) ?_ ?_ ?_ ((bound6_13 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_14,Article169.Next75A19.mass,ordinary]

private def p6_15 : Panel := by
  refine ⟨0.08807785, 0.09050955, 0.09086215, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_15 (hn : threshold ≤ N) (he : Even N) :
    0.000002209546741 * H N < bin N 0.1098 0.11076 0.09086215 := by
  refine step p6_15 hn he (a:=0.000002120286645) ?_ ?_ ?_ ((bound6_14 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_15,Article169.Next75A19.mass,ordinary]

private def p6_16 : Panel := by
  refine ⟨0.08772525, 0.09086215, 0.09121475, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_16 (hn : threshold ≤ N) (he : Even N) :
    0.000002260890746 * H N < bin N 0.1098 0.11076 0.09121475 := by
  refine step p6_16 hn he (a:=0.000002209546741) ?_ ?_ ?_ ((bound6_15 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_16,Article169.Next75A19.mass,ordinary]

private def p6_17 : Panel := by
  refine ⟨0.08737265, 0.09121475, 0.09156735, 0.1098, 0.11076, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6_17 (hn : threshold ≤ N) (he : Even N) :
    0.000002282276632 * H N < bin N 0.1098 0.11076 0.09156735 := by
  refine step p6_17 hn he (a:=0.000002260890746) ?_ ?_ ?_ ((bound6_16 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p6_17,Article169.Next75A19.mass,ordinary]

private theorem band6 (hn : threshold ≤ N) (he : Even N) :
    0.000048991155952 * H N < tally N 0.11076 :=
  sweep p6_17 hn (a:=0.000046708879320) ((band5 hn he).le) (bound6_17 hn he) (by norm_num)

private def p7_1 : Panel := by
  refine ⟨0.08717867, 0.08717867, 0.08732513, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000016975635 * H N < bin N 0.11076 0.11172 0.08732513 := by
  refine step p7_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_1,Article169.Next75A19.mass,ordinary]

private def p7_2 : Panel := by
  refine ⟨0.08732513, 0.08732513, 0.08748137, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000051234418 * H N < bin N 0.11076 0.11172 0.08748137 := by
  refine step p7_2 hn he (a:=0.000000016975635) ?_ ?_ ?_ ((bound7_1 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_2,Article169.Next75A19.mass,ordinary]

private def p7_3 : Panel := by
  refine ⟨0.08748137, 0.08748137, 0.08764737, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000103624936 * H N < bin N 0.11076 0.11172 0.08764737 := by
  refine step p7_3 hn he (a:=0.000000051234418) ?_ ?_ ?_ ((bound7_2 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_3,Article169.Next75A19.mass,ordinary]

private def p7_4 : Panel := by
  refine ⟨0.08764737, 0.08764737, 0.08782313, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000174342988 * H N < bin N 0.11076 0.11172 0.08782313 := by
  refine step p7_4 hn he (a:=0.000000103624936) ?_ ?_ ?_ ((bound7_3 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_4,Article169.Next75A19.mass,ordinary]

private def p7_5 : Panel := by
  refine ⟨0.08782313, 0.08782313, 0.08800865, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000262810191 * H N < bin N 0.11076 0.11172 0.08800865 := by
  refine step p7_5 hn he (a:=0.000000174342988) ?_ ?_ ?_ ((bound7_4 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_5,Article169.Next75A19.mass,ordinary]

private def p7_6 : Panel := by
  refine ⟨0.08800865, 0.08800865, 0.08820395, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000367558443 * H N < bin N 0.11076 0.11172 0.08820395 := by
  refine step p7_6 hn he (a:=0.000000262810191) ?_ ?_ ?_ ((bound7_5 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_6,Article169.Next75A19.mass,ordinary]

private def p7_7 : Panel := by
  refine ⟨0.08820395, 0.08820395, 0.08841877, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000491481755 * H N < bin N 0.11076 0.11172 0.08841877 := by
  refine step p7_7 hn he (a:=0.000000367558443) ?_ ?_ ?_ ((bound7_6 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_7,Article169.Next75A19.mass,ordinary]

private def p7_8 : Panel := by
  refine ⟨0.08841877, 0.08841877, 0.08867265, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000642308439 * H N < bin N 0.11076 0.11172 0.08867265 := by
  refine step p7_8 hn he (a:=0.000000491481755) ?_ ?_ ?_ ((bound7_7 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_8,Article169.Next75A19.mass,ordinary]

private def p7_9 : Panel := by
  refine ⟨0.08867265, 0.08867265, 0.08930734, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000978418135 * H N < bin N 0.11076 0.11172 0.08930734 := by
  refine step p7_9 hn he (a:=0.000000642308439) ?_ ?_ ?_ ((bound7_8 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_9,Article169.Next75A19.mass,ordinary]

private def p7_10 : Panel := by
  refine ⟨0.08834066, 0.08930734, 0.08963934, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_10 (hn : threshold ≤ N) (he : Even N) :
    0.000001093386339 * H N < bin N 0.11076 0.11172 0.08963934 := by
  refine step p7_10 hn he (a:=0.000000978418135) ?_ ?_ ?_ ((bound7_9 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_10,Article169.Next75A19.mass,ordinary]

private def p7_11 : Panel := by
  refine ⟨0.08800866, 0.08963934, 0.08997134, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_11 (hn : threshold ≤ N) (he : Even N) :
    0.000001169374555 * H N < bin N 0.11076 0.11172 0.08997134 := by
  refine step p7_11 hn he (a:=0.000001093386339) ?_ ?_ ?_ ((bound7_10 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_11,Article169.Next75A19.mass,ordinary]

private def p7_12 : Panel := by
  refine ⟨0.08767667, 0.08997134, 0.09030333, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_12 (hn : threshold ≤ N) (he : Even N) :
    0.000001213070728 * H N < bin N 0.11076 0.11172 0.09030333 := by
  refine step p7_12 hn he (a:=0.000001169374555) ?_ ?_ ?_ ((bound7_11 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_12,Article169.Next75A19.mass,ordinary]

private def p7_13 : Panel := by
  refine ⟨0.08735444, 0.09030333, 0.09062556, 0.11076, 0.11172, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7_13 (hn : threshold ≤ N) (he : Even N) :
    0.000001231144776 * H N < bin N 0.11076 0.11172 0.09062556 := by
  refine step p7_13 hn he (a:=0.000001213070728) ?_ ?_ ?_ ((bound7_12 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p7_13,Article169.Next75A19.mass,ordinary]

private theorem band7 (hn : threshold ≤ N) (he : Even N) :
    0.000050222300728 * H N < tally N 0.11172 :=
  sweep p7_13 hn (a:=0.000048991155952) ((band6 hn he).le) (bound7_13 hn he) (by norm_num)

private def p8_1 : Panel := by
  refine ⟨0.08719435, 0.08719435, 0.08736387, 0.11172, 0.11268, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000016540611 * H N < bin N 0.11172 0.11268 0.08736387 := by
  refine step p8_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p8_1,Article169.Next75A19.mass,ordinary]

private def p8_2 : Panel := by
  refine ⟨0.08736387, 0.08736387, 0.08754077, 0.11172, 0.11268, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000049005050 * H N < bin N 0.11172 0.11268 0.08754077 := by
  refine step p8_2 hn he (a:=0.000000016540611) ?_ ?_ ?_ ((bound8_1 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p8_2,Article169.Next75A19.mass,ordinary]

private def p8_3 : Panel := by
  refine ⟨0.08754077, 0.08754077, 0.08773240, 0.11172, 0.11268, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000097929010 * H N < bin N 0.11172 0.11268 0.08773240 := by
  refine step p8_3 hn he (a:=0.000000049005050) ?_ ?_ ?_ ((bound8_2 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p8_3,Article169.Next75A19.mass,ordinary]

private def p8_4 : Panel := by
  refine ⟨0.08773240, 0.08773240, 0.08793878, 0.11172, 0.11268, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000162489881 * H N < bin N 0.11172 0.11268 0.08793878 := by
  refine step p8_4 hn he (a:=0.000000097929010) ?_ ?_ ?_ ((bound8_3 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p8_4,Article169.Next75A19.mass,ordinary]

private def p8_5 : Panel := by
  refine ⟨0.08793878, 0.08793878, 0.08817463, 0.11172, 0.11268, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_5 (hn : threshold ≤ N) (he : Even N) :
    0.000000245105191 * H N < bin N 0.11172 0.11268 0.08817463 := by
  refine step p8_5 hn he (a:=0.000000162489881) ?_ ?_ ?_ ((bound8_4 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p8_5,Article169.Next75A19.mass,ordinary]

private def p8_6 : Panel := by
  refine ⟨0.08817463, 0.08817463, 0.08884536, 0.11172, 0.11268, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000460489856 * H N < bin N 0.11172 0.11268 0.08884536 := by
  refine step p8_6 hn he (a:=0.000000245105191) ?_ ?_ ?_ ((bound8_5 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p8_6,Article169.Next75A19.mass,ordinary]

private def p8_7 : Panel := by
  refine ⟨0.08779138, 0.08884536, 0.08922862, 0.11172, 0.11268, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000524438078 * H N < bin N 0.11172 0.11268 0.08922862 := by
  refine step p8_7 hn he (a:=0.000000460489856) ?_ ?_ ?_ ((bound8_6 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p8_7,Article169.Next75A19.mass,ordinary]

private def p8_8 : Panel := by
  refine ⟨0.08740811, 0.08922862, 0.08961189, 0.11172, 0.11268, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000551076451 * H N < bin N 0.11172 0.11268 0.08961189 := by
  refine step p8_8 hn he (a:=0.000000524438078) ?_ ?_ ?_ ((bound8_7 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p8_8,Article169.Next75A19.mass,ordinary]

private theorem band8 (hn : threshold ≤ N) (he : Even N) :
    0.000050773377179 * H N < tally N 0.11268 :=
  sweep p8_8 hn (a:=0.000050222300728) ((band7 hn he).le) (bound8_8 hn he) (by norm_num)

private def p9_1 : Panel := by
  refine ⟨0.08723126, 0.08723126, 0.08745023, 0.11268, 0.11364, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000017749853 * H N < bin N 0.11268 0.11364 0.08745023 := by
  refine step p9_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p9_1,Article169.Next75A19.mass,ordinary]

private def p9_2 : Panel := by
  refine ⟨0.08745023, 0.08745023, 0.08770403, 0.11268, 0.11364, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000054175741 * H N < bin N 0.11268 0.11364 0.08770403 := by
  refine step p9_2 hn he (a:=0.000000017749853) ?_ ?_ ?_ ((bound9_1 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p9_2,Article169.Next75A19.mass,ordinary]

private def p9_3 : Panel := by
  refine ⟨0.08770403, 0.08770403, 0.08835596, 0.11268, 0.11364, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000157926787 * H N < bin N 0.11268 0.11364 0.08835596 := by
  refine step p9_3 hn he (a:=0.000000054175741) ?_ ?_ ?_ ((bound9_2 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p9_3,Article169.Next75A19.mass,ordinary]

private def p9_4 : Panel := by
  refine ⟨0.08736564, 0.08835596, 0.08869436, 0.11268, 0.11364, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000177935858 * H N < bin N 0.11268 0.11364 0.08869436 := by
  refine step p9_4 hn he (a:=0.000000157926787) ?_ ?_ ?_ ((bound9_3 hn he).le) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p9_4,Article169.Next75A19.mass,ordinary]

private theorem band9 (hn : threshold ≤ N) (he : Even N) :
    0.000050951313037 * H N < tally N 0.11364 :=
  sweep p9_4 hn (a:=0.000050773377179) ((band8 hn he).le) (bound9_4 hn he) (by norm_num)

private def p10_1 : Panel := by
  refine ⟨0.08727496, 0.08727496, 0.08782503, 0.11364, 0.1146, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000025214092 * H N < bin N 0.11364 0.1146 0.08782503 := by
  refine step p10_1 hn he (a:=0) ?_ ?_ ?_ (zero_bin N _ _ _) ?_ <;>
    norm_num [credit,base,volume,rate,avg,slack,p10_1,Article169.Next75A19.mass,ordinary]

private theorem band10 (hn : threshold ≤ N) (he : Even N) :
    0.000050976527129 * H N < tally N 0.1146 :=
  sweep p10_1 hn (a:=0.000050951313037) ((band9 hn he).le) (bound10_1 hn he) (by norm_num)
theorem lower_paid (hn : threshold ≤ N) (he : Even N) :
    0.000050976527129 * H N < Mix97.paid N :=
  (band10 hn he).trans_le (A100N20.tally_le hn (by norm_num [Range52.edge,Tables.edges,List.getD]))

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.000050976527129 * H N < Mix97.paid N + A98N20.gain N := by
  refine (lower_paid hn he).trans_le (le_add_of_nonneg_right ?_)
  exact sum_nonneg fun _ _ ↦ by unfold A98N20.residual; split_ifs <;> positivity

theorem saved (hn : threshold ≤ N) (he : Even N) :
    0.0000075269211881666666 * H N + A98N20.gain N / 6 < Score99.savedCredit N := by
  linarith only [lower_paid hn he,A100N20.bridge hn he,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76686639473032464793598 * H N + A98N20.gain N / 6 < (D12 N:ℝ) := by
  linarith only [saved hn he,Score99.chen hn he]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76686639473032464793598 * H N < (D12 N:ℝ) := by
  have hg : 0 ≤ A98N20.gain N :=
    sum_nonneg fun _ _ ↦ by unfold A98N20.residual; split_ifs <;> positivity
  linarith only [chen hn he,hg]

#print axioms moment_lower
#print axioms fourth
#print axioms average
#print axioms bin_lower
#print axioms lower_paid
#print axioms joint
#print axioms saved
#print axioms chen
#print axioms d12

end Article169.A102N20
