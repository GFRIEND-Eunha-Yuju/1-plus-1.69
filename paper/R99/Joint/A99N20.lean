import Score98
/-! Two lower-band hits and a further hit. Use larger strips and a
separate upper-sieve price on each successive fourth-prime interval.
The score on survivor rows is unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
open scoped Classical
namespace Article169.A99N20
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
local notation "X" => (0.08965:ℝ)
local notation "Y" => (0.10765:ℝ)
private def scale (N : ℕ) := T09.X N * Q11.density (small N ordinary)
local notation "rows" => Article169.BQ14.rows
local notation "pack" => Article169.BQ14.pack

open private Article169.Next75A19.strip from Next75A19
local notation "strip" => Article169.Next75A19.strip
def low (N : ℕ) := strip N ordinary X
def side (N : ℕ) := strip N 0.105 Y
private theorem stripSub {a b : ℝ} {i : ℕ} (hn : threshold ≤ N) (hi : i < 16)
    (ha : Range52.edge i = a) (hb : b ≤ Range52.edge (i+1)) :
    strip N a b ⊆ anchors N i := by
  rw [BD11.band_eq hn hi,ha]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N b ≤ Cut.z N (Range52.edge (i+1)) :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hb)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  obtain ⟨hu,hp'⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp'⟩,g⟩,hd⟩

theorem low_sub (hn : threshold ≤ N) : low N ⊆ anchors N 0 :=
  stripSub hn (by decide) (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary])
    (by norm_num [Range52.edge,Tables.edges,List.getD])
theorem side_sub (hn : threshold ≤ N) : side N ⊆ anchors N 1 :=
  stripSub hn (by decide) (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD])

def triples (N : ℕ) := (rows (side N) (low N)).image pack
def mass3 (N : ℕ) := ∑ t ∈ triples N, 1 / ((modulus t).totient:ℝ)
def actual (N : ℕ) (t : Finset ℕ) := V04.restricted N ordinary (fun _ ↦ 1) (modulus t)
def raw (N : ℕ) := ∑ t ∈ triples N, actual N t


private theorem side_early (hn : threshold ≤ N) : side N ⊆ early N :=
  (side_sub hn).trans ((Article169.Next75A19.sub N).trans (Article169.BQ14.side_sub N))
private theorem low_early (hn : threshold ≤ N) : low N ⊆ early N :=
  (low_sub hn).trans (Article169.BQ14.first N)
private theorem dis (hn : threshold ≤ N) : Disjoint (side N) (low N) :=
  (Article169.Next75A19.dis N).symm.mono (side_sub hn) (low_sub hn)
private theorem support (hn : threshold ≤ N) : triples N ⊆ (early N).powersetCard 3 :=
  Article169.BQ14.support (side_early hn) (low_early hn) (dis hn)
private theorem prime0 (hq : r ∈ anchors N 0) : r.Prime :=
  BD05.early_prime N r (Article169.BQ14.first N hq)

theorem mass_lower (hn : threshold ≤ N) : 0.0000109427 ≤ mass3 N := by
  have hd := dis hn
  have hx : 0.02963284 ≤ Z10.mass (low N) := by
    refine le_trans ?_ (Article169.Next75A19.strip_mass hn
      (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num))
    norm_num [Article169.Next75A19.mass,ordinary]
  have hy : 0.02492358 ≤ Z10.mass (side N) := by
    refine le_trans ?_ (Article169.Next75A19.strip_mass hn
      (by norm_num) (by norm_num) (by norm_num))
    norm_num [Article169.Next75A19.mass]
  have hp := BD11.pair_lower hn ((low_sub hn).trans (filter_subset _ _)) (by norm_num) hx
  refine le_trans (by norm_num :
    (0.0000109427:ℝ) ≤ 0.02492358 * (0.02963284 * (0.02963284 - 1/10^20) / 2))
    ((mul_le_mul hy hp (by norm_num) (by linarith only [hy])).trans_eq ?_)
  rw [mass3,triples,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pq := BD05.early_prime N q (side_early hn hq)
  have su := (mem_powersetCard.mp hu).1
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (su h)
  have co : Nat.Coprime q (modulus u) := by
    refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
    exact (Nat.coprime_primes pq (BD05.early_prime N a
      (low_early hn (su ha)))).mpr
        (fun h ↦ nq (h.symm ▸ ha))
  change _ = 1 / ((modulus (insert q u)).totient : ℝ)
  rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
    Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

private theorem prod_le (hn : threshold ≤ N) (ht : t ∈ triples N) :
    (modulus t:ℝ) ≤ (N:ℝ)^(0.28695:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hd := dis hn
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (hs h)
  have ql : (q:ℝ) < (N:ℝ)^Y := Nat.lt_ceil.mp
    (Article169.BD11.inside (mem_filter.mp hq).1).2.2
  change (modulus (insert q u):ℝ) ≤ _
  rw [modulus,prod_insert nq,Nat.cast_mul,show (0.28695:ℝ) = Y + X * u.card by rw [hc]; norm_num,
    rpow_add (zero_lt_one.trans hN),Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
  refine mul_le_mul ql.le ?_ (by positivity) (by positivity)
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ h ↦
    (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hs h)).1).2.2).le


private theorem at_least (hn : threshold ≤ N) (ht : t ∈ triples N) :
    (N:ℝ)^(0.279:ℝ) ≤ (modulus t:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have nq : q ∉ u := fun h ↦ disjoint_left.mp (dis hn) hq (hs h)
  have hq' : (N:ℝ)^(0.105:ℝ) ≤ (q:ℝ) := Nat.le_of_ceil_le (Article169.BD11.inside (mem_filter.mp hq).1).2.1
  change _ ≤ (modulus (insert q u):ℝ)
  rw [modulus,prod_insert nq,Nat.cast_mul,show (0.279:ℝ) = 0.105 + 0.087 * u.card by rw [hc]; norm_num,
    rpow_add (zero_lt_one.trans hN),Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
  refine mul_le_mul hq' ?_ (by positivity) (by positivity)
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ h ↦ ?_
  exact (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary] : (0.087:ℝ) ≤ ordinary)).trans
    (Nat.le_of_ceil_le (Article169.BD11.inside (mem_filter.mp (hs h)).1).2.1)

private theorem s_upper (hn : threshold ≤ N) (ht : t ∈ triples N) :
    log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary) ≤ 2.539 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hm := lt_of_lt_of_le (by positivity) (at_least hn ht)
  have htop : Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.220899:ℝ) := by
    refine max_le (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])) ?_
    rw [BE07.radius,div_le_iff₀ hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (at_least hn ht) (by positivity))
    rw [← rpow_add h0]
    norm_num
  have h := log_le_log (lt_of_lt_of_le (by unfold Core53.z; positivity) (le_max_left _ _)) htop
  rw [log_rpow h0] at h
  rw [Core53.z,log_rpow h0,div_le_iff₀ (mul_pos (by norm_num [ordinary]) (log_pos hN))]
  refine h.trans ?_
  unfold ordinary
  linarith only [log_pos hN]

private theorem lower_factor (hn : threshold ≤ N) (ht : t ∈ triples N) :
    0.53768 ≤ Kernel53.factor false N ordinary (BE07.radius N t) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
  have hu : s ≤ 2.539 := s_upper hn ht
  have hm : (0:ℝ) < modulus t := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
      (BD05.early_prime N p ((mem_powersetCard.mp (support hn ht)).1 h)).pos)
  have hr : (N:ℝ)^(0.212949:ℝ) ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left (prod_le hn ht) (by positivity)).trans ?_
    rw [← rpow_add h0]
    norm_num
  have hl : 2.44678 ≤ s := by
    have h := log_le_log (by positivity) hr
    rw [log_rpow h0] at h
    unfold s Core53.z
    rw [log_rpow h0,le_div_iff₀ (mul_pos (by norm_num [ordinary]) (log_pos hN))]
    unfold ordinary at h ⊢
    linarith only [h,log_pos hN]
  have ht2 : 2 ≤ s := by linarith only [hl]
  have hk : 0.537681 * s ≤ cBuchstab * log (s-1) := by
    have hh : 0.369339 ≤ log (s-1) := by
      have h := Real.sum_range_le_log_div (x:=0.44678/2.44678) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      exact le_trans (by linarith only [h] : 0.369339 ≤ log (1.44678:ℝ))
        (log_le_log (by norm_num) (by linarith only [hl]))
    have hm' : 0 < s-1 := by linarith only [hl]
    have hd := Real.log_le_sub_one_of_pos (by positivity : 0 < 1.44678 / (s-1))
    rw [log_div (by norm_num) hm'.ne'] at hd
    have hstep : 1.44678 / (s-1) ≤ 1 - 0.6*(s-2.44678) := by
      rw [div_le_iff₀ hm']
      nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    have hconst : 0.369339 ≤ log (1.44678:ℝ) := by
      have h := Real.sum_range_le_log_div (x:=0.44678/2.44678) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      linarith only [h]
    linarith only [hl,hd,hstep,hconst,mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower (by linarith only [hh] : 0 ≤ log (s-1))]
  have hs : 0 < s := by linarith only [hl]
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
  rw [buchstabf_eq_on_2_4 _ ht2 (by linarith only [hu])]
  linarith only [(le_div_iff₀ hs).mpr hk,Positive54.eps_small]

private theorem nested (hn : threshold ≤ N) {a u v : ℝ} (h : u ≤ v) : strip N a u ⊆ strip N a v := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N u ≤ Cut.z N v := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  obtain ⟨hu,hp'⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp'⟩,g⟩,hd⟩


open private Article169.Mix97.lower_factor from Mix97
private theorem nested_triples (hn : threshold ≤ N) : Mix97.triples N ⊆ triples N := by
  have hs : A76N15.side N ⊆ side N := nested hn (by norm_num)
  have hl : A76N15.low N ⊆ low N := nested hn (by norm_num)
  apply image_mono
  refine product_subset_product hs ?_
  exact fun _ h ↦ mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp h).1.trans hl,(mem_powersetCard.mp h).2⟩

theorem raw_lower (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.53768 * scale N * mass3 N + 0.02932 * scale N * Mix97.mass3 N - 1.00000000000001 * A85N12.fee a 3 ≤ raw N := by
  have herr := A85N12.localized a (s:=triples N) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun _ ht ↦ by obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (support hn ht); exact ⟨l,hl⟩)
    (fun _ ht ↦ (mem_powersetCard.mp (support hn ht)).2)
    (fun _ ht ↦ BG17.support hn (support hn ht)) false

  have hl : 0.53768 * scale N * mass3 N + 0.02932 * scale N * Mix97.mass3 N ≤
      ∑ t ∈ triples N, Dual69.lowerPrice N t := by
    have sub := nested_triples hn
    have hx : 0.53768 * scale N * (mass3 N - Mix97.mass3 N) ≤
        ∑ t ∈ triples N \ Mix97.triples N, Dual69.lowerPrice N t := by
      rw [mass3,Mix97.mass3,← sum_sdiff_eq_sub sub,mul_sum]
      refine sum_le_sum fun t ht ↦ ?_
      have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
        (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
      unfold Dual69.lowerPrice Ideal53.price scale
      convert mul_le_mul_of_nonneg_left (lower_factor hn (mem_sdiff.mp ht).1) hc using 1 <;> ring
    have hy : 0.567 * scale N * Mix97.mass3 N ≤ ∑ t ∈ Mix97.triples N, Dual69.lowerPrice N t := by
      rw [Mix97.mass3,mul_sum]
      refine sum_le_sum fun t ht ↦ ?_
      have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
        (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
      unfold Dual69.lowerPrice Ideal53.price scale
      convert mul_le_mul_of_nonneg_left (Article169.Mix97.lower_factor hn ht) hc using 1 <;> ring
    rw [sum_sdiff_eq_sub sub] at hx
    linarith only [hx,hy]
  refine (sub_le_sub hl herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold Dual69.lowerPrice
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _


open private Article169.Mix97.eligible from Mix97
private theorem level4 (hn : threshold ≤ N) (ht : t ∈ triples N)
    (hr : r ∈ anchors N 0) (ho : r ∉ t) {u₀ K : ℝ} (hx : u₀ ≤ 0.105)
    (hp : (r:ℝ) ≤ (N:ℝ)^u₀) (hk : 0.000001 ≤ K)
    (hk' : 3.5621452 ≤ (K-0.000001) * ((0.212949-u₀)*11.49)) :
    (modulus (insert r t):ℝ) * Kernel53.level N ordinary (BE07.radius N (insert r t)) ≤
        (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N (insert r t)) ≤ K := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlog := log_pos hN
  let u := insert r t
  have hm : (0:ℝ) < modulus u := by
    exact_mod_cast (show 0 < modulus u from prod_pos fun p h ↦
      (BD05.early_prime N p ((insert_subset (Article169.BQ14.first N hr)
        (mem_powersetCard.mp (support hn ht)).1) h)).pos)
  have hprod : (modulus u:ℝ) ≤ (N:ℝ)^(u₀ + 0.28695:ℝ) := by
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    refine (mul_le_mul hp (prod_le hn ht) (by positivity) (by positivity)).trans ?_
    rw [← rpow_add h0]
  have hradius : (N:ℝ)^(0.212949-u₀:ℝ) ≤ BE07.radius N u := by
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
    rw [← rpow_add h0]
    apply le_of_eq
    congr 1
    ring
  have eq : Kernel53.level N ordinary (BE07.radius N u) = BE07.radius N u :=
    max_eq_right ((rpow_le_rpow_of_exponent_le hN.le
      (by unfold ordinary; linarith only [hx] : ordinary ≤ 0.212949-u₀)).trans hradius)
  constructor
  · rw [eq,BE07.radius,mul_div_cancel₀ _ hm.ne']
  have hsmall : BE07.radius N u ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    have ht0 : (0:ℝ) < modulus t := by
      exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
        (BD05.early_prime N p ((mem_powersetCard.mp (support hn ht)).1 h)).pos)
    refine div_le_div_of_nonneg_left (by positivity) ht0 ?_
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    exact le_mul_of_one_le_left ht0.le (by exact_mod_cast (prime0 hr).one_le)
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z,log_rpow h0]
    exact mul_pos (by norm_num [ordinary]) hlog
  let s := log (Kernel53.level N ordinary (BE07.radius N u)) / log (Core53.z N ordinary)
  have hl : (0.212949-u₀)*11.49 ≤ s := by
    have h := log_le_log (by positivity) hradius
    rw [log_rpow h0] at h
    unfold s
    rw [eq,le_div_iff₀ hz,Core53.z,log_rpow h0]
    unfold ordinary
    linarith only [h,hlog]
  have hs : 0 < s := by linarith only [hl,hx]
  have hu : s ≤ 3 := by
    have hv := s_upper hn ht
    unfold s
    rw [eq]
    exact (div_le_div_of_nonneg_right (log_le_log (lt_of_lt_of_le (by positivity) hradius)
      hsmall) hz.le).trans (hv.trans (by norm_num))
  simp only [Kernel53.factor,ite_true]
  rw [buchstabF_on_zero_three _ hs hu]

  have hh : cBuchstab / s ≤ K-0.000001 :=
    (div_le_iff₀ hs).mpr (BP15.constant_upper.trans (hk'.trans
      (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hk))))
  linarith only [hh,Positive54.eps_small]

private theorem all4 (hn : threshold ≤ N) (ht : t ∈ triples N)
    (hr : r ∈ anchors N 0) (ho : r ∉ t) :
    (modulus (insert r t):ℝ) * Kernel53.level N ordinary (BE07.radius N (insert r t)) ≤
        (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlog := log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (prime0 hr).pos
  have hp : (r:ℝ) ≤ (N:ℝ)^(0.105:ℝ) := by
    rw [← log_le_log_iff hr0 (by positivity),log_rpow h0]
    exact (div_le_iff₀ hlog).mp (BM19.band_size hr).2.le
  exact (level4 hn ht hr ho le_rfl hp (K:=2.872) (by norm_num) (by norm_num)).1
private def links (N : ℕ) (S : Finset ℕ) :=
  (triples N ×ˢ S).filter (fun x ↦ x.2 ∉ x.1)
private def extend (x : Finset ℕ × ℕ) := insert x.2 x.1
def extra (N : ℕ) (S : Finset ℕ) := ∑ x ∈ links N S, actual N (extend x)

private theorem link_sub (hn : threshold ≤ N) (hS : S ⊆ anchors N 0)
    (u : Finset ℕ) (hu : u ∈ (links N S).image extend) :
    u ⊆ early N ∧ u.card = 4 ∧ (modulus u:ℝ)*Kernel53.level N ordinary (BE07.radius N u) ≤
        (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨⟨t,r⟩,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨h,o⟩ := mem_filter.mp hx
  obtain ⟨ht,hr⟩ := mem_product.mp h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (support hn ht)
  have ho : r ∉ t := o
  refine ⟨insert_subset (Article169.BQ14.first N (hS hr)) hs,?_,all4 hn ht (hS hr) ho⟩
  rw [extend,card_insert_of_notMem ho,hc]

private theorem mult (S : Finset ℕ) (u : Finset ℕ) :
    ((links N S).filter fun x ↦ extend x = u).card ≤ u.card := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨t,r⟩ hx
    have e : insert r t = u := (mem_filter.mp hx).2
    rw [←e]
    exact mem_insert_self _ _
  rintro ⟨t,r⟩ hx ⟨v,s⟩ hy e
  change r = s at e
  subst s
  have he : insert r t = insert r v := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have ht : r ∉ t := (mem_filter.mp (mem_filter.mp hx).1).2
  have hv : r ∉ v := (mem_filter.mp (mem_filter.mp hy).1).2
  have eq := congrArg (fun w : Finset ℕ => w.erase r) he
  simp only [erase_insert ht,erase_insert hv] at eq
  exact Prod.ext eq rfl

private theorem charge (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N)
    (hS : S ⊆ anchors N 0) :
    extra N S ≤ (∑ x ∈ links N S, BG17.main N (extend x)) +
      4.00000000000004 * A85N12.fee a 4 := by
  let F := (links N S).image extend
  let e := fun t => |Kernel53.test true N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) -
    Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)|
  have h := A85N12.localized a (s:=F) (k:=4) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun u hu ↦ Article169.Mix97.eligible hn (link_sub hn hS u hu).1)
    (fun u hu ↦ (link_sub hn hS u hu).2.1)
    (fun u hu ↦ (link_sub hn hS u hu).2.2) true
  have hf : (∑ x ∈ links N S, e (extend x)) ≤ 4 * (∑ u ∈ F, e u) := by
    rw [← sum_fiberwise_of_maps_to (g:=extend) (t:=F) (fun x hx => mem_image_of_mem _ hx),mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [sum_congr rfl (fun _ hx => congrArg e (mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact_mod_cast (mult (N:=N) S u).trans_eq (link_sub hn hS u hu).2.1
  rw [← sub_le_iff_le_add',extra,←sum_sub_distrib]
  apply le_trans (b:=∑ x ∈ links N S, e (extend x))
  · refine sum_le_sum fun x _ => ?_
    have h₁ := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus (extend x)) (BE07.radius N (extend x))).2
    exact (sub_le_sub h₁ le_rfl).trans (le_abs_self _)
  change (∑ u ∈ F, e u) ≤ _ at h
  linarith only [hf,h]

private theorem scale_pos (hn : threshold ≤ N) (he : Even N) : 0 ≤ scale N :=
  (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (BG08.base_lower hn he)


private def main (N : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ links N S, BG17.main N (extend x)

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

private theorem limit {u K : ℝ} (hn : threshold ≤ N) (he : Even N)
    (hu : u ≤ 0.105) (hsub : S ⊆ seg N u)
    (hk : 0.000001 ≤ K) (hk' : 3.5621452 ≤ (K-0.000001) * ((0.212949-u)*11.49)) :
    main N S ≤ K * scale N * mass3 N * Z10.mass S := by
  have hS := hsub.trans ((subseg hn hu).trans (seg0 hn).subset)
  have hk0 : 0 ≤ K := by linarith only [hk]
  unfold main
  rw [mass3,Z10.mass,links,sum_filter,sum_product,mul_sum (a:=K * scale N),sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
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
      ((mem_powersetCard.mp (support hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have hp : (r:ℝ) ≤ (N:ℝ)^u := (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hsub hr)).1).2.2).le
  have h := mul_le_mul_of_nonneg_left (level4 hn ht (hS hr) ho hu hp hk hk').2
    (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus (insert r t)).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  change BG17.main N (insert r t) ≤ _
  unfold BG17.main Ideal53.price
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [show modulus (insert r t) = r * modulus t from prod_insert ho,
    Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,Nat.cast_one,scale]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private def priced (N : ℕ) (u K D : ℝ) : Prop :=
  main N (seg N u) ≤ K * scale N * mass3 N * Z10.mass (seg N u) - D * scale N * mass3 N

private theorem advance {u v K L D E : ℝ} (hn : threshold ≤ N) (he : Even N)
    (h : priced N u K D) (hu : ordinary ≤ u) (huv : u ≤ v) (hv : v ≤ 0.105)
    (hkl : K ≤ L) (hl : 0.000001 ≤ L)
    (hl' : 3.5621452 ≤ (L-0.000001) * ((0.212949-v)*11.49))
    (hd : E ≤ D + (L-K) * Article169.Next75A19.mass ordinary u) : priced N v L E := by
  have sub := subseg hn huv
  have ss : links N (seg N u) ⊆ links N (seg N v) :=
    filter_subset_filter _ (product_subset_product (Subset.refl _) sub)
  have eq : links N (seg N v \ seg N u) = links N (seg N v) \ links N (seg N u) := by
    ext x
    simp only [links,mem_filter,mem_sdiff,mem_product]
    tauto
  have hdiff := limit hn he hv (show seg N v \ seg N u ⊆ seg N v from sdiff_subset) hl hl'
  have hm : Article169.Next75A19.mass ordinary u ≤ Z10.mass (seg N u) :=
    Article169.Next75A19.strip_mass hn (by norm_num [ordinary]) hu (by linarith only [huv,hv])
  have hx : 0 ≤ scale N * mass3 N := mul_nonneg (scale_pos hn he)
    (le_trans (by norm_num) (mass_lower hn))
  have hy := mul_le_mul_of_nonneg_right (hd.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hkl)))) hx
  unfold priced at h ⊢
  unfold main Z10.mass at hdiff
  rw [eq,sum_sdiff_eq_sub ss,sum_sdiff_eq_sub sub] at hdiff
  unfold main Z10.mass at h ⊢
  unfold Z10.mass at hy
  linarith only [hy,hdiff,h]

theorem price (hn : threshold ≤ N) (he : Even N) :
    main N (anchors N 0) ≤ 0.5018 * scale N * mass3 N := by
  have h0 : priced N 0.089 2.50121 0.00000000 := by
    unfold priced
    rw [show (0.00000000:ℝ) = 0 by norm_num,zero_mul,zero_mul,sub_zero]
    exact limit hn he (by norm_num) (Subset.refl _) (by norm_num) (by norm_num)
  have h1 : priced N 0.091 2.54223 0.00091709 := by
    apply advance hn he h0 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h2 : priced N 0.093 2.58462 0.00280657 := by
    apply advance hn he h1 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h3 : priced N 0.095 2.62844 0.00571170 := by
    apply advance hn he h2 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h4 : priced N 0.097 2.67378 0.00968088 := by
    apply advance hn he h3 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h5 : priced N 0.099 2.72071 0.01476465 := by
    apply advance hn he h4 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h6 : priced N 0.101 2.76931 0.02101770 := by
    apply advance hn he h5 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h7 : priced N 0.103 2.81969 0.02850256 := by
    apply advance hn he h6 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h8 : priced N 0.105 2.87193 0.03728168 := by
    apply advance hn he h7 <;> norm_num [ordinary,Article169.Next75A19.mass]
  unfold priced at h8
  rw [seg0 hn] at h8
  have hm : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hx : 0 ≤ scale N * mass3 N := mul_nonneg (scale_pos hn he)
    (le_trans (by norm_num) (mass_lower hn))
  linarith only [h8,mul_le_mul_of_nonneg_left hm hx,hx]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.000005815 * H N < raw N - extra N (anchors N 0) := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := raw_lower a hn he
  have h₂ := charge a hn he (Subset.refl (anchors N 0))
  have h₃ := price hn he
  unfold main at h₃
  have hs : 12.9023388 * H N * 0.0000109427 ≤ scale N * mass3 N :=
    mul_le_mul (BG08.base_lower hn he) (mass_lower hn) (by norm_num) (scale_pos hn he)
  have hs' : 12.9023388 * H N * 0.000001983 ≤ scale N * Mix97.mass3 N :=
    mul_le_mul (BG08.base_lower hn he) (Mix97.mass_lower hn) (by norm_num) (scale_pos hn he)
  have hy (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h₁ h₂
  linarith only [h₁,h₂,h₃,ha,hs,hs',hy 1,hy 2,hy 3,hy 4,
    A85N12.split_net a,P13.hpos (above hn)]
#print axioms price
#print axioms lower

open Mix97 (pay paid)
private def smallCount (N p : ℕ) := ((low N).filter fun r ↦ r ∣ N-p).card
private def sideCount (N p : ℕ) := ((side N).filter fun r ↦ r ∣ N-p).card
open Anchor57 (start)
open A92N06.Extra (more)
open BQ16 (countAt)
private def localCount (N p : ℕ) :=
  ((triples N).filter fun t ↦ modulus t ∣ N-p).card


private theorem local_eq (hn : threshold ≤ N) (p : ℕ) :
    localCount N p = sideCount N p * (smallCount N p).choose 2 := by
  have hd := dis hn
  rw [localCount,triples,filter_image,card_image_of_injOn
    ((Article169.BQ14.unique hd).mono (by exact_mod_cast (filter_subset _ _)))]
  rw [Article169.BQ14.row_hits (side_early hn) (low_early hn)
    hd,card_product,card_powersetCard]
  rfl

private theorem overlap (hn : threshold ≤ N) (p : ℕ) (ht : t ∈ triples N) :
    (start N p ∩ t).card ≤ 2 := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  refine (card_le_card ?_).trans_eq hc
  intro r hr
  obtain ⟨hr₁,hr₂⟩ := mem_inter.mp hr
  rcases mem_insert.mp (show r ∈ insert q u from hr₂) with rfl|h
  · exact False.elim (disjoint_left.mp (Article169.Next75A19.dis N)
      (mem_filter.mp hr₁).1 (side_sub hn hq))
  · exact h

private theorem extra_ge (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, (((start N p).card:ℝ) - 2) * localCount N p) ≤
      extra N (anchors N 0) := by
  simp only [extra,actual,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := links N (anchors N 0))]
  refine sum_le_sum fun p _ ↦ ?_
  rw [links,sum_filter,sum_product,localCount,← sum_boole,mul_sum]
  refine sum_le_sum fun t ht ↦ ?_
  have prt : ∀ a ∈ t, Nat.Prime a :=
    fun a h ↦ BD05.early_prime N a ((mem_powersetCard.mp (support hn ht)).1 h)
  have eq (r : ℕ) (hr : r ∈ anchors N 0) (ho : r ∉ t) :
      modulus (insert r t) ∣ N-p ↔ r ∣ N-p ∧ modulus t ∣ N-p := by
    have hc : r.Coprime (modulus t) := Nat.coprime_prod_right_iff.mpr fun a h ↦
      (Nat.coprime_primes (prime0 hr) (prt a h)).mpr (fun e ↦ ho (e.symm ▸ h))
    rw [show modulus (insert r t) = r * modulus t from prod_insert ho]
    exact ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
      fun h ↦ hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hh : modulus t ∣ N-p

  · rw [ite_eq_left hh,mul_one]
    have hb : (start N p).card ≤ (start N p \ t).card + 2 :=
      (card_sdiff_add_card_inter (start N p) t).symm.le.trans (Nat.add_le_add_left (overlap hn p ht) _)
    have hr' : ((start N p).card:ℝ) - 2 ≤ ((start N p \ t).card:ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast hb
    refine hr'.trans_eq ?_
    rw [show (start N p \ t) = (anchors N 0).filter (fun r ↦ r ∉ t ∧ r ∣ N-p) by
      ext r
      simp only [start,mem_sdiff,mem_filter]
      tauto,← sum_boole]
    refine sum_congr rfl fun r hr ↦ ?_
    by_cases ho : r ∈ t
    · simp [ho]
    · simp [extend,ho,eq r hr ho,hh]
  · rw [ite_eq_right hh,mul_zero]
    exact sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

theorem lower_paid (hn : threshold ≤ N) (he : Even N) :
    0.000005815 * H N < paid N := by
  have h : raw N = ∑ p ∈ V20.survivors N, (localCount N p:ℝ) := by
    simp only [raw,actual,← Prime55.count_eq,S14.count,localCount,← sum_boole]
    rw [sum_comm]
  refine (lower hn he).trans_le ((sub_le_sub h.le (extra_ge hn)).trans ?_)
  rw [← sum_sub_distrib,paid]
  refine sum_le_sum fun p _ ↦ ?_
  have sub : smallCount N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (low_sub hn))
  by_cases ha : (start N p).card = 2
  · have hs : sideCount N p ≤ countAt N p 1 :=
      card_le_card (filter_subset_filter _ (side_sub hn))
    have hb : sideCount N p ≤ more N p :=
      hs.trans (single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
        (show 0 ∈ range 11 by decide))
    have ht : localCount N p ≤ more N p := by
      rw [local_eq hn]
      apply le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (sub.trans_eq ha)))
      simpa using hb
    simp [pay,ha]
    exact ht
  · rw [pay,ite_eq_right ha]
    by_cases hx : (start N p).card < 2
    · simp [local_eq hn,Nat.choose_eq_zero_of_lt (sub.trans_lt hx)]
    have hh : (3:ℝ) ≤ (start N p).card := by exact_mod_cast (by omega : 3 ≤ (start N p).card)
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (localCount N p))]

#print axioms lower_paid

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.000005815 * H N < Mix97.paid N + A98N20.gain N := by
  refine (lower_paid hn he).trans_le (le_add_of_nonneg_right ?_)
  exact sum_nonneg fun _ _ ↦ by unfold A98N20.residual; split_ifs <;> positivity
#print axioms joint

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76685886780913648126938 * H N + A98N20.gain N / 6 < (D12 N:ℝ) := by
  have h := Score98.chen hn he
  unfold Score98.savedCredit Score98.raised Full96.savedCredit at h
  rw [A96N15.remainder_eq] at h
  have hp := P13.hpos (above hn)
  have h11 : 0 ≤ A97N20.refund11 N := A97N20.outside_nn _ _ _
  linarith only [h,A97N15.loss hn he,lower_paid hn he,A95N17.extra_nn hn he,
    A95N20.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp,h11]
#print axioms d12
end Article169.A99N20
