import Score99
/-! A staircase in the two-anchor / one-side-prime region. The analytic
estimates are uniform versions of A99N20. Different steps have disjoint
side-prime support, even though their anchor cutoffs are nested. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
open scoped Classical
namespace Article169.A100N20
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
structure Panel where
  x : ℝ
  lo : ℝ
  hi : ℝ
  xl : ordinary ≤ x
  xu : x ≤ 0.105
  al : 0.105 ≤ lo
  ab : lo ≤ hi
  bu : hi ≤ Range52.edge (1+1)
  be : hi ≤ 1
  cap : 0.28695 = hi + x * 2
  xp : 1/10^20 ≤ mu ordinary x
  yp : 0 ≤ mu lo hi

variable (d : Panel)
def low (N : ℕ) := strip N ordinary d.x
def side (N : ℕ) := strip N d.lo d.hi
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


theorem low_sub (hn : threshold ≤ N) : low d N ⊆ anchors N 0 :=
  stripSub hn (by decide) (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary])
    (d.xu.trans (by norm_num [Range52.edge,Tables.edges,List.getD]))
theorem side_sub (hn : threshold ≤ N) : side d N ⊆ anchors N 1 := by
  refine Subset.trans ?_ (stripSub (a:=0.105) hn (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) d.bu)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N 0.105 ≤ Cut.z N d.lo :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN d.al)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,fun h' ↦ g ?_⟩,hd⟩
  obtain ⟨hu,hp'⟩ := mem_filter.mp h'
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp'⟩
def triples (N : ℕ) := (rows (side d N) (low d N)).image pack
def mass3 (N : ℕ) := ∑ t ∈ triples d N, 1 / ((modulus t).totient:ℝ)
def actual (N : ℕ) (t : Finset ℕ) := V04.restricted N ordinary (fun _ ↦ 1) (modulus t)
def raw (N : ℕ) := ∑ t ∈ triples d N, actual N t


private theorem side_early (hn : threshold ≤ N) : side d N ⊆ early N :=
  (side_sub d hn).trans ((Article169.Next75A19.sub N).trans (Article169.BQ14.side_sub N))
private theorem low_early (hn : threshold ≤ N) : low d N ⊆ early N :=
  (low_sub d hn).trans (Article169.BQ14.first N)
private theorem dis (hn : threshold ≤ N) : Disjoint (side d N) (low d N) :=
  (Article169.Next75A19.dis N).symm.mono (side_sub d hn) (low_sub d hn)
private theorem support (hn : threshold ≤ N) : triples d N ⊆ (early N).powersetCard 3 :=
  Article169.BQ14.support (side_early d hn) (low_early d hn) (dis d hn)
private theorem prime0 (hq : r ∈ anchors N 0) : r.Prime :=
  BD05.early_prime N r (Article169.BQ14.first N hq)


def volume := mu d.lo d.hi * (mu ordinary d.x * (mu ordinary d.x - 1/10^20) / 2)
theorem mass_lower (hn : threshold ≤ N) : volume d ≤ mass3 d N := by
  have hd := dis d hn
  have hx : mu ordinary d.x ≤ Z10.mass (low d N) :=
    Article169.Next75A19.strip_mass hn (by norm_num [ordinary]) d.xl (d.xu.trans (by norm_num))
  have hy : mu d.lo d.hi ≤ Z10.mass (side d N) :=
    Article169.Next75A19.strip_mass hn (le_trans (by norm_num) d.al) d.ab d.be
  have hp := BD11.pair_lower hn ((low_sub d hn).trans (filter_subset _ _)) d.xp hx
  have hu := sub_nonneg.mpr d.xp
  have hv : 0 ≤ mu ordinary d.x := le_trans (by norm_num) d.xp
  refine (mul_le_mul hy hp (div_nonneg (mul_nonneg hv hu) (by norm_num)) (d.yp.trans hy)).trans_eq ?_
  rw [mass3,triples,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pq := BD05.early_prime N q (side_early d hn hq)
  have su := (mem_powersetCard.mp hu).1
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (su h)
  have co : Nat.Coprime q (modulus u) := by
    refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
    exact (Nat.coprime_primes pq (BD05.early_prime N a
      (low_early d hn (su ha)))).mpr
        (fun h ↦ nq (h.symm ▸ ha))
  change _ = 1 / ((modulus (insert q u)).totient : ℝ)
  rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
    Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

private theorem prod_le (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    (modulus t:ℝ) ≤ (N:ℝ)^(0.28695:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hd := dis d hn
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (hs h)
  have ql : (q:ℝ) < (N:ℝ)^d.hi := Nat.lt_ceil.mp
    (Article169.BD11.inside (mem_filter.mp hq).1).2.2
  change (modulus (insert q u):ℝ) ≤ _
  rw [modulus,prod_insert nq,Nat.cast_mul,show (0.28695:ℝ) = d.hi + d.x * u.card by rw [hc]; simpa only [Nat.cast_ofNat] using d.cap,
    rpow_add (zero_lt_one.trans hN),Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
  refine mul_le_mul ql.le ?_ (by positivity) (by positivity)
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ h ↦
    (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hs h)).1).2.2).le


private theorem at_least (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    (N:ℝ)^(0.279:ℝ) ≤ (modulus t:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have nq : q ∉ u := fun h ↦ disjoint_left.mp (dis d hn) hq (hs h)
  have hq' : (N:ℝ)^(0.105:ℝ) ≤ (q:ℝ) := (rpow_le_rpow_of_exponent_le hN.le d.al).trans (Nat.le_of_ceil_le (Article169.BD11.inside (mem_filter.mp hq).1).2.1)
  change _ ≤ (modulus (insert q u):ℝ)
  rw [modulus,prod_insert nq,Nat.cast_mul,show (0.279:ℝ) = 0.105 + 0.087 * u.card by rw [hc]; norm_num,
    rpow_add (zero_lt_one.trans hN),Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
  refine mul_le_mul hq' ?_ (by positivity) (by positivity)
  refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ h ↦ ?_
  exact (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary] : (0.087:ℝ) ≤ ordinary)).trans
    (Nat.le_of_ceil_le (Article169.BD11.inside (mem_filter.mp (hs h)).1).2.1)

private theorem s_upper (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary) ≤ 2.539 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hm := lt_of_lt_of_le (by positivity) (at_least d hn ht)
  have htop : Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.220899:ℝ) := by
    refine max_le (rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])) ?_
    rw [BE07.radius,div_le_iff₀ hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (at_least d hn ht) (by positivity))
    rw [← rpow_add h0]
    norm_num
  have h := log_le_log (lt_of_lt_of_le (by unfold Core53.z; positivity) (le_max_left _ _)) htop
  rw [log_rpow h0] at h
  rw [Core53.z,log_rpow h0,div_le_iff₀ (mul_pos (by norm_num [ordinary]) (log_pos hN))]
  refine h.trans ?_
  unfold ordinary
  linarith only [log_pos hN]

private theorem lower_factor (hn : threshold ≤ N) (ht : t ∈ triples d N) :
    0.53768 ≤ Kernel53.factor false N ordinary (BE07.radius N t) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
  have hu : s ≤ 2.539 := s_upper d hn ht
  have hm : (0:ℝ) < modulus t := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
      (BD05.early_prime N p ((mem_powersetCard.mp (support d hn ht)).1 h)).pos)
  have hr : (N:ℝ)^(0.212949:ℝ) ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left (prod_le d hn ht) (by positivity)).trans ?_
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

theorem raw_lower (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.53768 * scale N * mass3 d N - 1.00000000000001 * A85N12.fee a 3 ≤ raw d N := by
  have herr := A85N12.localized a (s:=triples d N) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun _ ht ↦ by obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (support d hn ht); exact ⟨l,hl⟩)
    (fun _ ht ↦ (mem_powersetCard.mp (support d hn ht)).2)
    (fun _ ht ↦ BG17.support hn (support d hn ht)) false

  have hl : 0.53768 * scale N * mass3 d N ≤
      ∑ t ∈ triples d N, Dual69.lowerPrice N t := by
    rw [mass3,mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    unfold Dual69.lowerPrice Ideal53.price scale
    convert mul_le_mul_of_nonneg_left (lower_factor d hn ht) hc using 1 <;> ring
  refine (sub_le_sub hl herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold Dual69.lowerPrice
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _


open private Article169.Mix97.eligible from Mix97
private theorem level4 (hn : threshold ≤ N) (ht : t ∈ triples d N)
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
        (mem_powersetCard.mp (support d hn ht)).1) h)).pos)
  have hprod : (modulus u:ℝ) ≤ (N:ℝ)^(u₀ + 0.28695:ℝ) := by
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    refine (mul_le_mul hp (prod_le d hn ht) (by positivity) (by positivity)).trans ?_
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
        (BD05.early_prime N p ((mem_powersetCard.mp (support d hn ht)).1 h)).pos)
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
    have hv := s_upper d hn ht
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

private theorem all4 (hn : threshold ≤ N) (ht : t ∈ triples d N)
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
  exact (level4 d hn ht hr ho le_rfl hp (K:=2.872) (by norm_num) (by norm_num)).1
private def links (N : ℕ) (S : Finset ℕ) :=
  (triples d N ×ˢ S).filter (fun x ↦ x.2 ∉ x.1)
private def extend (x : Finset ℕ × ℕ) := insert x.2 x.1
def extra (N : ℕ) (S : Finset ℕ) := ∑ x ∈ links d N S, actual N (extend x)

private theorem link_sub (hn : threshold ≤ N) (hS : S ⊆ anchors N 0)
    (u : Finset ℕ) (hu : u ∈ (links d N S).image extend) :
    u ⊆ early N ∧ u.card = 4 ∧ (modulus u:ℝ)*Kernel53.level N ordinary (BE07.radius N u) ≤
        (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨⟨t,r⟩,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨h,o⟩ := mem_filter.mp hx
  obtain ⟨ht,hr⟩ := mem_product.mp h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (support d hn ht)
  have ho : r ∉ t := o
  refine ⟨insert_subset (Article169.BQ14.first N (hS hr)) hs,?_,all4 d hn ht (hS hr) ho⟩
  rw [extend,card_insert_of_notMem ho,hc]

private theorem mult (S : Finset ℕ) (u : Finset ℕ) :
    ((links d N S).filter fun x ↦ extend x = u).card ≤ u.card := by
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
    extra d N S ≤ (∑ x ∈ links d N S, BG17.main N (extend x)) +
      4.00000000000004 * A85N12.fee a 4 := by
  let F := (links d N S).image extend
  let e := fun t => |Kernel53.test true N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) -
    Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N)|
  have h := A85N12.localized a (s:=F) (k:=4) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun u hu ↦ Article169.Mix97.eligible hn (link_sub d hn hS u hu).1)
    (fun u hu ↦ (link_sub d hn hS u hu).2.1)
    (fun u hu ↦ (link_sub d hn hS u hu).2.2) true
  have hf : (∑ x ∈ links d N S, e (extend x)) ≤ 4 * (∑ u ∈ F, e u) := by
    rw [← sum_fiberwise_of_maps_to (g:=extend) (t:=F) (fun x hx => mem_image_of_mem _ hx),mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [sum_congr rfl (fun _ hx => congrArg e (mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact_mod_cast (mult (N:=N) d S u).trans_eq (link_sub d hn hS u hu).2.1
  rw [← sub_le_iff_le_add',extra,←sum_sub_distrib]
  apply le_trans (b:=∑ x ∈ links d N S, e (extend x))
  · refine sum_le_sum fun x _ => ?_
    have h₁ := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus (extend x)) (BE07.radius N (extend x))).2
    exact (sub_le_sub h₁ le_rfl).trans (le_abs_self _)
  change (∑ u ∈ F, e u) ≤ _ at h
  linarith only [hf,h]

private theorem scale_pos (hn : threshold ≤ N) (he : Even N) : 0 ≤ scale N :=
  (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (BG08.base_lower hn he)


private def main (N : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ links d N S, BG17.main N (extend x)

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
    main d N S ≤ K * scale N * mass3 d N * Z10.mass S := by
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
      ((mem_powersetCard.mp (support d hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have hp : (r:ℝ) ≤ (N:ℝ)^u := (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hsub hr)).1).2.2).le
  have h := mul_le_mul_of_nonneg_left (level4 d hn ht (hS hr) ho hu hp hk hk').2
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
  main d N (seg N u) ≤ K * scale N * mass3 d N * Z10.mass (seg N u) - D * scale N * mass3 d N

private theorem advance {u v K L D E : ℝ} (hn : threshold ≤ N) (he : Even N)
    (h : priced d N u K D) (hu : ordinary ≤ u) (huv : u ≤ v) (hv : v ≤ 0.105)
    (hkl : K ≤ L) (hl : 0.000001 ≤ L)
    (hl' : 3.5621452 ≤ (L-0.000001) * ((0.212949-v)*11.49))
    (hd : E ≤ D + (L-K) * Article169.Next75A19.mass ordinary u) : priced d N v L E := by
  have sub := subseg hn huv
  have ss : links d N (seg N u) ⊆ links d N (seg N v) :=
    filter_subset_filter _ (product_subset_product (Subset.refl _) sub)
  have eq : links d N (seg N v \ seg N u) = links d N (seg N v) \ links d N (seg N u) := by
    ext x
    simp only [links,mem_filter,mem_sdiff,mem_product]
    tauto
  have hdiff := limit d hn he hv (show seg N v \ seg N u ⊆ seg N v from sdiff_subset) hl hl'
  have hm : Article169.Next75A19.mass ordinary u ≤ Z10.mass (seg N u) :=
    Article169.Next75A19.strip_mass hn (by norm_num [ordinary]) hu (by linarith only [huv,hv])
  have hx : 0 ≤ scale N * mass3 d N := mul_nonneg (scale_pos hn he)
    (show 0 ≤ mass3 d N from sum_nonneg fun _ _ ↦ by positivity)
  have hy := mul_le_mul_of_nonneg_right (hd.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hkl)))) hx
  unfold priced at h ⊢
  unfold main Z10.mass at hdiff
  rw [eq,sum_sdiff_eq_sub ss,sum_sdiff_eq_sub sub] at hdiff
  unfold main Z10.mass at h ⊢
  unfold Z10.mass at hy
  linarith only [hy,hdiff,h]

theorem price (hn : threshold ≤ N) (he : Even N) :
    main d N (anchors N 0) ≤ 0.498513 * scale N * mass3 d N := by
  have h1 : priced d N 0.0875 2.4712949 0.000000000 := by
    unfold priced
    rw [show (0.000000000:ℝ) = 0 by norm_num,zero_mul,zero_mul,sub_zero]
    exact limit d hn he (by norm_num) (Subset.refl _) (by norm_num) (by norm_num)
  have h2 : priced d N 0.0880 2.4811841 0.000053011 := by
    apply advance d hn he h1 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h3 : priced d N 0.0885 2.4911528 0.000163250 := by
    apply advance d hn he h2 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h4 : priced d N 0.0890 2.5012019 0.000331310 := by
    apply advance d hn he h3 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h5 : priced d N 0.0895 2.5113324 0.000557800 := by
    apply advance d hn he h4 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h6 : priced d N 0.0900 2.5215453 0.000843338 := by
    apply advance d hn he h5 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h7 : priced d N 0.0905 2.5318416 0.001188555 := by
    apply advance d hn he h6 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h8 : priced d N 0.0910 2.5422223 0.001594094 := by
    apply advance d hn he h7 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h9 : priced d N 0.0915 2.5526885 0.002060613 := by
    apply advance d hn he h8 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h10 : priced d N 0.0920 2.5632413 0.002588784 := by
    apply advance d hn he h9 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h11 : priced d N 0.0925 2.5738816 0.003179279 := by
    apply advance d hn he h10 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h12 : priced d N 0.0930 2.5846107 0.003832805 := by
    apply advance d hn he h11 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h13 : priced d N 0.0935 2.5954296 0.004550065 := by
    apply advance d hn he h12 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h14 : priced d N 0.0940 2.6063394 0.005331780 := by
    apply advance d hn he h13 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h15 : priced d N 0.0945 2.6173413 0.006178690 := by
    apply advance d hn he h14 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h16 : priced d N 0.0950 2.6284366 0.007091557 := by
    apply advance d hn he h15 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h17 : priced d N 0.0955 2.6396263 0.008071133 := by
    apply advance d hn he h16 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h18 : priced d N 0.0960 2.6509116 0.009118199 := by
    apply advance d hn he h17 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h19 : priced d N 0.0965 2.6622939 0.010233567 := by
    apply advance d hn he h18 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h20 : priced d N 0.0970 2.6737743 0.011418036 := by
    apply advance d hn he h19 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h21 : priced d N 0.0975 2.6853542 0.012672448 := by
    apply advance d hn he h20 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h22 : priced d N 0.0980 2.6970349 0.013997649 := by
    apply advance d hn he h21 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h23 : priced d N 0.0985 2.7088176 0.015394489 := by
    apply advance d hn he h22 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h24 : priced d N 0.0990 2.7207036 0.016863843 := by
    apply advance d hn he h23 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h25 : priced d N 0.0995 2.7326945 0.018406636 := by
    apply advance d hn he h24 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h26 : priced d N 0.1000 2.7447915 0.020023761 := by
    apply advance d hn he h25 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h27 : priced d N 0.1005 2.7569961 0.021716162 := by
    apply advance d hn he h26 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h28 : priced d N 0.1010 2.7693098 0.023484801 := by
    apply advance d hn he h27 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h29 : priced d N 0.1015 2.7817339 0.025330626 := by
    apply advance d hn he h28 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h30 : priced d N 0.1020 2.7942700 0.027254644 := by
    apply advance d hn he h29 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h31 : priced d N 0.1025 2.8069195 0.029257849 := by
    apply advance d hn he h30 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h32 : priced d N 0.1030 2.8196842 0.031341313 := by
    apply advance d hn he h31 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h33 : priced d N 0.1035 2.8325654 0.033506045 := by
    apply advance d hn he h32 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h34 : priced d N 0.1040 2.8455649 0.035753152 := by
    apply advance d hn he h33 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h35 : priced d N 0.1045 2.8586843 0.038083725 := by
    apply advance d hn he h34 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h36 : priced d N 0.105 2.8719252 0.040498873 := by
    apply advance d hn he h35 <;> norm_num [ordinary,Article169.Next75A19.mass]
  unfold priced at h36
  rw [seg0 hn] at h36
  have hm : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hx : 0 ≤ scale N * mass3 d N := mul_nonneg (scale_pos hn he)
    (show 0 ≤ mass3 d N from sum_nonneg fun _ _ ↦ by positivity)
  linarith only [h36,mul_le_mul_of_nonneg_left hm hx,hx]


def credit := 12.9023388 * volume d * 0.039167 - 0.000000000031
theorem lower (hn : threshold ≤ N) (he : Even N) :
    credit d * H N < raw d N - extra d N (anchors N 0) := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := raw_lower d a hn he
  have h₂ := charge d a hn he (Subset.refl (anchors N 0))
  have h₃ := price d hn he
  unfold main at h₃

  have hs := mul_le_mul_of_nonneg_right (BG08.base_lower hn he)
    (show 0 ≤ mass3 d N from sum_nonneg fun _ _ ↦ by positivity)
  change 12.9023388 * H N * mass3 d N ≤ scale N * mass3 d N at hs
  have hm := mul_le_mul_of_nonneg_left (mass_lower d hn) (P13.hpos (above hn)).le
  have hy (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h₁ h₂
  unfold credit
  linarith only [h₁,h₂,h₃,ha,hs,hm,hy 1,hy 2,hy 3,hy 4,
    A85N12.split_net a,P13.hpos (above hn)]
open Mix97 (pay paid)
private def smallCount (N p : ℕ) := ((low d N).filter fun r ↦ r ∣ N-p).card
private def sideCount (N p : ℕ) := ((side d N).filter fun r ↦ r ∣ N-p).card
open Anchor57 (start)
open A92N06.Extra (more)
open BQ16 (countAt)
private def localCount (N p : ℕ) :=
  ((triples d N).filter fun t ↦ modulus t ∣ N-p).card


private theorem local_eq (hn : threshold ≤ N) (p : ℕ) :
    localCount d N p = sideCount d N p * (smallCount d N p).choose 2 := by
  have hd := dis d hn
  rw [localCount,triples,filter_image,card_image_of_injOn
    ((Article169.BQ14.unique hd).mono (by exact_mod_cast (filter_subset _ _)))]
  rw [Article169.BQ14.row_hits (side_early d hn) (low_early d hn)
    hd,card_product,card_powersetCard]
  rfl

private theorem overlap (hn : threshold ≤ N) (p : ℕ) (ht : t ∈ triples d N) :
    (start N p ∩ t).card ≤ 2 := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  refine (card_le_card ?_).trans_eq hc
  intro r hr
  obtain ⟨hr₁,hr₂⟩ := mem_inter.mp hr
  rcases mem_insert.mp (show r ∈ insert q u from hr₂) with rfl|h
  · exact False.elim (disjoint_left.mp (Article169.Next75A19.dis N)
      (mem_filter.mp hr₁).1 (side_sub d hn hq))
  · exact h

private theorem extra_ge (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, (((start N p).card:ℝ) - 2) * localCount d N p) ≤
      extra d N (anchors N 0) := by
  simp only [extra,actual,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := links d N (anchors N 0))]
  refine sum_le_sum fun p _ ↦ ?_
  rw [links,sum_filter,sum_product,localCount,← sum_boole,mul_sum]
  refine sum_le_sum fun t ht ↦ ?_
  have prt : ∀ a ∈ t, Nat.Prime a :=
    fun a h ↦ BD05.early_prime N a ((mem_powersetCard.mp (support d hn ht)).1 h)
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
      (card_sdiff_add_card_inter (start N p) t).symm.le.trans (Nat.add_le_add_left (overlap d hn p ht) _)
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


def bucket (N : ℕ) := ∑ p ∈ V20.survivors N,
  if (start N p).card = 2 then (sideCount d N p:ℝ) else 0

theorem bucket_lower (hn : threshold ≤ N) (he : Even N) :
    credit d * H N < bucket d N := by
  have h : raw d N = ∑ p ∈ V20.survivors N, (localCount d N p:ℝ) := by
    simp only [raw,actual,← Prime55.count_eq,S14.count,localCount,← sum_boole]
    rw [sum_comm]
  refine (lower d hn he).trans_le ((sub_le_sub h.le (extra_ge d hn)).trans ?_)
  rw [← sum_sub_distrib,bucket]
  refine sum_le_sum fun p _ ↦ ?_
  have sub : smallCount d N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (low_sub d hn))
  by_cases ha : (start N p).card = 2

  · have ht : localCount d N p ≤ sideCount d N p := by
      rw [local_eq d hn]
      apply le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (sub.trans_eq ha)))
      simp
    simp [ha]
    exact ht
  · rw [ite_eq_right ha]
    by_cases hx : (start N p).card < 2
    · simp [local_eq d hn,Nat.choose_eq_zero_of_lt (sub.trans_lt hx)]
    have hh : (3:ℝ) ≤ (start N p).card := by exact_mod_cast (by omega : 3 ≤ (start N p).card)
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (localCount d N p))]

set_option maxHeartbeats 750000
/-- Count only the side primes already covered, on rows with exactly two anchors. -/
def tally (N : ℕ) (u : ℝ) := ∑ p ∈ V20.survivors N,
  if (start N p).card = 2 then
    (((strip N 0.105 u).filter fun r ↦ r ∣ N-p).card:ℝ) else 0

private theorem strips_join (hn : threshold ≤ N) :
    Disjoint (strip N 0.105 d.lo) (side d N) ∧
    strip N 0.105 d.lo ∪ side d N = strip N 0.105 d.hi := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have inc {a b : ℝ} (h : a ≤ b) : primes (Cut.z N a) ⊆ primes (Cut.z N b) := by
    have hz : Cut.z N a ≤ Cut.z N b := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
    intro r hr
    obtain ⟨hu,hp⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hu).trans_le hz),hp⟩
  constructor
  · refine disjoint_left.mpr fun r hx hy ↦ ?_
    exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_sdiff.mp (mem_filter.mp hx).1).1
  ext r
  have h₁ : r ∈ primes (Cut.z N 0.105) → r ∈ primes (Cut.z N d.lo) := fun h ↦ inc d.al h
  have h₂ : r ∈ primes (Cut.z N d.lo) → r ∈ primes (Cut.z N d.hi) := fun h ↦ inc d.ab h
  constructor
  · intro hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨ha,hd⟩ := mem_filter.mp h
      obtain ⟨hb,hc⟩ := mem_sdiff.mp ha
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₂ hb,hc⟩,hd⟩
    · obtain ⟨ha,hd⟩ := mem_filter.mp h
      obtain ⟨hb,hc⟩ := mem_sdiff.mp ha
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,fun e ↦ hc (h₁ e)⟩,hd⟩
  intro hx
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  obtain ⟨hb,hc⟩ := mem_sdiff.mp ha
  by_cases hy : r ∈ primes (Cut.z N d.lo)
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,hc⟩,hd⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,hy⟩,hd⟩))

theorem tally_add (hn : threshold ≤ N) :
    tally N d.lo + bucket d N = tally N d.hi := by
  obtain ⟨hd,hu⟩ := strips_join d hn
  unfold tally bucket sideCount
  rw [← sum_add_distrib,← hu]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add]
  split_ifs <;> simp

theorem tally_le (hn : threshold ≤ N) {u : ℝ} (hu : u ≤ Range52.edge (1+1)) :
    tally N u ≤ paid N := by
  have hs : strip N 0.105 u ⊆ anchors N 1 :=
    stripSub hn (by decide) (by norm_num [Range52.edge,Tables.edges,List.getD]) hu
  refine sum_le_sum fun p _ ↦ ?_
  have hb : ((strip N 0.105 u).filter fun r ↦ r ∣ N-p).card ≤ countAt N p 1 :=
    card_le_card (filter_subset_filter _ hs)
  have hm : countAt N p 1 ≤ more N p :=
    single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
      (show 0 ∈ range 11 by decide)
  unfold pay
  split_ifs
  · exact_mod_cast hb.trans hm
  · exact le_rfl

private theorem step (hn : threshold ≤ N) (he : Even N) {a b : ℝ}
    (h : a * H N ≤ tally N d.lo) (h' : b ≤ a + credit d) :
    b * H N < tally N d.hi := by
  rw [← tally_add d hn]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h' (P13.hpos (above hn)).le) ?_
  rw [add_mul]
  exact add_lt_add_of_le_of_lt h (bucket_lower d hn he)


private theorem start_tally (N : ℕ) : 0 * H N ≤ tally N 0.105 := by
  rw [zero_mul]
  exact sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private def p1 : Panel := by
  refine ⟨0.0908935, 0.105, 0.105163, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1 (hn : threshold ≤ N) (he : Even N) :
    0.00000073833105 * H N < tally N 0.105163 :=
  step p1 hn he (a:=0) (start_tally N)
    (by norm_num [credit,volume,p1,Article169.Next75A19.mass,ordinary])

private def p2 : Panel := by
  refine ⟨0.090811, 0.105163, 0.105328, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2 (hn : threshold ≤ N) (he : Even N) :
    0.00000145367213 * H N < tally N 0.105328 :=
  step p2 hn he (a:=0.00000073833105) ((bound1 hn he).le)
    (by norm_num [credit,volume,p2,Article169.Next75A19.mass,ordinary])

private def p3 : Panel := by
  refine ⟨0.090728, 0.105328, 0.105494, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3 (hn : threshold ≤ N) (he : Even N) :
    0.00000214164091 * H N < tally N 0.105494 :=
  step p3 hn he (a:=0.00000145367213) ((bound2 hn he).le)
    (by norm_num [credit,volume,p3,Article169.Next75A19.mass,ordinary])

private def p4 : Panel := by
  refine ⟨0.0906435, 0.105494, 0.105663, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4 (hn : threshold ≤ N) (he : Even N) :
    0.00000280995468 * H N < tally N 0.105663 :=
  step p4 hn he (a:=0.00000214164091) ((bound3 hn he).le)
    (by norm_num [credit,volume,p4,Article169.Next75A19.mass,ordinary])

private def p5 : Panel := by
  refine ⟨0.0905585, 0.105663, 0.105833, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5 (hn : threshold ≤ N) (he : Even N) :
    0.00000345053277 * H N < tally N 0.105833 :=
  step p5 hn he (a:=0.00000280995468) ((bound4 hn he).le)
    (by norm_num [credit,volume,p5,Article169.Next75A19.mass,ordinary])

private def p6 : Panel := by
  refine ⟨0.090472, 0.105833, 0.106006, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6 (hn : threshold ≤ N) (he : Even N) :
    0.00000407042448 * H N < tally N 0.106006 :=
  step p6 hn he (a:=0.00000345053277) ((bound5 hn he).le)
    (by norm_num [credit,volume,p6,Article169.Next75A19.mass,ordinary])

private def p7 : Panel := by
  refine ⟨0.0903845, 0.106006, 0.106181, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7 (hn : threshold ≤ N) (he : Even N) :
    0.00000466559532 * H N < tally N 0.106181 :=
  step p7 hn he (a:=0.00000407042448) ((bound6 hn he).le)
    (by norm_num [credit,volume,p7,Article169.Next75A19.mass,ordinary])

private def p8 : Panel := by
  refine ⟨0.090296, 0.106181, 0.106358, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8 (hn : threshold ≤ N) (he : Even N) :
    0.00000523582617 * H N < tally N 0.106358 :=
  step p8 hn he (a:=0.00000466559532) ((bound7 hn he).le)
    (by norm_num [credit,volume,p8,Article169.Next75A19.mass,ordinary])

private def p9 : Panel := by
  refine ⟨0.0902065, 0.106358, 0.106537, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9 (hn : threshold ≤ N) (he : Even N) :
    0.00000578094339 * H N < tally N 0.106537 :=
  step p9 hn he (a:=0.00000523582617) ((bound8 hn he).le)
    (by norm_num [credit,volume,p9,Article169.Next75A19.mass,ordinary])

private def p10 : Panel := by
  refine ⟨0.090115, 0.106537, 0.10672, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10 (hn : threshold ≤ N) (he : Even N) :
    0.00000630622533 * H N < tally N 0.10672 :=
  step p10 hn he (a:=0.00000578094339) ((bound9 hn he).le)
    (by norm_num [credit,volume,p10,Article169.Next75A19.mass,ordinary])

private def p11 : Panel := by
  refine ⟨0.0900225, 0.10672, 0.106905, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11 (hn : threshold ≤ N) (he : Even N) :
    0.00000680551831 * H N < tally N 0.106905 :=
  step p11 hn he (a:=0.00000630622533) ((bound10 hn he).le)
    (by norm_num [credit,volume,p11,Article169.Next75A19.mass,ordinary])

private def p12 : Panel := by
  refine ⟨0.0899285, 0.106905, 0.107093, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12 (hn : threshold ≤ N) (he : Even N) :
    0.00000728118355 * H N < tally N 0.107093 :=
  step p12 hn he (a:=0.00000680551831) ((bound11 hn he).le)
    (by norm_num [credit,volume,p12,Article169.Next75A19.mass,ordinary])

private def p13 : Panel := by
  refine ⟨0.089833, 0.107093, 0.107284, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13 (hn : threshold ≤ N) (he : Even N) :
    0.00000773278249 * H N < tally N 0.107284 :=
  step p13 hn he (a:=0.00000728118355) ((bound12 hn he).le)
    (by norm_num [credit,volume,p13,Article169.Next75A19.mass,ordinary])

private def p14 : Panel := by
  refine ⟨0.0897355, 0.107284, 0.107479, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14 (hn : threshold ≤ N) (he : Even N) :
    0.00000816199716 * H N < tally N 0.107479 :=
  step p14 hn he (a:=0.00000773278249) ((bound13 hn he).le)
    (by norm_num [credit,volume,p14,Article169.Next75A19.mass,ordinary])

private def p15 : Panel := by
  refine ⟨0.0896365, 0.107479, 0.107677, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15 (hn : threshold ≤ N) (he : Even N) :
    0.00000856619064 * H N < tally N 0.107677 :=
  step p15 hn he (a:=0.00000816199716) ((bound14 hn he).le)
    (by norm_num [credit,volume,p15,Article169.Next75A19.mass,ordinary])

private def p16 : Panel := by
  refine ⟨0.0895355, 0.107677, 0.107879, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound16 (hn : threshold ≤ N) (he : Even N) :
    0.00000894691199 * H N < tally N 0.107879 :=
  step p16 hn he (a:=0.00000856619064) ((bound15 hn he).le)
    (by norm_num [credit,volume,p16,Article169.Next75A19.mass,ordinary])

private def p17 : Panel := by
  refine ⟨0.0894325, 0.107879, 0.108085, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound17 (hn : threshold ≤ N) (he : Even N) :
    0.00000930361889 * H N < tally N 0.108085 :=
  step p17 hn he (a:=0.00000894691199) ((bound16 hn he).le)
    (by norm_num [credit,volume,p17,Article169.Next75A19.mass,ordinary])

private def p18 : Panel := by
  refine ⟨0.089327, 0.108085, 0.108296, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound18 (hn : threshold ≤ N) (he : Even N) :
    0.00000963732521 * H N < tally N 0.108296 :=
  step p18 hn he (a:=0.00000930361889) ((bound17 hn he).le)
    (by norm_num [credit,volume,p18,Article169.Next75A19.mass,ordinary])

private def p19 : Panel := by
  refine ⟨0.089219, 0.108296, 0.108512, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound19 (hn : threshold ≤ N) (he : Even N) :
    0.00000994730755 * H N < tally N 0.108512 :=
  step p19 hn he (a:=0.00000963732521) ((bound18 hn he).le)
    (by norm_num [credit,volume,p19,Article169.Next75A19.mass,ordinary])

private def p20 : Panel := by
  refine ⟨0.089108, 0.108512, 0.108734, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound20 (hn : threshold ≤ N) (he : Even N) :
    0.00001023415845 * H N < tally N 0.108734 :=
  step p20 hn he (a:=0.00000994730755) ((bound19 hn he).le)
    (by norm_num [credit,volume,p20,Article169.Next75A19.mass,ordinary])

private def p21 : Panel := by
  refine ⟨0.088994, 0.108734, 0.108962, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound21 (hn : threshold ≤ N) (he : Even N) :
    0.00001049708588 * H N < tally N 0.108962 :=
  step p21 hn he (a:=0.00001023415845) ((bound20 hn he).le)
    (by norm_num [credit,volume,p21,Article169.Next75A19.mass,ordinary])

private def p22 : Panel := by
  refine ⟨0.0888765, 0.108962, 0.109197, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound22 (hn : threshold ≤ N) (he : Even N) :
    0.00001073640356 * H N < tally N 0.109197 :=
  step p22 hn he (a:=0.00001049708588) ((bound21 hn he).le)
    (by norm_num [credit,volume,p22,Article169.Next75A19.mass,ordinary])

private def p23 : Panel := by
  refine ⟨0.088755, 0.109197, 0.10944, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound23 (hn : threshold ≤ N) (he : Even N) :
    0.00001095215972 * H N < tally N 0.10944 :=
  step p23 hn he (a:=0.00001073640356) ((bound22 hn he).le)
    (by norm_num [credit,volume,p23,Article169.Next75A19.mass,ordinary])

private def p24 : Panel := by
  refine ⟨0.0886285, 0.10944, 0.109693, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound24 (hn : threshold ≤ N) (he : Even N) :
    0.00001114485468 * H N < tally N 0.109693 :=
  step p24 hn he (a:=0.00001095215972) ((bound23 hn he).le)
    (by norm_num [credit,volume,p24,Article169.Next75A19.mass,ordinary])

private def p25 : Panel := by
  refine ⟨0.0884975, 0.109693, 0.109955, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound25 (hn : threshold ≤ N) (he : Even N) :
    0.00001131284852 * H N < tally N 0.109955 :=
  step p25 hn he (a:=0.00001114485468) ((bound24 hn he).le)
    (by norm_num [credit,volume,p25,Article169.Next75A19.mass,ordinary])

private def p26 : Panel := by
  refine ⟨0.0883595, 0.109955, 0.110231, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound26 (hn : threshold ≤ N) (he : Even N) :
    0.00001145792405 * H N < tally N 0.110231 :=
  step p26 hn he (a:=0.00001131284852) ((bound25 hn he).le)
    (by norm_num [credit,volume,p26,Article169.Next75A19.mass,ordinary])

private def p27 : Panel := by
  refine ⟨0.0882135, 0.110231, 0.110523, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound27 (hn : threshold ≤ N) (he : Even N) :
    0.00001157938493 * H N < tally N 0.110523 :=
  step p27 hn he (a:=0.00001145792405) ((bound26 hn he).le)
    (by norm_num [credit,volume,p27,Article169.Next75A19.mass,ordinary])

private def p28 : Panel := by
  refine ⟨0.0880575, 0.110523, 0.110835, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound28 (hn : threshold ≤ N) (he : Even N) :
    0.00001167705227 * H N < tally N 0.110835 :=
  step p28 hn he (a:=0.00001157938493) ((bound27 hn he).le)
    (by norm_num [credit,volume,p28,Article169.Next75A19.mass,ordinary])

private def p29 : Panel := by
  refine ⟨0.087888, 0.110835, 0.111174, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound29 (hn : threshold ≤ N) (he : Even N) :
    0.00001175090359 * H N < tally N 0.111174 :=
  step p29 hn he (a:=0.00001167705227) ((bound28 hn he).le)
    (by norm_num [credit,volume,p29,Article169.Next75A19.mass,ordinary])

private def p30 : Panel := by
  refine ⟨0.0876975, 0.111174, 0.111555, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound30 (hn : threshold ≤ N) (he : Even N) :
    0.00001180100239 * H N < tally N 0.111555 :=
  step p30 hn he (a:=0.00001175090359) ((bound29 hn he).le)
    (by norm_num [credit,volume,p30,Article169.Next75A19.mass,ordinary])

private def p31 : Panel := by
  refine ⟨0.087471, 0.111555, 0.112008, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound31 (hn : threshold ≤ N) (he : Even N) :
    0.00001182686959 * H N < tally N 0.112008 :=
  step p31 hn he (a:=0.00001180100239) ((bound30 hn he).le)
    (by norm_num [credit,volume,p31,Article169.Next75A19.mass,ordinary])

private def p32 : Panel := by
  refine ⟨0.087085, 0.112008, 0.11278, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound32 (hn : threshold ≤ N) (he : Even N) :
    0.00001182747692 * H N < tally N 0.11278 :=
  step p32 hn he (a:=0.00001182686959) ((bound31 hn he).le)
    (by norm_num [credit,volume,p32,Article169.Next75A19.mass,ordinary])


theorem lower_paid (hn : threshold ≤ N) (he : Even N) :
    0.00001182747692 * H N < Mix97.paid N :=
  (bound32 hn he).trans_le (tally_le hn (by norm_num [Range52.edge,Tables.edges,List.getD]))

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.00001182747692 * H N < Mix97.paid N + A98N20.gain N := by
  refine (lower_paid hn he).trans_le (le_add_of_nonneg_right ?_)
  exact sum_nonneg fun _ _ ↦ by unfold A98N20.residual; split_ifs <;> positivity

/-- Keep the one-anchor term untouched and debit only the prior paid floor. -/
theorem bridge (hn : threshold ≤ N) (he : Even N) :
    (Mix97.paid N - 0.000005815 * H N + A98N20.gain N) / 6 ≤ Score99.savedCredit N := by
  have hp := P13.hpos (above hn)
  have h11 : 0 ≤ A97N20.refund11 N := A97N20.outside_nn _ _ _
  unfold Score99.savedCredit Score98.savedCredit Score98.raised Full96.savedCredit
  rw [A96N15.remainder_eq]
  linarith only [A97N15.loss hn he,A95N17.extra_nn hn he,A95N20.gain_nn hn he,
    div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp,h11]

theorem saved (hn : threshold ≤ N) (he : Even N) :
    0.0000010020794866666666 * H N + A98N20.gain N / 6 < Score99.savedCredit N := by
  linarith only [lower_paid hn he,bridge hn he,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76685986988862314793598 * H N + A98N20.gain N / 6 < (D12 N:ℝ) := by
  linarith only [saved hn he,Score99.chen hn he]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76685986988862314793598 * H N < (D12 N:ℝ) := by
  have hg : 0 ≤ A98N20.gain N :=
    sum_nonneg fun _ _ ↦ by unfold A98N20.residual; split_ifs <;> positivity
  linarith only [chen hn he,hg]

end Article169.A100N20
