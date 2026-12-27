import A86N11
/-! Upper estimate for all positive free rows with at least two marks below
.16675. The mixed rectangle is charged at the actual larger prime, using
a bilinear majorant for the weighted upper kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.B86N11
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (box d left right stage u)
open A85N11 (live adjusted returned)
open private Article169.A81N07.facts Article169.A81N07.region Article169.A81N07.inj
 Article169.A81N07.X Article169.A81N07.base_lower Article169.A81N07.rad
 Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq
 Article169.A81N07.side_cnt Article169.A81N07.mid_cnt Article169.A81N07.cnt
 Article169.A81N07.small_price from A81N07
open private Article169.A85N11.Shift.corrected Article169.A85N11.Shift.rectangle_cost from A85N11
open private Article169.Next75A19.strip from Next75A19
open private Article169.A78N02.scale from A78N02
open private Article169.A77N01.log_down from A77N01
open private Article169.A86N11.split_interval Article169.A86N11.off_sub from A86N11
open private Article169.A79N07.off_pay from A79N07
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BQ01.other_eq from Route60.Q01
variable {N p q : ℕ} {x : ℕ × ℕ}
local notation "strip" => Article169.Next75A19.strip
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
local notation "region" => Article169.A81N07.region
local notation "X₀" => Article169.A81N07.X
attribute [local irreducible] Mertens52.eps

private def err (N m : ℕ) := |Kernel53.test true N m 0.105 (rad N m) (Kernel53.realAP N) -
    Ideal53.price true N m 0.105 (rad N m) (T09.X N)|

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, err N (d x)) ≤ 0.000187 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hb := a.cost
  have hp := P13.hpos (above hn)
  rw [← sum_image (Article169.A81N07.inj hn)]
  have hf : ∀ m ∈ (box N).image d, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.105 := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hc,hs,_⟩ := region hn hx
    exact ⟨hp,hc,hs⟩
  have hs : ∀ m ∈ (box N).image d, (m:ℝ) * Kernel53.level N 0.105 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    obtain ⟨hp,_,_,_,_,hu⟩ := region hn hx
    have hq : (N:ℝ)^size N (d x) = d x := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast hp)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899 - size N (d x) by linarith only [hu]))]
    calc
      _ = (N:ℝ)^size N (d x) * (N:ℝ)^(0.499899 - size N (d x)) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  unfold err
  rcases a.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    refine (A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.105)
      (by norm_num : (0:ℝ) ≤ 0.000001) _ (rad N) ?_ hf hs).trans ?_
    · exact fun _ _ => A81N07.small_beta hn he (by norm_num) (by norm_num) true _
    linarith only [ht,hp]
  refine (Article169.A85N11.Shift.corrected hn he hm true _ (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
  linarith only [hb,hp,mul_le_of_le_one_right hk (Article169.A85N11.Shift.rectangle_cost hn),
    Article169.A78N02.scale hn he]

private theorem factor {d : ℕ} (hn : threshold ≤ N) (hl : 0.21 ≤ size N d) (hu : size N d ≤ 0.30125) :
    Kernel53.factor true N 0.105 (rad N d) ≤
      (3.56214521 * 0.105) / (0.499899 - size N d) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.105 (rad N d)) / log (Core53.z N 0.105) =
      (0.499899-size N d)/0.105 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N d by linarith only [hu])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have hx : 0 < (0.499899-size N d)/0.105 := div_pos (by linarith only [hu]) (by norm_num)
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hx ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hl])),
    div_div_eq_mul_div]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right BP15.constant_upper (by norm_num : (0:ℝ) ≤ 0.105))
    (by linarith only [hu] : 0 ≤ 0.499899-size N d)) he).trans ?_
  rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ (by linarith only [hu] : 0 < 0.499899-size N d)]
  linarith only [hl]

private def plane (r s : ℝ) := (11.829*s - 1.237)*r + (0.755*s - 0.057)
private def residue (r s : ℝ) :=
  plane r s * (0.499899-r-s) - (s-0.07775)*(3.56214521*0.105)

private theorem vertical {r s : ℝ} (hr : 0 ≤ r) (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675)
    (hl : 0 ≤ residue r 0.1345) (hh : 0 ≤ residue r 0.16675) :
    0 ≤ residue r s := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  unfold residue plane at *
  linarith only [mul_nonneg (sub_nonneg.mpr hu) hl,mul_nonneg (sub_nonneg.mpr hs) hh,
    mul_nonneg (show 0 ≤ 11.829*r+0.755 by positivity) h]

private theorem kernel {r s : ℝ} (hr : 0.105 ≤ r) (ht : r ≤ 0.1345)
    (hs : 0.1345 ≤ s) (hu : s ≤ 0.16675) :
    (s-0.07775)*((3.56214521*0.105)/(0.499899-(r+s))) ≤ plane r s := by
  rw [← mul_div_assoc,div_le_iff₀ (by linarith only [hu,ht] : 0 < 0.499899-(r+s))]
  have hl := vertical (r:=0.105) (by norm_num) hs hu
    (by norm_num [residue,plane]) (by norm_num [residue,plane])
  have hh := vertical (r:=0.1345) (by norm_num) hs hu
    (by norm_num [residue,plane]) (by norm_num [residue,plane])
  have h := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht)
  unfold residue plane at *
  linarith only [mul_nonneg (sub_nonneg.mpr ht) hl,mul_nonneg (sub_nonneg.mpr hr) hh,
    mul_nonneg (show 0 ≤ 11.829*s-1.237 by linarith only [hs]) h]

private def wt (N : ℕ) (x : ℕ × ℕ) := size N x.2 - 0.07775
private def main (N : ℕ) (x : ℕ × ℕ) :=
  plane (size N x.1) (size N x.2) * (Z13.a x.1 * Z13.a x.2)
private def act (N : ℕ) (x : ℕ × ℕ) :=
  V04.restricted N 0.105 (fun _ => 1) (d x)

private theorem point (hn : threshold ≤ N) (he : Even N) (hx : x ∈ box N) :
    wt N x * act N x ≤ X₀ N * main N x + 0.089 * err N (d x) := by
  obtain ⟨_,_,_,hs,hl,hu⟩ := region hn hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  obtain ⟨pr,_,hlr,hr⟩ := facts hn h₁
  obtain ⟨pq,_,hq,huq⟩ := facts hn h₂
  have hne : x.1 ≠ x.2 := fun h => by rw [h] at hr; exact hr.not_ge hq
  have ht : 1/((d x).totient:ℝ) = Z13.a x.1 * Z13.a x.2 := by
    rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
    have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,pq]
    rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hw : 0 ≤ wt N x := by unfold wt; linarith only [hq]
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (d x) (rad N (d x))).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N (d x) 0.105 (rad N (d x)) (Kernel53.realAP N) -
      Ideal53.price true N (d x) 0.105 (rad N (d x)) (T09.X N)))
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold wt; linarith only [huq]) (abs_nonneg _))
  have hf := factor hn (by linarith only [hl] : 0.21 ≤ size N (d x)) hu
  rw [hs] at hf
  have hh := (mul_le_mul_of_nonneg_left hf hw).trans (kernel hlr hr.le hq huq.le)
  unfold main
  rw [← ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : (0:ℝ) ≤ 1/((d x).totient:ℝ))) hX)
  unfold Article169.A81N07.X Ideal53.price
  exact le_of_eq (by ring)

private theorem left_upper (hn : threshold ≤ N) :
    (∑ q ∈ left N, Z13.a q) ≤ 0.247604 := by
  have eq := Article169.A86N11.split_interval hn
    (by norm_num : (0.105:ℝ) ≤ 0.1195) (by norm_num : (0.1195:ℝ) ≤ 0.1345)
  rw [left,eq.1,sum_union eq.2]
  have h1 := BL09.band_numeric hn (by decide : 1 < 16)
  have h2 := BL09.band_numeric hn (by decide : 2 < 16)
  rw [BD11.band_eq hn (by decide : 1 < 16)] at h1
  rw [BD11.band_eq hn (by decide : 2 < 16)] at h2
  norm_num [Z10.mass,Range52.edge,Tables.edges,BL09.width,List.getD] at h1 h2
  norm_num [Article169.Next75A19.strip,Z13.a]
  linarith only [h1,h2]

private theorem surface (hn : threshold ≤ N) : (∑ x ∈ box N, main N x) ≤ 0.006407 := by
  let mx := ∑ q ∈ left N, size N q * Z13.a q
  let my := ∑ q ∈ right N, size N q * Z13.a q
  let sx := ∑ q ∈ left N, Z13.a q
  let sy := ∑ q ∈ right N, Z13.a q
  have hl : 0.214931485 ≤ sy := by
    have h : 0.2149314857 ≤ log (0.16675/0.1345) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675) (by norm_num))
  have hx : mx ≤ 0.1345-0.105 + 1/10^12 := by
    simpa only [mx,left,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num : (0.105:ℝ) ≤ 0.1345)
  have hy : my ≤ 0.16675-0.1345 + 1/10^12 := by
    simpa only [my,right,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675)
  have hnz (q : ℕ) (hq : q ∈ left N) : 0 ≤ Z13.a q :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (facts hn hq).1.one_le))
  have hm : 0 ≤ mx := sum_nonneg fun q hq => mul_nonneg
    ((by norm_num : (0:ℝ) ≤ 0.105).trans (facts hn hq).2.2.1) (hnz q hq)
  have hs : 0 ≤ sx := sum_nonneg hnz
  have e : (∑ x ∈ box N, main N x) =
      (11.829*my - 1.237*sy)*mx + (0.755*my-0.057*sy)*sx := by
    rw [A81N07.box,sum_product,mul_comm _ mx,mul_comm _ sx]
    dsimp only [mx,my,sx,sy]
    simp only [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    unfold main plane
    ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right (show 11.829*my - 1.237*sy ≤ 0.115616 by
    linarith only [hy,hl]) hm
  have h2 := mul_le_mul_of_nonneg_right (show 0.755*my-0.057*sy ≤ 0.012098 by
    linarith only [hy,hl]) hs
  have hu : sx ≤ 0.247604 := left_upper hn
  linarith only [h1,h2,hu,hx]

theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, wt N x * act N x) ≤ 0.06855 * H N := by
  have ht := sum_le_sum fun x hx => point hn he (x:=x) hx
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm := mul_le_mul_of_nonneg_left (surface hn) hX
  unfold Article169.A81N07.X at ht hm
  linarith only [ht,hm,Article169.A78N02.scale hn he,
    discrepancy hn he,P13.hpos (above hn)]

#print axioms mixed

def mixedRows (N : ℕ) := (live N).filter fun p => Base60.b N p = 1 ∧ u N p = 1
def overlap (N : ℕ) := ∑ p ∈ mixedRows N, adjusted N p
def paired (N : ℕ) := ∑ p ∈ A86N11.doubles N, adjusted N p

theorem double_cap (hn : threshold ≤ N) (he : Even N) :
    paired N + A86N11.unused N 0.0221 ≤ 0.010408177 * H N := by
  have heq : (∑ p ∈ A86N11.doubles N, max (0.0221 - adjusted N p) 0) =
      ((A86N11.doubles N).card:ℝ) * 0.0221 - paired N := by
    rw [paired,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => max_eq_left (sub_nonneg.mpr ?_)
    obtain ⟨hl,hb⟩ := mem_filter.mp hp
    obtain ⟨hf,ha⟩ := mem_filter.mp hl
    rcases (A85N11.active hn hf ha).2 with h|h|h
    · omega
    · omega
    exact h.2.2
  rw [A86N11.unused,heq]
  linarith only [A86N11.pair_cap hn he,P13.hpos (above hn)]

private theorem link (hn : threshold ≤ N) (hp : p ∈ mixedRows N) :
    ∃ x ∈ box N, d x ∣ N-p ∧ adjusted N p ≤ wt N x := by
  obtain ⟨hl,hb,hu⟩ := mem_filter.mp hp
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have h1 : ((left N).filter fun q => q ∣ N-p).card = 1 :=
    (Article169.A81N07.side_cnt hn hs).trans hb
  have h2 : ((right N).filter fun q => q ∣ N-p).card = 1 :=
    (Article169.A81N07.mid_cnt hn p).trans hu
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((left N).filter fun q => q ∣ N-p).card by omega)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((right N).filter fun q => q ∣ N-p).card by omega)
  obtain ⟨hr,hrd⟩ := mem_filter.mp hr
  obtain ⟨hq,hqd⟩ := mem_filter.mp hq
  obtain ⟨pr,_,_,hr'⟩ := facts hn hr
  obtain ⟨pq,_,hq',_⟩ := facts hn hq
  have hne : r ≠ q := fun h => by rw [h] at hr'; exact hr'.not_ge hq'
  refine ⟨(r,q),mem_product.mpr ⟨hr,hq⟩,
    ((Nat.coprime_primes pr pq).mpr hne).mul_dvd_of_dvd_of_dvd hrd hqd,?_⟩
  have hro : r ∈ Base60.off N p := by
    refine mem_filter.mpr ⟨?_,hrd⟩
    rw [Article169.BQ01.other_eq,BD11.band_eq hn (by decide : 1 < 16),
      BD11.band_eq hn (by decide : 2 < 16)]
    rw [left,(Article169.A86N11.split_interval hn (by norm_num : (0.105:ℝ) ≤ 0.1195)
      (by norm_num : (0.1195:ℝ) ≤ 0.1345)).1] at hr
    norm_num [Range52.edge,Tables.edges,List.getD,Article169.Next75A19.strip] at hr ⊢
    exact hr
  have hoff : Base60.off N p = {r} := by
    obtain ⟨v,hv⟩ := card_eq_one.mp ((BQ01.card hs).symm.trans hb)
    rw [hv] at hro ⊢
    rw [mem_singleton.mp hro]
  have hqo : q ∈ A79N07.others N p := mem_sdiff.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨pq,hqd,(zero_lt_one.trans (mem_filter.mp hs).2.1).ne'⟩,
      by rw [hoff,mem_singleton]; exact hne.symm⟩
  have ht := single_le_sum (f:=pay N) (fun i _ => BG01.pay_nonneg N i) hqo
  have hraw : Exact78.raw N p + (∑ q ∈ A79N07.others N p, pay N q) = 0.178 := by
    rw [Exact78.raw,score,cost,Article169.A79N07.off_pay,A79N07.others,
      sum_sdiff_eq_sub (Article169.A86N11.off_sub hn hl)]
    ring
  have heq := A85N11.adjusted_eq hf hn
  norm_num [A81N07.hits,hb,hu,Nat.choose] at heq
  have hpay : 0.2945 - size N q ≤ pay N q := le_max_right _ _
  change adjusted N p ≤ size N q - 0.07775
  linarith only [heq,hraw,ht,hpay,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]

#print axioms double_cap
#print axioms link

def receipt (N p : ℕ) := ∑ x ∈ box N, if d x ∣ N-p then wt N x else 0
def spare (N : ℕ) := (∑ p ∈ stage N, receipt N p) - overlap N

private theorem wt_nn (hn : threshold ≤ N) (hx : x ∈ box N) : 0 ≤ wt N x := by
  have h := (facts hn (mem_product.mp hx).2).2.2.1
  unfold wt
  linarith only [h]

theorem spare_nn (hn : threshold ≤ N) : 0 ≤ spare N := by
  have hnn (p : ℕ) (x : ℕ × ℕ) (hx : x ∈ box N) :
      (0:ℝ) ≤ if d x ∣ N-p then wt N x else 0 := by
    split
    · exact wt_nn hn hx
    exact le_rfl
  have hs : mixedRows N ⊆ stage N := fun _ hp => (mem_inter.mp
    (Article169.A81N07.free_sub hn (mem_filter.mp (mem_filter.mp hp).1).1)).1
  apply sub_nonneg.mpr
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f:=receipt N) (fun p _ _ => sum_nonneg (hnn p)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨x,hx,hd,hw⟩ := link hn hp
  exact hw.trans ((ite_eq_left hd :
    (if d x ∣ N-p then wt N x else 0) = wt N x).symm.le.trans
      (single_le_sum (hnn p) hx))

theorem mixed_cap (hn : threshold ≤ N) (he : Even N) :
    overlap N + spare N ≤ 0.06855 * H N := by
  have h (x : ℕ × ℕ) : act N x =
      ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
    rw [act,← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have hi := mixed hn he
  simp only [h,mul_sum,mul_ite,mul_one,mul_zero] at hi
  rw [sum_comm] at hi
  rw [spare,add_comm,sub_add_cancel]
  exact hi

/-- Only rows with at most one prime below .16675 remain. -/
def thin (N : ℕ) := (live N).filter fun p => Base60.b N p + u N p ≤ 1
def due (N : ℕ) := ∑ p ∈ thin N, adjusted N p
def net (N : ℕ) := A85N11.rest N - returned N - 0.356 * A78N17.plus00 N
def refund (N : ℕ) := returned N + 0.356 * A78N17.plus00 N +
  spare N + A86N11.unused N 0.0221

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N :=
  add_nonneg (add_nonneg (add_nonneg (A85N11.returned_nn N)
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))) (spare_nn hn))
    (A86N11.unused_nn hn (by norm_num))

theorem partition (hn : threshold ≤ N) :
    A85N11.rest N = due N + overlap N + paired N := by
  rw [A85N11.rest,due,thin,overlap,mixedRows,paired,A86N11.doubles,
    sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hf,ha⟩ := mem_filter.mp hp
  rcases (A85N11.active hn hf ha).2 with h|h|h
  · have h' := A85N11.adjusted_eq hf hn
    have hu := Article169.A81N07.small_price hn hf
    have hb : u N p ≤ 1 := by
      by_contra! hbad
      have hv : (2:ℝ) ≤ u N p := by exact_mod_cast (show 2 ≤ u N p by omega)
      norm_num [A81N07.hits,h.1,Nat.choose] at h'
      linarith only [h',hu,hv,ha,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
    simp [h.1,hb]
  · rcases (show u N p = 0 ∨ u N p = 1 by omega) with hu|hu <;> simp [h.1,hu]
  simp [h.1,h.2.1]

theorem paid (hn : threshold ≤ N) (he : Even N) :
    net N + refund N ≤ due N + 0.078958177 * H N := by
  unfold net refund
  linarith only [partition hn,mixed_cap hn he,double_cap hn he]

theorem net_cap (hn : threshold ≤ N) (he : Even N) :
    A85N11.rest N - returned N - 0.356 * A78N17.plus00 N ≤
      due N - refund N + 0.078958177 * H N := by
  have h := paid hn he
  unfold net at h
  linarith only [h]

#print axioms mixed_cap
#print axioms refund_nn
#print axioms partition
#print axioms net_cap
