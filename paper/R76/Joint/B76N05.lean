import A76N05
import A76N19
import Positive76

/-! Extend the terminal sieve to 0.54. Below the switch at
(1+ordinary)/2, the lower anchor endpoint is ordinary. Reprice the terminal
part of Rank75 directly, retaining the two disjoint refunds of A76N19. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.B76N05
open Finset Real Sift V04 R70A01 Charge55
open A76N05 (window layer layer_split ordered_row)
open Next75A03 (interval)
open private Article169.F18.cut_iff from Article169.F18
open private Article169.R70A01.primes from R70A01
open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.A76N05.moment Article169.A76N05.inv from A76N05
variable {N : ℕ} {u v a b d C k j : ℝ}

/- The proof of A76N05.affine only needs u ≥ 0.54 and a ≥ 0.087.
Reuse its first moment, exact ordered row and harmonic estimates. -/
private def piece (N : ℕ) (u v a b : ℝ) :=
  (window N u v).filter fun x => a ≤ size N x.1 ∧ size N x.1 < b

private def bill (N : ℕ) (u v a b : ℝ) :=
  ∑ x ∈ piece N u v a b, Panel74.residue N x * BP03.orderedActual N x

private theorem affine (hn : threshold ≤ N) (he : Even N) (hu : 0.54 ≤ u)
    (_hv : u ≤ v) (ha : 0.087 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.105)
    (hd : 0.22 ≤ d) (hd' : d ≤ 0.23) (hdv : v + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2)
    (hk : 0 ≤ k) (hpos : 0 ≤ k*a+j)
    (hbound : ∀ t : ℝ, a ≤ t → t ≤ b →
      min (v-u) ((t-(2*u-1))/2) ≤ (k*t+j)*(u-t)) :
    bill N u v a b ≤ C * H N * (k*(b-a+1/10^12) +
      (j+1/10^12)*(∑ r ∈ interval N a b, 1/((r:ℝ)-1))) := by
  let T (r : ℕ) := interval N (u-size N r) (min (v-size N r) ((1-size N r)/2))
  let S := interval N a b ×ˢ primes N
  have hC : 0 ≤ C*H N := mul_nonneg (by linarith only [hc]) (P13.hpos (above hn)).le
  have sub : piece N u v a b ⊆ S.filter fun x => x.2 ∈ T x.1 := by
    intro x hx
    obtain ⟨hw,hr,hr'⟩ := mem_filter.mp hx
    obtain ⟨hm,hl,hl'⟩ := mem_filter.mp hw
    obtain ⟨pr,ps,hs,_⟩ := Article169.R70A01.primes (mem_filter.mp hm).1
    have hp := (mem_filter.mp hm).2
    unfold level at hl hl' hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Article169.Next75A03.mem_interval hn pr hr hr',
      mem_filter.mpr ⟨mem_range.mpr hs,ps⟩⟩,Article169.Next75A03.mem_interval hn ps
      (by linarith only [hl]) (lt_min (by linarith only [hl']) (by linarith only [hp]))⟩
  have point (x : ℕ × ℕ) (hx : x ∈ piece N u v a b) :
      Panel74.residue N x * BP03.orderedActual N x ≤ C * H N *
        (1/((x.1:ℝ)-1) * (1/((x.2:ℝ)-1))) := by
    obtain ⟨hw,_,hr⟩ := mem_filter.mp hx
    obtain ⟨hm,hl,hl'⟩ := mem_filter.mp hw
    have hs : 0.25 ≤ size N x.2 := by unfold level at hl; linarith only [hu,hl,hr,hb]
    have hh : x ∈ Side75A05.high N u := mem_filter.mpr
      ⟨mem_filter.mpr ⟨hm,not_lt.mpr (by linarith only [hs])⟩,not_lt.mpr hl⟩
    obtain ⟨pr,ps,_,_⟩ := Article169.R70A01.primes (mem_filter.mp hm).1
    have inc (p : ℕ) (hp : p.Prime) : 1/(p:ℝ) ≤ 1/((p:ℝ)-1) :=
      one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast hp.one_lt)) (sub_le_self _ zero_le_one)
    rw [Side75A05.residue_one (by linarith only [hu]) hh,one_mul]
    exact (ordered_row hn he hm hs hd hd' (by linarith only [hl',hdv]) hc ht).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (inc _ pr) (inc _ ps) (by positivity)
        (le_trans (by positivity) (inc _ pr))) hC)
  unfold bill
  refine le_trans (sum_le_sum point) ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) ?_) hC
  · intro x hx _
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hx).1
    have pr := (mem_filter.mp (mem_sdiff.mp hr).1).2
    have ps := (mem_filter.mp hs).2
    exact mul_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le)))
      (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast ps.one_le)))
  rw [sum_filter,sum_product]
  have h01 : 0.01 ≤ a := by linarith only [ha]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (Article169.A76N05.moment hn h01 hab) hk) le_rfl)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr',hnot⟩ := mem_sdiff.mp hr
  obtain ⟨hri,pr⟩ := mem_filter.mp hr'
  have hlo : a ≤ size N r := (Article169.F18.cut_iff (above hn) pr _).mp
    (le_of_not_gt fun h => hnot (mem_filter.mpr ⟨mem_range.mpr h,pr⟩))
  have hhi : size N r < b := lt_of_not_ge fun h =>
    (mem_range.mp hri).not_ge ((Article169.F18.cut_iff (above hn) pr _).mpr h)
  have h0 : 0 ≤ 1/((r:ℝ)-1) := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  change (∑ s ∈ primes N, if s ∈ T r then 1/((r:ℝ)-1) * (1/((s:ℝ)-1)) else 0) ≤ _
  rw [← sum_filter,← mul_sum]
  refine le_trans ?_ (le_of_eq (show 1/((r:ℝ)-1) * (k*size N r+j+1/10^12) =
    k*(size N r/((r:ℝ)-1)) + (j+1/10^12)*(1/((r:ℝ)-1)) by ring))
  refine mul_le_mul_of_nonneg_left ?_ h0
  let L := u-size N r
  let U := min (v-size N r) ((1-size N r)/2)
  have hl : 0.01 ≤ L := by unfold L; linarith only [hu,hhi,hb]
  have hl0 : 0 < L := by linarith only [hl]
  by_cases hlu : L ≤ U
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (t:=T r) (fun _ h => (mem_filter.mp h).2) ?_)
      ((BL09.interval_sharp hn hl hlu).trans (add_le_add ?_ le_rfl))
    · intro p hp _
      exact div_nonneg zero_le_one (sub_nonneg.mpr
        (by exact_mod_cast (mem_filter.mp (mem_sdiff.mp hp).1).2.one_le))
    refine (log_le_sub_one_of_pos (div_pos (hl0.trans_le hlu) hl0)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hl0]
    have eq : U - L = min (v-u) ((size N r-(2*u-1))/2) := by
      unfold U L
      rw [← min_sub_sub_right]
      congr 1 <;> ring
    have hw := hbound _ hlo hhi.le
    change U ≤ _ * L
    change _ ≤ _ * L at hw
    linarith only [hw,eq]
  · have hz : T r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      obtain ⟨h3,h4⟩ := mem_filter.mp h1
      have h5 := (Article169.F18.cut_iff (above hn) h4 L).mp
        (le_of_not_gt fun h => h2 (mem_filter.mpr ⟨mem_range.mpr h,h4⟩))
      exact (mem_range.mp h3).not_ge ((Article169.F18.cut_iff (above hn) h4 U).mpr
        ((not_le.mp hlu).le.trans h5))
    simp only [hz,notMem_empty,filter_false,sum_empty]
    linarith only [hpos,mul_le_mul_of_nonneg_left hlo hk]

/-- The anchor breakpoints 2u-1 and 2v-1 come from s < q. The first part
has a linearly increasing width. On the second part use a chord of 1/(u-t). -/
private theorem pieces (N : ℕ) (u v a b : ℝ) (ha : a = 2*u-1) :
    layer N u v = bill N u v a b + bill N u v b 0.105 := by
  unfold layer bill piece
  rw [← sum_filter_add_sum_filter_not (window N u v) (fun x => size N x.1 < b)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1,?_,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    obtain ⟨hm,hl,_⟩ := mem_filter.mp h.1
    have hp := (mem_filter.mp hm).2
    unfold level at hl hp
    linarith only [ha,hl,hp]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter,not_lt]
    refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
    have hm := (mem_filter.mp h.1).1
    exact (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).2

private def upperExp (x : ℝ) :=
  (∑ i ∈ range 6, x^i / (i.factorial : ℝ)) +
    x^6 * ((6:ℕ)+1:ℝ) / (((6:ℕ).factorial:ℝ)*6)

private def lowerExp (x : ℝ) := ∑ i ∈ range 9, x^i / (i.factorial:ℝ)

private theorem price (hn : threshold ≤ N) (he : Even N)
    (u v d C a b k K J L U B : ℝ)
    (cert : 0.54 ≤ u ∧ u ≤ v ∧ a = 2*u-1 ∧ b = 2*v-1 ∧ 0.087 ≤ a ∧ a ≤ b ∧ b ≤ 0.105 ∧
      0.22 ≤ d ∧ d ≤ 0.23 ∧ v+2*d ≤ 0.9999 ∧ 0.0001 < C ∧
      0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2 ∧
      0 ≤ k ∧ 0.5 ≤ k*(u-b) ∧ 1/10^12 ≤ k*a ∧ 0 ≤ K ∧ 0 ≤ J ∧
      v-u ≤ (K*b+J)*(u-b) ∧ v-u ≤ (K*0.105+J)*(u-0.105) ∧
      0 ≤ L ∧ L ≤ 1 ∧ upperExp L ≤ b/a ∧ 0 ≤ U ∧ 0.105/b ≤ lowerExp U ∧
      C * (k*(b-a+1/10^12) + (-(k*a)+1/10^12)*(L-2/10^12) +
        (K*(0.105-b+1/10^12) + (J+1/10^12)*(U+1/10^12))) ≤ B) :
    layer N u v ≤ B * H N := by
  obtain ⟨hu,hv,ha,hb,ha0,hab,hb0,hd,hd',hdv,hc,ht,hk,hk',hk0,hK,hJ,h1,h2,
    hL,hL',heL,hU,heU,hB⟩ := cert
  have ha1 : 0 < a := by linarith only [ha0]
  have hb1 := ha1.trans_le hab
  have hlog : L ≤ log (b/a) := (le_log_iff_exp_le (div_pos hb1 ha1)).mpr
    ((Real.exp_bound' hL hL' (n:=6) (by decide)).trans heL)
  have hlog' : log (0.105/b) ≤ U := (log_le_iff_le_exp (by positivity)).mpr
    (heU.trans (sum_le_exp_of_nonneg hU 9))
  have h₁ := affine hn he hu hv ha0 hab hb0 hd hd' hdv hc ht hk
    (show 0 ≤ k*a + -(k*a) by linarith) (by
      intro t hlo hhi
      refine le_trans (min_le_right _ _) ?_
      have hmid : 0.5 ≤ k*(u-t) := hk'.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hhi _) hk)
      rw [← ha]
      linarith only [mul_le_mul_of_nonneg_left hmid (sub_nonneg.mpr hlo)])
  have h₂ := affine hn he hu hv (ha0.trans hab) hb0 le_rfl hd hd' hdv hc ht hK
    (show 0 ≤ K*b+J by positivity) (by
      intro t hlo hhi
      refine le_trans (min_le_left _ _) ?_
      rcases hb0.eq_or_lt with hh|hh
      · have heq := le_antisymm (hhi.trans_eq hh.symm) hlo
        rwa [heq]
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
      have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hhi)
      have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlo)
      have h5 := mul_nonneg (mul_nonneg hK (sub_nonneg.mpr hlo))
        (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hb0))
      linarith only [h3,h4,h5])
  have h₃ := (sub_le_sub_right hlog (2/10^12)).trans
    (Article169.A76N05.inv hn (by linarith : 0.01 ≤ a) hab (by linarith))
  have h₄ := (BL09.interval_sharp hn (by linarith : 0.01 ≤ b) hb0).trans
    (add_le_add hlog' le_rfl)
  have hp := (P13.hpos (above hn)).le
  have hC : 0 ≤ C*H N := mul_nonneg (by linarith only [hc]) hp
  rw [pieces N u v a b ha]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonpos_left h₃ (by linarith only [hk0])))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₄ (by positivity)))) hC) ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hB hp


/-- Before the moving anchor reaches the first band, integrate the whole
first-band prime interval against the chord joining the two endpoint prices. -/
private theorem flat (hn : threshold ≤ N) (he : Even N)
    (u v d C a k j U B : ℝ)
    (cert : 0.54 ≤ u ∧ u ≤ v ∧ 0.087 ≤ a ∧ a ≤ ordinary ∧
      0.22 ≤ d ∧ d ≤ 0.23 ∧ v+2*d ≤ 0.9999 ∧ 0.0001 < C ∧
      0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2 ∧
      0 ≤ k ∧ 0 ≤ j ∧ v-u ≤ (k*a+j)*(u-a) ∧ v-u ≤ (k*0.105+j)*(u-0.105) ∧
      0 ≤ U ∧ 0.105/a ≤ lowerExp U ∧
      C * (k*(0.105-a+1/10^12)+(j+1/10^12)*(U+1/10^12)) ≤ B) :
    layer N u v ≤ B * H N := by
  obtain ⟨hu,hv,ha,ha',hd,hd',hdv,hc,ht,hk,hj,h1,h2,hU,heU,hB⟩ := cert
  have ha0 : 0 < a := by linarith only [ha]
  have ha1 : a < 0.105 := ha'.trans_lt (by norm_num [ordinary])
  have eq : layer N u v = bill N u v a 0.105 := by
    unfold layer bill piece
    refine sum_congr (filter_true_of_mem ?_).symm fun _ _ => rfl
    intro x hx
    have hm := (mem_filter.mp hx).1
    obtain ⟨hl,hr⟩ := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    exact ⟨ha'.trans hl,hr⟩
  have h := affine hn he hu hv ha ha1.le le_rfl hd hd' hdv hc ht hk
    (show 0 ≤ k*a+j by positivity) (by
      intro t hlo hhi
      refine le_trans (min_le_left _ _) ?_
      apply le_of_mul_le_mul_left _ (sub_pos.mpr ha1)
      have hl := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hhi)
      have hr := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlo)
      have hw := mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hlo))
        (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr ha1.le))
      linarith only [hl,hr,hw])
  have hlog : log (0.105/a) ≤ U := (log_le_iff_le_exp (by positivity)).mpr
    (heU.trans (sum_le_exp_of_nonneg hU 9))
  have hm := (BL09.interval_sharp hn (by linarith : 0.01 ≤ a) ha1.le).trans
    (add_le_add hlog le_rfl)
  have hp := (P13.hpos (above hn)).le
  have hC : 0 ≤ C*H N := mul_nonneg (by linarith only [hc]) hp
  rw [eq]
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (by positivity))) hC).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hB hp
private theorem join (N : ℕ) {u v w A B : ℝ} (hu : u ≤ v) (hv : v ≤ w)
    (h : layer N u v ≤ A * H N) (h' : layer N v w ≤ B * H N) :
    layer N u w ≤ (A+B) * H N := by
  rw [layer_split N hu hv,add_mul]
  exact add_le_add h h'


theorem high_eq (N : ℕ) {u : ℝ} (h : 0.54 ≤ u) :
    Side75A05.highTail N u = layer N u 0.5525 := by
  unfold Side75A05.highTail layer
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [Side75A05.high,Side75A05.rows,window,mem_filter,not_lt]
  constructor
  · exact fun hx => ⟨hx.1.1,hx.2,level_lt hx.1.1⟩
  · rintro ⟨hx,hl,_⟩
    have ha := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2
    unfold level at hl
    exact ⟨⟨hx,by linarith only [ha,hl,h]⟩,hl⟩

/- Grid step 1/4000. Below 0.5435 we use the full anchor band.
Above it we use the order-sensitive split. The transition at 0.5435
enlarges the anchor band by less than 0.000033. -/
private theorem cell0 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54 0.54025 ≤ 0.00802569575 * H N :=
  flat hn he 0.54 0.54025 0.229825 75.9598081 0.087032201914
    0.001268771525 0.000441491634 0.187682163055 0.00802569575
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell1 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54025 0.5405 ≤ 0.00802991078 * H N :=
  flat hn he 0.54025 0.5405 0.2297 76.0425037 0.087032201914
    0.001267343298 0.000441311493 0.187682163055 0.00802991078
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell2 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5405 0.54075 ≤ 0.00803413533 * H N :=
  flat hn he 0.5405 0.54075 0.229575 76.1253344 0.087032201914
    0.001265917482 0.000441131478 0.187682163055 0.00803413533
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell3 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54075 0.541 ≤ 0.00803836942 * H N :=
  flat hn he 0.54075 0.541 0.22945 76.2083005 0.087032201914
    0.001264494071 0.000440951589 0.187682163055 0.00803836942
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell4 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.541 0.54125 ≤ 0.00804261305 * H N :=
  flat hn he 0.541 0.54125 0.229325 76.2914024 0.087032201914
    0.001263073059 0.000440771825 0.187682163055 0.00804261305
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell5 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54125 0.5415 ≤ 0.00804686625 * H N :=
  flat hn he 0.54125 0.5415 0.2292 76.3746402 0.087032201914
    0.001261654442 0.000440592187 0.187682163055 0.00804686625
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell6 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5415 0.54175 ≤ 0.00805112901 * H N :=
  flat hn he 0.5415 0.54175 0.229075 76.4580143 0.087032201914
    0.001260238214 0.000440412674 0.187682163055 0.00805112901
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell7 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54175 0.542 ≤ 0.00805540138 * H N :=
  flat hn he 0.54175 0.542 0.22895 76.541525 0.087032201914
    0.00125882437 0.000440233287 0.187682163055 0.00805540138
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell8 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.542 0.54225 ≤ 0.00805968338 * H N :=
  flat hn he 0.542 0.54225 0.228825 76.6251727 0.087032201914
    0.001257412904 0.000440054026 0.187682163055 0.00805968338
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell9 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54225 0.5425 ≤ 0.00806397498 * H N :=
  flat hn he 0.54225 0.5425 0.2287 76.7089575 0.087032201914
    0.00125600381 0.000439874889 0.187682163055 0.00806397498
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell10 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5425 0.54275 ≤ 0.00806827623 * H N :=
  flat hn he 0.5425 0.54275 0.228575 76.7928798 0.087032201914
    0.001254597085 0.000439695878 0.187682163055 0.00806827623
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell11 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54275 0.543 ≤ 0.00807258714 * H N :=
  flat hn he 0.54275 0.543 0.22845 76.8769399 0.087032201914
    0.001253192721 0.000439516992 0.187682163055 0.00807258714
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell12 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.543 0.54325 ≤ 0.00807690771 * H N :=
  flat hn he 0.543 0.54325 0.228325 76.9611381 0.087032201914
    0.001251790715 0.000439338231 0.187682163055 0.00807690771
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell13 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54325 0.5435 ≤ 0.00808123798 * H N :=
  flat hn he 0.54325 0.5435 0.2282 77.0454747 0.087032201914
    0.00125039106 0.000439159595 0.187682163055 0.00808123798
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,ordinary])

private theorem cell14 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5435 0.54375 ≤ 0.00797989618 * H N :=
  price hn he 0.5435 0.54375 0.228075 77.12995 0.087 0.0875 1.096491228071
    0.001250275061 0.000438846547 0.005730674708 0.182321556804 0.00797989618
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell15 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54375 0.544 ≤ 0.00774225038 * H N :=
  price hn he 0.54375 0.544 0.22795 77.2145643 0.0875 0.088 1.097092704334
    0.001250248097 0.000438524521 0.005698021114 0.17662353569 0.00774225038
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell16 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.544 0.54425 ≤ 0.0075054693 * H N :=
  price hn he 0.544 0.54425 0.227825 77.299318 0.088 0.0885 1.097694840835
    0.001250221915 0.000438202782 0.005665737535 0.170957798154 0.0075054693
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell17 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54425 0.5445 ≤ 0.00726954089 * H N :=
  price hn he 0.54425 0.5445 0.2277 77.3842112 0.0885 0.089 1.098297638661
    0.001250196516 0.00043788133 0.005633817718 0.165323980436 0.00726954089
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell18 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5445 0.54475 ≤ 0.00703445331 * H N :=
  price hn he 0.5445 0.54475 0.227575 77.4692444 0.089 0.0895 1.098901098902
    0.001250171899 0.000437560165 0.005602255548 0.159721724887 0.00703445331
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell19 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54475 0.545 ≤ 0.00680019488 * H N :=
  price hn he 0.54475 0.545 0.22745 77.5544178 0.0895 0.09 1.09950522265
    0.001250148065 0.000437239286 0.005571045049 0.154150679838 0.00680019488
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell20 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.545 0.54525 ≤ 0.00656675411 * H N :=
  price hn he 0.545 0.54525 0.227325 77.6397318 0.09 0.0905 1.100110011002
    0.001250125013 0.000436918693 0.005540180375 0.148610499462 0.00656675411
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell21 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54525 0.5455 ≤ 0.00633411969 * H N :=
  price hn he 0.54525 0.5455 0.2272 77.7251866 0.0905 0.091 1.100715465053
    0.001250102743 0.000436598383 0.00550965581 0.143100843651 0.00633411969
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell22 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5455 0.54575 ≤ 0.00610228052 * H N :=
  price hn he 0.5455 0.54575 0.227075 77.8107825 0.091 0.0915 1.101321585904
    0.001250081256 0.000436278359 0.005479465764 0.137621377887 0.00610228052
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell23 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54575 0.546 ≤ 0.00587122563 * H N :=
  price hn he 0.54575 0.546 0.22695 77.89652 0.0915 0.092 1.101928374656
    0.00125006055 0.000435958617 0.005449604767 0.132171773119 0.00587122563
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell24 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.546 0.54625 ≤ 0.00564094426 * H N :=
  price hn he 0.546 0.54625 0.226825 77.9823992 0.092 0.0925 1.102535832415
    0.001250040627 0.000435639159 0.005420067469 0.12675170565 0.00564094426
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell25 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54625 0.5465 ≤ 0.0054114258 * H N :=
  price hn he 0.54625 0.5465 0.2267 78.0684206 0.0925 0.093 1.103143960287
    0.001250021485 0.000435319983 0.005390848634 0.121360857015 0.0054114258
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell26 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5465 0.54675 ≤ 0.00518265978 * H N :=
  price hn he 0.5465 0.54675 0.226575 78.1545843 0.093 0.0935 1.103752759382
    0.001250003126 0.000435001088 0.005361943141 0.115998913873 0.00518265978
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell27 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54675 0.547 ≤ 0.00495463595 * H N :=
  price hn he 0.54675 0.547 0.22645 78.2408908 0.0935 0.094 1.104362230812
    0.001249985548 0.000434682475 0.005333345975 0.110665567898 0.00495463595
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell28 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.547 0.54725 ≤ 0.00472734414 * H N :=
  price hn he 0.547 0.54725 0.226325 78.3273403 0.094 0.0945 1.104972375691
    0.001249968751 0.000434364141 0.005305052229 0.105360515668 0.00472734414
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell29 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54725 0.5475 ≤ 0.00450077441 * H N :=
  price hn he 0.54725 0.5475 0.2262 78.4139331 0.0945 0.095 1.105583195136
    0.001249952737 0.000434046088 0.0052770571 0.100083458567 0.00450077441
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell30 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5475 0.54775 ≤ 0.0042749169 * H N :=
  price hn he 0.5475 0.54775 0.226075 78.5006697 0.095 0.0955 1.106194690266
    0.001249937504 0.000433728314 0.005249355886 0.094834102681 0.0042749169
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell31 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54775 0.548 ≤ 0.00404976196 * H N :=
  price hn he 0.54775 0.548 0.22595 78.5875502 0.0955 0.096 1.106806862203
    0.001249923052 0.000433410819 0.005221943981 0.0896121587 0.00404976196
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell32 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.548 0.54825 ≤ 0.00382530002 * H N :=
  price hn he 0.548 0.54825 0.225825 78.6745751 0.096 0.0965 1.107419712071
    0.001249909382 0.000433093601 0.005194816877 0.084417341823 0.00382530002
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell33 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54825 0.5485 ≤ 0.00360152172 * H N :=
  price hn he 0.54825 0.5485 0.2257 78.7617446 0.0965 0.097 1.108033240998
    0.001249896493 0.000432776661 0.005167970158 0.079249371665 0.00360152172
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell34 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5485 0.54875 ≤ 0.00337841777 * H N :=
  price hn he 0.5485 0.54875 0.225575 78.849059 0.097 0.0975 1.108647450111
    0.001249884386 0.000432459998 0.0051413995 0.074107972164 0.00337841777
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell35 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54875 0.549 ≤ 0.00315597906 * H N :=
  price hn he 0.54875 0.549 0.22545 78.9365187 0.0975 0.098 1.109262340544
    0.00124987306 0.000432143611 0.005115100666 0.068992871497 0.00315597906
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell36 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.549 0.54925 ≤ 0.0029341966 * H N :=
  price hn he 0.549 0.54925 0.225325 79.024124 0.098 0.0985 1.10987791343
    0.001249862516 0.0004318275 0.005089069507 0.06390380199 0.0029341966
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell37 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54925 0.5495 ≤ 0.00271306152 * H N :=
  price hn he 0.54925 0.5495 0.2252 79.1118753 0.0985 0.099 1.110494169906
    0.001249852752 0.000431511663 0.005063301956 0.058840500033 0.00271306152
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell38 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5495 0.54975 ≤ 0.00249256508 * H N :=
  price hn he 0.5495 0.54975 0.225075 79.1997727 0.099 0.0995 1.111111111112
    0.00124984377 0.000431196101 0.005037794029 0.053802706003 0.00249256508
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell39 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54975 0.55 ≤ 0.00227269867 * H N :=
  price hn he 0.54975 0.55 0.22495 79.2878168 0.0995 0.1 1.111728738188
    0.001249835569 0.000430880813 0.005012541823 0.04879016418 0.00227269867
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell40 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55 0.55025 ≤ 0.00205345381 * H N :=
  price hn he 0.55 0.55025 0.224825 79.3760077 0.1 0.1005 1.112347052281
    0.001249828149 0.000430565798 0.00498754151 0.043802622669 0.00205345381
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell41 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55025 0.5505 ≤ 0.0018348221 * H N :=
  price hn he 0.55025 0.5505 0.2247 79.4643459 0.1005 0.101 1.112966054536
    0.00124982151 0.000430251055 0.004962789342 0.038839833327 0.0018348221
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell42 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5505 0.55075 ≤ 0.00161679533 * H N :=
  price hn he 0.5505 0.55075 0.224575 79.5528316 0.101 0.1015 1.113585746103
    0.001249815653 0.000429936585 0.00493828164 0.033901551686 0.00161679533
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell43 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55075 0.551 ≤ 0.00139936531 * H N :=
  price hn he 0.55075 0.551 0.22445 79.6414652 0.1015 0.102 1.114206128134
    0.001249810576 0.000429622386 0.004914014802 0.028987536884 0.00139936531
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell44 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.551 0.55125 ≤ 0.00118252405 * H N :=
  price hn he 0.551 0.55125 0.224325 79.730247 0.102 0.1025 1.114827201784
    0.001249806281 0.000429308458 0.004889985294 0.02409755159 0.00118252405
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell45 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55125 0.5515 ≤ 0.0009662636 * H N :=
  price hn he 0.55125 0.5515 0.2242 79.8191773 0.1025 0.103 1.11544896821
    0.001249802766 0.0004289948 0.004866189651 0.019231361938 0.0009662636
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell46 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5515 0.55175 ≤ 0.00075057618 * H N :=
  price hn he 0.5515 0.55175 0.224075 79.9082565 0.103 0.1035 1.116071428572
    0.001249800032 0.000428681411 0.004842624475 0.014388737463 0.00075057618
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell47 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55175 0.552 ≤ 0.00053545405 * H N :=
  price hn he 0.55175 0.552 0.22395 79.9974849 0.1035 0.104 1.116694584032
    0.00124979808 0.000428368292 0.004819286435 0.009569451027 0.00053545405
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell48 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.552 0.55225 ≤ 0.00032088963 * H N :=
  price hn he 0.552 0.55225 0.223825 80.0868629 0.104 0.1045 1.117318435755
    0.001249796909 0.000428055442 0.004796172263 0.004773278763 0.00032088963
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

private theorem cell49 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55225 0.5525 ≤ 0.00010687541 * H N :=
  price hn he 0.55225 0.5525 0.2237 80.1763907 0.1045 0.105 1.117942984908
    0.001249796518 0.000427742859 0.004773278752 0.00000000001 0.00010687541
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,upperExp])

theorem band0 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.54 0.5425 ≤ 0.08044777933 * H N := by
  have h := (join N (by norm_num) (by norm_num)
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell0 hn he)
        (cell1 hn he))
      (join N (by norm_num) (by norm_num)
        (cell2 hn he)
        (join N (by norm_num) (by norm_num)
          (cell3 hn he)
          (cell4 hn he))))
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell5 hn he)
        (cell6 hn he))
      (join N (by norm_num) (by norm_num)
        (cell7 hn he)
        (join N (by norm_num) (by norm_num)
          (cell8 hn he)
          (cell9 hn he)))))
  linarith only [h]

theorem band10 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5425 0.545 ≤ 0.076630814 * H N := by
  have h := (join N (by norm_num) (by norm_num)
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell10 hn he)
        (cell11 hn he))
      (join N (by norm_num) (by norm_num)
        (cell12 hn he)
        (join N (by norm_num) (by norm_num)
          (cell13 hn he)
          (cell14 hn he))))
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell15 hn he)
        (cell16 hn he))
      (join N (by norm_num) (by norm_num)
        (cell17 hn he)
        (join N (by norm_num) (by norm_num)
          (cell18 hn he)
          (cell19 hn he)))))
  linarith only [h]

theorem band20 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.545 0.5475 ≤ 0.05529216429 * H N := by
  have h := (join N (by norm_num) (by norm_num)
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell20 hn he)
        (cell21 hn he))
      (join N (by norm_num) (by norm_num)
        (cell22 hn he)
        (join N (by norm_num) (by norm_num)
          (cell23 hn he)
          (cell24 hn he))))
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell25 hn he)
        (cell26 hn he))
      (join N (by norm_num) (by norm_num)
        (cell27 hn he)
        (join N (by norm_num) (by norm_num)
          (cell28 hn he)
          (cell29 hn he)))))
  linarith only [h]

theorem band30 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5475 0.55 ≤ 0.0326984193 * H N := by
  have h := (join N (by norm_num) (by norm_num)
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell30 hn he)
        (cell31 hn he))
      (join N (by norm_num) (by norm_num)
        (cell32 hn he)
        (join N (by norm_num) (by norm_num)
          (cell33 hn he)
          (cell34 hn he))))
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell35 hn he)
        (cell36 hn he))
      (join N (by norm_num) (by norm_num)
        (cell37 hn he)
        (join N (by norm_num) (by norm_num)
          (cell38 hn he)
          (cell39 hn he)))))
  linarith only [h]

theorem band40 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55 0.5525 ≤ 0.01076701947 * H N := by
  have h := (join N (by norm_num) (by norm_num)
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell40 hn he)
        (cell41 hn he))
      (join N (by norm_num) (by norm_num)
        (cell42 hn he)
        (join N (by norm_num) (by norm_num)
          (cell43 hn he)
          (cell44 hn he))))
    (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (cell45 hn he)
        (cell46 hn he))
      (join N (by norm_num) (by norm_num)
        (cell47 hn he)
        (join N (by norm_num) (by norm_num)
          (cell48 hn he)
          (cell49 hn he)))))
  linarith only [h]

theorem high5500 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.55 ≤ 0.01076701947 * H N := by
  rw [high_eq N (by norm_num)]
  exact band40 hn he

theorem high5475 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.5475 ≤ 0.04346543877 * H N := by
  rw [high_eq N (by norm_num)]
  have h := high5500 hn he
  rw [high_eq N (by norm_num)] at h
  linarith only [join N (by norm_num) (by norm_num) (band30 hn he) h]

theorem high5450 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.545 ≤ 0.09875760306 * H N := by
  rw [high_eq N (by norm_num)]
  have h := high5475 hn he
  rw [high_eq N (by norm_num)] at h
  linarith only [join N (by norm_num) (by norm_num) (band20 hn he) h]

theorem high5425 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.5425 ≤ 0.17538841706 * H N := by
  rw [high_eq N (by norm_num)]
  have h := high5450 hn he
  rw [high_eq N (by norm_num)] at h
  linarith only [join N (by norm_num) (by norm_num) (band10 hn he) h]

theorem high5400 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.54 ≤ 0.25583619639 * H N := by
  rw [high_eq N (by norm_num)]
  have h := high5425 hn he
  rw [high_eq N (by norm_num)] at h
  linarith only [join N (by norm_num) (by norm_num) (band0 hn he) h]


/-- A rational lower bound for the logarithm on the terminal interval. -/
private theorem log_ratio (ha : 0.10 ≤ a) (hb : a ≤ 0.105) :
    2*(0.105-a)/(0.105+a) ≤ log (0.105/a) := by
  let t := 2*(0.105-a)/(0.105+a)
  have ha0 : 0 < a := by linarith
  have h0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have h1 : t ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : exp t ≤ 1+t+t^2/2+t^3/4 := by
    refine (exp_bound' h0 h1 (n:=3) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
    linarith only [pow_nonneg h0 3]
  rw [le_log_iff_exp_le (by positivity)]
  refine he.trans ?_
  have eq : 0.105/a = (2+t)/(2-t) := by
    rw [div_eq_div_iff ha0.ne' (by linarith : 2-t ≠ 0)]
    unfold t
    field_simp
    ring
  rw [eq,le_div_iff₀ (by linarith : 0 < 2-t)]
  linarith only [sq_nonneg (t^2)]

/-- Single final interval with the level 0.2237. The 1.3e-12 includes
both reciprocal endpoints and the outer first-moment allowance. -/
def cap (u : ℝ) : ℝ :=
  80.176391 * ((0.105-(2*u-1))^2 / (0.105+(2*u-1)) + 1.3/10^12) /
    (2*(u-0.105))

theorem terminal (hn : threshold ≤ N) (he : Even N) (hu : 0.55 ≤ u) (hv : u ≤ 0.5525) :
    Side75A05.highTail N u ≤ cap u * H N := by
  let a := 2*u-1
  let k := 1 / (2*(u-0.105))
  have ha : 0.10 ≤ a := by unfold a; linarith
  have hb : a ≤ 0.105 := by unfold a; linarith
  have ha0 : 0 < a := by linarith
  have hd : 0 < 2*(u-0.105) := by linarith
  have hk1 : 1 ≤ k := (one_le_div hd).mpr (by linarith)
  have hk := zero_le_one.trans hk1
  have h := affine hn he (by linarith : 0.54 ≤ u) hv (by linarith : 0.087 ≤ a)
    hb le_rfl (d := 0.2237) (by norm_num) (by norm_num) (by norm_num)
    (C := 80.176391) (by norm_num) (by norm_num) hk
    (show 0 ≤ k*a + -(k*a) by linarith) (by
      intro t h1 h2
      refine le_trans (min_le_right _ _) ?_
      have h3 : 0.5 ≤ k*(u-t) := by
        unfold k
        rw [div_mul_eq_mul_div,le_div_iff₀ hd]
        linarith
      change (t-a)/2 ≤ _
      linarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h1)])
  have hz : bill N u 0.5525 0.105 0.105 = 0 := by
    unfold bill
    have heq : piece N u 0.5525 0.105 0.105 = ∅ :=
      eq_empty_of_forall_notMem fun _ hm => (mem_filter.mp hm).2.2.not_ge (mem_filter.mp hm).2.1
    rw [heq,sum_empty]
  rw [high_eq N (by linarith),pieces N u 0.5525 a 0.105 rfl,hz,add_zero]
  let L := 2*(0.105-a)/(0.105+a)
  have hl : L ≤ 0.05 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hi := (sub_le_sub_right (log_ratio ha hb) (2/10^12)).trans
    (Article169.A76N05.inv hn (by linarith : 0.01 ≤ a) hb (by norm_num))
  have hj : -(k*a)+1/10^12 ≤ 0 := by
    linarith only [ha,mul_le_mul_of_nonneg_right hk1 ha0.le]
  have hp := P13.hpos (above hn)
  have heq : 0.105-a-a*L = (0.105-a)^2/(0.105+a) := by
    unfold L
    field_simp
    ring
  have hc : k*(0.105-a+1/10^12)+(-(k*a)+1/10^12)*(L-2/10^12) ≤
      k*((0.105-a)^2/(0.105+a)+1.3/10^12) := by
    rw [← heq]
    linarith only [mul_le_mul_of_nonneg_left hb hk,hk1,hl]
  refine h.trans ((mul_le_mul_of_nonneg_left ((add_le_add le_rfl
    (mul_le_mul_of_nonpos_left hi hj)).trans hc) (by positivity)).trans_eq ?_)
  unfold cap k a
  ring

theorem cap_anti (hu : 0.55 ≤ u) (huv : u ≤ v) (hv : v ≤ 0.5525) :
    cap v ≤ cap u := by
  have h1 : 0 < 0.105+(2*u-1) := by linarith
  have h2 : 0 < 0.105+(2*v-1) := by linarith
  have h3 : 0 < 2*(u-0.105) := by linarith
  unfold cap
  have hq : (0.105-(2*v-1))^2 / (0.105+(2*v-1)) ≤
      (0.105-(2*u-1))^2 / (0.105+(2*u-1)) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) h1
      (by linarith : 0.105+(2*u-1) ≤ 0.105+(2*v-1)))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) h2.le
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) h3
    (by linarith : 2*(u-0.105) ≤ 2*(v-0.105)))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hq le_rfl)
    (by norm_num)) (by linarith)

/-- On the 10^-8 grid this is the widest suffix affordable with the old
Close75 allowance using cap. This is a fact about the upper envelope only. -/
theorem grid_optimal (i : ℕ) (hi : 55000000 ≤ i) (hj : i ≤ 55250000) :
    cap ((i:ℝ)/10^8) ≤ 0.000001462 ↔ 55247074 ≤ i := by
  have hi' : (55000000:ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (i:ℝ) ≤ 55250000 := by exact_mod_cast hj
  constructor
  · intro h
    by_contra! hi0
    have hh : (i:ℝ) ≤ 55247073 := by exact_mod_cast (show i ≤ 55247073 by omega)
    have he := (cap_anti (by linarith : 0.55 ≤ (i:ℝ)/10^8)
      (by linarith : (i:ℝ)/10^8 ≤ 0.55247073) (by norm_num)).trans h
    norm_num [cap] at he
  · intro h
    have hh : (55247074:ℝ) ≤ i := by exact_mod_cast h
    exact (cap_anti (by norm_num : (0.55:ℝ) ≤ 0.55247074)
      (by linarith : 0.55247074 ≤ (i:ℝ)/10^8) (by linarith)).trans (by norm_num [cap])

theorem corner (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.55249 ≤ 0.00000017077 * H N :=
  (terminal hn he (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num [cap]) (P13.hpos (above hn)).le)

theorem wider (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.55247074 ≤ 0.000001461494 * H N :=
  (terminal hn he (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num [cap]) (P13.hpos (above hn)).le)

theorem tail540 (hn : threshold ≤ N) (he : Even N) :
    Panel74.tail N ≤
      (∑ x ∈ Side75A05.rows N with level N x < 0.54,
        Panel74.residue N x * BP03.orderedActual N x) + 0.25583619639 * H N := by
  change (∑ x ∈ Side75A05.rows N, Panel74.residue N x * BP03.orderedActual N x) ≤ _
  rw [← sum_filter_add_sum_filter_not (Side75A05.rows N) (fun x => level N x < 0.54)]
  exact add_le_add le_rfl (high5400 hn he)

/-- Only the unpaid part of the panel. The Rank75 credit and lower edge
allowance are taken once. At u = 0.55249 this is exactly Close75.middle. -/
def middle (N : ℕ) (u : ℝ) :=
  R66A12.bill N (R70A04.price N) - Rank75.credit N - Next75A01.missed N 0.1345 +
    ∑ x ∈ panel N with ¬ size N x.2 < 0.15175 ∧ level N x < u,
      Panel74.residue N x * BP03.orderedActual N x

theorem old_middle (N : ℕ) : middle N 0.55249 = Close75.middle N := rfl

theorem unpaid_split (N : ℕ) (hu : 0.54 ≤ u) :
    Count75.tailCost N - Next75A01.missed N 0.1345 =
      middle N u + Side75A05.highTail N u := by
  have ht : Next75A18.tailFrom N 0.15175 =
      (∑ x ∈ panel N with ¬ size N x.2 < 0.15175 ∧ level N x < u,
        Panel74.residue N x * BP03.orderedActual N x) + Side75A05.highTail N u := by
    unfold Next75A18.tailFrom
    rw [← sum_filter_add_sum_filter_not _ (fun x => level N x < u),filter_filter]
    refine congrArg (_ + ·) ?_
    unfold Side75A05.highTail
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Side75A05.high,Side75A05.rows,mem_filter,not_lt]
    constructor
    · exact fun h => ⟨⟨h.1.1,by linarith only [h.1.2]⟩,h.2⟩
    · intro h
      have hr := (BM19.band_size (mem_product.mp
        (mem_filter.mp (mem_filter.mp h.1.1).1).1).1).2
      have hl := h.2
      unfold level at hl
      exact ⟨⟨h.1.1,by linarith only [hl,hr,hu]⟩,h.2⟩
  rw [Count75.tailCost,ht,middle]
  ring

theorem compare (N : ℕ) (hu : 0.54 ≤ u) (huv : u ≤ v) (hv : v ≤ 0.5525) :
    middle N v = middle N u + layer N u v := by
  have h1 := unpaid_split N hu
  have h2 := unpaid_split N (hu.trans huv)
  rw [high_eq N hu,layer_split N huv hv] at h1
  rw [high_eq N (hu.trans huv)] at h2
  linarith only [h1,h2]

/-- Start from the already priced rank count. The interval [0.1345,0.15175)
pays the A76N19 refunds, and the terminal sum is still exact. -/
theorem lower_exact (hn : threshold ≤ N) (he : Even N) (hu : 0.54 ≤ u) :
    0.5862969641873807 * H N + 0.628453822193705 * (H N / log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N -
      (middle N u + Side75A05.highTail N u) +
      A76N19.refund N 3 + A76N19.refund N 4 < (D b170 N:ℝ) := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ => Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  rw [← unpaid_split N hu,Count75.tailCost]
  have h0 := Rank75.floor_count hn he
  unfold Reduction74.cost at h0
  linarith only [h0,h,Next75A01.joint_saved hn he,Next75A18.split N,A76N19.strip_refund hn he]

/-- A candidate replaces the terminal actual sum with one numerical price.
The lower-band refunds remain outside the minimization. -/
def paid (N : ℕ) (u c : ℝ) := middle N u + c*H N

/-- Comparison at a common baseline. For a lower cutoff the true saving is
the removed layer minus the increase in the numerical charge. -/
theorem gain_identity (N : ℕ) (hu : 0.54 ≤ u) (hv : u ≤ 0.55249) (c : ℝ) :
    Close75.middle N + 0.000001462 * H N - paid N u c =
      (0.000001462 - c) * H N + layer N u 0.55249 := by
  rw [← old_middle,compare N hu hv (by norm_num),paid]
  ring

theorem beats_old_iff (N : ℕ) (hu : 0.54 ≤ u) (hv : u ≤ 0.55249) (c : ℝ) :
    paid N u c ≤ Close75.middle N + 0.000001462 * H N ↔
      (c-0.000001462)*H N ≤ layer N u 0.55249 := by
  constructor <;> intro h <;> linarith only [h,gain_identity N hu hv c]

/-- The largest guaranteed coefficient gain from cap on this range of
cutoffs is attained at the old cutoff. Additional gains require the layer. -/
theorem gain_optimal (hu : 0.55 ≤ u) (hv : u ≤ 0.55249) :
    0.000001462 - cap u ≤ 0.000001462 - cap 0.55249 :=
  sub_le_sub_left (cap_anti hu hv (by norm_num)) _

def best (N : ℕ) :=
  min (paid N 0.55249 0.00000017077)
    (min (paid N 0.55247074 0.000001461494)
      (min (paid N 0.55 0.01076701947)
        (min (paid N 0.5475 0.04346543877)
          (min (paid N 0.545 0.09875760306)
            (min (paid N 0.5425 0.17538841706) (paid N 0.54 0.25583619639))))))

theorem best_upper (N : ℕ) :
    best N + 0.00000129123 * H N ≤ Close75.middle N + 0.000001462 * H N := by
  unfold best
  refine (add_le_add (min_le_left _ _) le_rfl).trans_eq ?_
  rw [paid,old_middle]
  ring

theorem best_lower (hn : threshold ≤ N) (he : Even N) :
    Count75.tailCost N - Next75A01.missed N 0.1345 ≤ best N := by
  have use_cut {t c : ℝ} (ht : 0.54 ≤ t) (h : Side75A05.highTail N t ≤ c*H N) :
      Count75.tailCost N - Next75A01.missed N 0.1345 ≤ paid N t c := by
    rw [unpaid_split N ht,paid]
    exact add_le_add le_rfl h
  exact le_min (use_cut (by norm_num) (corner hn he))
    (le_min (use_cut (by norm_num) (wider hn he))
      (le_min (use_cut (by norm_num) (high5500 hn he))
        (le_min (use_cut (by norm_num) (high5475 hn he))
          (le_min (use_cut (by norm_num) (high5450 hn he))
            (le_min (use_cut (by norm_num) (high5425 hn he)) (use_cut le_rfl (high5400 hn he)))))))

theorem exact_count (hn : threshold ≤ N) (he : Even N) :
    0.5862969641873807 * H N + 0.628453822193705 * (H N / log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N -
      best N + A76N19.refund N 3 + A76N19.refund N 4 < (D b170 N:ℝ) := by
  have h := lower_exact hn he (le_refl (0.54:ℝ))
  rw [← unpaid_split N le_rfl] at h
  linarith only [h,best_lower hn he]

open A76N19 (gain oriented errorCoeff)

/-- Take the larger of the two alternative refunds, never their sum. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    0.5862991656265882 * H N + 0.628453822193705 * (H N / log N) -
      errorCoeff * totalErr N - best N + max (gain N) (oriented N) < (D b170 N:ℝ) := by
  unfold errorCoeff
  rcases le_total (oriented N) (gain N) with h|h
  · rw [max_eq_left h]
    linarith only [exact_count hn he,A76N19.analytic hn he]
  rw [max_eq_right h]
  linarith only [exact_count hn he,A76N19.oriented_lower hn he]

/-- Same remaining sum and error coefficient as A76N19.count. -/
theorem at_old_cut (hn : threshold ≤ N) (he : Even N) :
    0.5862989948565882 * H N + 0.628453822193705 * (H N / log N) -
      errorCoeff * totalErr N - Close75.middle N + max (gain N) (oriented N) <
      (D b170 N:ℝ) := by
  linarith only [count hn he,best_upper N]

theorem at540 (hn : threshold ≤ N) (he : Even N) :
    0.3304629692365882 * H N + 0.628453822193705 * (H N / log N) -
      errorCoeff * totalErr N - middle N 0.54 + max (gain N) (oriented N) <
      (D b170 N:ℝ) := by
  have h := count hn he
  have hb : best N ≤ paid N 0.54 0.25583619639 := by
    unfold best
    repeat' first | exact le_rfl | apply min_le_of_right_le
  unfold paid at hb
  linarith only [h,hb]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hD : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.5862957263685882 * H N + 0.628453822193705 * (H N / log N) <
      best N - max (gain N) (oriented N) + errorCoeff * totalErr N := by
  linarith only [count hn he,hD]

private theorem refund_nonneg (N i : ℕ) : 0 ≤ A76N19.refund N i := by
  unfold A76N19.refund A76N19.raw A76N19.ordered
  refine sub_nonneg.mpr (sum_le_sum fun x _ => ?_)
  exact mul_le_mul_of_nonneg_left ((BP03.orderedActual_le_primeActual N x).trans
    (BP03.primeActual_le_actual N x)) (le_max_left _ _)

/-- Direct comparison with Close75.mid_count. No additional refund or
discrepancy estimate enters the improvement of 0.00000129123 H. -/
theorem rank_paid (hn : threshold ≤ N) (he : Even N) :
    0.5862967934173807 * H N + 0.628453822193705 * (H N / log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N -
      Close75.middle N < (D b170 N:ℝ) := by
  linarith only [exact_count hn he,best_upper N,refund_nonneg N 3,refund_nonneg N 4]

/-- The wider panel covers all levels at least 0.55247074 under the old
allowance. The remaining middle is smaller by exactly the newly covered layer. -/
theorem rank_wider (hn : threshold ≤ N) (he : Even N) :
    0.5862955026933807 * H N + 0.628453822193705 * (H N / log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N -
      middle N 0.55247074 < (D b170 N:ℝ) := by
  linarith only [lower_exact hn he (by norm_num : (0.54:ℝ) ≤ 0.55247074),
    wider hn he,refund_nonneg N 3,refund_nonneg N 4]

theorem rank540 (hn : threshold ≤ N) (he : Even N) :
    0.3304607677973807 * H N + 0.628453822193705 * (H N / log N) -
      (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N -
      middle N 0.54 < (D b170 N:ℝ) := by
  linarith only [lower_exact hn he (le_refl (0.54:ℝ)),high5400 hn he,
    refund_nonneg N 3,refund_nonneg N 4]

theorem paid_obstruction (hn : threshold ≤ N) (he : Even N)
    (hD : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.5862933541593807 * H N + 0.628453822193705 * (H N / log N) <
      Close75.middle N + (32426499581/1195675000 + 9 + 104/283 + 505/1132) * totalErr N := by
  linarith only [rank_paid hn he,hD]

#print axioms rank_paid
#print axioms rank_wider
#print axioms rank540
#print axioms paid_obstruction
#print axioms high5400
#print axioms terminal
#print axioms grid_optimal
#print axioms gain_identity
#print axioms count
#print axioms at_old_cut
#print axioms at540
#print axioms obstruction
end Article169.B76N05
