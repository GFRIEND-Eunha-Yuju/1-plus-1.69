import Close90
/-! The conductor estimate at the finer cutoff with one tagged divisor
and the moving lower limit 371/1149 on the second and third prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Precision91
open Article169.A90N09
open Article169.A90N09.Joint (payment weight z)
open Article169.A90N09.Lift (Tagged Admissible single_cost full full_eq distribution admissible restrict)
open A88N05 (region survivors abovePrimes)
open C86N05 (rem)
open A90N18 (Y)
open Move90 (high high_band)
variable {N p : ℕ}
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod active low packet)
open Product85 (w U)
open Product86 (exceptionSet)
open Article169.A90N09.Joint (moduli Q cutPrimes support unit low_eq conductors weights)
open Article169.A90N09.Joint.Flex (fee ordinary_cost collect exceptional_cost)
open A88N05 (PrimeBand onAP proj twist outputs)
open Switch88 (atom test tau)
open Shift89 (side_large)
open V04 (size)
open private Article169.A86N20.log_large from A86N20
variable {n q r u : ℕ} {S B : Finset ℕ}

theorem side_tag (hn : threshold ≤ N) {s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (hr : 0.087 ≤ size N r) (hs : 371/1149 ≤ size N s) : Tagged N (r*s) := by
  refine ⟨r,fun p hp hd => ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    exact ⟨rfl,side_large hn pr hr⟩
  have ht : size N p < 0.16666666666666666666 := (mem_filter.mp hp).2.1
  rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp h] at ht
  linarith only [ht,hs]



theorem product_tag (hn : threshold ≤ N) (hs : Admissible S N)
    {x : ℕ × ℕ} (hx : x ∈ region S (high N) N) : Tagged N (x.1*x.2) := by
  obtain ⟨hm,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨r,hr⟩ := hs.tag x.1 hm
  refine ⟨r,fun p hp hd ↦ hr p hp ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · exact h
  have e := (Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp hq).2.1).mp h
  have hl := (mem_filter.mp hp).2.1
  rw [e] at hl
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hq' := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hq).2.2
  rw [log_rpow hN] at hq'
  linarith only [(div_lt_iff₀ (log_pos (show (1:ℝ) < N by exact_mod_cast (above hn)))).mp hl,
    hq',log_natCast_nonneg N]

theorem unit_loss (hn : threshold ≤ N) (hs : Admissible S N) :
    (∑ q ∈ moduli N, weight N q * ((onAP S (high N) N q).card:ℝ)) -
      (∑ q ∈ moduli N, weight N q * full S (high N) N q) ≤ H N / 10^130 := by
  rw [← sum_sub_distrib]
  simp_rw [Shift89.test_eq,full_eq,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine (sum_le_sum fun x hx ↦ ?_).trans (Shift89.moment_cost (high_band hn) hn hs.range)
  refine le_trans ?_ (single_cost hn (mem_filter.mp hx).2 (product_tag hn hs hx))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← mul_sub,← neg_sub,mul_neg]
  exact neg_le_abs _

theorem price (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    (∑ x ∈ region S (high N) N, payment N (weight N) x) ≤
      rate N * (region S (high N) N).card + H N / 10^125 := by
  let T := high N
  have h : (∑ q ∈ moduli N, weight N q * full S T N q) -
      (∑ q ∈ moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q) ≤ H N / 10^241 := by
    rw [← sum_sub_distrib]
    refine le_trans ?_ (distribution S T hn (high_band hn) hs.range he)
    refine sum_le_sum fun q _ ↦ ?_
    rw [← mul_sub,← abs_mul]
    exact le_abs_self _
  rw [collect] at h
  have eq : (∑ x ∈ region S T N, payment N (weight N) x) =
      ∑ q ∈ moduli N, weight N q * ((onAP S T N q).card:ℝ) := by
    unfold payment
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have hrate := rate_le N
  rw [add_mul,add_div] at hrate
  have hu := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  have hm := mul_le_mul_of_nonneg_right (A90N09.Joint.mass_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  linarith only [h,eq,hu,hm,unit_loss hn hs,exceptional_cost S T hn he,P13.hpos (above hn)]

theorem enter (hn : threshold ≤ N) {p r s t : ℕ}
    (hp : p ∈ primes N) (pr : r.Prime) (ps : s.Prime) (pt : t.Prime)
    (hr : 0.087 ≤ size N r) (hs : 371/1149 ≤ size N s) (hst : s < t)
    (eq : r*s*t = N-p) (hS : r*s ∈ S) :
    p ∈ outputs (restrict S N) (high N) N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hpN := mem_range.mp (mem_filter.mp hp).1
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hpN)
  have hle := eq.trans_le (Nat.sub_le N p)
  have hst' : (N:ℝ)^(371/1149:ℝ) < t := by
    have hx := log_lt_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_lt.mpr hst)
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pt.pos),log_rpow hN]
    exact lt_of_le_of_lt ((le_div_iff₀ hl).mp hs) hx
  have htN := (Nat.le_mul_of_pos_left t (Nat.mul_pos pr.pos ps.pos)).trans hle
  have ht : t ∈ high N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le htN),pt,hst'⟩
  have hw : w N < r := by
    by_contra! h
    have h1 := log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr h)
    linarith only [h1,hl,(le_div_iff₀ hl).mp hr,Product85.w_upper hn]
  have hm : r*s ∈ restrict S N :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨hS,mem_Ioc.mpr ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),
      (Nat.le_mul_of_pos_right _ pt.pos).trans hle⟩⟩,side_tag hn pr ps hr hs⟩
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(r*s,t),
    mem_filter.mpr ⟨mem_product.mpr ⟨hm,ht⟩,hle⟩,?_⟩,(mem_filter.mp hp).2⟩
  change N-r*s*t = p
  rw [eq,Nat.sub_sub_self hpN.le]


theorem cap (hn : threshold ≤ N) (he : Even N) {X R : Finset ℕ} {a : ℝ}
    (hX : X ⊆ outputs (restrict R N) (high N) N)
    (hv0 : ((region R (high N) N).card:ℝ) ≤ a * ((N:ℝ)/log N)) :
    (X.card:ℝ) ≤ (8.000000000000000016 * a + 1/10^99) * H N := by
  let S := restrict R N
  let T := high N
  have hs : Admissible S N := admissible _ _
  have hsub : region S T N ⊆ region R T N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have hcard : X.card ≤ (survivors S T N).card := by
    refine le_trans (card_le_card (t:= (survivors S T N).image (rem N)) ?_) card_image_le
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp (hX hp)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hpr⟩,rfl⟩
  have h : ((survivors S T N).card:ℝ) ≤
      ((survivors S T N).filter (fun x ↦ rem N x ≤ z N)).card +
        ∑ x ∈ survivors S T N, payment N (weight N) x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors S T N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (pay_nn hn (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add,A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)]
  have hp : (∑ x ∈ survivors S T N, payment N (weight N) x) ≤
      rate N * (region S T N).card + H N / 10^125 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ hx _ ↦ pay_nn hn hx).trans (price hn he hs)
  have hv : rate N * (region S T N).card ≤ 8.000000000000000016 * a * H N := by
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card hsub)).trans
      hv0) (rate_nn N)).trans_eq ?_
    unfold rate H
    ring
  linarith only [h,hp,hv,A90N09.Joint.Flex.small_pairs S T hn hs.range (high_band hn),
    Nat.cast_le (α:=ℝ) |>.mpr hcard,P13.hpos (above hn)]

open A90N18 (core wing)

theorem wing_bound (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} {a : ℝ}
    (cover : ∀ {r s : ℕ}, r ∈ primes N → s ∈ primes N → 100/1149 ≤ size N r →
      size N r < 371/1149 → 371/1149 ≤ size N s → size N r + 2 * size N s < 1 →
      r*s ≤ N → r*s ∈ S)
    (hv : ((region S (high N) N).card:ℝ) ≤ a * (N:ℝ)/log N) :
    ((wing N Y).card:ℝ) ≤ (8.000000000000000016 * a + 1/10^99) * H N := by
  rw [mul_div_assoc] at hv
  refine cap hn he ?_ hv
  intro p hp
  obtain ⟨hw,heq⟩ := mem_filter.mp hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,_,hc,_,hb⟩ := A90N18.factors hn A90N18.Y_safe hw
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hp' : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hw).1).1).1).1
  exact enter hn hp' pr ps pt (by linarith only [ha]) hc hst eq
    (cover hr hs ha (hb heq) hc (Shift89.below hn pr ps hst hle)
      ((Nat.le_mul_of_pos_right _ pt.pos).trans hle))

theorem core_bound (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} {a : ℝ}
    (cover : ∀ {r s : ℕ}, r ∈ primes N → s ∈ primes N → 371/1149 ≤ size N r →
      size N r < 1/3 → size N r ≤ size N s → size N r + 2 * size N s < 1 →
      r*s ≤ N → r*s ∈ S)
    (hv : ((region S (high N) N).card:ℝ) ≤ a * (N:ℝ)/log N) :
    ((core N Y).card:ℝ) ≤ (8.000000000000000016 * a + 1/10^99) * H N := by
  rw [mul_div_assoc] at hv
  refine cap hn he ?_ hv
  intro p hp
  obtain ⟨hw,heq⟩ := mem_filter.mp hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,hlt,hc,hb,_⟩ := A90N18.factors hn A90N18.Y_safe hw
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hp' : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hw).1).1).1).1
  have hd := Shift89.below hn pr ps hst hle
  exact enter hn hp' pr ps pt (by linarith only [ha]) hc hst eq
    (cover hr hs (hb heq) (by linarith only [hlt,hd]) hlt.le hd
      ((Nat.le_mul_of_pos_right _ pt.pos).trans hle))

open private Article169.E90N01.scale from E90N01
open C86N05 (strip)
open A88N05 (region abovePrimes partners)
open private Article169.E90N01.ys Article169.E90N01.row Article169.E90N01.row_nonneg
  Article169.E90N01.count from E90N01
open private Article169.E90N01.node Article169.E90N01.X Article169.E90N01.price
  Article169.E90N01.cell_bound Article169.E90N01.price_sum from E90N01
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15
open private Article169.A76N10.cut from A76N10
local notation "node" => Article169.E90N01.node
local notation "price" => Article169.E90N01.price
local notation "row" => Article169.E90N01.row
local notation "ys" => Article169.E90N01.ys
open Sift Charge55 Anchor57
open Tail90 (tailT tailS)
theorem tail_embedding (hn : threshold ≤ N) :
    tailT N ⊆ A88N05.outputs (restrict (tailS N) N) (Move90.high N) N := by
  intro p hp
  obtain ⟨htp,hzero⟩ := mem_filter.mp hp
  obtain ⟨hw, hw1⟩ := mem_filter.mp htp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,_,hc,_,hl⟩ := A90N18.factors hn A90N18.Y_safe hw
  have hb := hl hw1
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hv := (mem_inter.mp (mem_filter.mp hw).1).1
  have hpool := (mem_filter.mp hv).1
  have hp' : p ∈ primes N := (mem_filter.mp hpool).1
  have hr' : 0.105 ≤ size N r := by
    by_contra! hu
    have hd : r ∣ N-p := eq ▸ dvd_mul_of_dvd_left (dvd_mul_right r s) t
    have hband : r ∈ J12a.band N 0 := by
      rw [BD11.band_eq hn (by decide : 0 < 16)]
      rw [show Range52.edge 0 = ordinary by norm_num [Range52.edge,Tables.edges,List.getD,ordinary],
        show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_ceil.mpr ((Article169.A76N10.cut hn pr).mpr hu)),pr⟩,?_⟩,
        F11.not_dvd_of_hit hpool pr hd⟩
      intro h
      exact ha.not_gt ((Article169.A76N10.cut hn pr).mp
        (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1)))
    exact (card_pos.mpr ⟨r,mem_filter.mpr ⟨hband,hd⟩⟩ : 0 < (start N p).card).ne' hzero
  apply enter hn hp' pr ps pt (by linarith only [hr']) hc hst eq
  have hlo : node 2064 ≤ 0.105 := by norm_num [Article169.E90N01.node,Article169.E90N01.X]
  have hst' := Shift89.below hn pr ps hst hle
  exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hr,hlo.trans hr',hb.le⟩,
    mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hst']⟩⟩,rfl⟩

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) ≤ (8.000000000000000016 * 0.5378823830901850823830896472 + 1/10^99) * H N :=
  cap hn he (tail_embedding hn) (Tail90.tail_grid hn)

#print axioms tail_bound

#print axioms cap
end Article169.Precision91
