import B90N08
import Fine91
import B90N16
import B90N06
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Best91
open Finset Real
open A90N18 (core wing Y)
open Mix90 (returned)
variable {N : ℕ}


open Sift Charge55 Anchor57
open Tail90 (tailT)
open B90N16 (tailS)
open V04 (size)
open private Article169.A76N10.cut from A76N10
theorem tail_embedding (hn : threshold ≤ N) :
    tailT N ⊆ A88N05.outputs (A90N09.Lift.restrict (tailS N) N) (Move90.high N) N := by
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
  apply Precision91.enter hn hp' pr ps pt (by linarith only [hr']) hc hst eq
  have hst' := Shift89.below hn pr ps hst hle
  exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hr,hr',hb.le⟩,
    mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hst']⟩⟩,rfl⟩


theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) ≤ (8.000000000000000016 * 0.53785589500964260589500910475 + 1/10^99) * H N :=
  Precision91.cap hn he (tail_embedding hn) (B90N16.tail_grid hn)

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.764291303193787836134 * H N + 2/3 * A78N17.plus00 N < (D12 N:ℝ) := by
  linarith only [B90N06.joint_lower hn he,B90N08.weighted hn,B90N08.cross_lower hn he,B90N06.net hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.764291303193787836134 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N]

theorem log_cut :
    log ((1-0.476134153702951636781)/0.476134153702951636781) ≤ 0.095535982991967902391 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476134153702951636781) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580446 * H N < (D 0.90888565663998 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.90888565663998, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.90888565663998) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.476134153702951636781,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90888565663998 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p90888565663998 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90888565663998 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms chen
#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90888565663998
end Article169.Best91
