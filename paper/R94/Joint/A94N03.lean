import Overlap93
import A93N17

/-! Reprice the singleton part of the combined rows. The first thirteen
labels share a cumulative bound at 193/800. Each decrease of the
rate multiplies a prefix ending at that precise label boundary. For the last
three labels both logarithms are integrated separately. All transfers
use the same even integer. The seven non-pure third moments are
repriced separately on the wide radius, using the R93 pointwise factor
bound with a different affine majorant for every product of bands. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A94N03
open Finset Real Sift Charge55
open BD15 (rate)
open R70A12 (wide mult)
open C89N02 (term splitBand)
variable {N i : ℕ}

private def bucket (N i : ℕ) := ∑ q ∈ J12a.band N i, term N q

section Bands
open V04
open private Article169.R66A17.bounds Article169.R66A17.subset_block from R66A17

private theorem band_eq (hn : threshold ≤ N) (hi : i < 16) :
    J12a.band N i = band N (Range52.edge i) (Range52.edge (i+1)) := by
  apply Subset.antisymm
  · intro q hq
    have hb := BL09.band_subset hn hi hq
    obtain ⟨pr,hl,hu⟩ := Article169.R66A17.bounds hn hb
    have hp := (mem_filter.mp hq).1
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hlt : (q:ℝ) < N := (Prime55.facts hn hp).2.2.2.trans_le
      ((rpow_le_rpow_of_exponent_le hN (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq (rpow_one _))
    exact mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hlt),pr⟩,
      (mem_filter.mp hp).2,hl,hu⟩
  rw [BD11.band_eq hn hi]
  exact fun _ hq ↦ mem_filter.mpr ⟨Article169.R66A17.subset_block hn hq,(mem_band.mp hq).2.1⟩

private theorem prefix_eq (hn : threshold ≤ N) (k : ℕ) (hk : k ≤ 16) :
    ordinary ≤ Range52.edge k ∧
    (∑ i ∈ range k, bucket N i) = ∑ q ∈ band N ordinary (Range52.edge k), term N q := by
  induction k with
  | zero =>
    have h0 : Range52.edge 0 = ordinary := by norm_num [Range52.edge,Tables.edges,ordinary,List.getD]
    rw [h0]
    simp [band]
  | succ k ih =>
    obtain ⟨h0,h1⟩ := ih (by omega)
    have h2 := (BL09.endpoints hk).2
    refine ⟨h0.trans h2,?_⟩
    rw [sum_range_succ,h1,splitBand h0 h2]
    unfold bucket
    rw [band_eq hn hk]

theorem pooled_prefix (hn : threshold ≤ N) :
    (∑ i ∈ range 13, bucket N i) ≤ 1.05940808921453166638 := by
  rw [(prefix_eq hn 13 (by decide)).2,show Range52.edge 13 = 0.24125 by
    norm_num [Range52.edge,Tables.edges,List.getD]]
  exact A93N17.Micro.early hn

private theorem first (hn : threshold ≤ N) :
    bucket N 0 ≤ 0.18853176681299874116 := by
  unfold bucket
  rw [A92N18.same_first hn]
  exact A93N17.Micro.prefix_grid hn

private theorem late13 (hn : threshold ≤ N) : bucket N 13 ≤ 0.07197633715311863378 := by
  have hx : log ((0.25575:ℝ)/0.24125) ≤ 0.058366664612640554931 := by
    have h := Real.sum_range_sub_log_div_le (x := (0.25575-0.24125)/(0.25575+0.24125)) (by norm_num) 10
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have hy : log ((A93N17.depth-0.24125)/(A93N17.depth-0.25575)) ≤ 0.057693005942084435188 := by
    have h := Real.sum_range_sub_log_div_le (x := (0.25575-0.24125)/(2*A93N17.depth-0.24125-0.25575))
      (by norm_num [A93N17.depth]) 10
    norm_num [sum_range_succ,A93N17.depth] at h ⊢
    linarith only [(abs_le.mp h).2]
  unfold bucket
  rw [band_eq hn (by decide : 13 < 16),
    show Range52.edge 13 = 0.24125 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (13+1) = 0.25575 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine (A93N17.late hn (by norm_num) (by norm_num) (by norm_num)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left hx _) (add_le_add_left hy _))
    (by norm_num [A93N17.scale,A93N17.depth])) ?_
  norm_num [A93N17.scale,A93N17.depth]

private theorem late14 (hn : threshold ≤ N) : bucket N 14 ≤ 0.03478672458167322056 := by
  have hx : log ((0.26275:ℝ)/0.25575) ≤ 0.027002604925324644229 := by
    have h := Real.sum_range_sub_log_div_le (x := (0.26275-0.25575)/(0.26275+0.25575)) (by norm_num) 10
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have hy : log ((A93N17.depth-0.25575)/(A93N17.depth-0.26275)) ≤ 0.029089938184199447132 := by
    have h := Real.sum_range_sub_log_div_le (x := (0.26275-0.25575)/(2*A93N17.depth-0.25575-0.26275))
      (by norm_num [A93N17.depth]) 10
    norm_num [sum_range_succ,A93N17.depth] at h ⊢
    linarith only [(abs_le.mp h).2]
  unfold bucket
  rw [band_eq hn (by decide : 14 < 16),
    show Range52.edge 14 = 0.25575 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (14+1) = 0.26275 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine (A93N17.late hn (by norm_num) (by norm_num) (by norm_num)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left hx _) (add_le_add_left hy _))
    (by norm_num [A93N17.scale,A93N17.depth])) ?_
  norm_num [A93N17.scale,A93N17.depth]

private theorem late15 (hn : threshold ≤ N) : bucket N 15 ≤ 0.15988488396769878745 := by
  have hx : log ((0.2945:ℝ)/0.26275) ≤ 0.114075993334580889741 := by
    have h := Real.sum_range_sub_log_div_le (x := (0.2945-0.26275)/(0.2945+0.26275)) (by norm_num) 10
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have hy : log ((A93N17.depth-0.26275)/(A93N17.depth-0.2945)) ≤ 0.143733554829784668622 := by
    have h := Real.sum_range_sub_log_div_le (x := (0.2945-0.26275)/(2*A93N17.depth-0.26275-0.2945))
      (by norm_num [A93N17.depth]) 10
    norm_num [sum_range_succ,A93N17.depth] at h ⊢
    linarith only [(abs_le.mp h).2]
  unfold bucket
  rw [band_eq hn (by decide : 15 < 16),
    show Range52.edge 15 = 0.26275 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (15+1) = 0.2945 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine (A93N17.late hn (by norm_num) (by norm_num) (by norm_num)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left hx _) (add_le_add_left hy _))
    (by norm_num [A93N17.scale,A93N17.depth])) ?_
  norm_num [A93N17.scale,A93N17.depth]

end Bands

section Layers
open V04
open private Article169.B90N18.Micro.node Article169.B90N18.Micro.bill
  Article169.B90N18.Micro.intc from B90N18
open private Article169.A92N18.Delay.cut_cost Article169.A92N18.Delay.partialLine from A92N18
open private Article169.A93N17.Micro.partial_cost Article169.A93N17.Micro.saving from A93N17
open private Article169.B90N06.k from B90N06

/-- Net bill of one complete cell. Its intercept earns the reciprocal
moment saving. The split cell at a label boundary uses the unrebated line. -/
private def net (j : ℕ) : ℚ :=
  Article169.B90N18.Micro.bill j - Article169.B90N18.Micro.intc j * 0.999999999999e-12

private def cum (n : ℕ) : ℚ := ∑ j ∈ range n, net j

private theorem advance {n : ℕ} {a b : ℚ} (l : ℕ)
    (h : cum n ≤ a) (hs : (∑ i ∈ range l, net (n+i)) ≤ b-a) :
    cum (n+l) ≤ b := by
  rw [cum,sum_range_add]
  exact (add_le_add h hs).trans_eq (by ring)

private theorem at_boundary {i j : ℕ} {x a b : ℚ}
    (hn : threshold ≤ N) (hi : i ≤ 16) (hj : j < 3072)
    (he : Range52.edge i = x)
    (h0 : (100:ℚ)/1149 ≤ Article169.B90N18.Micro.node j)
    (hl : Article169.B90N18.Micro.node j ≤ x)
    (hu : x ≤ Article169.B90N18.Micro.node (j+1))
    (hc : cum j ≤ a)
    (hb : (3.56214483598342/3.562145200003) *
      (a + Article169.A92N18.Delay.partialLine j x) ≤ b) :
    (∑ z ∈ range i, bucket N z) ≤ (b:ℝ) := by
  have h0' : ordinary ≤ (Article169.B90N18.Micro.node j:ℝ) := by
    unfold ordinary
    have h0c := (Rat.cast_le (K:=ℝ)).mpr h0
    push_cast at h0c
    exact h0c
  have hl' := (Rat.cast_le (K:=ℝ)).mpr hl
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hu
  have h := Article169.A93N17.Micro.partial_cost hn j hj.le
  have hcost : (∑ q ∈ band N ordinary (Article169.B90N18.Micro.node j), term N q) ≤
      Article169.B90N06.k * (cum j:ℝ) := by
    unfold cum net
    rw [sum_sub_distrib,← sum_mul,Rat.cast_sub,Rat.cast_mul]
    rw [show ((0.999999999999e-12:ℚ):ℝ) = Article169.A93N17.Micro.saving by
      norm_num [Article169.A93N17.Micro.saving]]
    exact h
  rw [(prefix_eq hn i hi).2,he,splitBand h0' hl']
  have lhs := add_le_add hcost (Article169.A92N18.Delay.cut_cost hn hj hl' hu')
  rw [← mul_add] at lhs
  refine lhs.trans ((mul_le_mul_of_nonneg_left
    (add_le_add_left ((Rat.cast_le (K:=ℝ)).mpr hc) _) (by norm_num [Article169.B90N06.k])).trans ?_)
  have hr := (Rat.cast_le (K:=ℝ)).mpr hb
  rw [Rat.cast_mul,Rat.cast_add] at hr
  convert hr using 2
  norm_num [Article169.B90N06.k]

private theorem start : cum 0 ≤ 0 := by simp [cum]

set_option maxHeartbeats 180000000 in
private theorem cost2 : cum 646 ≤ 0.31851082397430288470069811 := by
  exact advance 646 start (by decide +kernel)

private theorem prefix2 (hn : threshold ≤ N) :
    (∑ z ∈ range 2, bucket N z) ≤ 0.318830695312374848488 := by
  have h := at_boundary (i:=2) (x:=0.1195) (b:=0.318830695312374848488) hn (by decide) (j:=646) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost2 (by decide +kernel)
  push_cast at h
  exact h

set_option maxHeartbeats 180000000 in
private theorem cost3 : cum 945 ≤ 0.43818013114213935508974237 := by
  exact advance 299 cost2 (by decide +kernel)

private theorem prefix3 (hn : threshold ≤ N) :
    (∑ z ∈ range 3, bucket N z) ≤ 0.438389254482657306381 := by
  have h := at_boundary (i:=3) (x:=0.1345) (b:=0.438389254482657306381) hn (by decide) (j:=945) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost3 (by decide +kernel)
  push_cast at h
  exact h

set_option maxHeartbeats 180000000 in
private theorem cost4 : cum 1109 ≤ 0.49850804567426137140200440 := by
  exact advance 164 cost3 (by decide +kernel)

private theorem prefix4 (hn : threshold ≤ N) :
    (∑ z ∈ range 4, bucket N z) ≤ 0.498827014657090879537 := by
  have h := at_boundary (i:=4) (x:=0.14275) (b:=0.498827014657090879537) hn (by decide) (j:=1109) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost4 (by decide +kernel)
  push_cast at h
  exact h

set_option maxHeartbeats 180000000 in
private theorem cost5 : cum 1289 ≤ 0.56108388314392721452855762 := by
  exact advance 180 cost4 (by decide +kernel)

private theorem prefix5 (hn : threshold ≤ N) :
    (∑ z ∈ range 5, bucket N z) ≤ 0.561141538498914654876 := by
  have h := at_boundary (i:=5) (x:=0.15175) (b:=0.561141538498914654876) hn (by decide) (j:=1289) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost5 (by decide +kernel)
  push_cast at h
  exact h

set_option maxHeartbeats 180000000 in
private theorem cost6 : cum 1587 ≤ 0.65758940002173010948206328 := by
  exact advance 298 cost5 (by decide +kernel)

private theorem prefix6 (hn : threshold ≤ N) :
    (∑ z ∈ range 6, bucket N z) ≤ 0.657890394666994520630 := by
  have h := at_boundary (i:=6) (x:=0.16675) (b:=0.657890394666994520630) hn (by decide) (j:=1587) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost6 (by decide +kernel)
  push_cast at h
  exact h

set_option maxHeartbeats 180000000 in
private theorem cost7 : cum 1926 ≤ 0.75865760959782673095990212 := by
  exact advance 339 cost6 (by decide +kernel)

private theorem prefix7 (hn : threshold ≤ N) :
    (∑ z ∈ range 7, bucket N z) ≤ 0.758831482029002063442 := by
  have h := at_boundary (i:=7) (x:=0.18375) (b:=0.758831482029002063442) hn (by decide) (j:=1926) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost7 (by decide +kernel)
  push_cast at h
  exact h

set_option maxHeartbeats 180000000 in
private theorem cost8 : cum 2156 ≤ 0.82306028925471203784739173 := by
  exact advance 230 cost7 (by decide +kernel)

private theorem prefix8 (hn : threshold ≤ N) :
    (∑ z ∈ range 8, bucket N z) ≤ 0.823315000529230999169 := by
  have h := at_boundary (i:=8) (x:=0.1953125) (b:=0.823315000529230999169) hn (by decide) (j:=2156) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost8 (by decide +kernel)
  push_cast at h
  exact h

set_option maxHeartbeats 180000000 in
private theorem cost10 : cum 2280 ≤ 0.85665006349234180939481148 := by
  exact advance 124 cost8 (by decide +kernel)

private theorem prefix10 (hn : threshold ≤ N) :
    (∑ z ∈ range 10, bucket N z) ≤ 0.856699505786857643598 := by
  have h := at_boundary (i:=10) (x:=0.2015) (b:=0.856699505786857643598) hn (by decide) (j:=2280) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost10 (by decide +kernel)
  push_cast at h
  exact h

set_option maxHeartbeats 180000000 in
private theorem cost11 : cum 2643 ≤ 0.95147137550476489194404470 := by
  exact advance 363 cost10 (by decide +kernel)

private theorem prefix11 (hn : threshold ≤ N) :
    (∑ z ∈ range 11, bucket N z) ≤ 0.951655865449552207316 := by
  have h := at_boundary (i:=11) (x:=0.21975) (b:=0.951655865449552207316) hn (by decide) (j:=2643) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost11 (by decide +kernel)
  push_cast at h
  exact h

set_option maxHeartbeats 180000000 in
private theorem cost12 : cum 2842 ≤ 1.00186946681395859629843135 := by
  exact advance 199 cost11 (by decide +kernel)

private theorem prefix12 (hn : threshold ≤ N) :
    (∑ z ∈ range 12, bucket N z) ≤ 1.002100993562944060466 := by
  have h := at_boundary (i:=12) (x:=0.22975) (b:=1.002100993562944060466) hn (by decide) (j:=2842) (by decide)
    (by norm_num [Range52.edge,Tables.edges,List.getD]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cost12 (by decide +kernel)
  push_cast at h
  exact h

end Layers

/-- Summation by parts in the decreasing singleton rates. The rates of
labels 8 and 9 coincide, so their common boundary has zero coefficient. -/
theorem integrated (hn : threshold ≤ N) :
    (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, mult N q / ((q:ℝ)-1)) ≤ 13.674552293677977364952 := by
  change (∑ i ∈ range 16, rate i * bucket N i) ≤ _
  have hp := pooled_prefix hn

  have h2 := prefix2 hn
  have h3 := prefix3 hn
  have h4 := prefix4 hn
  have h5 := prefix5 hn
  have h6 := prefix6 hn
  have h7 := prefix7 hn
  have h8 := prefix8 hn
  have h10 := prefix10 hn
  have h11 := prefix11 hn
  have h12 := prefix12 hn
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd] at hp h2 h3 h4 h5 h6 h7 h8 h10 h11 h12 ⊢
  norm_num [rate,Duo55.fee,V20.debits,List.getD]
  linarith only [hp,first hn,late13 hn,late14 hn,late15 hn,h2,h3,h4,h5,h6,h7,h8,h10,h11,h12]

#print axioms integrated
section Tariff
open Tables Thin Kernel53 Ideal53 Ux17 Prime55
open A79N17 (singleCredit)
open B76N17 (singleErr)
open private Article169.BE15.by_level from Route56.E15
open private Article169.A79N17.delta from A79N17

theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, rate (level N q) *
      (scalar N (wide N q) / ((q:ℝ)-1))) ≤
      13.674552293677977364952 * (T09.X N * Q11.density (small N ordinary)) := by
  have h := integrated hn
  rw [Article169.BE15.by_level hn (fun q ↦ mult N q / ((q:ℝ)-1))] at h
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hm)
  rw [sum_mul]
  refine sum_le_sum fun q _ ↦ le_of_eq ?_
  unfold scalar mult
  ring
theorem singleton_price (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N + singleCredit N ≤
      13.674552293677977364952 * (T09.X N * Q11.density (small N ordinary)) +
      14.8301887 * singleErr N := by
  have hm := main_upper hn he
  refine le_trans ?_ (add_le_add hm le_rfl)
  simp only [Duo55.singles, Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) + singleCredit N ≤ _
  rw [Article169.BE15.by_level hn (S14.count N)]
  unfold singleCredit singleErr
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hp : Ideal53.price true N q ordinary (R70A12.wide N q) (T09.X N) =
      scalar N (R70A12.wide N q) / ((q:ℝ)-1) := by
    rw [Ideal53.price, Nat.totient_prime (Prime55.facts hn hq).1,
      Nat.cast_sub (Prime55.facts hn hq).1.one_le,Nat.cast_one,div_mul_eq_mul_div]
    rfl
  rw [Prime55.count_eq]
  unfold Article169.A79N17.delta excess
  rw [hp]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (R70A12.wide N q)).2
    (BD19.rate_nonneg (Tables.level N q))) le_rfl) (le_of_eq ?_)
  ring
end Tariff

#print axioms singleton_price

section Mixed
open Duo55 Base60 Fine66
open A92N11 (main err rad)
variable {j : ℕ} {S T I J : Finset ℕ}
open private Article169.R66A10.width Article169.R66A10.tile Article169.R66A10.tile_nonneg
  Article169.R66A10.tile_upper Article169.R66A10.F Article169.R66A10.axis
  Article169.R66A10.f_nonneg Article169.R66A10.major from R66A10
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.A93N03.Line Article169.A93N03.factor Article169.A93N03.lift_price from A93N03
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.twice
  Article169.BQ14.unique Article169.BQ14.support Article169.BQ14.transpose
  Article169.BQ14.moment Article169.BQ14.apart Article169.BQ14.side_eq from Route60.Q14
open private Article169.Fine66.divisors from Fine66Bounds
open private Article169.R70A16.Cover Article169.R70A16.cells Article169.R70A16.value
  Article169.R70A16.integrated Article169.R70A16.cover Article169.R70A16.coverOther
  Article169.R70A16.num03 Article169.R70A16.num01 Article169.R70A16.num10 Article169.R70A16.num12
  Article169.R70A16.num20 Article169.R70A16.num21 Article169.R70A16.num11 from R70A16

/-- Every restricted sum below is charged the entire wide-radius error.
The density lower bound absorbs it into the reported price of that sum. -/
private theorem transfer (hn : threshold ≤ N) (he : Even N) {U : Finset (Finset ℕ)}
    (hs : U ⊆ (early N).powersetCard 3) :
    (∑ t ∈ U, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤
      (∑ t ∈ U, main N t) + 3.8e-13 * (T09.X N * Q11.density (small N ordinary)) := by
  have h : (∑ t ∈ U, err N t) ≤ 4.902e-12 * H N :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ abs_nonneg _)).trans (A92N11.error hn he)
  have hp := P13.hpos (above hn)
  have he' : (∑ t ∈ U, err N t) ≤ 3.8e-13 * (T09.X N * Q11.density (small N ordinary)) := by
    linarith only [h,hp,D89N01.Density.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]
  refine le_trans ?_ (add_le_add le_rfl he')
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (rad N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private theorem mass (hn : threshold ≤ N)
    (hs : Article169.R70A16.Cover N S I) :
    (∑ p ∈ S, Z13.a p) ≤ ((∑ i ∈ I, Article169.R66A10.width i : ℚ) : ℝ) := by
  rw [Rat.cast_sum]
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ I, if p ∈ Article169.R66A10.tile N i then Z13.a p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := I)
        (f := fun i ↦ if p ∈ Article169.R66A10.tile N i then Z13.a p else 0)
        (fun i _ ↦ ite_nonneg (Article169.BN17.ap_nonneg (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      rw [← sum_filter]
      refine le_trans ?_ (Article169.R66A10.tile_upper hn (mem_range.mp (hs.1 hi)))
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun _ hp _ ↦ Article169.R66A10.tile_nonneg hp)

private theorem mass0 (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 0, Z13.a p) ≤ 0.18768216326 := by
  have h : (∑ i ∈ Article169.R70A16.cells 0, Article169.R66A10.width i) ≤ 0.18768216326 := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hu
  exact (mass hn (Article169.R70A16.cover hn (by decide : 0 < 3))).trans hu

private theorem mass1 (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 1, Z13.a p) ≤ 0.12935602137 := by
  have h : (∑ i ∈ Article169.R70A16.cells 1, Article169.R66A10.width i) ≤ 0.12935602137 := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hu
  exact (mass hn (Article169.R70A16.cover hn (by decide : 1 < 3))).trans hu

private theorem mass2 (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 2, Z13.a p) ≤ 0.11824782784 := by
  have h : (∑ i ∈ Article169.R70A16.cells 2, Article169.R66A10.width i) ≤ 0.11824782784 := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hu
  exact (mass hn (Article169.R70A16.cover hn (by decide : 2 < 3))).trans hu

private theorem mass3 (hn : threshold ≤ N) :
    (∑ p ∈ other N, Z13.a p) ≤ 0.24760384921 := by
  have h : (∑ i ∈ Ico 36 95, Article169.R66A10.width i) ≤ 0.24760384921 := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hu
  exact (mass hn (Article169.R70A16.coverOther hn)).trans hu

/-- Ordered bound for one singleton in S and an unordered pair in T.
The independent term in the affine majorant integrates to M(S) M(T)^2. -/
private theorem rectangle (hn : threshold ≤ N) (he : Even N)
    (hs : Article169.R70A16.Cover N S I) (ht : Article169.R70A16.Cover N T J)
    (hd : Disjoint S T) {k b : ℝ}
    (hl : Article169.A93N03.Line k b 0) (hk : 0 ≤ k) (hb : 0 ≤ b) :
    2 * (∑ t ∈ (Article169.BQ14.rows S T).image Article169.BQ14.pack, main N t) ≤
      (T09.X N * Q11.density (small N ordinary)) *
        (k * (Article169.R70A16.value I J:ℝ) + b * ((∑ p ∈ S, Z13.a p) * (∑ q ∈ T, Z13.a q)^2)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (Article169.R70A16.integrated hn hs ht) hk) le_rfl) hX)
  rw [sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,mul_sum]
  unfold Article169.R66A10.axis
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun p hp => ?_
  let w (q r : ℕ) := X * ((k * Article169.R66A10.F (V04.size N p) (V04.size N q) (V04.size N r) + b) *
    Z13.a p * Z13.a q * Z13.a r)
  have hp' := hs.2.1 hp
  have hw (q : ℕ) (hq : q ∈ T) (r : ℕ) (hr : r ∈ T) : 0 ≤ w q r := by
    have hq' := ht.2.1 hq
    have hr' := ht.2.1 hr
    have hf := Article169.R66A10.f_nonneg (Article169.BP17.size_bounds hn hp').2
      (Article169.BP17.size_bounds hn hq').2 (Article169.BP17.size_bounds hn hr').2
    exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hk hf) hb)
      (Article169.BN17.ap_nonneg hp')) (Article169.BN17.ap_nonneg hq'))
        (Article169.BN17.ap_nonneg hr'))
  refine le_trans (Article169.BQ14.twice T (fun t => main N (insert p t)) w hw ?_) ?_
  · intro q hq r hr hqr
    have hpq : p ≠ q := fun h => disjoint_left.mp hd hp (h.symm ▸ hq)
    have hpr : p ≠ r := fun h => disjoint_left.mp hd hp (h.symm ▸ hr)
    have h := Article169.A93N03.factor hl hn hp' (ht.2.1 hq) (ht.2.1 hr) hpq hpr hqr
    rw [zero_mul,add_zero] at h
    exact A92N11.price_le he hp' (ht.2.1 hq) (ht.2.1 hr) hpq hpr hqr h
  · simp only [sq,sum_mul,mul_sum,← sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_)
    unfold w
    ring

private theorem priced (hn : threshold ≤ N) (he : Even N)
    (hs : Article169.R70A16.Cover N S I) (ht : Article169.R70A16.Cover N T J)
    (hd : Disjoint S T) {k b x y c : ℝ} {v : ℚ}
    (hl : Article169.A93N03.Line k b 0) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hx : (∑ p ∈ S, Z13.a p) ≤ x) (hy : (∑ p ∈ T, Z13.a p) ≤ y)
    (hv : Article169.R70A16.value I J ≤ v)
    (hc : (k * (v:ℝ) + b * (x * y^2))/2 + 3.8e-13 ≤ c) :
    Article169.BQ14.moment N S T ≤ c * (T09.X N * Q11.density (small N ordinary)) := by
  rw [Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  refine (transfer hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)).trans ?_
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx' := sum_nonneg (s:=S) fun _ h ↦ Article169.BN17.ap_nonneg (hs.2.1 h)
  have hy' := sum_nonneg (s:=T) fun _ h ↦ Article169.BN17.ap_nonneg (ht.2.1 h)
  have hu := (rectangle hn he hs ht hd hl hk hb).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr hv) hk)
      (mul_le_mul_of_nonneg_left (mul_le_mul hx (pow_le_pow_left₀ hy' hy 2)
        (sq_nonneg _) (hx'.trans hx)) hb)) hp)
  linarith only [hu,mul_le_mul_of_nonneg_right hc hp]

private theorem apart {i j N : ℕ} (hne : i ≠ j) : Disjoint (J12a.band N i) (J12a.band N j) :=
  disjoint_left.mpr fun _ hp hq ↦ hne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

private theorem line03 : Article169.A93N03.Line 0.999987764145544991793 0.000011410865689185744476 0 := by
  intro x hx _
  have h : 3.56214483598042 * ordinary / (x + 0.000000999999) ≤
      0.999987764145544991793 * (3.5621452 * ordinary / x) + 0.000011410865689185744476 := by
    rw [← mul_div_assoc,div_add' _ _ _ hx.ne',div_le_div_iff₀ (by positivity) hx]
    unfold ordinary
    linarith only [sq_nonneg (x - 0.16482900),hx]
  rw [zero_mul,add_zero]
  linarith only [h]

private theorem side_explicit_local (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N ≤ 0.010820891959956811949 * (T09.X N * Q11.density (small N ordinary)) := by
  rw [Article169.BQ14.side_eq hn]
  exact priced hn he (Article169.R70A16.cover hn (by decide : 0 < 3))
    (Article169.R70A16.coverOther hn) (Article169.BQ14.apart N)
    line03 (by norm_num) (by norm_num) (mass0 hn) (mass3 hn)
    Article169.R70A16.num03 (by norm_num)

private theorem line01 : Article169.A93N03.Line 0.999988763915851401060 0.000009607902427501089837 0 := by
  intro x hx _
  have h : 3.56214483598042 * ordinary / (x + 0.000000999999) ≤
      0.999988763915851401060 * (3.5621452 * ordinary / x) + 0.000009607902427501089837 := by
    rw [← mul_div_assoc,div_add' _ _ _ hx.ne',div_le_div_iff₀ (by positivity) hx]
    unfold ordinary
    linarith only [sq_nonneg (x - 0.17962999),hx]
  rw [zero_mul,add_zero]
  linarith only [h]

private theorem tri01_local (hn : threshold ≤ N) (he : Even N) :
    tri N 0 1 ≤ 0.002710045412066577324 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 0 < 3))
    (Article169.R70A16.cover hn (by decide : 1 < 3)) (apart (by decide))
    line01 (by norm_num) (by norm_num) (mass0 hn) (mass1 hn)
    Article169.R70A16.num01 (by norm_num)

private theorem line10 : Article169.A93N03.Line 0.999989692222243340678 0.000008072540662913359315 0 := by
  intro x hx _
  have h : 3.56214483598042 * ordinary / (x + 0.000000999999) ≤
      0.999989692222243340678 * (3.5621452 * ordinary / x) + 0.000008072540662913359315 := by
    rw [← mul_div_assoc,div_add' _ _ _ hx.ne',div_le_div_iff₀ (by positivity) hx]
    unfold ordinary
    linarith only [sq_nonneg (x - 0.19596938),hx]
  rw [zero_mul,add_zero]
  linarith only [h]

private theorem tri10_local (hn : threshold ≤ N) (he : Even N) :
    tri N 1 0 ≤ 0.003604157500731513000 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 1 < 3))
    (Article169.R70A16.cover hn (by decide : 0 < 3)) (apart (by decide))
    line10 (by norm_num) (by norm_num) (mass1 hn) (mass0 hn)
    Article169.R70A16.num10 (by norm_num)

private theorem line11 : Article169.A93N03.Line 0.999987650121954047972 0.000011626336534579034186 0 := by
  intro x hx _
  have h : 3.56214483598042 * ordinary / (x + 0.000000999999) ≤
      0.999987650121954047972 * (3.5621452 * ordinary / x) + 0.000011626336534579034186 := by
    rw [← mul_div_assoc,div_add' _ _ _ hx.ne',div_le_div_iff₀ (by positivity) hx]
    unfold ordinary
    linarith only [sq_nonneg (x - 0.16329446),hx]
  rw [zero_mul,add_zero]
  linarith only [h]

private theorem cube1_local (hn : threshold ≤ N) (he : Even N) :
    cube N 1 ≤ 0.000684898360892805941 * (T09.X N * Q11.density (small N ordinary)) := by
  have hs := Article169.R70A16.cover hn (by decide : 1 < 3)
  have heq : cube N 1 = ∑ t ∈ (J12a.band N 1).powersetCard 3,
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
    simp only [cube,BQ16.countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 1).powersetCard 3)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_boole,Article169.Fine66.divisors hs.2.1,card_powersetCard]
  rw [heq]
  have sub : (J12a.band N 1).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs.2.1,hc⟩
  refine (transfer hn he sub).trans ?_
  let S := J12a.band N 1
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6 * (0.0041094157485181/6) := by
    have hu := (Rat.cast_le (K := ℝ)).mpr Article169.R70A16.num11
    refine le_trans (le_of_eq ?_) ((Article169.R70A16.integrated hn hs hs).trans (hu.trans (by norm_num)))
    simp only [sum_product,Article169.R66A10.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [Article169.R66A10.major]
    ring
  have hh := Article169.A93N03.lift_price hn he hs.2.1 hi (mass1 hn)
    (le_refl _) line11 (by norm_num) (by norm_num) (by norm_num)
  rw [zero_mul,add_zero] at hh
  refine (add_le_add hh le_rfl).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)

private theorem line12 : Article169.A93N03.Line 0.999984937684428255833 0.000017346255485894645116 0 := by
  intro x hx _
  have h : 3.56214483598042 * ordinary / (x + 0.000000999999) ≤
      0.999984937684428255833 * (3.5621452 * ordinary / x) + 0.000017346255485894645116 := by
    rw [← mul_div_assoc,div_add' _ _ _ hx.ne',div_le_div_iff₀ (by positivity) hx]
    unfold ordinary
    linarith only [sq_nonneg (x - 0.13368708),hx]
  rw [zero_mul,add_zero]
  linarith only [h]

private theorem tri12_local (hn : threshold ≤ N) (he : Even N) :
    tri N 1 2 ≤ 0.002097209675552817025 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 1 < 3))
    (Article169.R70A16.cover hn (by decide : 2 < 3)) (apart (by decide))
    line12 (by norm_num) (by norm_num) (mass1 hn) (mass2 hn)
    Article169.R70A16.num12 (by norm_num)

private theorem line20 : Article169.A93N03.Line 0.999988858808189862995 0.000009444826741997518461 0 := by
  intro x hx _
  have h : 3.56214483598042 * ordinary / (x + 0.000000999999) ≤
      0.999988858808189862995 * (3.5621452 * ordinary / x) + 0.000009444826741997518461 := by
    rw [← mul_div_assoc,div_add' _ _ _ hx.ne',div_le_div_iff₀ (by positivity) hx]
    unfold ordinary
    linarith only [sq_nonneg (x - 0.18117412),hx]
  rw [zero_mul,add_zero]
  linarith only [h]

private theorem tri20_local (hn : threshold ≤ N) (he : Even N) :
    tri N 2 0 ≤ 0.003563708370256968351 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 2 < 3))
    (Article169.R70A16.cover hn (by decide : 0 < 3)) (apart (by decide))
    line20 (by norm_num) (by norm_num) (mass2 hn) (mass0 hn)
    Article169.R70A16.num20 (by norm_num)

private theorem line21 : Article169.A93N03.Line 0.999986429520945294059 0.000014059173384838612421 0 := by
  intro x hx _
  have h : 3.56214483598042 * ordinary / (x + 0.000000999999) ≤
      0.999986429520945294059 * (3.5621452 * ordinary / x) + 0.000014059173384838612421 := by
    rw [← mul_div_assoc,div_add' _ _ _ hx.ne',div_le_div_iff₀ (by positivity) hx]
    unfold ordinary
    linarith only [sq_nonneg (x - 0.14849531),hx]
  rw [zero_mul,add_zero]
  linarith only [h]

private theorem tri21_local (hn : threshold ≤ N) (he : Even N) :
    tri N 2 1 ≤ 0.002065438840586270549 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 2 < 3))
    (Article169.R70A16.cover hn (by decide : 1 < 3)) (apart (by decide))
    line21 (by norm_num) (by norm_num) (mass2 hn) (mass1 hn)
    Article169.R70A16.num21 (by norm_num)

#print axioms side_explicit_local
#print axioms cube1_local
#print axioms tri10_local
end Mixed


/- In the signed ledger the singleton debit occurs once. The diagonal
00 cell keeps its R93 coefficient. Wide-radius errors in the seven
mixed terms are already in their prices. Only the pure loss remains. -/

open A85N12 (Account)
open B90N11 (root joint_error)
open A93N09 (benchmark)
open A86N17 (rest pairCredit splitSaving saved)
open private Article169.A86N17.reserve_price from A86N17
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open A79N17 (singleCredit singleCredit_nonneg single_price)
open A80N17 (wideErr)
local notation "fee0" => Article169.Next75A17.fee

private theorem biasedCore (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.758180248258189173989400000 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3 + 0.000002913868158317131) * (T09.X N * Q11.density (small N ordinary)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + A93N09.excess N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    by change _ ≤ BQ16.diag N 0; unfold A93N09.excess benchmark; exact le_of_eq (by ring)
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Article169.A86N17.reserve_price hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    side_explicit_local hn he, tri01_local hn he, tri10_local hn he,
    cube1_local hn he, tri12_local hn he, tri20_local hn he, tri21_local hn he,
    root a hn he, singleton_price hn he, Article169.Next75A17.full hn he,
    (Next75A17.pure_bounds hn he).2,
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841574161322297239 * (H N + 0.999999999999 * (H N / log N)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore a hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, D89N01.Density.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


theorem settled (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.841574161322297239 * (H N + 0.999999999999 * (H N / log N)) + saved N + 11.6595771 * A93N09.excess N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [biased a hn he,joint_error a hn he,P13.hpos (above hn)]

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    66.841574161210469575 * H N + 66.841574161255455664 * (H N / log N) +
      saved N + 11.6595771 * A93N09.excess N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := settled a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold A85N12.full at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms ledger
open Angle Tables Pricing
open Budget64 (rowFee edgeFee)
open A93N10 (defect hits)

/-- Other credits still available after the R93 correction on the 00 cell. -/
def retained (N : ℕ) :=
  A86N17.rest N + A79N17.singleCredit N + A86N17.pairCredit N + 6.6025115 * B76N17.singleErr N

theorem retained_nn (hn : threshold ≤ N) : 0 ≤ retained N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold retained
  linarith only [A86N17.rest_nn hn,hs,A79N17.singleCredit_nonneg N,A86N17.pairCredit_nonneg N]

theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.841587364814522018 * H N + 66.841587364964571190 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N < Budget64.S N := by
  have h := ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained
  linarith only [h,A93N03.slack hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    66.841587364814522018 * H N + 66.841587364964571190 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N < Budget64.S N := by
  linarith only [signed_full hn he,retained_nn hn]

/-- Additional amount over Rows93.signed, leaving A93N09.gain intact. -/
def gain (N : ℕ) := 0.000037595714582839 * H N + 0.000037595714582801 * (H N / log N)

theorem gain_pos (hn : threshold ≤ N) : 0 < gain N := by
  have hp := P13.hpos (above hn)
  unfold gain
  linarith only [hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    (R - 18 * Rows93.fee N) * H N + gain N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have h : (R - 18 * Rows93.fee N) * H N =
      (R - 18 * 1.528047395792079529) * H N + Pooled92.saved N + Rows93.gain N := by
    unfold Rows93.fee Pooled92.fee
    field_simp [hp.ne']
    ring
  rw [h]
  unfold R Pooled92.saved Rows93.gain A93N03.gain gain
  linarith only [signed hn he,hp]

def fee (N : ℕ) := Rows93.fee N - gain N / H N / 18

theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (fee N) ∧ rowFee N < fee N ∧ fee N < Rows93.fee N := by
  have hp := P13.hpos (above hn)
  have h : R - 18 * Rows93.fee N < (Budget64.S N - gain N) / H N := by
    rw [lt_div_iff₀ hp]
    linarith only [lower hn he]
  rw [sub_div] at h
  have hs : rowFee N < fee N := by
    unfold rowFee fee
    linarith only [h]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs,
    sub_lt_self _ (div_pos (div_pos (gain_pos hn) hp) (by norm_num))⟩

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.841587364814522018 * H N < Budget64.S N := by
  linarith only [signed hn he,A93N09.gain_nn hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528045105837005117 ∧
    Budget64.rowFee N < 1.528045105837005117 ∧
    66.841587364814522018 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.528045105837005117 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rows93.cap N + gain N - Top.total N) / 18 < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht := Ledger65.invariant N false
  unfold Sharp54.bill at ht
  have hu := Pricing.to_upper hn ((Budget64.exact_edge hn _).mpr (le_refl (edgeFee N)))
  have heq : edgeFee N * H N = Pooled92.estimate N * H N + defect N - (hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  have hx := lower hn he
  unfold Rows93.fee at hx
  have hyd : (R - 18 * (Pooled92.fee N - Rows93.gain N / H N / 18)) * H N =
      (R - 18 * Pooled92.fee N) * H N + Rows93.gain N := by
    field_simp [hp.ne']
    ring
  rw [hyd] at hx
  unfold Rows93.cap Pooled92.cap Pooled92.room
  linarith only [ht,hx,hu,heq,Ledger65.balance hn false,hp]

theorem ranked (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rows93.limit N + gain N - Rows93.ranks N) / 18 < (D b170 N:ℝ) := by
  unfold Rows93.limit Rows93.ranks
  linarith only [margin hn he,A93N02.total_upper hn he]

#print axioms signed_full
#print axioms signed
#print axioms lower
#print axioms rows
#print axioms fixed_rows
#print axioms margin
#print axioms ranked
end Article169.A94N03

