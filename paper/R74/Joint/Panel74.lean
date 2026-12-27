import Count74

/-! Charge both active ranks on the same anchor and side. Subtract the
rank-four price on that pair before projecting to ordered prime quotients.
Only the positive residual is charged on the second panel. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.Panel74
open Finset Sift Base59 Charge55 R70A01
open private Article169.R66A12.row Article169.R66A12.row_nonneg
  Article169.R66A12.row_sum Article169.R66A12.single_row from R66A12
open private Article169.R70A04.upper Article169.R70A04.four from R70A04
open private Article169.R70A01.rect_cap Article169.R70A01.low_subset from R70A01
variable {N p : ℕ} {x : ℕ × ℕ}

def residue (N : ℕ) (x : ℕ × ℕ) := max 0 (R70A01.fee N x - R70A04.price N x)

def tail (N : ℕ) := ∑ x ∈ panel N with ¬ V04.size N x.2 < 0.1165,
  residue N x * BP03.orderedActual N x

def surplus (N : ℕ) := ∑ p ∈ active N 4, R70A04.surplus N p

theorem small (hn : threshold ≤ N) (hx : x ∈ panel N) (hs : V04.size N x.2 < 0.1165) :
    residue N x ≤ (41/630) * R70A01.fee N x := by
  have hc := Article169.R70A01.rect_cap hn
    (Article169.R70A01.low_subset hn (mem_filter.mpr ⟨hx,hs⟩))
  have hr := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  have hd : 0 < 0.178 + V04.size N x.1 := by
    unfold ordinary at hr
    linarith only [hr.1]
  have hb : (589/1698 : ℝ) ≤ R70A04.price N x := by
    rw [R70A04.price, le_div_iff₀ hd]
    unfold R70A04.share R66A12.high
    rw [max_eq_left (by linarith only [hs] : V04.size N x.2 - 0.2945 ≤ 0)]
    exact le_max_of_le_right (by linarith only [hr.2])
  exact max_le (mul_nonneg (by norm_num) (fee_bounds hx).1) (by linarith only [hc,hb])

theorem zero (hx : x ∈ panel N) (hs : level N x ≤ 161/750) : residue N x = 0 := by
  have hr := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  unfold ordinary at hr
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hr.1]
  unfold level at hs
  have ha : V04.size N x.2 - 0.2945 ≤ 0 := by linarith only [hr.1,hs]
  refine max_eq_left (sub_nonpos.mpr ?_)
  rw [R70A01.fee, R70A04.price]
  refine div_le_div_of_nonneg_right ?_ hd.le
  unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
  rw [max_eq_left ha]
  exact le_max_of_le_right (by linarith only [hs, le_max_right (0:ℝ) (0.2945 - V04.size N x.2)])

private theorem three (hn : threshold ≤ N) (hp : p ∈ active N 3) :
    BM19.boosted N p / R66A11.cap N p ≤
      Article169.R66A12.row N p (R70A04.price N) +
      ∑ x ∈ panel N, if p ∈ BP03.orderedHits N x then residue N x else 0 := by
  obtain ⟨r,s,q,h,hr,hl,hx,hw⟩ := Single58.triple hn (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hs : s ∈ rest N p := by
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.ps,?_,?_⟩,?_⟩
    · rw [h.prod]
      exact dvd_mul_of_dvd_left (dvd_mul_left s r) _
    · rw [h.prod]
      exact (Nat.mul_pos (Nat.mul_pos h.pr.pos h.ps.pos) h.pq.pos).ne'
    · simpa [hr] using h.rs.symm
  have ha := Article169.R66A12.single_row hp h.anchor hs hl (R70A04.price N)
    (Article169.R70A04.upper N)
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have eq : (N-p) / (r*s) = q := by
    rw [h.prod,Nat.mul_div_cancel_left _ (Nat.mul_pos h.pr.pos h.ps.pos)]
  have hit : p ∈ BP03.orderedHits N (r,s) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h.hit⟩,?_⟩,?_⟩
    · exact eq.symm ▸ h.pq
    · exact eq.symm ▸ h.order
  have hm := single_le_sum (s := panel N)
    (f := fun x ↦ if p ∈ BP03.orderedHits N x then residue N x else 0)
    (fun _ _ ↦ ite_nonneg (le_max_left _ _) le_rfl) (ordered_support hx hit)
  rw [ite_eq_left hit] at hm
  rw [R66A11.cap,hr,sum_singleton,hw]
  change R70A01.fee N (r,s) ≤ _
  have he : R70A01.fee N (r,s) - R70A04.price N (r,s) ≤ residue N (r,s) := le_max_right _ _
  linarith only [hm,ha,he]

def unused (N : ℕ) := ∑ p ∈ V20.survivors N \ R66A13.both N,
  Article169.R66A12.row N p (R70A04.price N)

theorem common (hn : threshold ≤ N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + surplus N + unused N ≤
      R66A12.bill N (R70A04.price N) + ∑ x ∈ panel N, residue N x * BP03.orderedActual N x := by
  have h := sum_le_sum (s := active N 3) (fun _ hp ↦ three hn hp)
  rw [sum_add_distrib,← R66A11.rankWeight,sum_comm (s := active N 3) (t := panel N)] at h
  have hw : (∑ x ∈ panel N, ∑ p ∈ active N 3,
      if p ∈ BP03.orderedHits N x then residue N x else 0) ≤
      ∑ x ∈ panel N, residue N x * BP03.orderedActual N x := by
    refine sum_le_sum fun x _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (fun _ hp ↦ (mem_filter.mp hp).2))) (le_max_left _ _)
  have hd := sum_le_sum (s := active N 4) (fun _ hp ↦ Article169.R70A04.four hp)
  rw [sum_add_distrib,← R66A11.rankWeight] at hd
  have hs : R66A13.both N ⊆ V20.survivors N := by
    intro p hp
    have ha : p ∈ BQ19.positive N := (mem_union.mp hp).elim
      R64A06.active_positive R64A06.active_positive
    exact (mem_inter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have ht : unused N = R66A12.bill N (R70A04.price N) -
      ∑ p ∈ R66A13.both N, Article169.R66A12.row N p (R70A04.price N) := by
    rw [unused,sum_sdiff_eq_sub hs,Article169.R66A12.row_sum]
  rw [R66A13.split_both] at ht
  unfold surplus
  linarith only [h,hw,hd,ht]

theorem priced (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + surplus N + unused N ≤
      R66A12.bill N (R70A04.price N) + 0.006386817154118 * H N +
      (41/566) * totalErr N + tail N := by
  have h := common hn
  rw [← sum_filter_add_sum_filter_not (panel N) (fun x => V04.size N x.2 < 0.1165)] at h
  have hl : (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      residue N x * BP03.orderedActual N x) ≤
      (41/630) * (0.098138897734 * H N + (315/283) * totalErr N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (low_actual hn he) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul (small hn (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (fee_bounds (mem_filter.mp hx).1).1)
  unfold tail
  linarith only [hl,h,P13.hpos (above hn)]

end Article169.Panel74
