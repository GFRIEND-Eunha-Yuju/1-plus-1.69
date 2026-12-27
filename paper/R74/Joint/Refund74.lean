import Panel74

/-! Every survivor with at least two anchors contributes outside the
rank-three and rank-four panel. Count the incidences in bands 1 and 2,
including their multiplicity, before removing this part of the bill. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Refund74
open Finset Sift Anchor57 Base59 Charge55 Panel74 Filter
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.R70A15.budget from R70A15
variable {N p r s : ℕ}

private theorem partner (hp : p ∈ V20.survivors N) (hs : s ∈ Base60.off N p) :
    s ∈ V04.band N shifted (0.311545 + 0.089) ∧ V04.size N s < 0.2945 := by
  obtain ⟨ho,hd⟩ := mem_filter.mp hs
  obtain ⟨he,hz⟩ := mem_sdiff.mp ho
  obtain ⟨hl,hi⟩ := mem_filter.mp he
  have hj : 1 ≤ Tables.level N s := Nat.one_le_iff_ne_zero.mpr
    (fun h ↦ hz (mem_filter.mpr ⟨hl,h⟩))
  have h1 := (V18.le_level_iff (N := N) (q := s) (j := 1) (by decide) (by decide)).mp hj
  have h3 := lt_of_not_ge (fun h ↦ hi.not_ge
    ((V18.le_level_iff (N := N) (q := s) (j := 3) (by decide) (by decide)).mpr h))
  change (((21/200:ℚ):ℝ)) ≤ V04.size N s at h1
  change V04.size N s < ((269/2000:ℚ):ℝ) at h3
  norm_num at h1 h3
  obtain ⟨hm,ha⟩ := mem_filter.mp hp
  have hpp := (mem_filter.mp (mem_filter.mp hm).1).2
  have hN : s < N := (Nat.le_of_dvd (zero_lt_one.trans ha.1) hd).trans_lt
    (Nat.sub_lt (zero_lt_one.trans (ha.1.trans_le (Nat.sub_le N p))) hpp.pos)
  refine ⟨V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hN,BD05.early_prime N s he⟩,
    (mem_filter.mp hl).2,?_,?_⟩,?_⟩
  · unfold shifted
    linarith only [h1]
  · linarith only [h3]
  · linarith only [h3]

private theorem pair (hp : p ∈ V20.survivors N) (hr : r ∈ start N p)
    (hs : s ∈ Base60.off N p) :
    (r,s) ∈ R66A12.panel N (R70A04.price N) ∧ modulus {r,s} ∣ N-p ∧
      (589/1698:ℝ) ≤ R70A04.price N (r,s) := by
  obtain ⟨hb,hu⟩ := partner hp hs
  obtain ⟨h0,hd⟩ := mem_filter.mp hr
  have hne : r ≠ s := fun h ↦ (mem_sdiff.mp (mem_filter.mp hs).1).2 (h ▸ h0)
  have hpr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h0).1).1).1
  have hps := (mem_filter.mp (V04.mem_band.mp hb).1).2
  have h := BM19.band_size h0
  unfold ordinary at h
  have hpos : 0 < 0.178 + V04.size N r := by linarith only [h.1]
  have hf : (589/1698:ℝ) ≤ R70A04.price N (r,s) := by
    unfold R70A04.price R70A04.share R66A12.high
    dsimp only
    rw [max_eq_left (sub_nonpos.mpr hu.le),le_div_iff₀ hpos]
    exact le_max_of_le_right (by linarith only [h.2])
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h0,hb⟩,hne⟩,
    lt_of_lt_of_le (by norm_num) hf⟩,?_,hf⟩
  rw [modulus,prod_pair hne]
  exact ((Nat.coprime_primes hpr hps).mpr hne).mul_dvd_of_dvd_of_dvd hd (mem_filter.mp hs).2

private theorem incidence (hp : p ∈ V20.survivors N) :
    (589/1698:ℝ) * ((start N p).card * (Base60.b N p:ℝ)) ≤
      Article169.R66A12.row N p (R70A04.price N) := by
  let t := start N p ×ˢ Base60.off N p
  have ht (x : ℕ × ℕ) (hx : x ∈ t) := pair hp (mem_product.mp hx).1 (mem_product.mp hx).2
  have hs : t ⊆ R66A12.panel N (R70A04.price N) := fun x hx ↦ (ht x hx).1
  have hc : (589/1698:ℝ) * ((start N p).card * (Base60.b N p:ℝ)) =
      ∑ _x ∈ t, (589/1698:ℝ) := by
    rw [BQ01.card hp,sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,mul_comm]
  rw [hc,Article169.R66A12.row]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ hx _ ↦ ite_nonneg (mem_filter.mp hx).2.le le_rfl))
  refine sum_le_sum fun x hx ↦ ?_
  rw [ite_eq_left (ht x hx).2.1]
  exact (ht x hx).2.2

private theorem per_prime (hp : p ∈ V20.survivors N) :
    (589/7641:ℝ) * (((start N p).card.choose 2 : ℝ) * Base60.b N p) ≤
      if p ∈ R66A13.both N then 0 else Article169.R66A12.row N p (R70A04.price N) := by
  split
  next hb =>
    have hs : p ∈ Base59.single N := (mem_filter.mp (show p ∈ BQ19.positive N from
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive)).1
    rw [(mem_filter.mp hs).2]
    norm_num [Nat.choose]
  next =>
    have lemma0 (k b : ℕ) (hb : 100*k + 120*b ≤ 1148) :
        2 * (k.choose 2 * b) ≤ 9 * (k*b) := by
      have hu : k ≤ 11 := by omega
      interval_cases k <;> norm_num [Nat.choose] <;> omega
    have hk : (2:ℝ) * (((start N p).card.choose 2:ℝ) * (Base60.b N p:ℝ)) ≤
        9 * ((start N p).card * (Base60.b N p:ℝ)) := by
      exact_mod_cast lemma0 _ _ (Article169.R70A15.budget hp)
    linarith only [hk,incidence hp]

theorem saved (N : ℕ) : (589/7641:ℝ) * Base60.missed N ≤ unused N := by
  have h := sum_le_sum (s := V20.survivors N) (fun _ hp ↦ per_prime hp)
  rw [← mul_sum] at h
  have ht : V20.survivors N \ R66A13.both N =
      (V20.survivors N).filter (fun p ↦ p ∉ R66A13.both N) := by ext; simp
  rw [unused,ht,sum_filter]
  simp only [ite_not,Base60.missed,Base60.a]
  exact h

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    0.000946797650831 * H N - (589/2547) * totalErr N ≤ unused N := by
  linarith only [saved N,R71A12.mixed_lower hn he,P13.hpos (above hn)]

end Article169.Refund74
