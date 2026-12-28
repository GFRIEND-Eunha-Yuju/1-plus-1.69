import Geometric95

/-! Quantitative estimates per number of prime factors, for the exact
set in Square94. The logarithmic loss on small m is paid only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8500000
open scoped Classical
namespace Article169.Cases95
open Real Finset
open Square94 (part)
open Switch95 (rowset)
open V04 (size)
open A95N05 (a pool)
variable {N k m : ℕ}

def width (k : ℕ) := 1-((k:ℝ)+1)*a
theorem sub (hn : threshold ≤ N) :
    rowset N k ⊆ pool N k (width k) := by
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨h,hp,hf,hk⟩ := Switch95.factor hn hx
  obtain ⟨ha,hb,hs,_,hg⟩ := Switch95.data hn (mem_sigma.mp hx).1
  have hc : 0 < Switch95.co x := Nat.pos_of_ne_zero fun he ↦ by rw [he,zero_mul] at h; omega
  have hd : Switch95.co x ∣ x.1 := h ▸ dvd_mul_right _ _
  have ht := mem_filter.mp hp
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (by omega) hd).trans_lt hb),
    hc,fun q hq ↦ hs q (dvd_trans hq hd),hk,?_,?_⟩
  · intro p hp
    exact (le_div_iff₀ hl).mpr (mem_filter.mp (hg p (mem_of_mem_erase (hf ▸ hp)))).2.2
  have hh := log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans ha))
    (Nat.cast_le (α:=ℝ) |>.mpr hb.le)
  rw [← h,Nat.cast_mul,log_mul (Nat.cast_pos.mpr hc).ne' (Nat.cast_pos.mpr ht.2.1.pos).ne'] at hh
  have hd' : a * log N ≤ log x.2 := ht.2.2
  rw [width,size,div_le_iff₀ hl]
  linarith only [hh,hd']

theorem small (hn : threshold ≤ N) (k : ℕ) :
    (((part N (k+1)).filter fun m : ℕ ↦ (m:ℝ) ≤ Sector.tiny N).card:ℝ) ≤ H N / 10^150 := by
  have h : ((part N (k+1)).filter fun m : ℕ ↦ (m:ℝ) ≤ Sector.tiny N) ⊆
      Icc 1 ⌊Sector.tiny N⌋₊ := by
    intro m hm
    obtain ⟨hm,h⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨(Switch95.data hn hm).1.le,Nat.le_floor h⟩
  have hc := card_le_card h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  refine (Nat.cast_le.mpr hc).trans ((Nat.floor_le ?_).trans (Sector.tiny_bound hn))
  unfold Sector.tiny
  have := log_natCast_nonneg N
  positivity

theorem total (hn : threshold ≤ N) (k : ℕ) :
    (1-1/10^236) * ((part N (k+1)).card:ℝ) ≤
      (∑ m ∈ part N (k+1), log m / log N) + H N / 10^150 := by
  refine le_trans ?_ (add_le_add le_rfl (small hn k))
  rw [← sum_boole,← sum_add_distrib,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun m _ ↦ ?_
  split
  · linarith only [div_nonneg (log_natCast_nonneg m) (log_natCast_nonneg N)]
  rename_i h
  rw [add_zero,le_div_iff₀ (by linarith only [Grid80.tall hn] : 0 < log N)]
  refine (D89N06.tiny_log_fine hn).trans (log_le_log ?_ (le_of_not_ge h))
  unfold Sector.tiny
  have := log_natCast_nonneg N
  have : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  positivity

theorem price (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k) (hw : 0 ≤ width k) (d : ℕ) :
    (1-1/10^236) * ((part N (k+1)).card:ℝ) ≤
      8.000000000000000017 * H N * Geometric95.cap k (width k) d 0 +
        H N / 10^241 + H N / 10^150 := by
  have h : (∑ s ∈ rowset N k, 1/(s:ℝ)) ≤ Geometric95.cap k (width k) d 0 := by
    refine le_trans ?_ (Geometric95.reciprocal hn hw k d)
    simp only [one_div]
    exact sum_le_sum_of_subset_of_nonneg (sub hn) fun _ _ _ ↦ by positivity
  refine (total hn k).trans (add_le_add ((Switch95.bound hn he hk).trans
    (add_le_add (mul_le_mul_of_nonneg_left h ?_) le_rfl)) le_rfl)
  exact mul_nonneg (by norm_num) (P13.hpos (above hn)).le

theorem apply_price (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k) (hw : 0 ≤ width k)
    (d : ℕ) {c : ℝ} (h : 8.000000000000000017 * Geometric95.cap k (width k) d 0 +
        1/10^241 + 1/10^150 < (1-1/10^236)*c) :
    ((part N (k+1)).card:ℝ) < c * H N := by
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 1-1/10^236)
  linarith only [price hn he hk hw d,mul_lt_mul_of_pos_right h (P13.hpos (above hn))]

#print axioms apply_price
end Article169.Cases95
