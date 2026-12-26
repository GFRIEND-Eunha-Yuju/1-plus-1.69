import Route58.Base58
import Route57.G06
import Route56.E13

/-! Switching with a variable cutoff for the larger prime. The quadratic
majorant uses the first three moments of the smaller prime on the strip. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.BN06
open Finset Real Filter Sift U15 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open private Article169.BG06.large Article169.BG06.upper Article169.BG06.scale
  Article169.BG06.discrepancy from Route57.G06
open private Article169.BE13.x Article169.BE13.w Article169.BE13.strip
  Article169.BE13.cut_mem Article169.BE13.strip_mem Article169.BE13.moment
  Article169.BE13.moment_error Article169.BE13.logs from Route56.E13
variable {N r : ℕ}

private theorem in_strip : rows N ⊆ Article169.BE13.strip N := by
  intro r hr
  have hp := row_prime hr
  exact mem_sdiff.mpr ⟨(Article169.BE13.cut_mem hp).mpr (by linarith only [(Article169.BE13.logs hr).2]),
    fun h => (Article169.BE13.logs hr).1.not_ge ((Article169.BE13.cut_mem hp).mp h)⟩

private def poly (x : ℝ) := 4.000331 + 16.52 * (0.08825 - x)^2

private theorem majorant {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 0.08825) :
    1 ≤ (x + 0.41175) * (0.99996 - (x + 0.41175)) * poly x := by
  have hd : 4 ≤ 16.52 * ((x + 0.41175) * (0.99996 - (x + 0.41175))) := by
    linarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2), hx.1, hx.2]
  have hh : 4 + 16.52 * ((0.08825-x)^2 + 0.00002) ≤ poly x := by
    unfold poly
    linarith
  have hp : 0 ≤ (x + 0.41175) * (0.99996 - (x + 0.41175)) := by linarith only [hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hp)
  linarith only [mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (0.08825-x)^2 + 0.00002 by positivity), hx.2]

private theorem integral (hn : threshold ≤ N) :
    16.021 * (∑ r ∈ rows N, Article169.BE13.w N r * poly (Article169.BE13.x N r)) ≤ 5.716516 := by
  have he : (∑ r ∈ Article169.BE13.strip N, Article169.BE13.w N r * poly (Article169.BE13.x N r)) =
      4.000331 * Article169.BE13.moment N 0 + 16.52 * (0.08825^2 * Article169.BE13.moment N 0 -
        2 * 0.08825 * Article169.BE13.moment N 1 + Article169.BE13.moment N 2) := by
    simp only [Article169.BE13.moment, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun r _ => by unfold poly; ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg in_strip ?_) (by norm_num)) ?_
  · intro p _ _
    exact mul_nonneg (div_nonneg (div_nonneg (log_natCast_nonneg p)
      (Nat.cast_nonneg _)) (log_natCast_nonneg N)) (by unfold poly; positivity)
  · have h0 := (abs_le.mp (Article169.BE13.moment_error hn 0)).2
    have h1 := (abs_le.mp (Article169.BE13.moment_error hn 1)).1
    have h2 := (abs_le.mp (Article169.BE13.moment_error hn 2)).2
    norm_num at h0 h1 h2
    rw [he]
    linarith only [h0,h1,h2]

private def y (N r : ℕ) := (N:ℝ) ^ (0.99996:ℝ) / r

private theorem log_y (hn : threshold ≤ N) (hr : r ∈ rows N) :
    log (y N r) = (0.99996 - (Article169.BE13.x N r + 0.41175)) * log N := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  rw [y, log_div (by positivity) hpr.ne', log_rpow hp, Article169.BE13.x, sub_add_cancel,
    sub_mul, div_mul_cancel₀ _ (log_pos (Article169.BG06.large hn)).ne']

private theorem cutoff (hn : threshold ≤ N) (hr : r ∈ rows N) :
    (N:ℝ) ^ (0.1249:ℝ) < y N r := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hpr : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  rw [y, ← log_lt_log_iff (by positivity) (by positivity), log_div (by positivity) hpr.ne',
    log_rpow hp, log_rpow hp]
  linarith only [(Article169.BE13.logs hr).2, log_pos (Article169.BG06.large hn)]

private theorem short {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ a ∈ s, 0 < f a)
    (hi : Set.InjOn f ↑s) {z : ℝ} (hz : 0 ≤ z) :
    (∑ a ∈ s, if (f a : ℝ) ≤ z then (1:ℝ) else 0) ≤ z := by
  rw [sum_boole]
  have hs : (s.filter fun a => (f a:ℝ) ≤ z).card ≤ (Icc 1 ⌊z⌋₊).card :=
    card_le_card_of_injOn f (fun a ha =>
      mem_Icc.mpr ⟨hf a (mem_filter.mp ha).1, Nat.le_floor (mem_filter.mp ha).2⟩)
      (hi.mono (filter_subset _ _))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hs
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hz)

private theorem log_pos_y (hn : threshold ≤ N) (hr : r ∈ rows N) :
    0 < log (y N r) :=
  log_pos ((one_lt_rpow (Article169.BG06.large hn) (by norm_num : (0:ℝ) < 0.1249)).trans (cutoff hn hr))

/-- Outside two short intervals the von Mangoldt weight pays at least log y. -/
private theorem row_compare (hn : threshold ≤ N) (hr : r ∈ rows N) :
    ((Q16.Q N r).card:ℝ) ≤ BG06.switched N r / log (y N r) + 2 * y N r := by
  have hl := log_pos_y hn hr
  have hy := (rpow_pos_of_pos (zero_lt_one.trans (Article169.BG06.large hn)) _).trans (cutoff hn hr)
  let W (q : ℕ) : ℝ := vonMangoldt q * wSum (BG06.sieving N) (BG06.lam N) (N-r*q)
  have hnn (q : ℕ) : 0 ≤ W q :=
    mul_nonneg vonMangoldt_nonneg
      (le_trans (by unfold siftInd; split <;> norm_num) (Article169.BG06.upper hn _))
  have hpoint (q : ℕ) (hq : q ∈ Q16.Q N r) :
      (1:ℝ) ≤ W q / log (y N r) + (if (q:ℝ) ≤ y N r then 1 else 0) +
        (if (↑(N-r*q : ℕ) : ℝ) ≤ y N r then 1 else 0) := by
    have hnq := div_nonneg (hnn q) hl.le
    split_ifs <;> try linarith only [hnq]
    rename_i h1 h2
    obtain ⟨hpr,_,_,hprime,_⟩ := mem_filter.mp hq
    have hs : siftInd (BG06.sieving N) (N-r*q) = 1 := by
      apply ite_eq_left
      intro p h hdiv
      have hlt : (p:ℝ) < y N r := (S10.small_lt_z hn h).trans (cutoff hn hr)
      exact (hlt.trans (lt_of_not_ge h2)).ne (congrArg Nat.cast
        ((Nat.prime_dvd_prime_iff_eq (is_prime N _ p h) hprime).mp hdiv))
    rw [add_zero, add_zero, one_le_div hl]
    unfold W
    rw [vonMangoldt_apply_prime (mem_filter.mp hpr).2]
    exact (log_lt_log hy (lt_of_not_ge h1)).le.trans
      (le_mul_of_one_le_right (log_natCast_nonneg q) (hs ▸ Article169.BG06.upper hn _))
  have hq := short (s := Q16.Q N r) (f := fun q => q)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.pos) (fun _ _ _ _ h => h) hy.le
  have hp := short (s := Q16.Q N r) (f := fun q => N-r*q)
    (fun _ h => (mem_filter.mp h).2.2.2.1.pos) (by
      intro a ha b hb heq
      have ha' := (mem_filter.mp (show a ∈ Q16.Q N r from ha)).2.2.1
      have hb' := (mem_filter.mp (show b ∈ Q16.Q N r from hb)).2.2.1
      exact Nat.eq_of_mul_eq_mul_left (row_prime hr).pos (by dsimp at heq; omega)) hy.le
  have hsub : Q16.Q N r ⊆ Icc 1 (N/r) := by
    intro q h
    obtain ⟨hpr,_,hlt,_⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(mem_filter.mp hpr).2.pos,
      (Nat.le_div_iff_mul_le (row_prime hr).pos).mpr ((Nat.mul_comm q r).le.trans hlt.le)⟩
  have hs : ∑ q ∈ Q16.Q N r, W q ≤ BG06.switched N r :=
    sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hnn q
  have hh := sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib, ← sum_div] at hh
  linarith only [hh, div_le_div_of_nonneg_right hs hl.le, hq, hp]

private theorem row_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hb : BG06.Uniform (N/r+1)) :
    ((Q16.Q N r).card:ℝ) ≤ 16.021 * H N * (Article169.BE13.w N r * poly (Article169.BE13.x N r)) +
      2 * y N r := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht := (sub_le_iff_le_add.mp
    (BG06.switched_error hn hr (Article169.BG06.scale hr) (Nat.le_succ _) hb)).trans
      (add_le_add (Article169.BG06.discrepancy hn hr)
        (mul_le_mul_of_nonneg_left (BG06.density hn he) (Nat.cast_nonneg _)))
  have hu := mul_le_mul_of_nonneg_right
    (show (↑(N/r : ℕ) : ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le)
    (by positivity : 0 ≤ 16.02 * CN N / log N)
  refine (row_compare hn hr).trans (add_le_add ?_ le_rfl)
  rw [div_le_iff₀ (log_pos_y hn hr), log_y hn hr]
  refine ht.trans ((add_le_add le_rfl hu).trans ?_)
  have hw : Article169.BE13.w N r = (Article169.BE13.x N r + 0.41175) / r := by
    rw [Article169.BE13.w, Article169.BE13.x, sub_add_cancel]
    ring
  let A := 16.021 * ((N:ℝ)/r) * (CN N / log N)
  calc
    _ = A := by unfold A; ring
    _ ≤ A * ((Article169.BE13.x N r + 0.41175) * (0.99996 - (Article169.BE13.x N r + 0.41175)) *
        poly (Article169.BE13.x N r)) :=
      le_mul_of_one_le_right (by unfold A; positivity)
        (majorant (Article169.BE13.strip_mem hn (in_strip hr)))
    _ = _ := by
      rw [hw]
      have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
      unfold A H
      field_simp

private theorem endpoints (hn : threshold ≤ N) :
    ∑ r ∈ rows N, 2 * y N r ≤ H N / 10^150 := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have ht : (N:ℝ) ^ (0.99996:ℝ) ≤ H N / 10^150 := by
    refine le_trans ?_ (Sector.tiny_bound hn)
    rw [Sector.tiny, le_div_iff₀ (by positivity), ← log_le_log_iff (by positivity) hp,
      log_mul (by positivity) (by positivity), log_rpow hp, log_pow, Nat.cast_ofNat]
    linarith only [Sector.log_cut (Sector.at_tower hn), hl]
  calc
    _ = 2 * (N:ℝ) ^ (0.99996:ℝ) * (∑ r ∈ rows N, 1 / (r:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by unfold y; ring
    _ ≤ 2 * (N:ℝ) ^ (0.99996:ℝ) * 0.1942 :=
      mul_le_mul_of_nonneg_left (BG06.reciprocal hn) (by positivity)
    _ ≤ _ := by linarith only [ht, P13.hpos (above hn)]

/-- The variable cutoff retains the dependence on the smaller prime. -/
theorem count (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ rows N, BG06.Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) ≤ 5.71652 * H N := by
  rw [count_eq, Nat.cast_sum]
  refine (sum_le_sum fun r hr => row_bound hn he hr (hb r hr)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have hp := P13.hpos (above hn)
  linarith only [mul_le_mul_of_nonneg_right (integral hn) hp.le, endpoints hn, hp]

/-- Include the diagonal contribution to the high sector. -/
theorem highB_upper (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ rows N, BG06.Uniform (N/r+1)) :
    (Sector.highB N : ℝ) ≤ 5.71653 * H N := by
  have h : (Sector.highB N:ℝ) ≤ (OffDiagonal.count N:ℝ) + (Q06.diagonal N).card := by
    exact_mod_cast OffDiagonal.bound N
  linarith only [h, count hn he hb, Q06.bound hn, P13.hpos (above hn)]

/-- Uniformity holds on every row for all sufficiently large even integers. -/
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) ≤ 5.71652 * H N ∧ (Sector.highB N : ℝ) ≤ 5.71653 * H N := by
  filter_upwards [eventually_ge_atTop threshold, BG06.rows_eventual] with N hn hb he
  exact ⟨count hn he hb, highB_upper hn he hb⟩

end Article169.BN06
