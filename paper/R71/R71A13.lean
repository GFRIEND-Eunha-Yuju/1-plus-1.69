import R70A20

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.R71A13
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BM17.in_early from Route57.M17
variable {N p : ℕ}

/-- The exact first-band endpoints give a sharper reciprocal mass than
`Triple67.reciprocal` uses. The exponential certificate is inherited from
Route55.D11 and is independent of the later triple-price estimates. -/
private theorem mass_finer (hn : threshold ≤ N) :
    0.187682163034 ≤ Z10.mass (J12a.band N 0) := by
  rw [Z10.mass, BD11.band_eq hn (by decide : 0 < 16),
    show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine le_trans ?_ (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

/-- The sharper mass certificate propagates through the exact third-layer
identity and the existing pointwise price ledger. -/
theorem reciprocal_finer (hn : threshold ≤ N) :
    0.001101837991 ≤ Z10.layer (J12a.band N 0) 3 := by
  have pr (p : ℕ) (hp : p ∈ J12a.band N 0) :=
    BD05.early_prime N p (Article169.BM17.in_early hp)
  have h₀ (p : ℕ) (hp : p ∈ J12a.band N 0) : 0 ≤ Z13.a p :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (pr p hp).one_le))
  have h₁ (p : ℕ) (hp : p ∈ J12a.band N 0) : Z13.a p ≤ 1/10^9 := by
    have hL := K15.huge hn
    have hb := (I17.late_range hn
      (mem_filter.mp (mem_filter.mp (Article169.BM17.in_early hp)).1).1).1
    unfold V04.size ordinary at hb
    rw [le_div_iff₀ (by linarith only [hL] : 0 < log N)] at hb
    have hlog := log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (pr p hp).pos)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hlog,hb,hL])
  have hu : Z10.mass (J12a.band N 0) ≤ 0.187682164 := by
    refine le_trans (BL09.band_numeric hn (by decide : 0 < 16)) ?_
    norm_num [BL09.width,List.getD]
  have hl : 0.187682163034 ≤ Z10.mass (J12a.band N 0) := mass_finer hn
  have hsq : (∑ p ∈ J12a.band N 0, (Z13.a p)^2) ≤
      1/10^9 * 0.187682164 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1/10^9))
    rw [Z10.mass,mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h₁ p hp) (h₀ p hp)
  have hcube : 0 ≤ ∑ p ∈ J12a.band N 0, (Z13.a p)^3 :=
    sum_nonneg fun p hp ↦ pow_nonneg (h₀ p hp) _
  have h := mul_le_mul hu hsq (sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  linarith only [BM17.reciprocal_exact _ pr,h,hcube,pow_le_pow_left₀ (by norm_num) hl 3]

/-- The improved reciprocal layer is combined with the already certified
ordered price ledger, without changing its radius, error, or support terms. -/
theorem normalized_finer (hn : threshold ≤ N) (he : Even N) :
    0.00058127888944 * (T09.X N * Q11.density (small N ordinary)) ≤
      ∑ t ∈ Triple67.window N, Dual69.lowerPrice N t := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_left (reciprocal_finer hn) hx
  have hp := Article169.R70A20.prices hn he
  unfold Triple67.window at hp ⊢
  linarith only [h,hp,R66A10.main000 hn he,hx]

/-- The sharper mass certificate improves the main coefficient while retaining
R66A01's positive logarithmic correction. -/
theorem main_with_log_finer (hn : threshold ≤ N) (he : Even N) :
    0.00749985724539 * (H N + 0.99999999999 * (H N / log N)) ≤
      ∑ t ∈ Triple67.window N, Dual69.lowerPrice N t := by
  have hp := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [normalized_finer hn he,R66A01.base_lower hn he,hp,div_pos hp hl]

open private Article169.Dual69.early from Dual69
open private Article169.BG17.fits from Route57.G17

/-- The same single-radius discrepancy charge now sits below the improved
price sum. -/
theorem triples_with_log_finer (hn : threshold ≤ N) (he : Even N) :
    0.00749985724539 * (H N + 0.99999999999 * (H N / log N)) - 3 * totalErr N ≤
      Base58.triples N := by
  have herr : (∑ t ∈ Triple67.window N, BG08.loss N (BE07.radius N) t) ≤
      3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_
      (fun _ ht ↦ BG17.support hn (Article169.Dual69.early ht))
      false (by norm_num) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    intro t ht
    obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (Article169.Dual69.early ht)
    exact ⟨l,hl⟩
  rw [Base58.triples,BM17.anchor_eq]
  refine le_trans (sub_le_sub (main_with_log_finer hn he) herr) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

/-- Pointwise improved lower bound for the Goldbach triple ledger. -/
theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.00749985724539 * H N - 3 * totalErr N ≤ Base58.triples N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [triples_with_log_finer hn he,
    div_pos (P13.hpos (above hn)) hl]

end Article169.R71A13
