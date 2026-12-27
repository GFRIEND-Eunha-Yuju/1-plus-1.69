import Pooled82

/-! A uniform bound for the discrepancy at each positive quadratic
node after removing the uniquely determined secondary term. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2300000
open scoped Classical
namespace Article169.Weight82
open Finset Real Choice81 Wider51 Modal79
open A78N12 (node)
open private Article169.A81N12.sample from A81N12
variable {N k : ℕ} {M : Model}

theorem ap (hn : threshold ≤ N) (he : Even N) (hv : Valid N M) (hk : k ≠ 0)
    {q : ℕ} (hq : q ∈ slice N) (hb : (q:ℝ) ≤ 10^30 * log N^7) :
    Correct80.dist N M.b M.f (node N k) q ≤
      (node N k:ℝ)/log (node N k)^14 + (node N k:ℝ)/log (node N k)^14 :=
  B81N12.ap hn he hv hk hq hb fun _ hp => Prime82.project hn he hv hk hp

theorem balanced (hn : threshold ≤ N) (he : Even N) (hv : Valid N M) (hk : k ≠ 0) :
    let m := node N k
    A81N12.Balanced N M.b M.f m (10^12 * log m ^ 6) (m / log m ^ 10) := by
  intro m
  have ht : 10^38 ≤ log m := (Small80.at_node hn hk).2.1
  have hs : 1 ≤ log m := by linarith
  have hp : 0 < log m := by linarith
  have hm : m ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  have hl : log m ≤ log N := log_le_log
    (by exact_mod_cast (lt_of_lt_of_le (by decide) (Power79.node_large hn hk) : 0 < m))
    (by exact_mod_cast hm)
  refine A81N12.of_pointwise (by positivity) (by positivity) fun q hq => ?_
  have hh : (q:ℝ) ≤ 10^30 * log N^7 := by
    refine (mem_filter.mp hq).2.trans ?_
    exact mul_le_mul (by norm_num)
      ((pow_le_pow_right₀ hs (show 6 ≤ 7 by decide)).trans (pow_le_pow_left₀ hp.le hl 7))
      (by positivity) (by positivity)
  refine (ap hn he hv hk (mem_filter.mp hq).1 hh).trans ?_
  change (m:ℝ)/log m^14 + (m:ℝ)/log m^14 ≤ _
  field_simp
  have h4 := le_self_pow₀ hs (show 4 ≠ 0 by decide)
  nlinarith only [mul_le_mul_of_nonneg_left (show 2 ≤ log m ^ 4 by linarith) (Nat.cast_nonneg (α:=ℝ) m)]

lemma scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 10^38 ≤ y) :
    4*(10^12*y^6)*(x/y^10 + x/y^10) + 25000*y^4*(x/(10^12*y^6)) ≤
      0.000001 * x / y^2 := by
  have hp : 0 < y := by linarith
  field_simp
  nlinarith only [hx,mul_le_mul_of_nonneg_left (show 10^76 ≤ y^2 by
    have t := pow_le_pow_left₀ (show (0:ℝ) ≤ 10^38 by norm_num) hy 2
    rwa [← pow_mul] at t) hx]

theorem nodal (hn : threshold ≤ N) (he : Even N) (hv : Valid N M) (hk : k ≠ 0)
    (hd : Squarefree M.b) (ha : |M.f (node N k)| ≤ 2*N) :
    discrepancy N M.b M.f (node N k) ≤ 0.000003 * N / log N := by
  let m := node N k
  have ht : 10^38 ≤ log m := (Small80.at_node hn hk).2.1
  have hs : 1 ≤ log m := by linarith
  have hp : 0 < log m := by linarith
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hm : (m:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  have hB : log m ^ 5 ≤ 10^12 * log m ^ 6 :=
    (pow_le_pow_right₀ hs (by decide : 5 ≤ 6)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hc : 1000 * (10^12 * log m ^ 6) ≤ 10^30 * log m ^ 7 := by
    rw [← mul_assoc]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hs (by decide)) (by positivity) (by positivity)
  refine (Article169.A81N12.sample hn he hk hd (B81N12.conductor_mem hn hv)
    ha hB hc (balanced hn he hv hk)).trans ?_
  have hnode : 0.99999 * log N ≤ log m := A80N05.node_log hn hk
  have hc' := (scalar (Nat.cast_nonneg (α:=ℝ) m) ht).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hnode 2)))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 0.324021 * log N))).trans ?_
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

