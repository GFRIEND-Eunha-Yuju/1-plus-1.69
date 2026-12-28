import Score97

/-! Exact support obstruction for enlarging the first row of the pair grid.
It concerns the wide lower sieve, not positivity of actual counts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Article169.A98N16
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open A92N11 (rad)
open V04 (size)
open private Article169.R66A14.edge Article169.R66A14.ps from R66A14
open private Article169.BQ16.apart from Route60.Q16
local notation "ed" => Article169.R66A14.edge
variable {N p q j : ℕ}

theorem support_iff (hn : threshold ≤ N) {t : Finset ℕ} {v : ℝ}
    (hm : (N:ℝ)^v = modulus t) :
    2 < log (Kernel53.level N ordinary (rad N t)) / log (Core53.z N ordinary) ↔
      v < 0.499899999999 - 200/1149 := by
  have hn' : (1:ℝ) < N := by exact_mod_cast above hn
  have hn0 := zero_lt_one.trans hn'
  have hl := log_pos hn'
  rw [Kernel53.level,rad,R70A12.wide,← hm,← rpow_sub hn0,Core53.z]
  by_cases h : ordinary ≤ 0.499899999999 - v
  · rw [max_eq_right (rpow_le_rpow_of_exponent_le hn'.le h),log_rpow hn0,log_rpow hn0,
      lt_div_iff₀ (mul_pos (by norm_num [ordinary]) hl),← mul_assoc,mul_lt_mul_iff_left₀ hl]
    unfold ordinary
    constructor <;> intro h' <;> linarith only [h']
  · rw [max_eq_left (rpow_le_rpow_of_exponent_le hn'.le (le_of_not_ge h)),
      log_rpow hn0,div_self (mul_pos (by norm_num [ordinary]) hl).ne']
    unfold ordinary at h
    constructor <;> intro h' <;> linarith

theorem outside (hn : threshold ≤ N) (hj : 13 ≤ j)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N j) :
    let s := log (Kernel53.level N ordinary (rad N {p,q})) / log (Core53.z N ordinary)
    buchstabf cBuchstab s ≤ 0 := by
  have hne := Article169.BQ16.apart (by omega : 0 ≠ j) hp hq
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have hn0 := zero_lt_one.trans hN
  have hm : (N:ℝ)^(size N p + size N q) = modulus {p,q} := by
    rw [rpow_add hn0,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hne,Nat.cast_mul]
  have hq' : (ed 13:ℝ) ≤ size N q :=
    (V18.le_level_iff (by decide : 1 ≤ 13) (by decide)).mp
      (hj.trans (mem_filter.mp hq).2.ge)
  have hp' := (BM19.band_size hp).1
  norm_num [Article169.R66A14.edge,Tables.edges,List.getD,ordinary] at hp' hq'
  have hz : buchstabf cBuchstab 2 = 0 := by
    rw [buchstabf_eq_on_2_4 _ (le_refl _) (by norm_num)]
    norm_num
  dsimp only
  refine (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr ?_)
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 2)) ?_).trans_eq hz
  · have h : 1 < Core53.z N ordinary :=
      one_lt_rpow hN (by norm_num [ordinary])
    exact div_pos (log_pos (h.trans_le (le_max_left _ _))) (log_pos h)
  · exact le_of_not_gt fun h => by linarith only [(support_iff hn hm).mp h,hp',hq']

/-- Among triples with one anchor and two positive labels, the
lower-left corner clears s=2 precisely for 011 and 012. -/
theorem triple_cells : ∀ i ∈ Ico 1 16, ∀ k ∈ Ico i 16,
    (ed 0 + ed i + ed k < 0.499899999999 - 200/1149 ↔ i = 1 ∧ k ≤ 2) := by
  decide +kernel

/-- Exact positive-label geometry. Entry i is the last viable second
label, followed by the last fully supported label. -/
theorem nonanchor_cells : ∀ i ∈ Ico 1 16, ∀ k ∈ Ico i 16,
    (ed i + ed k < 0.499899999999 - 200/1149 ↔
      k ≤ ([0,11,10,7,6,6] : List ℕ).getD i 0) ∧
    (ed (i+1) + ed (k+1) ≤ 0.499899999999 - 200/1149 ↔
      k ≤ ([0,9,6,5,5] : List ℕ).getD i 0) := by
  decide +kernel

#print axioms nonanchor_cells
#print axioms support_iff
#print axioms outside
#print axioms triple_cells
end Article169.A98N16

