import Route54.T04
import Route54.T11
import Route54.T13
import Route54.U01
import Route54.U02

/-! Move numerical values of the lower linear sieve function directly to the two
root counts, with the error allowance for the actual prime pool. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Root54
open Finset Real Kernel53 Scheme53 Sift Book52 Filter
variable {N : ℕ} {c d f : ℝ}
def scale (N : ℕ) := (N:ℝ)^(0.49:ℝ)

theorem price_lower (hn : threshold ≤ N)
    (hd : d * CN N / log N ≤ Q11.density (small N c))
    (hf : f ≤ Kernel53.factor false N c (scale N)) (hd0 : 0 ≤ d) (hf0 : 0 ≤ f) :
    (d*f) * H N ≤ Ideal53.price false N 1 c (scale N) (T04.mass N) := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hCN : 0 < CN N := by linarith only [Sector.cn N]
  rw [Ideal53.price,Nat.totient_one,Nat.cast_one,div_one]
  have h1 := mul_le_mul hd hf hf0 ((by positivity : 0 ≤ d * CN N / log N).trans hd)
  refine le_trans ?_ (mul_le_mul (Ux01.mass hn) h1 (by positivity)
    ((by positivity : 0 ≤ (N:ℝ) / log N).trans (Ux01.mass hn)))
  unfold H
  exact le_of_eq (by ring)

def target (N : ℕ) (c : ℝ) := Ideal53.price false N 1 c (scale N) (T04.mass N)

theorem both : ∀ᶠ N : ℕ in atTop, Even N → ∀ c : ℝ, (c = ordinary ∨ c = shifted) →
    target N c - (1+|T04.beta false N c (scale N)|) * (H N /10^99) ≤ sift N c := by
  filter_upwards [T04.root_estimate,eventually_ge_atTop threshold] with N h hn he c hc
  have hp : 0 < c := by rcases hc with rfl|rfl <;> norm_num [ordinary,shifted]
  refine le_trans ?_ (Test53.root hn he hp (scale N))
  have ht := (abs_le.mp (h he false c (scale N) hc le_rfl)).1
  unfold target
  linarith only [ht]

theorem ordinary_shifted :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ c : ℝ, (c = ordinary ∨ c = shifted) →
    ∀ d f : ℝ, 0 ≤ d → 0 ≤ f → d * CN N / log N ≤ Q11.density (small N c) →
    f ≤ Kernel53.factor false N c (scale N) → |T04.beta false N c (scale N)| ≤ 2 →
    (d*f - 3/10^99) * H N ≤ sift N c := by
  filter_upwards [both,eventually_ge_atTop threshold] with N h hn he c hc d f hd0 hf0 hd hf hb
  have hr := h he c hc
  unfold target at hr
  linarith only [hr,price_lower hn hd hf hd0 hf0,
    mul_le_mul_of_nonneg_right hb (P13.hpos (above hn)).le]

theorem retained (hn : threshold ≤ N) (he : Even N) :
    6.3396227 * sift N ordinary + 11.6603773 * sift N shifted - 59.48229133 * H N +
      Book52.total (obs N) T13.other / 10^7 <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [T13.ledger_eq]
  linarith only [T13.block_lower hn he]

theorem first_block : ∀ᶠ N : ℕ in atTop, Even N →
    5.780003611745 * H N + 6.3396226 * sift N shifted < T13.block N := by
  filter_upwards [T11.rough_eventually,eventually_ge_atTop threshold] with N h hn he
  have hr : 10.29435 * H N < sift N ordinary := h he
  linarith only [hr,T13.block_lower hn he]

end Article169.Root54
