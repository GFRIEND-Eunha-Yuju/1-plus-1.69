import Article169.I01
import Article169.I02
import Article169.I03
import Article169.I04
import Article169.I05
import Article169.I06
import Article169.I07
import Article169.I08
import Article169.I09
import Article169.I18

/-! A single signed distribution error suffices for both sieve levels. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
open scoped Classical
namespace Article169.Diagonal51
open Finset Real Separated Weighted F20
variable {N : ℕ}

def w (N : ℕ) := G19.weights N (radius N)
def v (N q : ℕ) := G19.weights N (adaptive N q)
def actual (N : ℕ) := score N (radius N) (w N) (adaptive N) (v N)
def c (N q : ℕ) := earlyC N (radius N) (w N) q - lateC N (adaptive N) (v N) q
def mods (N : ℕ) := (Icc 1 (limit N)).filter fun q => q.Coprime N
def mainTerm (N : ℕ) :=
  18 * x N / Z13.G (G19.support N (radius N)) * (1 - deficit N (radius N)) -
    ∑ q ∈ G19.late N, Band.tariff N q * Z13.a q * x N / Z13.G (G19.support N (adaptive N q))
def error (N : ℕ) :=
  ∑ q ∈ mods N, c N q * (psiAP (x N) q N - x N / q.totient)
def rebate (N : ℕ) := (∑ p ∈ Sift.pool N, log p * G09.gap N p) -
    18 * ∑ p ∈ Cut.dead N, log p

theorem coeff_bound (he : Even N) :
    ∀ q ∈ Icc 1 (limit N), |c N q| ≤ 54 * tau q ^ 3 := by
  intro q h
  have hq : 0 < q := (mem_Icc.mp h).1
  unfold c
  refine (abs_sub _ _).trans ?_
  have hu := I03.earlyC_le (N:=N) (D:=radius N) (w:=w N) hq
    (fun _ _ => G19.weights_le he _ _)
  have hl := I04.lateC_le (N:=N) (d:=adaptive N) (v:=v N) hq
    (fun _ _ _ _ => G19.weights_le he _ _)
  linarith only [hu,hl]

theorem evaluate (hn : threshold ≤ N) (f : ℕ → ℝ)
    (hf : ∀ q, ¬ q.Coprime N → f q = 0) :
    earlyForm N (radius N) (w N) f - lateForm N (adaptive N) (v N) f =
      ∑ q ∈ mods N, c N q * f q := by
  rw [I06.earlyForm_eq (I05.radius_level hn),
    I07.lateForm_eq (fun q _ => I05.adaptive_level N q), ← sum_sub_distrib]
  simp only [c, sub_mul]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro q hq h
  rw [hf q (fun hu => h (mem_filter.mpr ⟨hq,hu⟩)),mul_zero,mul_zero,sub_zero]

theorem exact_main (hn : threshold ≤ N) (he : Even N) :
    mainTerm N = ∑ q ∈ mods N, c N q * (x N / q.totient) := by
  have h := evaluate hn (density N) (fun q hq => ite_eq_right hq)
  unfold w v at h
  rw [I08.earlyForm_eq he (I05.radius_pos hn),
    I09.lateForm_eq he (fun _ hq => I05.adaptive_pos hn hq)] at h
  refine h.trans (sum_congr rfl fun q hq => ?_)
  rw [density,ite_eq_left (mem_filter.mp hq).2]

theorem approximation (hn : threshold ≤ N) (he : Even N) :
    |mainTerm N + error N - actual N| ≤ H N / 10^140 := by
  rw [actual, I02.score_eq, evaluate hn _ (fun _ hq => H02.logAP_eq_zero hq),
    exact_main hn he,error,← sum_add_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (I18.weighted_error hn (coeff_bound he)))
  refine sum_le_sum fun q _ => le_of_eq ?_
  rw [← abs_mul]
  congr 1
  ring

theorem bound (hn : threshold ≤ N) (he : Even N) :
    actual N + rebate N ≤ log N * Band.raw N := by
  have h := I01.score_gap_dead (w:=w N) (d:=adaptive N) (v:=v N)
    hn (I05.radius_pos hn) (G19.weights_empty he (I05.radius_pos hn))
      (fun _ hq => I05.adaptive_pos hn hq)
      (fun _ hq => G19.weights_empty he (I05.adaptive_pos hn hq))
  unfold actual rebate
  linarith only [h]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + error N + rebate N - H N/10^140 -
      log N * (Thin.cost N + 36 * H N/10^150) ≤ log N * (Thin.main N - Thin.cost N) := by
  have hl : 0 ≤ log N := by linarith only [K15.huge hn]
  linarith only [(abs_le.mp (approximation hn he)).2,bound hn he,
    mul_le_mul_of_nonneg_left (Model.precision hn).2 hl]

end Article169.Diagonal51
