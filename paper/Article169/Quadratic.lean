import Article169.U13
import Article169.U14
import Article169.U15
import Article169.U16

/-! A quadratic upper sieve on the strict sector. All endpoint errors are
charged together. The finite quadratic form is kept with its signs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open scoped Classical
namespace Article169.Quadratic
open Finset OffDiagonal U13 U15

def hit (N r q : ℕ) (t : Finset ℕ) : Prop :=
  ∀ ℓ ∈ t, ℓ ∣ q ∨ r*q ≡ N [MOD ℓ]

def overlap (N r : ℕ) (t : Finset ℕ) :=
  ((Ioc r (N/r)).filter fun q => hit N r q t).card

def test (N r q : ℕ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) :=
  ∑ t ∈ T, if hit N r q t then f t else 0

def form (N r : ℕ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) :=
  ∑ s ∈ T, ∑ t ∈ T, f s * f t * overlap N r (s ∪ t)

theorem local_size {N r ℓ : ℕ} (hp : ℓ.Prime) (hn : ¬ ℓ ∣ N*r) :
    ((range ℓ).filter fun q => hit N r q {ℓ}).card = 2 := by
  simpa [hit] using U14.card_local_residues hp hn

theorem gram (N r : ℕ) (T : Finset (Finset ℕ)) (f : Finset ℕ → ℝ) :
    form N r T f = ∑ q ∈ Ioc r (N/r), (test N r q T f)^2 := by
  have h (s t : Finset ℕ) : f s * f t * (overlap N r (s ∪ t) : ℝ) =
      ∑ q ∈ Ioc r (N/r), (if hit N r q s then f s else 0) *
        (if hit N r q t then f t else 0) := by
    rw [overlap,← sum_boole,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    have e : hit N r q (s ∪ t) ↔ hit N r q s ∧ hit N r q t := by
      simp only [hit,mem_union]
      grind
    by_cases hs : hit N r q s <;> by_cases ht : hit N r q t <;> simp [e,hs,ht]
  unfold form
  simp_rw [h]
  rw [show (∑ s ∈ T, ∑ t ∈ T, ∑ q ∈ Ioc r (N/r),
      (if hit N r q s then f s else 0) * (if hit N r q t then f t else 0)) =
    ∑ s ∈ T, ∑ q ∈ Ioc r (N/r), ∑ t ∈ T,
      (if hit N r q s then f s else 0) * (if hit N r q t then f t else 0) from
        sum_congr rfl fun _ _ => sum_comm, sum_comm]
  simp only [test,sq,sum_mul_sum]

structure Plan (r : ℕ) where
  family : Finset (Finset ℕ)
  weight : Finset ℕ → ℝ
  empty : ∅ ∈ family
  unit : weight ∅ = 1
  allowed : ∀ t ∈ family, t ⊆ primes r

theorem majorize (N r : ℕ) (v : Plan r) :
    ((sifted N r (primes r)).card : ℝ) ≤ form N r v.family v.weight := by
  rw [gram,sifted,← sum_boole]
  apply sum_le_sum
  intro q _
  split
  · rename_i h
    have e : test N r q v.family v.weight = 1 := by
      unfold test
      rw [sum_eq_single_of_mem ∅ v.empty]
      · simp [hit,v.unit]
      intro t ht hne
      obtain ⟨ℓ,hℓ⟩ := nonempty_iff_ne_empty.mpr hne
      have hx := h ℓ (v.allowed t ht hℓ)
      exact ite_eq_right (fun he => (he ℓ hℓ).elim
        (fun hd => hx.1 (Nat.modEq_zero_iff_dvd.mpr hd)) hx.2)
    rw [e,one_pow]
  · exact sq_nonneg _

theorem row_bound {N r : ℕ} (hr : r ∈ outer N) (v : Plan r) :
    ((Q16.Q N r).card:ℝ) ≤ form N r v.family v.weight + 1 := by
  have h : (Q16.Q N r).card ≤ (sifted N r (primes r)).card + 1 :=
    (card_Q_le hr (Subset.refl _)).trans (by split <;> omega)
  exact (show ((Q16.Q N r).card:ℝ) ≤ ((sifted N r (primes r)).card:ℝ) + 1 by
      exact_mod_cast h).trans (add_le_add_left (majorize N r v) 1)

theorem rows_card {N : ℕ} (hn : threshold ≤ N) : ((rows N).card:ℝ) ≤ H N / 10^100 := by
  have sub : rows N ⊆ Ioc 0 (Nat.sqrt N) := by
    intro r hr
    have e := (mem_filter.mp hr).2
    exact mem_Ioc.mpr ⟨(row_prime hr).pos,Nat.le_sqrt.mpr (by simpa [sq] using e.le)⟩
  have hcount : (rows N).card ≤ Nat.sqrt N := by
    simpa using card_le_card sub
  have hl := Sector.at_tower hn
  have hlog : 0 < Real.log N := by linarith
  have hN : (0 : ℝ) < N := (Real.log_pos_iff (Nat.cast_nonneg N)).mp hlog |>.trans' zero_lt_one
  let y := Real.exp (Real.log N / 2)
  have hy : 0 < y := Real.exp_pos _
  have hy2 : y * y = N := by
    unfold y
    rw [← Real.exp_add, add_halves, Real.exp_log hN]
  have hc : ((rows N).card : ℝ) ≤ y := by
    have hs : (Nat.sqrt N : ℝ) * Nat.sqrt N ≤ (N : ℝ) := by
      exact_mod_cast Nat.sqrt_le N
    refine (Nat.cast_le.mpr hcount).trans ((sq_le_sq₀ (Nat.cast_nonneg _) hy.le).mp ?_)
    simpa only [sq] using hs.trans_eq hy2.symm
  unfold H
  rw [div_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ y * (65 / 100 * y) := mul_le_mul hc (Q06.exp_half_bound hl) (by positivity) hy.le
    _ = 65 / 100 * (N : ℝ) := by rw [← hy2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Sector.cn N).le hN.le

def total (N : ℕ) (v : ∀ r, Plan r) :=
  ∑ r ∈ rows N, form N r (v r).family (v r).weight

theorem upper {N : ℕ} (hn : threshold ≤ N) (v : ∀ r, Plan r) :
    (count N:ℝ) ≤ total N v + H N / 10^100 := by
  rw [count_eq, Nat.cast_sum]
  have h := sum_le_sum (s:=rows N) (fun r hr => row_bound (mem_filter.mp hr).1 (v r))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (add_le_add le_rfl (rows_card hn))

end Article169.Quadratic
