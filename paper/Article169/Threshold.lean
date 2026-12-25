import Article169.Signed
import Article169.P10
import Article169.P13
import Article169.P17
import Article169.P20
set_option autoImplicit false
noncomputable section
namespace Article169

theorem E_one (t : ℕ) : E 1 t = 10^t := rfl
theorem E_step (j t : ℕ) : E (j + 1) t = 10 ^ E j t := by rw [E]

theorem tower_facts : Even threshold ∧ 4 ≤ threshold ∧
    4600 < Real.log threshold ∧ CN threshold = C2 * (4/3) :=
  ⟨P10.parity 6 14000 (by decide), P20.even_tower 14000 (by decide),
    P20.large_log 14000 le_rfl, P10.cn 6 14000 (by decide)⟩

theorem above {N : ℕ} (h : threshold ≤ N) : 2 ≤ N :=
  le_trans (by decide : 2 ≤ 4) (le_trans tower_facts.2.1 h)

theorem positive_count {N : ℕ} {b c : ℝ} (hN : 2 ≤ N)
    (hc : 0 < c) (h : c * H N < (D b N:ℝ)) : 0 < D b N := by
  have h' := lt_trans (mul_pos hc (P13.hpos hN)) h
  exact_mod_cast h'

theorem main_of_estimates
    (h : ∀ N : ℕ, Even N → threshold ≤ N →
      ∃ (w : ℕ → ℝ) (er ep eb : ℝ), Estimates N w er ep eb) : Statement312 := by
  intro N he hn
  obtain ⟨w, er, ep, eb, hs⟩ := h N he hn
  exact count_of_estimates (P13.hpos (above hn)) hs

theorem liLiu_at_threshold (h : Statement312) (N : ℕ) (he : Even N)
    (hN : E 7 14000 ≤ N) : LL b170 N ∧ LL (7/10) N := by
  have hp := positive_count (above hN) (by norm_num : (0:ℝ) < 3439258/10^12) (h N he hN)
  exact ⟨(P02.D_iff (by norm_num [b170]) (by norm_num [b170]) N).mp hp,
    (P02.D_iff (by norm_num) (by norm_num) N).mp
      (lt_of_lt_of_le hp (P02.D_mono (by norm_num [b170]) N))⟩

theorem integer_conclusion (h : Statement312) (N : ℕ) (he : Even N)
    (hN : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 := by
  obtain ⟨p,r,q,hp,hr,hq,hs,hb⟩ := (liLiu_at_threshold h N he hN).1
  exact ⟨p,r,q,hp,hr,hq,hs,P17.pin170.mp hb⟩

private theorem at_power {N : ℕ} (hN : 2 ≤ N) (hc : CN N = C2 * (4/3)) :
    (298069:ℝ)/10^11 * N / (Real.log N)^2 < (3439258:ℝ)/10^12 * H N := by
  have h : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  unfold H
  rw [hc, ← mul_div_assoc, ← mul_assoc]
  apply div_lt_div_of_pos_right _ (pow_pos (Real.log_pos h) 2)
  apply mul_lt_mul_of_pos_right _ (by linarith)
  linarith only [P13.c2]

theorem at_threshold (h : Statement312) :
    (298069:ℝ)/10^11 * threshold / (Real.log threshold)^2 < (D b170 threshold:ℝ) :=
  lt_trans (at_power (above le_rfl) tower_facts.2.2.2) (h threshold tower_facts.1 le_rfl)

end Article169
