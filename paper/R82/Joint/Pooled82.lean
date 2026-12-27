import Near82
import B81N12
import B81N13

/-! The explicit pooled lower estimate. All character hypotheses in the
finite-node transfer are discharged here, including the possible real
exceptional character. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Prime82
open Real A80N05 B81N09 LeanLab.PNTPort
open A78N12 (node)
variable {N k : ℕ} {p : Pair} {z : ℂ}

lemma reduce (hn : threshold ≤ N) (hk : k ≠ 0) :
    0.12 * node N k / Real.log (node N k)^14 ≤ (node N k:ℝ) / Real.log (node N k)^14 :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
    (by positivity)

theorem secondary (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N)
    (hz : Page81.Candidate N p z) :
    ‖BV.psiChi (node N k) p.2 + ((↑(node N k:ℝ):ℂ)^z / z)‖ ≤
      0.12 * node N k / Real.log (node N k)^14 := by
  by_cases h : Near N p (node N k) z
  · exact near hn hk hp h
  have hs : ¬ ∃ w, Near N p (node N k) w := by
    rintro ⟨w,hw⟩
    obtain ⟨_,rfl⟩ := Page81.unique hn hz hw.1
    exact h hw
  obtain ⟨hx,hy⟩ := node_size hn hk
  have hpos : 0 < z.re := by linarith only [(A81N05.real_box hn hz.1 hz.2.1 hz.2.2).2.1]
  rw [match_power hn hz _ (Nat.cast_nonneg _)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (add_le_add (ordinary hn hk hp hs) (far hn hx hy hz h)).trans_eq (by ring)

theorem clean (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N)
    (h : ¬ ∃ z, Page81.Candidate N p z) :
    ‖BV.psiChi (node N k) p.2‖ ≤ (node N k:ℝ) / Real.log (node N k)^14 := by
  have hs : ¬ ∃ z, Near N p (node N k) z := by
    rintro ⟨z,hz⟩
    exact h ⟨z,hz.1⟩
  exact (ordinary hn hk hp hs).trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)) (by positivity))

theorem project (hn : threshold ≤ N) (he : Even N) {M : Choice81.Model}
    (hm : Choice81.Valid N M) (hk : k ≠ 0) (hp : p ∈ low N N) :
    |proj (node N k) N p - (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
      (node N k:ℝ) / Real.log (node N k)^14 :=
  B81N13.node_projection hn he hp hm (fun _ hz => (secondary hn hk hp hz).trans (reduce hn hk))
    (clean hn hk hp)

theorem test (hn : threshold ≤ N) (he : Even N) {M : Choice81.Model}
    (hm : Choice81.Valid N M) : A81N12.Test N M.b M.f M.price :=
  B81N12.test hn he hm fun _ _ hk _ hp => project hn he hm hk hp

theorem explicit (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  obtain ⟨M,hm,_⟩ := Choice81.canonical hn
  exact Choice81.pooled hn he hm (test hn he hm)

theorem pooled : ∀ N : ℕ, Even N → E 7 14000 ≤ N → Joint.Pooled N 1.699998 :=
  fun _ he hn => (explicit hn he).1

#print axioms secondary
#print axioms explicit
#print axioms pooled

