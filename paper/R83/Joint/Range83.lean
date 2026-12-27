import Fade83

/-! Either the raw error meets the explicit budget or the unique
real zero satisfies simultaneous lower and upper bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1100000
open scoped Classical
namespace Article169.Range83
open Real A80N05 Finset Charge55
variable {N : ℕ} {p : Pair} {z : ℂ}

def Window (N : ℕ) (p : Pair) (z : ℂ) : Prop :=
  Page81.Candidate N p z ∧ 10^100 ≤ p.1 ∧
  (p.1.totient:ℝ) < 10000 * (log N)^2 ∧
  1 / (5880 * (p.1:ℝ)^2 * (1 + log p.1)) ≤ 1 - z.re ∧
  (1 - z.re) * log N < log (10000 * (log N)^2 / p.1.totient)

theorem locate (hn : threshold ≤ N) (he : Even N)
    (h : 0.000285 * H N < totalErr N) :
    ∃ p z, Window N p z := by
  by_cases ha : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := ha
    have hb : ¬ Decay79.Decays N p.1 z.re :=
      fun ht => (not_lt_of_ge (Fade83.decaying hn he hc ht)) h
    unfold Decay79.Decays at hb
    have hs := lt_of_not_ge hb
    obtain ⟨hi,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
    obtain ⟨ha,hq⟩ := mem_filter.mp hc.1
    have hp := (mem_filter.mp ha).1
    obtain ⟨inst,hz⟩ := hc.2.1
    have e : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have hg := Gap81.gap (Page81.principal_excluded hp) hq hl.le hu.le (by rw [e];exact hz)
    refine ⟨p,z,hc,Page81.large hn hc,?_,hg,hs⟩
    have h0 : 0 < log N := by linarith only [Sector.at_tower hn]
    have ht : 0 < (p.1.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
    have hn' := lt_trans (mul_pos (sub_pos.mpr hu) h0) hs
    have r := (lt_log_iff_exp_lt (by positivity)).mp hn'
    rw [Real.exp_zero,lt_div_iff₀ ht,one_mul] at r
    exact r
  linarith only [h,Floor82.plain_error hn he (.inl ⟨ha,rfl⟩),P13.hpos (above hn)]

theorem unique (hn : threshold ≤ N) (he : Even N) :
    totalErr N ≤ 0.000285 * H N ∨ ∃! t : Pair × ℂ, Window N t.1 t.2 := by
  rcases le_or_gt (totalErr N) (0.000285 * H N) with h|h
  · exact Or.inl h
  obtain ⟨p,z,hp⟩ := locate hn he h
  refine Or.inr ⟨⟨p,z⟩,hp,?_⟩
  rintro ⟨q,w⟩ hq
  exact Prod.ext (Page81.unique hn hq.1 hp.1).1 (Page81.unique hn hq.1 hp.1).2

theorem conductor (hn : threshold ≤ N) (hw : Window N p z) :
    log N < 5880 * (p.1:ℝ)^2 * (1 + log p.1) *
      log (10000 * (log N)^2 / p.1.totient) := by
  have h0 : 0 < log N := by linarith only [Sector.at_tower hn]
  have ht : 0 < (p.1:ℝ) := Nat.cast_pos.mpr (by have := hw.2.1; omega)
  have hp := log_natCast_nonneg p.1
  have hr := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hw.2.2.2.1 h0.le) hw.2.2.2.2
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),mul_comm] at hr
  exact hr

#print axioms unique
#print axioms conductor

