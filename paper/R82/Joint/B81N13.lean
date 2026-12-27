import Choice81
import A81N11

/-! Projection of the unique exceptional term at the residue N.
The model is selected independently of the character estimates.
All power and projection identities hold at any natural sample. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.B81N13
open Finset Real Wider51 LeanLab.PNTPort A80N05 Page81 Choice81
open A78N12 (node)

variable {N k m q Q : ℕ} {M : Model} {p r : Pair} {z : ℂ} {E B : ℝ}

/-- For even N, the primitive quadratic twist is determined by the conductor.
The second pair need only be primitive, even if q is not coprime to N. -/
private theorem same_quadratic (he : Even N) (hr : r ∈ active N) (hr2 : r.2^2 = 1)
    (hp : p.2.IsPrimitive) (hd : p.1 = r.1) (hp2 : p.2^2 = 1) : p = r := by
  rcases p with ⟨d,χ⟩
  rcases r with ⟨b,η⟩
  change d = b at hd
  subst d
  have e : χ = η := (active_real he hr hr2).2 χ hp hp2
  rw [e]

private theorem on_packet (he : Even N) (h : Candidate N r z) (hp : p.2.IsPrimitive)
    (y : ℝ) :
    (if p.1 = r.1 ∧ p.2^2 = 1 then y else 0) = spike r y p := by
  obtain ⟨hr,hr2⟩ := mem_filter.mp h.1
  have e : (p.1 = r.1 ∧ p.2^2 = 1) ↔ p = r :=
    ⟨fun hd => same_quadratic he (mem_filter.mp hr).1 hr2 hp hd.1 hd.2,
      fun hpr => by subst p; exact ⟨rfl,hr2⟩⟩
  simp only [spike,e]

/-- Every exceptional complex power projects with the sign already used
by Choice81.adjusted, including the conjugation in the residue class. -/
theorem project_identity (hn : threshold ≤ N) (h : Candidate N p z) (m : ℕ) :
    proj m N p - (adjusted N p z).f m =
      ((starRingEnd ℂ) (p.2 N) *
        (BV.psiChi m p.2 + ((↑(m:ℝ):ℂ)^z / z))).re := by
  have hz : (z.re : ℂ) = z := by
    have hi := (A81N05.real_box hn h.1 h.2.1 h.2.2).1
    apply Complex.ext <;> simp [hi]
  have e : (↑(m:ℝ):ℂ)^z / z = (↑((m:ℝ)^z.re / z.re):ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_cpow (Nat.cast_nonneg m),hz]
  rw [e]
  simp only [proj,adjusted,Power79.value,mul_add,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re]
  ring

/-- A non-candidate can never receive the correction, even when the
chosen conductor belongs to another low pair. -/
theorem no_correction (he : Even N) (hp : p.2.IsPrimitive) (hm : Valid N M)
    (h0 : ¬ ∃ z, Candidate N p z) (m : ℕ) :
    (if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0) = 0 := by
  rcases hm with ⟨_,rfl⟩ | ⟨r,z,h,rfl⟩
  · split <;> rfl
  change (if p.1 = r.1 ∧ p.2^2 = 1 then (adjusted N r z).f m else 0) = 0
  rw [on_packet he h hp,spike,ite_eq_right]
  rintro rfl
  exact h0 ⟨z,h⟩

/-- No loss in passing from the corrected complex norm to the real
projected deviation. The bound is arbitrary and can depend on the sample. -/
theorem projection (hn : threshold ≤ N) (he : Even N) (hp : p ∈ low N N)
    (hm : Valid N M)
    (hz : ∀ z : ℂ, Candidate N p z →
      ‖BV.psiChi m p.2 + ((↑(m:ℝ):ℂ)^z / z)‖ ≤ E)
    (h0 : (¬ ∃ z, Candidate N p z) → ‖BV.psiChi m p.2‖ ≤ E) :
    |proj m N p - (if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0)| ≤ E := by
  by_cases h : ∃ z, Candidate N p z
  · obtain ⟨z,h⟩ := h
    have hm' : M = adjusted N p z :=
      (Choice81.canonical hn).unique hm (Or.inr ⟨p,z,h,rfl⟩)
    subst M
    have ht : p.1 = (adjusted N p z).b ∧ p.2^2 = 1 :=
      ⟨rfl,(mem_filter.mp h.1).2⟩
    rw [ite_eq_left ht,project_identity hn h]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)).trans (hz z h)
  have hpr := (in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.2
  rw [no_correction he hpr hm h,sub_zero]
  exact (abs_proj m N p).trans (h0 h)

theorem node_projection (hn : threshold ≤ N) (he : Even N) (hp : p ∈ low N N)
    (hm : Valid N M)
    (hz : ∀ z : ℂ, Candidate N p z →
      ‖BV.psiChi (node N k) p.2 + ((↑(node N k:ℝ):ℂ)^z / z)‖ ≤
        (node N k:ℝ) / log (node N k)^14)
    (h0 : (¬ ∃ z, Candidate N p z) →
      ‖BV.psiChi (node N k) p.2‖ ≤ (node N k:ℝ) / log (node N k)^14) :
    |proj (node N k) N p - (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
      (node N k:ℝ) / log (node N k)^14 :=
  projection hn he hp hm hz h0

private theorem sum_on (he : Even N) (h : Candidate N r z) (S : Finset Pair)
    (hs : ∀ p ∈ S, p.2.IsPrimitive) (y : ℝ) :
    (∑ p ∈ S, if p.1 = r.1 ∧ p.2^2 = 1 then y else 0) =
      if r ∈ S then y else 0 := by
  refine (sum_congr (s₂:=S) (g:=spike r y) rfl fun p hp => on_packet he h (hs p hp) y).trans ?_
  exact sum_ite_eq' S r (fun _ => y)

/-- Exactly one lift contributes for every multiple of the exceptional
conductor. No cutoff or coprimality condition on q is required. -/
theorem sum_correction (he : Even N) (hm : Valid N M) (m q : ℕ) :
    (∑ p ∈ atMod (capN N) q, if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0) =
      if M.b ∣ q then M.f m else 0 := by
  rcases hm with ⟨_,rfl⟩ | ⟨r,z,h,rfl⟩
  · rw [sum_eq_zero (fun p _ => by split <;> rfl)]
    split <;> rfl
  have hr := (mem_filter.mp (mem_filter.mp (mem_filter.mp h.1).1).1).1
  refine (sum_on he h (atMod (capN N) q)
    (fun p hp => (in_packet.mp (mem_filter.mp hp).1).2.2) ((adjusted N r z).f m)).trans ?_
  simp only [atMod,mem_filter,hr,true_and,adjusted]
  congr 1

theorem sum_low (he : Even N) (hm : Valid N M) (m q : ℕ) :
    (∑ p ∈ (low N N).filter (fun p => p.1 ∣ q),
      if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0) =
      if M.b ∣ q then M.f m else 0 := by
  rcases hm with ⟨_,rfl⟩ | ⟨r,z,h,rfl⟩
  · rw [sum_eq_zero (fun p _ => by split <;> rfl)]
    split <;> rfl
  have hr := (mem_filter.mp h.1).1
  refine (sum_on he h ((low N N).filter (fun p => p.1 ∣ q))
    (fun p hp => (in_packet.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).2.2)
    ((adjusted N r z).f m)).trans ?_
  simp only [mem_filter,hr,true_and,adjusted]
  congr 1

/-- Exact truncated form. The cutoff condition matters when the
exceptional modulus is outside the small-conductor sum. -/
theorem sum_truncated (he : Even N) (hm : Valid N M) (m q : ℕ) (B : ℝ) :
    (∑ p ∈ (atMod (capN N) q).filter (fun p => (p.1:ℝ) ≤ B),
      if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0) =
      if M.b ∣ q ∧ (M.b:ℝ) ≤ B then M.f m else 0 := by
  rcases hm with ⟨_,rfl⟩ | ⟨r,z,h,rfl⟩
  · rw [sum_eq_zero (fun p _ => by split <;> rfl)]
    split <;> rfl
  have hr := (mem_filter.mp (mem_filter.mp (mem_filter.mp h.1).1).1).1
  refine (sum_on he h ((atMod (capN N) q).filter (fun p => (p.1:ℝ) ≤ B))
    (fun p hp => (in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.2)
    ((adjusted N r z).f m)).trans ?_
  simp only [atMod,mem_filter,hr,true_and,adjusted]
  congr 1

private theorem full_filter (hq : q ∈ A81N12.lower N B) :
    (atMod (capN N) q).filter (fun p => (p.1:ℝ) ≤ B) = atMod (capN N) q := by
  obtain ⟨hs,hb⟩ := mem_filter.mp hq
  have h1 := (mem_Icc.mp (mem_filter.mp hs).1).1
  exact filter_true_of_mem fun p hp =>
    (Nat.cast_le.mpr (Nat.le_of_dvd h1 (mem_filter.mp hp).2)).trans hb

theorem sum_lower (he : Even N) (hm : Valid N M) (m : ℕ) (hq : q ∈ A81N12.lower N B) :
    (∑ p ∈ (atMod (capN N) q).filter (fun p => (p.1:ℝ) ≤ B),
      if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0) =
      if M.b ∣ q then M.f m else 0 := by
  rw [full_filter hq]
  exact sum_correction he hm m q

/-- Exactly one term per nonprincipal character, also for q = 1. -/
theorem card_atMod (hq : q ∈ slice N) :
    ((atMod (capN N) q).card:ℝ) = (q.totient:ℝ) - 1 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have : NeZero q := ⟨by omega⟩
  have t := Nat.totient_pos.mpr h1
  have h := reindex h2 (fun _ => (1:ℝ))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one,
    card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,Nat.cast_sub t,Nat.cast_one] at h
  exact h.symm

private theorem atMod_low (hq : q ∈ slice N) (hb : (q:ℝ) ≤ A81N05.cutoff N) :
    atMod (capN N) q ⊆ low N N := by
  obtain ⟨h,hc⟩ := mem_filter.mp hq
  have h1 := (mem_Icc.mp h).1
  intro p hp
  obtain ⟨hp',hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp',Nat.Coprime.of_dvd_left hd hc⟩,
    (Nat.cast_le.mpr (Nat.le_of_dvd h1 hd)).trans hb⟩

/-- The full nonprincipal projection contributes exactly φ(q)-1 copies
of the individual error at most. -/
theorem sum_projection (he : Even N) (hm : Valid N M) (hq : q ∈ slice N)
    (hb : (q:ℝ) ≤ A81N05.cutoff N)
    (h : ∀ p ∈ low N N, p.1 ∣ q →
      |proj m N p - (if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0)| ≤ E) :
    |(∑ p ∈ atMod (capN N) q, proj m N p) - Correct80.correction M.b (M.f m) q| ≤
      ((q.totient:ℝ) - 1) * E := by
  rw [Correct80.correction,← sum_correction he hm m q,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun p hp => h p (atMod_low hq hb hp) (mem_filter.mp hp).2)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_atMod hq]

/-- Adding the principal term and dividing by φ(q) does not enlarge
the individual analytic error. -/
theorem normalized_at (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    (hm : Valid N M) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ A81N05.cutoff N)
    (hE : (node N k:ℝ) / log (node N k)^14 ≤ E)
    (h : ∀ p ∈ low N N, p.1 ∣ q →
      |proj (node N k) N p -
        (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
        E) :
    |(Chebyshev.psi (node N k) + ∑ p ∈ atMod (capN N) q, proj (node N k) N p) / q.totient -
      ((node N k:ℝ) + Correct80.correction M.b (M.f (node N k)) q) / q.totient| ≤
        E := by
  have h1 := (mem_Icc.mp (mem_filter.mp hq).1).1
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add ((A81N11.psi_node hn hk).trans hE)
    (sum_projection he hm hq hb h)).trans_eq (by ring))

theorem normalized (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    (hm : Valid N M) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ A81N05.cutoff N)
    (h : ∀ p ∈ low N N, p.1 ∣ q →
      |proj (node N k) N p -
        (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
        (node N k:ℝ) / log (node N k)^14) :
    |(Chebyshev.psi (node N k) + ∑ p ∈ atMod (capN N) q, proj (node N k) N p) / q.totient -
      ((node N k:ℝ) + Correct80.correction M.b (M.f (node N k)) q) / q.totient| ≤
        (node N k:ℝ) / log (node N k)^14 :=
  normalized_at hn he hk hm hq hb le_rfl h

/-- The loss from induction is small even at the fourteen-power scale. -/
theorem bad_node (hn : threshold ≤ N) (hk : k ≠ 0) (hq : q ∈ slice N) :
    BV.psiBad (node N k) q ≤ (node N k:ℝ) / log (node N k)^14 := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have h3 : (q:ℝ) ≤ N := (Nat.cast_le.mpr h2).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ) ^ (0.4999:ℝ))).trans
      (rpow_le_self_of_one_le hn1 (by norm_num)))
  have h4 := log_le_log (Nat.cast_pos.mpr h1) h3
  have hy0 : 0 < log (node N k) := by linarith
  have h5 : log q / log 2 ≤ 4 * log (node N k) := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith only [h4,A80N05.node_log hn hk,hy0,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le hy0.le]
  have h := log_le_rpow_div (by linarith only [hx] : (0:ℝ) ≤ node N k)
    (by norm_num : (0:ℝ) < 1/17)
  have hp := pow_le_pow_left₀ hy0.le h 17
  rw [div_pow,← rpow_mul_natCast (by linarith only [hx] : (0:ℝ) ≤ node N k)] at hp
  norm_num at hp
  refine (BV.psiBad_le (by linarith only [hx] : (1:ℝ) ≤ node N k) h1).trans
    ((mul_le_mul_of_nonneg_right h5 hy0.le).trans ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp,hx,mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ log (node N k)^16)]

/-- The residue test only uses conductors dividing this particular q. -/
theorem node_dist_at (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    (hm : Valid N M) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ A81N05.cutoff N)
    (hE : (node N k:ℝ) / log (node N k)^14 ≤ E)
    (h : ∀ p ∈ low N N, p.1 ∣ q →
      |proj (node N k) N p -
        (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
        E) :
    Correct80.dist N M.b M.f (node N k) q ≤ (node N k:ℝ) / log (node N k)^14 + E := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  have : NeZero q := ⟨by omega⟩
  unfold Correct80.dist
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((A80N05.signed h2 (node N k) hc.symm).trans (bad_node hn hk hq))
    (normalized_at hn he hk hm hq hb hE h))

theorem node_dist (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    (hm : Valid N M) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ A81N05.cutoff N)
    (h : ∀ p ∈ low N N, p.1 ∣ q →
      |proj (node N k) N p -
        (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
        (node N k:ℝ) / log (node N k)^14) :
    Correct80.dist N M.b M.f (node N k) q ≤ 2 * node N k / log (node N k)^14 :=
  (node_dist_at hn he hk hm hq hb le_rfl h).trans_eq (by ring)

private theorem charges {x t : ℝ} (hx : 2 ≤ x) (hy : 10^38 ≤ log x)
    (ht : 0.0149 ≤ t) :
    2*x / log x^14 ≤ t*x / (10^6 * log x^8) ∧
    2*x / log x^14 ≤ 0.00025*x / (10^8 * log x^6) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < log x := by linarith
  have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^38) hy 6
  have h8 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^38) hy 8
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht hx0.le) (by positivity))
    field_simp
    linarith only [h6]
  · field_simp
    linarith only [h8]

private theorem caps (hn : threshold ≤ N) (hk : k ≠ 0) :
    10^8 * log (node N k)^5 ≤ 10^6 * log (node N k)^6 ∧
    10^6 * log (node N k)^6 ≤ A81N05.cutoff N := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have hp : 0 < log (node N k) := by linarith
  have hu : (node N k:ℝ) ≤ N :=
    Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  have hlog := log_le_log (by linarith only [hx] : (0:ℝ) < node N k) hu
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hy
      (by positivity : (0:ℝ) ≤ log (node N k)^5),pow_nonneg hp.le 5]
  · unfold A81N05.cutoff
    refine mul_le_mul (by norm_num) ?_ (by positivity) (by norm_num)
    exact (pow_le_pow_right₀ (by linarith only [hy] : 1 ≤ log (node N k))
      (by decide : 6 ≤ 7)).trans (pow_le_pow_left₀ hp.le hlog 7)


/-- Conductors beyond the tested moduli are never used. -/
def support (N m : ℕ) : ℝ :=
  if m = N-2 then 10^6 * log m^6 else 10^8 * log m^5

/-- Reserve precisely the induction error, using the smaller of the
two possible terminal prices. -/
def allowance (N m : ℕ) : ℝ :=
  (if m = N-2 then 0.0149 * m / (10^6 * log m^8) else
    0.00025 * m / (10^8 * log m^6)) - (m:ℝ) / log m^14

theorem allowance_leeway (hn : threshold ≤ N) (hk : k ≠ 0) :
    (node N k:ℝ) / log (node N k)^14 ≤ allowance N (node N k) := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  obtain ⟨hl,hr⟩ := charges hx hy (le_refl 0.0149)
  rw [allowance,le_sub_iff_add_le,← two_mul,← mul_div_assoc]
  split
  · exact hl
  · exact hr

private theorem support_le (hn : threshold ≤ N) (hk : k ≠ 0) :
    support N (node N k) ≤ 10^6 * log (node N k)^6 := by
  unfold support
  split
  · exact le_rfl
  · exact (caps hn hk).1

/-- Only pairs whose conductors lie below the current cutoff need the
analytic estimate. No assumption that the chosen conductor lies there. -/
theorem test_relaxed (hn : threshold ≤ N) (he : Even N) (hm : Valid N M)
    (h : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      (p.1:ℝ) ≤ support N (node N k) →
      |proj (node N k) N p -
        (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
        allowance N (node N k)) :
    A81N12.Test N M.b M.f M.price := by
  have ht : 0.0149 ≤ M.price := by
    rcases hm with ⟨_,rfl⟩ | ⟨r,z,_,rfl⟩
    · norm_num [plain]
    · change (0.0149:ℝ) ≤ if Decay79.Decays N r.1 z.re then 0.0455 else 0.0149
      split <;> norm_num
  intro k hki hk
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have hp : 0 < log (node N k) := by linarith
  have ht0 : 0 < M.price := by linarith
  have hb := (support_le hn hk).trans (caps hn hk).2
  have step (q : ℕ) (hq : q ∈ slice N) (hB : (q:ℝ) ≤ support N (node N k)) :
      Correct80.dist N M.b M.f (node N k) q ≤
        (node N k:ℝ) / log (node N k)^14 + allowance N (node N k) := by
    have h1 := (mem_Icc.mp (mem_filter.mp hq).1).1
    exact node_dist_at hn he hk hm hq (hB.trans hb) (allowance_leeway hn hk) fun p hp hd =>
      h k hki hk p hp ((Nat.cast_le.mpr (Nat.le_of_dvd h1 hd)).trans hB)
  dsimp only
  split
  · rename_i eq
    refine A81N12.of_pointwise (by positivity) (by positivity) fun q hq => ?_
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    refine (step q hq (by simpa only [support,ite_eq_left eq] using hq')).trans ?_
    rw [allowance,ite_eq_left eq,add_comm,sub_add_cancel]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)) (by positivity)
  · rename_i ne
    refine A81N12.of_pointwise (by positivity) (by positivity) fun q hq => ?_
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    refine (step q hq (by simpa only [support,ite_eq_right ne] using hq')).trans ?_
    rw [allowance,ite_eq_right ne]
    linarith only

/-- Reduction to exactly the exceptional and ordinary character estimates.
The exceptional model is constructed here and is not an additional input. -/
theorem pooled_relaxed (hn : threshold ≤ N) (he : Even N)
    (hz : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      (p.1:ℝ) ≤ support N (node N k) → ∀ z : ℂ, Candidate N p z →
      ‖BV.psiChi (node N k) p.2 + ((↑(node N k:ℝ):ℂ)^z / z)‖ ≤
        allowance N (node N k))
    (h0 : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      (p.1:ℝ) ≤ support N (node N k) → (¬ ∃ z, Candidate N p z) →
      ‖BV.psiChi (node N k) p.2‖ ≤ allowance N (node N k)) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  obtain ⟨M,hm,_⟩ := Choice81.canonical hn
  refine Choice81.pooled hn he hm (test_relaxed hn he hm ?_)
  intro k hki hk p hp hc
  exact projection hn he hp hm (hz k hki hk p hp hc) (h0 k hki hk p hp hc)

theorem test_of_projection (hn : threshold ≤ N) (he : Even N) (hm : Valid N M)
    (h : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      (p.1:ℝ) ≤ 10^6 * log (node N k)^6 →
      |proj (node N k) N p -
        (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
        (node N k:ℝ) / log (node N k)^14) :
    A81N12.Test N M.b M.f M.price := by
  refine test_relaxed hn he hm fun k hi hk p hp hc => ?_
  exact (h k hi hk p hp (hc.trans (support_le hn hk))).trans (allowance_leeway hn hk)

/-- Reduction to exactly the exceptional and ordinary character estimates.
The exceptional model is constructed here and is not an additional input. -/
theorem pooled_of_norms (hn : threshold ≤ N) (he : Even N)
    (hz : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      (p.1:ℝ) ≤ 10^6 * log (node N k)^6 → ∀ z : ℂ, Candidate N p z →
      ‖BV.psiChi (node N k) p.2 + ((↑(node N k:ℝ):ℂ)^z / z)‖ ≤
        (node N k:ℝ) / log (node N k)^14)
    (h0 : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      (p.1:ℝ) ≤ 10^6 * log (node N k)^6 → (¬ ∃ z, Candidate N p z) →
      ‖BV.psiChi (node N k) p.2‖ ≤ (node N k:ℝ) / log (node N k)^14) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  obtain ⟨M,hm,_⟩ := Choice81.canonical hn
  refine Choice81.pooled hn he hm (test_of_projection hn he hm ?_)
  intro k hki hk p hp hc
  exact node_projection hn he hp hm (hz k hki hk p hp hc) (h0 k hki hk p hp hc)

#print axioms project_identity
#print axioms projection
#print axioms node_projection
#print axioms sum_correction
#print axioms sum_low
#print axioms sum_truncated
#print axioms sum_lower
#print axioms normalized
#print axioms node_dist
#print axioms test_of_projection
#print axioms pooled_relaxed
#print axioms pooled_of_norms
end Article169.B81N13
