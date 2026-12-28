import Clip94

/-! Prime mass for the disjoint rectangle N^(1/6) < r ≤ N^0.41175,
N^0.58824 < q ≤ N/r. Adapt the Abel argument of A86N05 to
the lower endpoint 1/6 and keep the upper endpoint below 1/2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.Wide94
open Finset Real Annulus94
open A88N05 (region survivors)
open A76N09 (z)
open A86N05 (kernel primitive)
open private Article169.BE13.cut Article169.BE13.cut_mem Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.A86N05.logs_le Article169.A86N05.theta_short from A86N05
local notation "ω" => Article169.BE13.w
variable {N : ℕ} {s : Finset ℕ} {x : ℝ}

theorem facts (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ small N) :
    r.Prime ∧ 1/6 < z N r ∧ z N r ≤ 0.41175 := by
  obtain ⟨h,hu⟩ := mem_filter.mp hr
  obtain ⟨_,hp,h⟩ := mem_filter.mp h
  have hN := Article169.BG06.large hn
  have he := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) h
  rw [log_rpow (zero_lt_one.trans hN)] at he
  exact ⟨hp,(lt_div_iff₀ (log_pos hN)).mpr he,hu⟩

private theorem decreasing {a b : ℝ} (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    kernel b ≤ kernel a := by
  have h1 : 0 < a := by linarith only [ha]
  have h2 : 0 < 1-a := by linarith only [hab,hb]
  apply one_div_le_one_div_of_le (show 0 < a*(1-a) by positivity)
  linarith only [mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 1-b-a by linarith only [hab,hb])]

private theorem deriv {t : ℝ} (ha : 1/6 ≤ t) (hb : t ≤ 0.5) :
    HasDerivAt primitive (kernel t) t := by
  have h1 : 0 < t := by linarith only [ha]
  have h2 : 0 < 1-t := by linarith only [hb]
  have hd := ((hasDerivAt_id' t).log h1.ne').sub
    (((hasDerivAt_id' t).const_sub (1:ℝ)).log h2.ne')
  convert hd using 1
  · rfl
  unfold kernel
  field_simp
  ring

private theorem tangent {a b : ℝ} (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    kernel b * (b-a) ≤ primitive b - primitive a ∧
    primitive b - primitive a ≤ kernel a * (b-a) := by
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope primitive kernel h
    (fun t ht ↦ (deriv (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht ↦ deriv (ha.trans ht.1.le) (ht.2.le.trans hb))
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp
    ((decreasing (ha.trans hx.1.le) hx.2.le hb).trans hd.le),
    (div_le_iff₀ (sub_pos.mpr h)).mp
      (hd.symm.le.trans (decreasing ha hx.1.le (hx.2.le.trans hb)))⟩

private theorem prefix_lower (hn : threshold ≤ N) {t : ℝ}
    (_hat : 1/6 ≤ t) (ht : t ≤ 0.41175) :
    t-1/6-11/log N ≤ ∑ p ∈ small N with z N p < t, ω N p := by
  let a : ℝ := 1/6
  have ha : 0 < a := by norm_num [a]
  change t-a-11/log N ≤ _
  have hL := log_pos (Article169.BG06.large hn)
  have hnn (p : ℕ) : 0 ≤ ω N p :=
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le
  let c := t-1/log N
  have hc : c * log N = t*log N - 1 := by
    unfold c
    rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  by_cases h : a ≤ c
  · have hm : Article169.BE13.cut N a ⊆ Article169.BE13.cut N c :=
      Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hL.le)))
    have hsub : Article169.BE13.cut N c \ Article169.BE13.cut N a ⊆
        (small N).filter fun p => z N p < t := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      have hp' := Nat.prime_of_mem_primesLE h1
      have hpa := lt_of_not_ge (mt (Article169.BE13.cut_mem hp').mpr h2)
      have hpc := (Article169.BE13.cut_mem hp').mp h1
      have hpt : log p < t * log N := by linarith only [hc,hpc]
      have hpN : p < N := by
        have hlog : log p < log N := by
          linarith only [hpt,mul_le_mul_of_nonneg_right ht hL.le,hL]
        exact Nat.cast_lt (α:=ℝ) |>.mp ((log_lt_log_iff (Nat.cast_pos.mpr hp'.pos)
          (lt_trans zero_lt_one (Article169.BG06.large hn))).mp hlog)
      have ho : p ∈ support N := by
        have hNp := zero_lt_one.trans (Article169.BG06.large hn)
        refine mem_filter.mpr ⟨mem_range.mpr (by omega),hp',?_⟩
        rw [← log_lt_log_iff (rpow_pos_of_pos hNp _) (Nat.cast_pos.mpr hp'.pos),log_rpow hNp]
        exact hpa
      have hzt : z N p < t := (div_lt_iff₀ hL).mpr hpt
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ho,hzt.le.trans ht⟩,hzt⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p))
    rw [sum_sdiff_eq_sub hm]
    simp only [Article169.BE13.w,← sum_div,← sub_div]
    change _ ≤ (M50.F (c*log N) - M50.F (a*log N)) / log N
    rw [le_div_iff₀ hL,sub_mul,div_mul_cancel₀ _ hL.ne']
    have h0 := mul_nonneg (show 0 ≤ a by linarith only [ha]) hL.le
    have h1 := h0.trans (mul_le_mul_of_nonneg_right h hL.le)
    linarith only [hc,(M59.F_bounds_five h1).1,(M59.F_bounds_five h0).2]
  · refine le_trans ?_ (sum_nonneg (fun p _ => hnn p))
    unfold c at h
    have hsm : 1/log N ≤ 11/log N := div_le_div_of_nonneg_right (by norm_num) hL.le
    linarith only [hsm,not_le.mp h]

private theorem lower_abel (hn : threshold ≤ N)
    {a b : ℝ} (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b)
    (hm : ∀ t, a ≤ t → t ≤ b → t-a-11/log N ≤ ∑ p ∈ s with z N p < t, ω N p) :
    primitive b - primitive a - 11/log N * kernel a ≤
      (∑ p ∈ s, ω N p * kernel (z N p)) +
        (b - a - 11/log N - ∑ p ∈ s, ω N p) * kernel b := by
  have hL := log_pos (Article169.BG06.large hn)
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    have ht : b-a-11/log N ≤ ∑ p ∈ s, ω N p :=
      (hm b hab le_rfl).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p _ _ => div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le))
    rcases s.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty] at ht
      rw [sum_empty,sum_empty]
      linarith only [(tangent ha hab hb).2,
        mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr (decreasing ha hab hb))]
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (z N) hne
    have hpa := (hl p hp).le
    have hpb := hu p hp
    have hh (t : ℝ) (hat : a ≤ t) (htp : t ≤ z N p) :
        t-a-11/log N ≤ ∑ q ∈ s.erase p with z N q < t, ω N q := by
      have he : ((s.erase p).filter fun q => z N q < t) = s.filter fun q => z N q < t := by
        ext q
        simp only [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h =>
          ⟨⟨fun e => (not_lt.mpr htp) (e ▸ h.2),h.1⟩,h.2⟩⟩
      rw [he]
      exact hm _ hat (htp.trans hpb)
    have hi := ih (s.erase p) (erase_ssubset hp) hpa (hpb.trans hb)
      (fun _ h => hl _ (mem_of_mem_erase h)) (fun _ h => hmax _ (mem_of_mem_erase h)) hh
    have hv := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (decreasing (ha.trans hpa) hpb hb))
    rw [← add_sum_erase s (ω N) hp] at hv ⊢
    rw [← add_sum_erase s (fun q ↦ ω N q * kernel (z N q)) hp]
    linarith only [hi,hv,(tangent (ha.trans hpa) hpb hb).2]

theorem endpoint : 1.25270225388437821464 ≤ primitive 0.41175 - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=((5*1647:ℝ)-2*2353)/(5*1647+2*2353))
    (by norm_num) (by norm_num) 21
  have h₂ := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 24
  norm_num [sum_range_succ] at h h₂
  have heq : primitive 0.41175 - primitive (1/6) = log 2 + log ((5*1647:ℝ)/(2*2353)) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.41175:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [h,h₂]

theorem weighted (hn : threshold ≤ N) :
    1.25270225388437821463 ≤ ∑ p ∈ small N, ω N p * kernel (z N p) := by
  have hL := log_pos (Article169.BG06.large hn)
  have ht := lower_abel hn (s:=small N) le_rfl (by norm_num : (1:ℝ)/6 ≤ 0.41175) (by norm_num)
    (fun _ h ↦ (facts hn h).2.1) (fun _ h ↦ (facts hn h).2.2)
    (fun _ h h' ↦ prefix_lower hn h h')
  have hmass : 0.41175 - 1/6 - 11/log N ≤ ∑ p ∈ small N, ω N p :=
    (prefix_lower hn (by norm_num : (1:ℝ)/6 ≤ 0.41175) le_rfl).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ ↦ div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le))
  have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmass)
    (by norm_num [kernel] : 0 ≤ kernel 0.41175)
  have hd : 11/log N * kernel (1/6) ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [he,ht,hd,endpoint]

#print axioms weighted

end Article169.Wide94
