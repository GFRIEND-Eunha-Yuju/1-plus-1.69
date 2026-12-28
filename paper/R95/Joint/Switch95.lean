import Transfer95

/-! Remove each prime of a squarefree composite exactly once. Give its
occurrence weight log p / log N. The complementary factors r,q survive
the switched sieve even if either of them divides N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.Switch95
open Real Finset Transfer95
open Square94 (part)
open A88N05 (region)
open A90N09.Joint (cutPrimes)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N k m p : ℕ}

def marked (N k : ℕ) := (part N (k+1)).sigma Nat.primeFactors
def co (x : (Σ _ : ℕ, ℕ)) := ∏ r ∈ x.1.primeFactors.erase x.2, r
def rowset (N k : ℕ) := (marked N k).image co
def pair (x : (Σ _ : ℕ, ℕ)) := (co x,x.2)

theorem data (hn : threshold ≤ N) (hm : m ∈ part N (k+1)) :
    1 < m ∧ m < N ∧ Squarefree m ∧ m.primeFactors.card = k+1 ∧
      ∀ p ∈ m.primeFactors, p ∈ Transfer95.P N := by
  obtain ⟨hr,hl⟩ := mem_filter.mp hm
  obtain ⟨hc,hs⟩ := mem_filter.mp hr
  obtain ⟨ha,hp⟩ := mem_filter.mp hc
  obtain ⟨hu,_,h⟩ := Distinct94.shape hn ha
  obtain ⟨hm,_,hx⟩ := h.resolve_left hp
  refine ⟨hm,hu,hs,?_,?_⟩
  · have he : m.primeFactors = m.primeFactorsList.toFinset := by
      ext r
      rw [List.mem_toFinset,Nat.mem_primeFactors_iff_mem_primeFactorsList]
    rw [he,List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hs),hl]
  intro p hp
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hw := hx p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv := log_le_log (rpow_pos_of_pos hn' _) hw
  rw [log_rpow hn'] at hv
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.le_of_dvd (by omega) hd).trans hu.le)),pr,hv⟩

theorem factor (hn : threshold ≤ N) {x : (Σ _ : ℕ, ℕ)} (hx : x ∈ marked N k) :
    co x * x.2 = x.1 ∧ x.2 ∈ Transfer95.P N ∧
    (co x).primeFactors = x.1.primeFactors.erase x.2 ∧
    (co x).primeFactors.card = k := by
  obtain ⟨hm,hp⟩ := mem_sigma.mp hx
  obtain ⟨_,_,hs,hk,h⟩ := data hn hm
  have he : (co x).primeFactors = x.1.primeFactors.erase x.2 :=
    Nat.primeFactors_prod fun _ ha ↦ (Nat.mem_primeFactors.mp (mem_of_mem_erase ha)).1
  refine ⟨?_,h _ hp,he,?_⟩
  · exact (prod_erase_mul _ (fun p : ℕ ↦ p) hp).trans (Nat.prod_primeFactors_of_squarefree hs)
  rw [he,card_erase_of_mem hp,hk,Nat.add_sub_cancel]

theorem ready (hn : threshold ≤ N) (hk : 1 ≤ k) : Ready N (rowset N k) := by
  have hs {s : ℕ} (h : s ∈ rowset N k) :
      s ∈ Ioc (Product85.w N) N ∧ (∀ q, A90N09.Joint.weight N q ≠ 0 → s.Coprime q) ∧
        a * log N ≤ log ((N:ℝ)/s) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨he,hp,hf,hk'⟩ := factor hn hx
    obtain ⟨h1,hu,_,_,ha⟩ := data hn (mem_sigma.mp hx).1
    have hm : co x * x.2 ≤ N := he.trans_le hu.le
    have hp' := mem_filter.mp hp
    have ho : 0 < co x := Nat.pos_of_ne_zero fun hz ↦ by rw [hz,zero_mul] at he; omega
    have hl : ∀ r ∈ x.1.primeFactors.erase x.2, Product85.w N < r ∧
        ∀ q, A90N09.Joint.weight N q ≠ 0 → r.Coprime q := by
      intro r hr
      obtain ⟨_,pr,h⟩ := mem_filter.mp (ha r (mem_of_mem_erase hr))
      exact A90N09.Joint.Flex.eligible hn pr h
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (co x).primeFactors.card by omega)
    refine ⟨mem_Ioc.mpr ⟨(hl r (hf ▸ hr)).1.trans_le
      (Nat.le_of_dvd ho (Nat.dvd_of_mem_primeFactors hr)),
      (Nat.le_mul_of_pos_right _ hp'.2.1.pos).trans hm⟩,?_,?_⟩
    · intro q hq
      exact Nat.Coprime.prod_left fun r hr ↦ (hl _ hr).2 q hq
    refine hp'.2.2.trans (log_le_log (Nat.cast_pos.mpr hp'.2.1.pos)
      ((le_div_iff₀ (Nat.cast_pos.mpr ho : (0:ℝ) < co x)).mpr ?_))
    rw [mul_comm]
    exact_mod_cast hm
  exact ⟨fun _ h ↦ (hs h).1,fun _ h ↦ (hs h).2.1,fun _ h ↦ (hs h).2.2⟩

theorem guarded (hn : threshold ≤ N) (hm : m ∈ part N (k+1)) :
    ∀ p ∈ cutPrimes N, ¬p ∣ N-m := by
  have ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have hr : x ∈ region (Annulus94.support N) (Annulus94.support N) N := by
    rcases mem_union.mp hx with h|h
    · exact Composite94.wide_sub hn (Distinct94.W_sub N h)
    exact Composite94.shell_sub hn (Distinct94.T_sub N h)
  obtain ⟨h,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,ht⟩ := mem_product.mp h
  unfold C86N05.rem
  rw [Nat.sub_sub_self hu]
  intro p hp hd
  obtain ⟨hp,hl,_⟩ := mem_filter.mp hp
  have pr := (mem_filter.mp hp).2
  have no {t : ℕ} (ht : t ∈ Annulus94.support N) (hd : p ∣ t) : False := by
    obtain ⟨_,pt,hc⟩ := mem_filter.mp ht
    have e := (Nat.prime_dvd_prime_iff_eq pr pt).mp hd
    subst t
    have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
    have h₁ := log_lt_log (rpow_pos_of_pos hN _) hc
    rw [log_rpow hN] at h₁
    have h₂ := (div_lt_iff₀ (by linarith only [Grid80.tall hn] : 0 < log N)).mp hl
    linarith only [h₁,h₂,log_natCast_nonneg N]
  exact (pr.dvd_mul.mp hd).elim (no hs) (no ht)

theorem subtotal (hn : threshold ≤ N) :
    ∑ m ∈ part N (k+1), log m / log N =
      ∑ x ∈ marked N k, log x.2 / log N := by
  unfold marked
  rw [sum_sigma]
  refine sum_congr rfl fun m hm ↦ ?_
  have h := Nat.prod_primeFactors_of_squarefree (data hn hm).2.2.1
  change log m / log N = ∑ p ∈ m.primeFactors, log p / log N
  rw [← sum_div,← Real.log_prod (s:=m.primeFactors) (f:=fun p : ℕ ↦ (p:ℝ)) (fun p hp ↦
    (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos : (0:ℝ) < p).ne'),← Nat.cast_prod,h]

theorem bound (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k) :
    (∑ m ∈ part N (k+1), log m / log N) ≤
      8.000000000000000017 * H N * (∑ s ∈ rowset N k, 1/(s:ℝ)) + Transfer95.E N := by
  rw [subtotal hn]
  refine le_trans ?_ (weighted hn he (ready hn hk))
  have hh : (∑ s ∈ rowset N k, f N s * sumRow N s) =
      ∑ x ∈ region (rowset N k) (Transfer95.P N) N, f N x.1 * test N x := by
    rw [← show (∑ s ∈ rowset N k, ∑ x ∈ region {s} (Transfer95.P N) N, f N x.1 * test N x) =
        ∑ x ∈ region (rowset N k) (Transfer95.P N) N, f N x.1 * test N x by
      simpa using Clip94.fibers N (rowset N k) (Transfer95.P N) (fun _ ↦ True) (fun x ↦ f N x.1 * test N x)]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sumRow,mul_sum]
    exact sum_congr rfl fun x hx ↦ by rw [mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  rw [hh]
  apply sum_le_sum_of_injOn pair
  · intro x hx y hy h
    have e₁ : co x = co y := congrArg Prod.fst h
    have e₂ : x.2 = y.2 := congrArg Prod.snd h
    have e : x.1 = y.1 := (factor hn hx).1.symm.trans
      ((congrArg₂ (· * ·) e₁ e₂).trans (factor hn hy).1)
    exact Sigma.ext e (heq_of_eq e₂)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨e,h,_⟩ := factor hn hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem co hx,h⟩,
      e.trans_le (data hn (mem_sigma.mp hx).1).2.1.le⟩
  · intro x hx
    obtain ⟨e,h,_⟩ := factor hn hx
    have hm := (mem_sigma.mp hx).1
    have hg : test N (pair x) = 1 := by
      simp only [test,B90N03.test,siftInd,C86N05.rem,pair,e]
      exact ite_eq_left (guarded hn hm)
    rw [hg,mul_one]
    obtain ⟨hu,hv,_⟩ := data hn hm
    have ho : 0 < co x := Nat.pos_of_ne_zero fun hz ↦ by rw [hz,zero_mul] at e; omega
    have hl : (x.2:ℝ) ≤ N / (co x:ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr ho),mul_comm]
      exact_mod_cast e.trans_le hv.le
    exact div_le_div_of_nonneg_right (log_le_log
      (Nat.cast_pos.mpr (mem_filter.mp h).2.1.pos) hl) (log_natCast_nonneg N)
  · intro x hx _
    have hs := (mem_product.mp (mem_filter.mp hx).1).1
    exact mul_nonneg (row hn (ready hn hk) hs).1 (nn _ _)

#print axioms bound
end Article169.Switch95
