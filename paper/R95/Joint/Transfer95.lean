import Square94

/-! Switch the sieve onto an arbitrary set of rough cofactors.
Charge one uniform distribution error, even after weighting the rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.Transfer95
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A88N05 (region PrimeBand)
open A90N09.Joint (cutPrimes payment weight mass)
open Product86 (exceptionSet)
open private Article169.A93N12.prime_count from A93N12
variable {N : ℕ} {S : Finset ℕ}

def a : ℝ := 0.16666666666666666666
def P (N : ℕ) := (range (N+1)).filter fun (p : ℕ) ↦ p.Prime ∧ a * log N ≤ log p
def coeff : ℝ := 8.000000000000000016
def rate (N : ℕ) := coeff * (CN N / log N)
def E (N : ℕ) := H N / 10^241
def f (N s : ℕ) := log ((N:ℝ)/s) / log N
def test (N : ℕ) (x : ℕ × ℕ) := B90N03.test N x
def sumRow (N s : ℕ) :=
  ∑ x ∈ region {s} (P N) N, test N x
def cells (N s : ℕ) := ((region {s} (P N) N).card:ℝ)
def delta (N s : ℕ) := sumRow N s - rate N * cells N s

structure Ready (N : ℕ) (S : Finset ℕ) : Prop where
  range : S ⊆ Ioc (Product85.w N) N
  cop : ∀ s ∈ S, ∀ q, weight N q ≠ 0 → s.Coprime q
  size : ∀ s ∈ S, a * log N ≤ log ((N:ℝ)/s)

theorem primeBand (_hn : threshold ≤ N) : PrimeBand (P N) N := by
  constructor
  · intro p hp
    obtain ⟨h,pr,hl⟩ := mem_filter.mp hp
    exact ⟨pr,Nat.le_of_lt_succ (mem_range.mp h),
      (mul_le_mul_of_nonneg_right (by norm_num [a] : 0.166633 ≤ a) (log_natCast_nonneg N)).trans hl⟩
  intro r hr s hs t ht hrt hts
  obtain ⟨_,pr,hl⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_range.mpr (hts.trans_lt (mem_range.mp (mem_filter.mp hs).1)),
    ht,hl.trans (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr hrt))⟩

theorem nn (N : ℕ) (x : ℕ × ℕ) : 0 ≤ test N x := B90N03.test_nn _ _
theorem ready_sub {R : Finset ℕ} (h : Ready N S) (hs : R ⊆ S) : Ready N R :=
  ⟨hs.trans h.range,fun _ hx ↦ h.cop _ (hs hx),fun _ hx ↦ h.size _ (hs hx)⟩

theorem transfer (hn : threshold ≤ N) (he : Even N) (hs : Ready N S) :
    (∑ x ∈ region S (P N) N, test N x) ≤ rate N * (region S (P N) N).card + E N := by
  let T := P N
  have hc : A90N09.Joint.Flex.Compatible S T N := by
    intro q hq
    refine ⟨fun m hm ↦ hs.cop m hm q hq,?_⟩
    intro p hp
    obtain ⟨_,pr,hl⟩ := mem_filter.mp hp
    exact (A90N09.Joint.Flex.eligible hn pr hl).2 q hq
  have h : |(∑ x ∈ region S T N, payment N (weight N) x) -
      ∑ q ∈ A90N09.Joint.moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (A90N09.Joint.Flex.distribution S T hn (primeBand hn) hs.range hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP S T N q).card:ℝ) * weight N q - _| ≤ _
    rw [mul_comm _ (weight N q),← mul_sub,abs_mul]
  rw [A90N09.Joint.Flex.collect] at h
  have hm := A90N09.Joint.mass_bound hn he
  have hu : mass N + 8.000000000000000015 * (1/10^40) * CN N / log N ≤ rate N := by
    have hp : 0 ≤ CN N / log N :=
      div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg N)
    unfold rate coeff
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have z := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  rw [add_mul] at z
  have ht := sum_le_sum (s:=region S T N) fun x hx ↦ A90N09.Joint.Flex.dominates S T hn hx
  change (∑ x ∈ region S T N, test N x) ≤ _ at ht
  change (∑ x ∈ region S T N, test N x) ≤ rate N * (region S T N).card + H N / 10^241
  linarith only [z,ht,(abs_le.mp h).2,(abs_le.mp (A93N19.small_cost S T hn he)).2]

theorem total (N : ℕ) (S : Finset ℕ) :
    ∑ s ∈ S, sumRow N s = ∑ x ∈ region S (P N) N, test N x := by
  simpa [sumRow] using Clip94.fibers N S (P N) (fun _ ↦ True) (test N)

theorem weighted_error (hn : threshold ≤ N) (he : Even N) (hs : Ready N S)
    (g : ℕ → ℝ) (hg : ∀ s ∈ S, 0 ≤ g s ∧ g s ≤ 1) :
    ∑ s ∈ S, g s * delta N s ≤ E N := by
  let R := S.filter fun s ↦ 0 ≤ delta N s
  have hz : (∑ s ∈ S, g s * delta N s) ≤ ∑ s ∈ R, delta N s := by
    unfold R
    rw [sum_filter]
    refine sum_le_sum fun s h ↦ ?_
    split
    · exact mul_le_of_le_one_left (by assumption) (hg s h).2
    · exact mul_nonpos_of_nonneg_of_nonpos (hg s h).1 (le_of_not_ge (by assumption))
  have hh : ∑ s ∈ R, cells N s = ((region R (P N) N).card:ℝ) := by
    simpa [cells] using Clip94.fibers N R (P N) (fun _ ↦ True) (fun _ ↦ 1)
  refine hz.trans ?_
  unfold delta
  rw [sum_sub_distrib,total,← mul_sum,hh,sub_le_iff_le_add']
  exact transfer hn he (ready_sub hs (filter_subset _ _))

theorem row (hn : threshold ≤ N) (hs : Ready N S) {s : ℕ} (hx : s ∈ S) :
    0 ≤ f N s ∧ f N s ≤ 1 ∧
    f N s * cells N s ≤ 1.00000000000000000000000000000000001 * ((N:ℝ)/log N) * (1/(s:ℝ)) := by
  let T := (P N).filter fun p ↦ s*p ≤ N
  have eq : region {s} (P N) N = ({s} : Finset ℕ) ×ˢ T := by
    ext x
    simp only [region,T,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have ht : (0:ℝ) < s := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ioc.mp (hs.range hx)).1)
  have hz : 10^38 ≤ log ((N:ℝ)/s) := by
    have h := hs.size _ hx
    unfold a at h
    linarith only [h,Grid80.tall hn]
  have h2 : 2 ≤ (N:ℝ)/s := by
    linarith only [hz,log_le_sub_one_of_pos (div_pos hn' ht)]
  have hu := Article169.A93N12.prime_count h2 hz T (fun p hp ↦ by
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    refine ⟨(mem_filter.mp hp).2.1,(le_div_iff₀ ht).mpr ?_⟩
    rw [mul_comm]; exact_mod_cast hu)
  unfold f cells
  rw [eq,card_product,card_singleton,one_mul]
  refine ⟨div_nonneg (by linarith only [hz]) hl.le,(div_le_iff₀ hl).mpr ?_,?_⟩
  · rw [log_div hn'.ne' ht.ne',one_mul]
    exact sub_le_self _ (log_natCast_nonneg s)
  rw [div_mul_eq_mul_div,mul_comm (log _)]
  exact (div_le_div_of_nonneg_right hu hl.le).trans_eq (by ring)

theorem weighted (hn : threshold ≤ N) (he : Even N) (hs : Ready N S) :
    (∑ s ∈ S, f N s * sumRow N s) ≤
      8.000000000000000017 * H N * (∑ s ∈ S, 1/(s:ℝ)) + E N := by
  have h := weighted_error hn he hs (f N) (fun _ hx ↦ ⟨(row hn hs hx).1,(row hn hs hx).2.1⟩)
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hp : 0 ≤ rate N := by unfold rate coeff; positivity
  have hr := sum_le_sum (s:=S) fun _ hx ↦ mul_le_mul_of_nonneg_left (row hn hs hx).2.2 hp
  have hb : rate N * (1.00000000000000000000000000000000001 * ((N:ℝ)/log N)) ≤
      8.000000000000000017 * H N := by
    unfold rate coeff
    rw [show 8.000000000000000016 * (CN N / log N) *
        (1.00000000000000000000000000000000001 * ((N:ℝ)/log N)) =
        (8.000000000000000016 * 1.00000000000000000000000000000000001) * H N by unfold H; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le
  have hw : 0 ≤ ∑ s ∈ S, 1/(s:ℝ) := sum_nonneg fun _ _ ↦ by positivity
  simp only [delta,mul_sub,mul_left_comm (f N _) (rate N),sum_sub_distrib] at h
  rw [← mul_sum,← mul_sum,← mul_sum,← mul_assoc] at hr
  rw [← mul_sum] at h
  linarith only [h,hr,mul_le_mul_of_nonneg_right hb hw]

#print axioms weighted
end Article169.Transfer95
