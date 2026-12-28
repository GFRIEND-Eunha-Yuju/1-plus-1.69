import Ceiling94

/-! Remove all square divisors using a telescoping majorant.
The remaining composite contribution is a sum of five counts of distinct
integers, grouped by the exact number of different prime factors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Square94
open Finset Real
open Distinct94 (accepted composites)
variable {N : ℕ}

def cut (N : ℕ) := (N:ℝ)^(0.16666666666666666666:ℝ)
def repeated (N : ℕ) := (accepted N).filter fun m ↦ ¬Squarefree m
def simple (N : ℕ) := (accepted N).filter Squarefree
def rest (N : ℕ) := (composites N).filter Squarefree
def part (N k : ℕ) := (rest N).filter fun m ↦ m.primeFactorsList.length = k

theorem composite {m : ℕ} (h : m ∈ repeated N) : ¬m.Prime := by
  intro hp
  apply (mem_filter.mp h).2
  rw [Nat.squarefree_iff_nodup_primeFactorsList hp.ne_zero,Nat.primeFactorsList_prime hp]
  simp

theorem divisors (hn : threshold ≤ N) {m : ℕ} (hm : m ∈ repeated N) :
    1 < m ∧ m < N ∧ ∃ p ∈ Ico ⌊cut N⌋₊ N, p*p ∣ m := by
  have h := composite hm
  obtain ⟨ha,hb⟩ := mem_filter.mp hm
  obtain ⟨hl,_,hx⟩ := Distinct94.shape hn ha
  obtain ⟨hp,_,hz⟩ := hx.resolve_left h
  rw [Nat.squarefree_iff_prime_squarefree] at hb
  push Not at hb
  obtain ⟨p,hp',hd⟩ := hb
  have hd' : p ∣ m := dvd_trans (dvd_mul_right p p) hd
  have hy : cut N ≤ (p:ℝ) :=
    hz p ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hp',hd'⟩)
  exact ⟨hp,hl,p,mem_Ico.mpr ⟨Nat.cast_le (α:=ℝ) |>.mp
    ((Nat.floor_le (by unfold cut; positivity)).trans hy),
    (Nat.le_of_dvd (by omega) hd').trans_lt hl⟩,hd⟩

theorem union_bound (hn : threshold ≤ N) :
    ((repeated N).card:ℝ) ≤ ∑ p ∈ Ico ⌊cut N⌋₊ N, (N:ℝ)/((p:ℝ)*p) := by
  let s (p : ℕ) := (range N).filter fun e ↦ p*p ∣ e+1
  have h : (repeated N).card ≤ ((Ico ⌊cut N⌋₊ N).biUnion s).card := by
    apply card_le_card_of_injOn (fun m ↦ m-1)
    · intro m hm
      obtain ⟨hp,hl,p,hy,hd⟩ := divisors hn hm
      exact mem_biUnion.mpr ⟨p,hy,mem_filter.mpr ⟨mem_range.mpr (show m-1 < N by omega),
        by rw [Nat.sub_add_cancel hp.le]; exact hd⟩⟩
    intro m hm n hn' h
    have ha := (divisors hn hm).1
    have hb := (divisors hn hn').1
    change m-1 = n-1 at h
    omega
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (h.trans card_biUnion_le)
  rw [Nat.cast_sum] at hu
  refine hu.trans (sum_le_sum fun p _ ↦ ?_)
  unfold s
  rw [Nat.card_multiples,← Nat.cast_mul]
  exact Nat.cast_div_le

theorem telescoping {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ N) :
    (∑ p ∈ Ico k N, (N:ℝ)/((p:ℝ)*p)) ≤ 2*N/k := by
  have h : (∑ p ∈ Ico k N, (N:ℝ)/((p:ℝ)*p)) ≤
      ∑ p ∈ Ico k N, ((-(2*(N:ℝ))/((p+1:ℕ):ℝ)) - (-(2*(N:ℝ))/p)) := by
    refine sum_le_sum fun p hp ↦ ?_
    have hu : (1:ℝ) ≤ p := by exact_mod_cast hk.trans (mem_Ico.mp hp).1
    have ht : (0:ℝ) < p := zero_lt_one.trans_le hu
    push_cast
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) N)]
  rw [sum_Ico_sub (fun i : ℕ ↦ -(2*(N:ℝ))/i) hle] at h
  rw [neg_div,neg_div,sub_neg_eq_add] at h
  exact h.trans (add_le_of_nonpos_left (neg_nonpos.mpr (by positivity)))

theorem tiny (hn : threshold ≤ N) :
    ((repeated N).card:ℝ) ≤ H N / 10^150 := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have hp := zero_lt_one.trans hN
  have hc : 1 ≤ cut N := one_le_rpow hN.le (by norm_num)
  have hk : 1 ≤ ⌊cut N⌋₊ := Nat.floor_pos.mpr hc
  have hle : ⌊cut N⌋₊ ≤ N := Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le
    (zero_le_one.trans hc)).trans ((rpow_le_rpow_of_exponent_le hN.le
      (by norm_num : (0.16666666666666666666:ℝ) ≤ 1)).trans_eq (rpow_one _)))
  have hu : cut N ≤ 2 * (⌊cut N⌋₊:ℝ) := by
    linarith only [Nat.lt_floor_add_one (cut N),(show (1:ℝ) ≤ ⌊cut N⌋₊ by exact_mod_cast hk)]
  have h : 2*(N:ℝ)/(⌊cut N⌋₊:ℝ) ≤ 4*(N:ℝ)/cut N := by
    rw [div_le_div_iff₀ (by exact_mod_cast hk : (0:ℝ) < ⌊cut N⌋₊) (zero_lt_one.trans_le hc)]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le]
  refine ((union_bound hn).trans ((telescoping hk hle).trans h)).trans
    (le_trans ?_ (Sector.tiny_bound hn))
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  unfold cut
  rw [← log_le_log_iff (by positivity) ht,log_div (by positivity) (by positivity),
    log_mul (by norm_num) hp.ne',log_rpow hp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),Grid80.tall hn,
    D89N06.tiny_log_fine hn]

theorem count (hn : threshold ≤ N) (he : Even N) :
    6.9467771127926388861498 * H N + Composite94.saved N + A94N19.gain N / 2 <
      ((simple N).card:ℝ) := by
  have h : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have ht := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at ht
  linarith only [ht,Distinct94.many hn he,tiny hn,P13.hpos (above hn)]

theorem pieces (hn : threshold ≤ N) :
    ((rest N).card:ℝ) = ∑ k ∈ Icc 2 6, ((part N k).card:ℝ) := by
  have h : Set.MapsTo (fun m : ℕ ↦ m.primeFactorsList.length) (rest N : Set ℕ) (Icc 2 6 : Finset ℕ) := by
    intro m hm
    obtain ⟨h,hp⟩ := mem_filter.mp (mem_filter.mp hm).1
    exact ((Distinct94.shape hn h).2.2.resolve_left hp).2.1
  rw [← Nat.cast_sum]
  exact congrArg (Nat.cast (R:=ℝ)) (card_eq_sum_card_fiberwise h)

def limit (N : ℕ) := 6.9467736735346388861498 * H N + Composite94.credit N / 2

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - (rest N).card) < (D b170 N:ℝ) := by
  have h : (composites N).card ≤ (rest N).card + (repeated N).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    by_cases hs : Squarefree m
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hs⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hm).1,hs⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add] at hc
  have ht := Distinct94.margin hn he
  unfold limit Distinct94.limit at *
  linarith only [ht,hc,tiny hn,P13.hpos (above hn)]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    (∑ k ∈ Icc 2 6, ((part N k).card:ℝ)) ≤ limit N) : Statement312 := by
  intro N he hn
  have hu := h N he hn
  rw [← pieces hn] at hu
  linarith only [margin hn he,hu]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ S : Finset ℕ, 6.9467771127926388861498 * GoldbachBelowTwo.H N < (S.card:ℝ) ∧
      ∀ m ∈ S, m < N ∧ Squarefree m ∧
        (∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-m = r*q ∧
          (r:ℝ) ≤ (q:ℝ)^GoldbachBelowTwo.b170) ∧
        (m.Prime ∨ (1 < m ∧ m.primeFactorsList.length ∈ Icc 2 6 ∧
          ∀ p ∈ m.primeFactorsList, (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (p:ℝ))) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨simple N,by linarith only [count hn he,Composite94.saved_nn N,A94N19.gain_nn hn he],?_⟩
  intro m hm
  obtain ⟨hm,hs⟩ := mem_filter.mp hm
  obtain ⟨hl,hb,hp⟩ := Distinct94.shape hn hm
  exact ⟨hl,hs,hb,hp⟩

theorem window (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    limit N < ∑ k ∈ Icc 2 6, ((part N k).card:ℝ) ∧
    (∑ k ∈ Icc 2 6, ((part N k).card:ℝ)) <
      10.02208089270747445248 * H N - Ceiling94.refund N := by
  rw [← pieces hn]
  exact ⟨by linarith only [margin hn he,hd],lt_of_le_of_lt
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (Ceiling94.interval hn he hd).2⟩

#print axioms tiny
#print axioms count
#print axioms pieces
#print axioms margin
#print axioms article
#print axioms explicit
#print axioms window
end Article169.Square94
