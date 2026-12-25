import Article169.Exceptions
import Article169.Ranks
import Article169.Q03

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
namespace Article169.Angle
open Tables Exceptions

def p (i : ℕ) : ℝ := (numerators.getD i 0 : ℝ) / common
def a (i : ℕ) : ℝ :=
  (((penalties.zipWith (· * ·) markerPrices).getD i 0 : ℕ) : ℝ) / (markerScale * (10:ℝ)^7)

private theorem array_sum (xs : List ℕ) :
    ∑ i ∈ Finset.range xs.length, (xs.getD i 0:ℝ) = (xs.sum:ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Finset.sum_range_succ',List.sum_cons,Nat.cast_add]
    simpa [List.getD, add_comm] using congrArg (fun y : ℝ => y + x) ih

theorem p_sum : ∑ i ∈ Finset.range 12, p i = P := by
  unfold p
  rw [← Finset.sum_div, ← dimensions.2.2.1, array_sum]
  norm_num [numerators,common,P]

theorem a_sum : ∑ i ∈ Finset.range 20, a i = A := by
  have e : (penalties.zipWith (· * ·) markerPrices).length = 20 := by decide +kernel
  unfold a
  rw [← Finset.sum_div, ← e, array_sum]
  have h : (((penalties.zipWith (· * ·) markerPrices).sum:ℕ):ℝ) *
      1000000000000000000000 = 1145352555484476613653 * (markerScale:ℝ) * 10^7 := by
    have u := congrArg (fun x : ℕ => (x:ℝ)) marker_sum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at u
    exact u
  rw [div_eq_iff (by norm_num [markerScale])]
  unfold A
  linarith only [h]

private theorem amp : (rows.map Row.amp).sum = 7203093156 := by decide +kernel

theorem uniform {N : ℕ} (hn : 4 ≤ N) {p : ℕ} (hp : p ∈ primes N) :
    W N (N-p) ≤ 10^7 := by
  have h : ∀ xs : List Row, (∀ r ∈ xs, r ∈ rows) →
      account N (N-p) xs ≤ 650 * ((xs.map Row.amp).sum:ℝ) := by
    intro xs
    induction xs with
    | nil => simp [account]
    | cons r rs ih =>
      intro hr
      have hx := (le_abs_self _).trans (bound_per_term hn r (hr r List.mem_cons_self) p hp)
      have hk := ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))
      simp only [account,List.map_cons,List.sum_cons,Nat.cast_add] at hk ⊢
      linarith only [hk,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) r.amp)]
  have hx := h rows (fun _ h => h)
  rw [amp] at hx
  rw [raw]
  norm_num only [Nat.cast_ofNat] at hx
  linarith only [hx]

def live (N : ℕ) : Finset ℕ :=
  (clean N).filter (fun p => rough N (N-p) ∧ ¬ Two (N-p))

theorem clean_loss {N : ℕ} (hn : threshold ≤ N) :
    loss N (W N) ≤ (∑ p ∈ live N, max (W N (N-p)) 0) + H N / 10^100 := by
  let f : ℕ → ℝ := fun p => if ¬ Two (N-p) then max (W N (N-p)) 0 else 0
  have hb (p : ℕ) (hp : p ∈ primes N) : |f p| ≤ 10^7 := by
    unfold f
    split
    · rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (uniform (le_trans tower_facts.2.1 hn) hp) (by norm_num)
    · norm_num
  have h := (le_abs_self _).trans (clean_error hn f hb)
  have he : ∑ p ∈ clean N, f p = ∑ p ∈ live N, max (W N (N-p)) 0 := by
    unfold live
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro p _
    by_cases h : rough N (N-p)
    · simp [f,h]
    · simp [f,h,W]
  rw [← he, loss, Finset.sum_filter]
  exact sub_le_iff_le_add'.mp h

def pay (d : ℕ → ℕ → ℝ) (m : ℕ) := ∑ i ∈ Finset.range 20, d i m
def reduced (N : ℕ) (d : ℕ → ℕ → ℝ) (i : ℕ) :=
  ∑ p ∈ (live N).filter (fun p => (N-p).primeFactorsList.length = i),
    max (W N (N-p) - pay d (N-p)) 0

theorem split {N : ℕ} (hn : threshold ≤ N) (d : ℕ → ℕ → ℝ)
    (hd : ∀ i < 20, ∀ m, 0 ≤ d i m) :
    loss N (W N) ≤ (∑ i ∈ Finset.range 12, reduced N d i) +
    (∑ i ∈ Finset.range 20, ∑ p ∈ live N, d i (N-p)) + H N / 10^100 := by
  refine (clean_loss hn).trans (add_le_add_left ?_ _)
  have hpay : (∑ i ∈ Finset.range 20, ∑ p ∈ live N, d i (N-p)) =
      ∑ p ∈ live N, pay d (N-p) := Finset.sum_comm
  rw [hpay]
  simp only [reduced,Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro p hp
  obtain ⟨hc,hh,_⟩ := Finset.mem_filter.mp hp
  have hm := (Finset.mem_sdiff.mp hc).1
  obtain ⟨hnp,hp'⟩ := Finset.mem_filter.mp hm
  have hlt : N-p < N := Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 2) (above hn)) hp'.pos
  have hlen : (N-p).primeFactorsList.length < 12 :=
    Nat.lt_succ_of_le (Q05.rough_length (le_trans tower_facts.2.1 hn) hlt hh)
  have hpos : 0 ≤ pay d (N-p) :=
    Finset.sum_nonneg (fun i hi => hd i (Finset.mem_range.mp hi) _)
  simp only [Finset.sum_ite_eq,Finset.mem_range, hlen, ite_true]
  exact max_le (sub_le_iff_le_add.mp (le_max_left _ _)) (add_nonneg (le_max_right _ _) hpos)

def Input (N : ℕ) (e : ℝ) :=
  ∃ d : ℕ → ℕ → ℝ, (∀ i < 20, ∀ m, 0 ≤ d i m) ∧
  (∀ i < 12, reduced N d i ≤ (p i + e/2) * H N) ∧
  (∀ i < 20, (∑ p ∈ live N, d i (N-p)) ≤ (a i + e/2) * H N)

theorem angular {N : ℕ} (hn : threshold ≤ N) {e : ℝ} (he : 1/10^100 ≤ e)
    (h : Input N e) : Tables.Angular N e := by
  obtain ⟨d,hpos,hr,ha⟩ := h
  have r := Finset.sum_le_sum (s := Finset.range 12) (fun i hi => hr i (Finset.mem_range.mp hi))
  have a' := Finset.sum_le_sum (s := Finset.range 20) (fun i hi => ha i (Finset.mem_range.mp hi))
  rw [← Finset.sum_mul,Finset.sum_add_distrib,p_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at r
  rw [← Finset.sum_mul,Finset.sum_add_distrib,a_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a'
  have hH := P13.hpos (above hn)
  unfold Tables.Angular
  norm_num only [Nat.cast_ofNat] at r a'
  linarith only [r,a',split hn d hpos,mul_le_mul_of_nonneg_right he hH.le,hH]
end Article169.Angle
