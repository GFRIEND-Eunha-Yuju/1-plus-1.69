import Article169.Weight
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.Tables

def term (N m : ℕ) (r : Row) : ℝ :=
  if rough N m then (incidence (queries (marks N m)) r : ℝ) else 0

def account (N m : ℕ) (xs : List Row) : ℝ :=
  (xs.map (fun r => (r.amp:ℝ) * term N m r)).sum

def rowSum (N : ℕ) (r : Row) : ℝ := ∑ p ∈ primes N, term N (N-p) r
def error (d : Row → ℝ) (xs : List Row) : ℝ := (xs.map fun r => (r.amp:ℝ) * d r).sum

theorem raw (N m : ℕ) : W N m = account N m rows / 10^7 := by
  unfold W account term units
  by_cases h : rough N m
  · simp only [h, ite_true, Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul,
      Int.cast_natCast]
  · simp [h]

theorem linear (N : ℕ) :
    signed N (W N) = (∑ p ∈ primes N, account N (N-p) rows) / 10^7 := by
  unfold signed
  simp only [raw, Finset.sum_div]

theorem row_bound (N : ℕ) (d : Row → ℝ) (xs : List Row)
    (hr : ∀ r ∈ xs, ((r.price:ℝ)/70000000000000000 - d r) * H N ≤ rowSum N r) :
    ((value xs:ℝ)/70000000000000000 - error d xs) * H N ≤
      ∑ p ∈ primes N, account N (N-p) xs := by
  induction xs with
  | nil => simp [account,error,value]
  | cons r rs ih =>
    have h := mul_le_mul_of_nonneg_left (hr r List.mem_cons_self)
      (show (0:ℝ) ≤ r.amp by positivity)
    have k := ih (fun t ht => hr t (List.mem_cons_of_mem _ ht))
    have h1 : value (r::rs) = (r.amp:ℤ)*r.price + value rs := by simp [value]
    have h2 : error d (r::rs) = (r.amp:ℝ)*d r + error d rs := by simp [error]
    have h3 : ∀ m, account N m (r::rs) = (r.amp:ℝ)*term N m r + account N m rs := by
      intro m
      simp [account]
    rw [h1, h2, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold rowSum at h
    linarith only [h,k]

theorem ledger_bound (N : ℕ) (hH : 0 < H N) (d : Row → ℝ) (er : ℝ)
    (hr : ∀ r ∈ rows, ((r.price:ℝ)/70000000000000000 - d r) * H N ≤ rowSum N r)
    (hd : error d rows ≤ 18 * 10^7 * er) :
    (R - 18*er) * H N ≤ signed N (W N) := by
  have h := row_bound N d rows hr
  rw [total] at h
  rw [linear]
  unfold R
  norm_num only [Int.cast_ofNat] at h
  linarith only [h, mul_le_mul_of_nonneg_right hd hH.le]

/-- Fixed row signs and band positions. No cap, count, or positivity premise. -/
def RowEstimates (N : ℕ) (er : ℝ) := ∃ d : Row → ℝ,
  (∀ r ∈ rows, ((r.price:ℝ)/70000000000000000 - d r) * H N ≤ rowSum N r) ∧
  error d rows ≤ 18 * 10^7 * er

def Angular (N : ℕ) (ep : ℝ) := loss N (W N) ≤ (P + A + 18*ep) * H N
def Excluded (N : ℕ) (eb : ℝ) := (B b170 N:ℝ) ≤ (badCost + eb) * H N

def AnalyticInput := ∀ N : ℕ, Even N → E 7 14000 ≤ N →
  ∃ er ep eb : ℝ, RowEstimates N er ∧ Angular N ep ∧ Excluded N eb ∧ er + ep + eb ≤ fee

theorem assembly (h : AnalyticInput) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ er ep eb : ℝ, Estimates N (W N) er ep eb := by
  obtain ⟨er,ep,eb,⟨d,hr,hd⟩,hp,hb,hf⟩ := h N he hn
  exact ⟨er,ep,eb,cap N,ledger_bound N (P13.hpos (above hn)) d er hr hd,hp,hb,hf⟩

theorem article312 (h : AnalyticInput) : Statement312 := by
  apply main_of_estimates
  exact fun N he hn => ⟨W N, assembly h N he hn⟩

theorem sharp (h : AnalyticInput) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    (3439258728378:ℝ)/10^18 * H N < (D b170 N:ℝ) := by
  obtain ⟨er,ep,eb,e⟩ := assembly h N he hn
  apply transfer N (W N) (R-18*er) (P+A) (18*ep) 0 (badCost+eb) _
    (P13.hpos (above hn)) e.cap e.rows e.positive e.excluded le_rfl
  have hfee : fee < 1/25000 := P15.fee
  have hk : (3439258728378:ℝ)/10^18 < (R-P-A)/18 - 1/25000 - badCost := by
    unfold R P A badCost
    rw [P15.prelog]
    exact P14.sharp_lower
  linarith only [hk,e.errors,hfee]

end Article169.Tables
