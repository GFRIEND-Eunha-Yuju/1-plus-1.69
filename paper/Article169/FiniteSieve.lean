import Article169.Bonferroni
import Article169.OffDiagonal
import Article169.Angle
import Article169.Q04
import Article169.Q14

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
namespace Article169.FiniteSieve
open Tables Budget Sift Bonferroni OffDiagonal

/-- A choice of depth may be different on each marked row. -/
def price (N : ℕ) (k : Row → ℕ) (r : Row) :=
  lower N ordinary (k r) (weight N r) - H N / 10^100
def book (N : ℕ) (k : Row → ℕ) (xs : List Row) :=
  (xs.map fun r => (r.amp:ℝ) * price N k r).sum

theorem book_bound {N : ℕ} (hn : threshold ≤ N) (k : Row → ℕ) (xs : List Row)
    (sub : ∀ r ∈ xs, r ∈ rows) :
    book N k xs ≤ ∑ p ∈ primes N, account N (N-p) xs := by
  induction xs with
  | nil => simp [book,account]
  | cons r rs ih =>
    have h := mul_le_mul_of_nonneg_left
      (per_row hn r (sub r List.mem_cons_self) (k r)) (Nat.cast_nonneg (α:=ℝ) r.amp)
    have t := ih fun i hi => sub i (List.mem_cons_of_mem _ hi)
    simp only [book,price,List.map_cons,List.sum_cons,account,
      Finset.sum_add_distrib,← Finset.mul_sum] at t ⊢
    exact add_le_add h t

/-- An unconditional numerical inequality, possibly nonpositive.
Strict positivity needs bounds on the input sums. -/
theorem finite_lower {N : ℕ} (hn : threshold ≤ N) (k : Row → ℕ) :
    (book N k rows / 10^7 - loss N (W N)) / 18 -
      (count N:ℝ) - H N / 10^99 ≤ (D b170 N:ℝ) := by
  have h := signed_to_count N (W N) (cap N)
  rw [linear] at h
  linarith only [h,book_bound hn k rows (fun _ h => h),(sandwich hn).2]

/-- These are the remaining lower estimates for the two ordinary
rough cutoffs and the active signed, marked rows. -/
def RowsAt (skip : Bool) (N : ℕ) :=
  (∃ i : ℕ, (mainPrice - toll) * H N ≤ lower N ordinary i (fun _ => 1)) ∧
  (∃ j : ℕ, (nextPrice - toll) * H N ≤ lower N shifted j (fun _ => 1)) ∧
  (∀ r ∈ rows, active skip r → ∃ k : ℕ,
    ((r.price:ℝ) / den - 329/10^9) * H N ≤ lower N ordinary k (weight N r))

theorem pay_rows {N : ℕ} (hn : threshold ≤ N) {skip : Bool} (h : RowsAt skip N) :
    RowEstimates N (reserve skip) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,hm⟩ := h
  have hp := P13.hpos (above hn)
  refine row_result hp skip ?_ ?_ ?_
  · exact hi.trans ((lower_le N ordinary i _).trans (root_le N ordinary))
  · exact hj.trans ((lower_le N shifted j _).trans (root_le N shifted))
  · intro r hr ha
    obtain ⟨k,hk⟩ := hm r hr ha
    have ht : toll = 330/10^9 := by norm_num [toll,den]
    rw [ht]
    linarith only [hk,per_row hn r hr k,hp]

def angularFee (skip : Bool) : ℝ := if skip then 5/10^6 else 1/10^5
def exclusionFee (skip : Bool) : ℝ := if skip then 4/10^6 else 1/10^5

theorem budget (skip : Bool) :
    reserve skip + angularFee skip + (exclusionFee skip + 1/10^99) ≤ 1/25000 := by
  cases skip
  · have h := standard_fees
    have h' : fee < 1/25000 := P15.fee
    simp only [angularFee,exclusionFee,Bool.false_eq_true,ite_false]
    linarith only [h,h']
  · simp only [angularFee,exclusionFee,ite_true]
    linarith only [reduced_fees]

private theorem arithmetic (x y z r p a b c : ℝ) (h : x+y+z ≤ 1/25000)
    (hm : c < (r-p-a)/18 - 1/25000 - b) :
    c < (r-18*x-(p+a)-18*y)/18 - 0 - (b+z) := by
  linarith only [h,hm]

/-- Exactly three analytic inputs. No row-error allocation argument. -/
structure At (skip : Bool) (N : ℕ) : Prop where
  marks : RowsAt skip N
  angular : Angle.Input N (angularFee skip)
  offDiagonal : (count N:ℝ) ≤ (badCost + exclusionFee skip) * H N

theorem count_of_three {N : ℕ} (hn : threshold ≤ N) {skip : Bool} (h : At skip N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  obtain ⟨d,hr,hd⟩ := pay_rows hn h.marks
  have hs := ledger_bound N hp d _ hr hd
  have ha := Angle.angular hn (by cases skip <;> norm_num [angularFee]) h.angular
  have he := OffDiagonal.excluded hn h.offDiagonal
  apply transfer N (W N) (R - 18*reserve skip) (P+A) (18*angularFee skip) 0
    (badCost+(exclusionFee skip+1/10^99)) _ hp (cap N) hs ha he le_rfl
  exact arithmetic (reserve skip) (angularFee skip) (exclusionFee skip+1/10^99)
    R P A badCost (3439258/10^12) (budget skip) margin.1

theorem article (h : ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ skip : Bool, At skip N) :
    Statement312 := by
  intro N he hn
  obtain ⟨skip,h'⟩ := h N he hn
  exact count_of_three hn h'

theorem exponent (h : ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ skip : Bool, At skip N)
    (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (article h) N he hn

end Article169.FiniteSieve
