import Exact65

/-! All slack from row deletion is the observed value of the omitted positive
rows. The three regroupings cost exactly zero, even on repeated labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Ledger65
open Tables Sift Book52 R64A15
open private Article169.Rows64.centered Article169.Rows64.split Article169.Rows64.shift_eq from Rows64
variable {N : ℕ}

def restored (N : ℕ) (r : Row) : ℝ := if merged r then 0 else obs N r
def refund (N : ℕ) (six : Bool) := Book52.total (restored N) (dropped six) / 10^7

theorem row_exact {r : Row} (six : Bool) (hr : r ∈ dropped six) (N : ℕ) :
    carry N r + (shift r : ℝ) * (H N / Budget.den) + restored N r = marginAt N r := by
  obtain ⟨ha,_⟩ := List.mem_filter.mp hr
  by_cases hm : merged r = true
  · simpa only [carry,shift,restored,hm,ite_true,add_zero] using Exact65.exact_paid ha hm N
  simp [carry,shift,restored,hm,marginAt]
  ring

theorem block_exact (six : Bool) (N : ℕ) :
    Book52.total (carry N) (dropped six) + (credit six : ℝ) * (H N / Budget.den) +
      Book52.total (restored N) (dropped six) = Book52.total (marginAt N) (dropped six) := by
  rw [← shift_cert,unitsAt,Int.cast_list_sum,List.map_map]
  simp only [Function.comp_def,Int.cast_mul,Int.cast_natCast]
  unfold Book52.total
  rw [← List.sum_map_mul_right,← List.sum_map_add,← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [mul_assoc,← mul_add,← mul_add,row_exact six hr N]

theorem marked_exact (N : ℕ) (six : Bool) :
    Book52.total (marginAt N) (marked.filter (keep six)) + Book52.total (carry N) (dropped six) +
      (unitsAt (target six) marked:ℝ) * (H N / Budget.den) +
      Book52.total (restored N) (dropped six) = Book52.total (obs N) marked := by
  rw [Article169.Rows64.centered,Article169.Rows64.split marked six (marginAt N),
    ← Article169.Rows64.shift_eq,Int.cast_add,add_mul]
  have h := block_exact six N
  unfold dropped at *
  linarith only [h]

theorem sieve_exact (N : ℕ) (six : Bool) :
    Budget64.S N = (R - 18 * feeR six) * H N - Rows64.deficit N six + refund N six := by
  rw [budget, Budget64.S, ledger]
  unfold Rows64.deficit refund
  have h := marked_exact N six
  unfold Budget.den at h ⊢
  linarith only [h]

theorem refund_nonneg (N : ℕ) (six : Bool) : 0 ≤ refund N six := by
  linarith only [Rows64.signed_bound N six,sieve_exact N six]

theorem invariant (N : ℕ) (six : Bool) :
    Credit65.cap six * H N - Credit65.debit N six + refund N six =
      Budget64.S N - Sharp54.bill N -
      (R - P - A - 18 * badCost - 18 / 25000 + 181 / 10^100) * H N := by
  unfold Credit65.cap Credit65.debit Sharp54.bill
  rw [sieve_exact N six]
  ring

theorem balance (hn : threshold ≤ N) (six : Bool) :
    (3439258:ℝ)/10^12 * H N +
      (Credit65.cap six * H N - Credit65.debit N six + refund N six) / 18 < (D b170 N:ℝ) := by
  rw [invariant]
  refine lt_of_lt_of_le ?_ (Sharp54.account hn)
  unfold Budget64.S Sharp54.bill
  linarith only [mul_lt_mul_of_pos_right margin.1 (P13.hpos (above hn))]

def Paid (N : ℕ) := Credit65.debit N false ≤ Credit65.cap false * H N + refund N false

theorem paid_iff (N : ℕ) (six : Bool) :
    Paid N ↔ Credit65.debit N six ≤ Credit65.cap six * H N + refund N six := by
  unfold Paid
  constructor <;> intro h <;> linarith only [h,invariant N false,invariant N six]

theorem count (hn : threshold ≤ N) (h : Paid N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Paid at h
  linarith only [h,balance hn false]

theorem statement (h : ∀ n : ℕ, Even n → threshold ≤ n → Paid n) : Statement312 :=
  fun n he hn => count hn (h n he hn)

theorem integer (h : ∀ n : ℕ, Even n → threshold ≤ n → Paid n)
    (n : ℕ) (he : Even n) (hn : E 7 14000 ≤ n) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      n = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (statement h) n he hn

#print axioms row_exact
#print axioms block_exact
#print axioms marked_exact
#print axioms sieve_exact
#print axioms refund_nonneg
#print axioms invariant
#print axioms balance
#print axioms paid_iff
#print axioms count
#print axioms statement
#print axioms integer
end Article169.Ledger65
