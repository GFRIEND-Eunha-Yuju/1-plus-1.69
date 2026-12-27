import Close84
import Mixed84
import Price84
import Sieve84

set_option autoImplicit false
open Filter Article169

example : GoldbachBelowTwo.b170 = (349999:ℝ) / 500000 := rfl
example (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.699998 ∧ 66.58371991338459 * H N < Budget64.S N ∧
    Joint.Pooled N 1.542371076 ∧ Budget64.rowFee N < 1.542371076 :=
  Close84.rows N he hn

example (h : ∀ N : ℕ, Even N → threshold ≤ N → Close84.Remaining N) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  Close84.printed h

#print axioms Article169.Close84.rows
#print axioms Article169.Close84.margin
#print axioms Article169.Close84.lower
#print axioms Article169.Close84.simultaneous
#print axioms Article169.Close84.point
#print axioms Article169.Close84.sufficient
#print axioms Article169.Close84.printed
#print axioms Article169.Close84.public_point
#print axioms Article169.Close84.obstruction
#print axioms Article169.Mixed84.joint_error
#print axioms Article169.Price84.directional
#print axioms Article169.Sieve84.nonneg
#print axioms Article169.Sieve84.corrected
#print axioms Article169.Sieve84.regular
#print axioms Article169.Sieve84.paid
#print axioms Article169.Sieve84.signed
#print axioms Article169.Sieve84.positive
#print axioms Article169.Sieve84.improved
