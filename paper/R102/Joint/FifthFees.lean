import A101N07
import Article169.Z18

/-! Certificate to distinguish the four-low-factor support within rank five. -/
namespace Article169.FifthFees
open A99N04 (lowKey)
def fee (i : ℕ) : ℕ :=
  [10188680,12452831,14842768,16698114,11037736,9056604,2264152].getD i 0
def test (s : List ℕ) : Bool :=
  let t := lowKey s
  let v := A99N04.eval t
  if v ≤ 2 then true else
    decide (t.length = 4 ∧ v ≤ 57169811 ∧ v ≤ ((s.map fee).sum : ℤ))
def Checked : Prop := (Z18.labels 5).all test = true
end Article169.FifthFees
