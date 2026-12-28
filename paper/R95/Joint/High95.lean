import Cases95

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.High95
open private Article169.A94N20.eps from A94N20
variable {N : ℕ}

theorem four (hn : threshold ≤ N) (he : Even N) :
    ((Square94.part N 4).card:ℝ) < 0.7324088078302377425 * H N := by
  apply Cases95.apply_price hn he (k:=3) (by decide) (by norm_num [Cases95.width,A95N05.a]) 16
  norm_num [Geometric95.cap,Geometric95.budget,Moment95.scale,Article169.A94N20.eps,
    Cases95.width,A95N05.a]
#print axioms four

theorem five (hn : threshold ≤ N) (he : Even N) :
    ((Square94.part N 5).card:ℝ) < 0.0077881199437799373 * H N := by
  apply Cases95.apply_price hn he (k:=4) (by decide) (by norm_num [Cases95.width,A95N05.a]) 12
  norm_num [Geometric95.cap,Geometric95.budget,Moment95.scale,Article169.A94N20.eps,
    Cases95.width,A95N05.a]
#print axioms five

theorem six (hn : threshold ≤ N) (he : Even N) :
    ((Square94.part N 6).card:ℝ) < 0.000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000443 * H N := by
  apply Cases95.apply_price hn he (k:=5) (by decide) (by norm_num [Cases95.width,A95N05.a]) 2
  norm_num [Geometric95.cap,Geometric95.budget,Moment95.scale,Article169.A94N20.eps,
    Cases95.width,A95N05.a]
#print axioms six
end Article169.High95
