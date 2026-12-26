import Route60.Pool60

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
open scoped Classical

namespace Article169.BQ21

open Article169
open Article169.Pool60
open Article169.Sift

/-- The checked positive lower bound for the pooled joint mass. -/
theorem joint_mass_pos {N : ℕ}
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0 < Sift.sumAP N (Sift.small N ordinary) (Joint.combined N) := by
  have h := Pool60.lower hn he hb
  have hp := P13.hpos (above hn)
  linarith

/-- The corresponding checked pooled estimate at the R60 error parameter. -/
theorem pooled_185744223 {N : ℕ}
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.85744223 :=
  Pool60.pooled hn he hb

/-- The two checked consequences are available together under the same
uniformity hypothesis. -/
theorem joint_mass_pos_and_pooled {N : ℕ}
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0 < Sift.sumAP N (Sift.small N ordinary) (Joint.combined N) ∧
      Joint.Pooled N 1.85744223 :=
  ⟨joint_mass_pos hn he hb, pooled_185744223 hn he hb⟩

end Article169.BQ21
