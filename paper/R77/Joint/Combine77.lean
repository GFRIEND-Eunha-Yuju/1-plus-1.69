import Overlap77
import A77N18
import A77N13
import A77N11

/-! Use the two side labels at their individual weights in both counts.
The same three-factor sum occurs in two inequalities with opposite signs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.Combine77
open Finset Sift Base57 Charge55
open private Article169.A77N18.errors Article169.A77N18.split from A77N18
variable {N : ℕ}

theorem joined (hn : threshold ≤ N) (he : Even N) :
    5.62840945640994 * H N + 5.61051175791704 * (H N / Real.log N) -
      57.497 * totalErr N - Short76.cost N - A77N18.net N <
      Clip76.mass N + ((Band59.short N).card:ℝ) + (80/89) * (A76N18.short N).card := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [A77N18.net_eq,Clip76.mass,div_eq_mul_inv _ (0.178:ℝ),show (0.178:ℝ)⁻¹ = 500/89 by norm_num]
  linarith only [A77N18.lower hn he,Article169.A77N18.errors hn he,Article169.A77N18.split hn,
    Clip76.clean_sum hn,Clip76.signed hn he,A77N13.before hn he,R71A10.explicit_sharp hn he,
    hp,ht,div_nonneg hp.le (Real.log_natCast_nonneg N)]

def other (N : ℕ) := Short76.cost N + (500/89) * due N + A77N18.net N -
    (500/89) * Overlap77.residue N

def priced (N : ℕ) := other N + (15/178) * (First77.owed N).card

theorem raw (hn : threshold ≤ N) (he : Even N) :
    5.62840945640994 * H N + 5.61051175791704 * (H N / Real.log N) -
      57.497 * totalErr N - other N - (OffDiagonal.count N:ℝ) +
      (15/178) * (Ledger77.lowerSide N).card < (D b170 N:ℝ) := by
  have h := Overlap77.combine hn
  unfold Clip76.burden at h
  unfold other
  linarith only [joined hn he,h]

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.69530640181888 * H N + 5.61051175791704 * (H N / Real.log N) -
      58.812 * totalErr N - priced N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold priced
  linarith only [raw hn he,First77.lower hn he,P13.hpos (above hn),ht]

def shortCost (N : ℕ) := Short76.cost N + (B76N18.single N).card - A77N11.refund N

theorem short (hn : threshold ≤ N) (he : Even N) :
    2.18222513690519142 * H N + 2.19153314387252282 * (H N / Real.log N) -
      (3592432402273/119878800000 + 1649/60) * totalErr N - shortCost N < (D b170 N:ℝ) := by
  have ht : ((Band59.short N).card:ℝ) + (A76N18.short N).card ≤ D b170 N := by
    exact_mod_cast A76N18.lower_count hn (show A76N18.index ≤ b170 by norm_num [A76N18.index,b170])
  unfold shortCost
  linarith only [ht,A77N13.short hn he,A77N11.short_single hn he]

def debit (N : ℕ) : ℝ :=
  14.8301887 * Short76.cost N +
  13.245283 * (((B76N18.single N).card:ℝ) - A77N11.refund N) +
  0.7924528 * (First77.owed N).card

theorem refund (hn : threshold ≤ N) (he : Even N) :
    30.529804176978996 * H N + 30.035886973990257 * (H N / Real.log N) -
      835.071 * totalErr N - debit N < Ledger77.refund N := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  unfold Ledger77.refund debit
  linarith only [A77N13.short hn he,A77N11.short_single hn he,First77.lower hn he,ht,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms count
#print axioms short
#print axioms refund
end Article169.Combine77
