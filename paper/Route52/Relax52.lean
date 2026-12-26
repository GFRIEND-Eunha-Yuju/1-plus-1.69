import Route52.Transfer52

/-! Three choices of tolerances. Prices and errors use integer units up to the
final comparison with H. The price column includes the signs of the marks. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Relax52
open Tables Sift Joint Book52 Transfer52
variable {N : ℕ}

inductive Strategy
  | standard
  | uniform
  | mixed
  deriving DecidableEq

def basic : Strategy → ℤ
  | .standard => 330
  | .uniform => 587
  | .mixed => 330

def ticks (s : Strategy) (r : Row) : ℤ :=
  if s == .mixed && r.before != r.price then 1250 else basic s

def quote (s : Strategy) (r : Row) : ℤ :=
  if s == .mixed && r.key == [6,7] then r.before else r.price

def units (s : Strategy) (r : Row) : ℤ := quote s r - ticks s r * 70000000
def amount : Strategy → ℤ
  | .standard => -88292276039817464120809030
  | .uniform => -88292401428059570030809030
  | .mixed => -88292403998201256974934030

def feeR : Strategy → ℝ
  | .standard => 13109 / 10^9
  | .uniform => 23317 / 10^9
  | .mixed => 23264 / 10^9

def main (s : Strategy) := Budget.mainPrice - (basic s:ℝ) / 10^9
def next (s : Strategy) := Budget.nextPrice - (basic s:ℝ) / 10^9

theorem cert (s : Strategy) : unitsAt (units s) marked = amount s := by
  cases s <;> decide +kernel

theorem budget (s : Strategy) :
    R-18*feeR s ≤ 12.6792453 * main s + 5.3207547 * next s +
      (unitsAt (units s) marked:ℝ)/Budget.den/10^7 := by
  rw [cert]
  cases s <;> norm_num [R,feeR,main,next,basic,Budget.mainPrice,Budget.nextPrice,
    Budget.den,amount]

def Bounds (s : Strategy) (N : ℕ) : Prop :=
  main s * H N ≤ sift N ordinary ∧ next s * H N ≤ sift N shifted ∧
  ∀ r ∈ marked, ((quote s r:ℝ) / Budget.den - (ticks s r:ℝ) / 10^9) * H N ≤ obs N r

theorem pooled (s : Strategy) (hn : threshold ≤ N) (h : Bounds s N) : Pooled N (feeR s) := by
  refine Book52.pooled N (P13.hpos (above hn)) (units s) _ _ _ h.1 h.2.1 ?_ (budget s)
  intro r hr
  have hx := h.2.2 r hr
  rw [units,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  unfold Budget.den at hx ⊢
  linarith only [hx]

def coef : Strategy → ℝ
  | .standard => 13663 / 10^9
  | .uniform => 34555 / 10^10
  | .mixed => 35085 / 10^10

theorem count (s : Strategy) (hn : threshold ≤ N) (hr : Bounds s N)
    (ha : Active N (5/10^6)) (hu : Pricing.Upper N (1/10^5)) :
    coef s * H N + (J07a.credit N + V17.saving N) / 18 < (D b170 N:ℝ) := by
  exact Transfer52.transfer hn (pooled s hn hr) (by norm_num) ha hu
    (by cases s <;> norm_num [coef,feeR])

theorem article (s : Strategy) (h : ∀ N, Even N → threshold ≤ N →
    Bounds s N ∧ Active N (5/10^6) ∧ Pricing.Upper N (1/10^5)) : Statement312 := by
  intro N he hn
  obtain ⟨hr,ha,hu⟩ := h N he hn
  have hc : (3439258:ℝ)/10^12 ≤ coef s := by cases s <;> norm_num [coef]
  linarith only [count s hn hr ha hu,J07a.credit_nonneg N,V17.saving_nonneg N,
    mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le]
end Article169.Relax52
