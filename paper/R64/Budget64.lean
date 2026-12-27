import Pool64

/-! Eliminate all real fee witnesses at the actual signed sieve value.
In particular the exclusion fee has no sign constraint. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Budget64
open Sift Finset Bonferroni Angle Tables
variable {N : ℕ}

def S (N : ℕ) := sumAP N (small N ordinary) (Joint.combined N)
def price := Pricing.adjusted * Real.log (500000/349999)
def rowFee (N : ℕ) := (R - S N / H N) / 18
def edgeFee (N : ℕ) := (OffDiagonal.count N : ℝ) / H N - price
def balance (N : ℕ) := 1/25000 - 1/10^98 - rowFee N - edgeFee N

theorem exact_rows (hn : threshold ≤ N) (e : ℝ) :
    Joint.Pooled N e ↔ rowFee N ≤ e := by
  have hp := P13.hpos (above hn)
  have h : rowFee N ≤ e ↔ (R-18*e)*H N ≤ S N := by
    rw [← le_div_iff₀ hp]
    unfold rowFee
    constructor <;> intro h <;> linarith only [h]
  rw [h]
  constructor
  · rintro ⟨k,hk⟩
    exact hk.trans (lower_le N ordinary k (Joint.combined N))
  · intro hs
    exact ⟨(small N ordinary).card,by rw [Joint.full_lower]; exact hs⟩

theorem exact_edge (hn : threshold ≤ N) (e : ℝ) :
    Pricing.Upper N e ↔ edgeFee N ≤ e := by
  change (OffDiagonal.count N:ℝ) ≤ (price+e)*H N ↔ _
  rw [← div_le_iff₀ (P13.hpos (above hn))]
  unfold edgeFee
  constructor <;> intro h <;> linarith only [h]

theorem groups_mono (hn : threshold ≤ N) {x y : ℝ} (h : x ≤ y)
    (hg : Joint.Groups N x) : Joint.Groups N y := by
  have hp := (P13.hpos (above hn)).le
  have hs (z : ℝ) : (z+16/25*x)*H N ≤ (z+16/25*y)*H N :=
    mul_le_mul_of_nonneg_right (by linarith only [h]) hp
  exact ⟨fun i hi hj => (hg.1 i hi hj).trans (hs _),fun i hi => (hg.2 i hi).trans (hs _)⟩

def Test (N : ℕ) : Prop := 1/10^98 ≤ balance N ∧ Joint.Groups N (balance N)

theorem exact_joint :
    Joint46 ↔ ∀ N : ℕ, Even N → threshold ≤ N → Test N := by
  constructor
  · intro hj n he hn
    obtain ⟨er,ea,eb,hr,ha,hb,he',ht⟩ := hj n he hn
    have h : ea ≤ balance n := by
      unfold balance
      linarith only [ht,(exact_rows hn er).mp hr,(exact_edge hn eb).mp hb]
    exact ⟨he'.trans h,groups_mono hn h ha⟩
  · intro h n he hn
    obtain ⟨ha,hg⟩ := h n he hn
    exact ⟨_,_,_,(exact_rows hn (rowFee n)).mpr le_rfl,hg,
      (exact_edge hn (edgeFee n)).mpr le_rfl,ha,by unfold balance; linarith⟩

/-- The usable slack after retaining the positive third-order refund. -/
def available (N : ℕ) :=
  1/25000 - 1/10^98 - (R - 62.147104524651 - 5.3207547 * Third58.refund N / H N) / 18 -
    edgeFee N

theorem more (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    available N < balance N := by
  have hp := P13.hpos (above hn)
  have hh : 62.147104524651 + 5.3207547 * Third58.refund N / H N < S N / H N := by
    rw [lt_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    exact Pool64.full hn he hb
  unfold available balance rowFee
  linarith only [hh]

theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : 1/10^98 ≤ available N) (g : Joint.Groups N (available N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hs := more hn he hb
  apply Joint.from_groups hn ((exact_rows hn _).mpr (le_refl (rowFee N))) g
    ((exact_edge hn _).mpr (le_refl (edgeFee N))) h
  unfold balance at hs
  linarith only [hs]

theorem fixed_fee_cap {ea eb : ℝ} (ha : 1/10^98 ≤ ea)
    (ht : 1.788849708069 + ea + eb + 1/10^98 ≤ 1/25000) :
    eb ≤ -1.788809708069 - 2/10^98 := by linarith only [ha,ht]

#print axioms exact_joint
#print axioms more
#print axioms count
end Article169.Budget64
