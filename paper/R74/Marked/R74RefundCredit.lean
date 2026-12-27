import R64A01
import R71A13
import R74Quartic

/-! Refund and fourth-moment estimates on the actual survivors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.R74RefundCredit
open Finset Sift Charge55
open private Article169.BN16.length_le from Route58.N16

variable {N : ℕ}

/-- The multiplicity-three contribution is invisible to the refund. -/
def exactThree (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, if (Anchor57.start N p).card = 3 then (1 : ℝ) else 0

private theorem local_bounds (hn : threshold ≤ N) (p : ℕ) (hp : p ∈ V20.survivors N) :
    let k := (Anchor57.start N p).card
    let e : ℝ := if k = 3 then 1 else 0
    (k.choose 3 : ℝ) ≤ e + 4 * ((k - 1).choose 3 : ℝ) ∧
    11 * ((k - 1).choose 3 : ℝ) + 8 * e ≤ 8 * (k.choose 3 : ℝ) ∧
    ((k - 1).choose 3 : ℝ) ≤ (k.choose 4 : ℝ) := by
  have hk : (Anchor57.start N p).card ≤ 11 := by
    rw [BN01.card hn hp]
    exact List.count_le_length.trans (Article169.BN16.length_le hp)
  dsimp only
  generalize (Anchor57.start N p).card = k at hk ⊢
  interval_cases k <;> norm_num [Nat.choose]

theorem bounds (hn : threshold ≤ N) :
    Base58.triples N ≤ exactThree N + 4 * Third58.refund N ∧
    11 * Third58.refund N + 8 * exactThree N ≤ 8 * Base58.triples N ∧
    Third58.refund N ≤ Quartic70.fourth N := by
  simp only [Base58.triples, exactThree, Third58.refund, Quartic70.fourth,
    mul_sum, ← sum_add_distrib]
  exact ⟨sum_le_sum fun p hp ↦ (local_bounds hn p hp).1,
    sum_le_sum fun p hp ↦ (local_bounds hn p hp).2.1,
    sum_le_sum fun p hp ↦ (local_bounds hn p hp).2.2⟩

theorem fourth_floor (hn : threshold ≤ N) :
    4 / 11 * Quartic70.fourth N ≤ Third58.refund N := by
  have h := (max_le_iff.mp (R64A01.refund_floor hn)).1
  simpa only [R64A01.moment, Nat.cast_sum, Quartic70.fourth] using h

theorem pos_iff_fourth (hn : threshold ≤ N) :
    0 < Third58.refund N ↔ 0 < Quartic70.fourth N := by
  constructor
  · exact fun h ↦ lt_of_lt_of_le h (bounds hn).2.2
  · intro h
    linarith only [fourth_floor hn, h]

theorem pos_iff_triples (hn : threshold ≤ N) :
    0 < Third58.refund N ↔ exactThree N < Base58.triples N := by
  obtain ⟨h₁, h₂, _⟩ := bounds hn
  constructor <;> intro h <;> linarith only [h, h₁, h₂]

theorem triples_floor (hn : threshold ≤ N) (he : Even N) :
    0.00749985724539 * H N - 3 * totalErr N - exactThree N ≤
      4 * Third58.refund N := by
  linarith only [R71A13.triples hn he, (bounds hn).1]

def cap (N : ℕ) : ℝ := 0.0019562254443 * H N + 3.9 * totalErr N

/-- Gain over charging the entire quartic cap and dropping the refund. -/
def recovered (N : ℕ) : ℝ :=
  5.3207547 * Third58.refund N + 16.7501726 * (cap N - Quartic70.fourth N)

theorem recovered_lower (hn : threshold ≤ N) (he : Even N) :
    0.0059109393707741054424 * H N + (5.3207547 * (4 / 11) * 3.9) * totalErr N ≤
      recovered N := by
  unfold recovered cap
  linarith only [fourth_floor hn, R74Quartic.bound hn he]

theorem positive_credit (hn : threshold ≤ N) (he : Even N) :
    0.0059109393707741 * H N < recovered N := by
  have herr : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := recovered_lower hn he
  linarith only [h, herr, P13.hpos (above hn)]

theorem refund_upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    5.3207547 * Third58.refund N < 0.009645070172717 * H N := by
  linarith only [(bounds hn).2.2, R74Quartic.bound hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

end Article169.R74RefundCredit
