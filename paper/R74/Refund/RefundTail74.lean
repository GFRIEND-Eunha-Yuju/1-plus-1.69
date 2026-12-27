import Tail66
import Tail70

/-! A pointwise comparison of two tail bounds. The original Tail70 charge
is used through four first-band hits. For five or more hits the earlier
Tail66 gain covers both the change in reserved pairs and the refund gap. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 48000000
open scoped Classical
namespace Article169.RefundTail74
open Finset Sift Charge55 Duo55 BQ16 Fine66
open private Article169.BE09.part from Route56.E09
open private Article169.BN16.length_le from Route58.N16
open private Article169.BQ16.hits from Route60.Q16
local notation "P" => Article169.BE09.part
variable {N p : ℕ}

private theorem hold_le (s : List ℕ) (hs : s.length ≤ 11) :
    P Tail70.hold 2 s ≤ P Tail66.hold 2 s + 12100000 := by
  have single (v : List ℕ) : Tail70.hold v ≤ Tail66.hold v + 220000 := by
    unfold Tail70.hold Tail66.hold
    split_ifs <;> omega
  have aux (l : List (List ℕ)) :
      (l.map Tail70.hold).sum ≤ (l.map Tail66.hold).sum + 220000 * (l.length : ℤ) := by
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      linarith only [single v, ih]
  have h := aux (s.sublistsLen 2)
  rw [List.length_sublistsLen] at h
  have h55 : s.length.choose 2 ≤ 55 :=
    (Nat.choose_le_choose 2 hs).trans (by decide)
  unfold Article169.BE09.part
  omega

private theorem high : ∀ a b c : Fin 7, a.val + b.val + c.val ≤ 6 →
    let z := a.val + 5
    let e := z + b.val + c.val
    Tail70.gain e z b.val c.val + 12100000 +
        53207547 * (z.choose 4 : ℤ) ≤
      Tail66.gain e z b.val c.val + 53207547 * ((z - 1).choose 3 : ℤ) := by
  decide +kernel

theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    Tail70.gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) +
      P Tail70.hold 2 s + 53207547 * ((s.count 0).choose 4 : ℤ) ≤
      BP16.credit s + 53207547 * ((s.count 0 - 1).choose 3 : ℤ) := by
  have h66 := Tail66.point hp
  have h70 := Tail70.point hp
  have hl := Article169.BN16.length_le hp
  dsimp only at h66 h70 ⊢
  generalize V20.low N (N-p) = s at h66 h70 hl ⊢
  by_cases hz : s.count 0 < 5
  · have heq : (s.count 0).choose 4 = (s.count 0 - 1).choose 3 :=
      (by decide : ∀ i : Fin 5, i.val.choose 4 = (i.val - 1).choose 3) ⟨_, hz⟩
    rw [heq]
    exact add_le_add h70 le_rfl
  · have hu : Duo55.hits s ≤ 11 := (List.length_filter_le _ _).trans hl
    rw [Article169.BQ16.hits] at hu h66 ⊢
    have h := high ⟨s.count 0 - 5, by omega⟩ ⟨s.count 1, by omega⟩
      ⟨s.count 2, by omega⟩ (by dsimp; omega)
    dsimp only at h
    rw [Nat.sub_add_cancel (by omega : 5 ≤ s.count 0)] at h
    linarith only [h66, h, hold_le s hl]

theorem moments (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      5.2213660 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      3.0792166 * BQ14.sideTriples N - 6.5195513 * Base58.triples N -
      3.5637923 * tri N 0 1 - 9.8855100 * tri N 1 0 -
      4.6163702 * cube N 1 - 2.1712685 * tri N 1 2 -
      7.9385194 * tri N 2 0 - 3.9004695 * tri N 2 1 -
      11.4294179 * Quartic70.fourth N + Tail70.reserve N ≤
        BP16.refund N + 5.3207547 * Third58.refund N := by
  rw [Tail70.exact]
  simp only [BQ16.diag, BQ16.cross, Base58.triples, Quartic70.fourth, tri, cube,
    BQ14.sideTriples, BP16.refund, Third58.refund, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [Base60.b, Base60.h, Base60.a, countAt, BN01.card hn hp,
    BN01.band_card hp (by decide : 0 < 16), BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  have h := Int.cast_le (R := ℝ) |>.mpr (point hp)
  dsimp only [Tail70.gain] at h
  push_cast at h
  linarith only [h]

#print axioms point
#print axioms moments
end Article169.RefundTail74

