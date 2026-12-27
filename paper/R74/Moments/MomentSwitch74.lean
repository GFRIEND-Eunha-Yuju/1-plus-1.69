import MomentTail74
import Tail66

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.MomentSwitch74
open Finset Filter Sift Charge55
open private Article169.BN16.length_le from Route58.N16
open private Article169.BQ16.hits from Route60.Q16
open private Article169.BE09.part from Route56.E09
variable {N p : ℕ}

-- The two reservations can differ on at most 55 unordered position pairs.
private theorem fee (s : List ℕ) : Tail70.hold s ≤ Tail66.hold s + 219681 := by
  unfold Tail70.hold Tail66.hold
  split_ifs <;> norm_num

private theorem fees (v : List (List ℕ)) :
    (v.map Tail70.hold).sum ≤ (v.map Tail66.hold).sum + 219681 * (v.length : ℤ) := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, fee x]

private theorem fee_cap (s : List ℕ) (hs : s.length ≤ 11) :
    Article169.BE09.part Tail70.hold 2 s ≤
      Article169.BE09.part Tail66.hold 2 s + 219681 * 55 := by
  have h := fees (s.sublistsLen 2)
  rw [List.length_sublistsLen] at h
  have hc : s.length.choose 2 ≤ 55 :=
    (Nat.choose_le_choose 2 hs).trans (by decide)
  unfold Article169.BE09.part
  omega

-- Only 84 feasible triples occur above the switching point.
theorem high : ∀ i j k : Fin 7, i.val + j.val + k.val ≤ 6 →
    let z := i.val + 5
    let e := z + j.val + k.val
    Tail70.gain e z j.val k.val + 219681 * 55 + 53207547 * (z.choose 4 : ℤ) ≤
      Tail66.gain e z j.val k.val + 53207547 * ((z - 1).choose 3 : ℤ) := by
  decide +kernel

theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    Tail70.gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) +
      Article169.BE09.part Tail70.hold 2 s + 53207547 * ((s.count 0).choose 4 : ℤ) ≤
    BP16.credit s + 53207547 * ((s.count 0 - 1).choose 3 : ℤ) := by
  have h66 := Tail66.point hp
  have h70 := Tail70.point hp
  have hl := Article169.BN16.length_le hp
  dsimp only at h66 h70 ⊢
  generalize V20.low N (N-p) = s at hl h66 h70 ⊢
  by_cases hz : s.count 0 ≤ 4
  · have he : (s.count 0).choose 4 = (s.count 0 - 1).choose 3 := by
      generalize s.count 0 = z at hz ⊢
      interval_cases z <;> rfl
    rw [he]
    exact add_le_add_left h70 _
  · have hh : Duo55.hits s ≤ 11 := (List.length_filter_le _ _).trans hl
    have eq := Article169.BQ16.hits s
    rw [eq] at hh h66 ⊢
    have h := high ⟨s.count 0 - 5, by omega⟩ ⟨s.count 1, by omega⟩
      ⟨s.count 2, by omega⟩ (by dsimp; omega)
    dsimp only at h
    rw [Nat.sub_add_cancel (by omega : 5 ≤ s.count 0)] at h
    linarith only [h, h66, fee_cap s hl]

end Article169.MomentSwitch74
