import Route55.D16
import Route55.D17
import Route55.D18
import Article169.Rank10

/-! Long low words with one switch charge, independent of the multiplicity of zero.
The first table has the least possible uniform cap. The second also dominates
the short-word debits on every pair. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000

namespace Article169.BE10
open Pattern
open private Article169.BD17.cover from Route55.D17

/-- The excess charge from billing the switch at every occurrence of zero. -/
def extra (s : List ℕ) : ℤ :=
  53207547 * ((s.count 0 : ℤ) - (if 0 ∈ s then 1 else 0))

/-- Symmetric prices on the first three labels, with a choice of common or long rates. -/
def debitPair (common : Bool) : List ℕ → ℤ
  | [0,0] | [1,1] => if common then 106415096 else 88528305
  | [0,1] | [1,0] => if common then 49861635 else 60322740
  | [0,2] | [2,0] => if common then 54753144 else 74684630
  | [1,2] | [2,1] => if common then 5660375 else 5108499
  | [2,2] => if common then 9666669 else 0
  | _ => 0

def graded (common : Bool) (s : List ℕ) : ℤ :=
  180000000 - (s.map Duo55.fee).sum - ((s.sublistsLen 2).map (debitPair common)).sum

theorem debitPair_bounds (common : Bool) (x : List ℕ) :
    0 ≤ debitPair common x ∧
    debitPair common x ≤ (if x.all (· < 3) then
      (if common then 106415096 else 88528305) else 0) := by
  cases common <;> unfold debitPair <;> split <;> simp <;> split <;> norm_num

/-- The common table may replace either short-word table. -/
theorem common_le_short (eight : Bool) (s : List ℕ) :
    graded true s ≤ BD18.graded eight s := by
  unfold graded BD18.graded
  apply sub_le_sub_left
  apply List.sum_le_sum
  intro x _
  cases eight <;> unfold BD18.debitPair <;> split <;> simp [debitPair]
  all_goals exact (debitPair_bounds true x).1

theorem uniform_le_graded (common : Bool) (s : List ℕ) :
    BD18.uniform (if common then 106415096 else 88528305) s ≤ graded common s := by
  unfold BD18.uniform graded
  apply sub_le_sub_left
  have h := List.sum_le_sum (l := s.sublistsLen 2) (f := debitPair common)
    (g := fun x => if x.all (· < 3) then (if common then 106415096 else 88528305) else 0)
    (fun x _ => (debitPair_bounds common x).2)
  rw [BD02.sum_const_sublistsLen s (· < 3) 2] at h
  exact h

private def valid (s : List ℕ) : Bool :=
  decide (max (graded false s) (graded true s) + extra s ≤ Pattern.score s)

private theorem check00 : ((dataCheck0900.drop 0).take 28).all valid = true := by
  decide +kernel

private theorem check01 : ((dataCheck0900.drop 28).take 28).all valid = true := by
  decide +kernel

private theorem check02 : ((dataCheck0900.drop 56).take 28).all valid = true := by
  decide +kernel

private theorem check03 : ((dataCheck0900.drop 84).take 28).all valid = true := by
  decide +kernel

private theorem check04 : ((dataCheck0901.drop 0).take 28).all valid = true := by
  decide +kernel

private theorem check05 : ((dataCheck0901.drop 28).take 28).all valid = true := by
  decide +kernel

private theorem check06 : ((dataCheck0901.drop 56).take 28).all valid = true := by
  decide +kernel

private theorem check07 : ((dataCheck0901.drop 84).take 28).all valid = true := by
  decide +kernel

private theorem check08 : ((dataCheck0902.drop 0).take 28).all valid = true := by
  decide +kernel

private theorem check09 : ((dataCheck0902.drop 28).take 28).all valid = true := by
  decide +kernel

private theorem check10 : ((dataCheck0902.drop 56).take 28).all valid = true := by
  decide +kernel

private theorem check11 : ((dataCheck0902.drop 84).take 28).all valid = true := by
  decide +kernel

private theorem check12 : ((dataCheck0903.drop 0).take 28).all valid = true := by
  decide +kernel

private theorem check13 : ((dataCheck0903.drop 28).take 28).all valid = true := by
  decide +kernel

private theorem check14 : ((dataCheck0903.drop 56).take 28).all valid = true := by
  decide +kernel

private theorem check15 : ((dataCheck0903.drop 84).take 28).all valid = true := by
  decide +kernel

private theorem check16 : ((dataCheck0904.drop 0).take 28).all valid = true := by
  decide +kernel

private theorem check17 : ((dataCheck0904.drop 28).take 28).all valid = true := by
  decide +kernel

private theorem check18 : ((dataCheck0904.drop 56).take 28).all valid = true := by
  decide +kernel

private theorem check19 : ((dataCheck0904.drop 84).take 28).all valid = true := by
  decide +kernel

private theorem check20 : dataCheck0905.all valid = true := by
  decide +kernel

private theorem nine_all : (X01.enum X08.pr 9 1149 0).all valid = true := by
  rw [Article169.BD17.cover]
  simp only [List.all_append,
    check00, check01, check02, check03, check04,
    check05, check06, check07, check08, check09,
    check10, check11, check12, check13, check14,
    check15, check16, check17, check18, check19,
    check20, Bool.and_true]

private theorem ten₀ : (dataCheck1000.take 25).all valid = true := by
  decide +kernel

private theorem ten₁ : ((dataCheck1000.drop 25).take 25).all valid = true := by
  decide +kernel

private theorem ten₂ : (dataCheck1000.drop 50).all valid = true := by
  decide +kernel

private theorem ten_all : (X01.enum X08.pr 10 1149 0).all valid = true := by
  have h : X01.enum X08.pr 10 1149 0 =
      dataCheck1000.take 25 ++ (dataCheck1000.drop 25).take 25 ++
      dataCheck1000.drop 50 := by decide +kernel
  rw [h]
  simp only [List.all_append, ten₀, ten₁, ten₂, Bool.and_true]

-- Only four words remain at the last rank.
private theorem eleven_all : (X01.enum X08.pr 11 1149 0).all valid = true := by
  decide +kernel

/-- All three ranks are covered internally, including the rank-nine certificate. -/
theorem long_graded (common : Bool) (s : List ℕ) (hs : s.Pairwise (· ≤ ·))
    (lo : 9 ≤ s.length) (hi : ∀ i ∈ s, i < 16) (hb : (s.map X08.pr).sum < 1149) :
    graded common s + extra s ≤ Tables.units s := by
  have bound := List.length_nsmul_le_sum (s.map X08.pr) 100 (by
    intro x hx
    obtain ⟨i, hm, rfl⟩ := List.mem_map.mp hx
    exact X08.pr_mono 0 i (Nat.zero_le _) ((hi i hm).trans (by decide)))
  rw [List.length_map, smul_eq_mul] at bound
  have he := X01.mem_enum (lo := 0) hs rfl
    (fun i hm => ⟨Nat.zero_le i, (hi i hm).trans (by decide)⟩) hb X08.pr_mono
  have hv : valid s = true := by
    rcases (show s.length = 9 ∨ s.length = 10 ∨ s.length = 11 by omega) with h | h | h
    · rw [h] at he
      exact List.all_eq_true.mp nine_all s he
    · rw [h] at he
      exact List.all_eq_true.mp ten_all s he
    · rw [h] at he
      exact List.all_eq_true.mp eleven_all s he
  have hp : max (graded false s) (graded true s) + extra s ≤ Pattern.score s :=
    of_decide_eq_true hv
  rw [← Pattern.score_eq]
  have hle : graded common s ≤ max (graded false s) (graded true s) := by
    cases common
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact (add_le_add hle le_rfl).trans hp

/-- The optimal integer uniform rate for the corrected long-word estimate. -/
theorem long_sharp (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (lo : 9 ≤ s.length)
    (hi : ∀ i ∈ s, i < 16) (hb : (s.map X08.pr).sum < 1149) :
    BD18.uniform 88528305 s + extra s ≤ Tables.units s :=
  (add_le_add (uniform_le_graded false s) le_rfl).trans (long_graded false s hs lo hi hb)

/-- The original rate leaves a saving of 17971695 for each early pair. -/
theorem long_with_pair_saving (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (lo : 9 ≤ s.length)
    (hi : ∀ i ∈ s, i < 16) (hb : (s.map X08.pr).sum < 1149) :
    Duo55.value s + 53207547 * ((s.count 0 : ℤ) - (if 0 ∈ s then 1 else 0)) +
      17971695 * ((Duo55.hits s).choose 2 : ℤ) ≤ Tables.units s := by
  have h := long_sharp s hs lo hi hb
  unfold BD18.uniform extra at h
  unfold Duo55.value
  omega

/-- A single switch debit suffices on all admissible long low words. -/
theorem long (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (lo : 9 ≤ s.length)
    (hi : ∀ i ∈ s, i < 16) (hb : (s.map X08.pr).sum < 1149) :
    Duo55.value s + 53207547 * ((s.count 0 : ℤ) - (if 0 ∈ s then 1 else 0)) ≤
      Tables.units s := by
  have h := long_with_pair_saving s hs lo hi hb
  omega

/-- Five zeros and four threes force the stated uniform rate. -/
theorem uniform_necessary {b : ℤ}
    (h : ∀ s : List ℕ, s.Pairwise (· ≤ ·) → 9 ≤ s.length → (∀ i ∈ s, i < 16) →
      (s.map X08.pr).sum < 1149 → BD18.uniform b s + extra s ≤ Tables.units s) :
    88528305 ≤ b := by
  let s : List ℕ := [0,0,0,0,0,3,3,3,3]
  have hw := h s (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [← Pattern.score_eq] at hw
  have ht : 180000000 - (s.map Duo55.fee).sum + extra s - Pattern.score s = 885283044 := by
    decide +kernel
  have hc : ((Duo55.hits s).choose 2 : ℤ) = 10 := by decide +kernel
  unfold BD18.uniform at hw
  rw [hc] at hw
  omega

/-- The unmodified rank-eight prices already fail at rank nine. -/
theorem short_rates_fail :
    ∃ s : List ℕ, s.Pairwise (· ≤ ·) ∧ s.length = 9 ∧ (∀ i ∈ s, i < 16) ∧
      (s.map X08.pr).sum < 1149 ∧ Tables.units s < BD18.graded true s + extra s := by
  refine ⟨[0,0,1,1,1,1,1,1,1], ?_⟩
  rw [← Pattern.score_eq]
  decide +kernel

end Article169.BE10
