import Route56.Graded56
import Article169.Rank9

/-! The graded pair estimate on the nine-letter words within the integer budget. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000

namespace Article169.BF17
open Pattern

private def valid (s : List ℕ) : Bool := decide (Graded56.value s ≤ Pattern.score s)

/-- Splitting the published words into short intervals preserves the exact enumeration. -/
private theorem cover : X01.enum X08.pr 9 1149 0 =
    ((dataCheck0900.drop 0).take 28) ++
    ((dataCheck0900.drop 28).take 28) ++
    ((dataCheck0900.drop 56).take 28) ++
    ((dataCheck0900.drop 84).take 28) ++
    ((dataCheck0901.drop 0).take 28) ++
    ((dataCheck0901.drop 28).take 28) ++
    ((dataCheck0901.drop 56).take 28) ++
    ((dataCheck0901.drop 84).take 28) ++
    ((dataCheck0902.drop 0).take 28) ++
    ((dataCheck0902.drop 28).take 28) ++
    ((dataCheck0902.drop 56).take 28) ++
    ((dataCheck0902.drop 84).take 28) ++
    ((dataCheck0903.drop 0).take 28) ++
    ((dataCheck0903.drop 28).take 28) ++
    ((dataCheck0903.drop 56).take 28) ++
    ((dataCheck0903.drop 84).take 28) ++
    ((dataCheck0904.drop 0).take 28) ++
    ((dataCheck0904.drop 28).take 28) ++
    ((dataCheck0904.drop 56).take 28) ++
    ((dataCheck0904.drop 84).take 28) ++
    dataCheck0905 := by
  decide +kernel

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
  rw [cover]
  simp only [List.all_append,
    check00, check01, check02, check03, check04,
    check05, check06, check07, check08, check09,
    check10, check11, check12, check13, check14,
    check15, check16, check17, check18, check19,
    check20, Bool.and_true]

/-- The graded value is a lower bound for the score throughout the nine-letter enumeration. -/
theorem nine : ∀ s ∈ X01.enum X08.pr 9 1149 0, Graded56.value s ≤ Pattern.score s := by
  intro s hs
  exact of_decide_eq_true (List.all_eq_true.mp nine_all s hs)

end Article169.BF17
