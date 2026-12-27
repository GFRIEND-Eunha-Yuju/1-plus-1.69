import GoldbachBelowTwo.Lower170.Wire.Complete
import GoldbachBelowTwo.Main.SignedThresholdEventually

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000

/-!
# RowsFast8 certificate assembly from the shipped 190-row analytic inputs

This module only wires existing certificate objects.  It does not manufacture a
`Rows170PremisesEv`, a row integral, a remainder bound, or a numeric error budget.
The four fields of `Rows170Certificate190` are exactly the inputs consumed by the
existing transfer assembly.
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo
open GoldbachBelowTwo.Lower170
open GoldbachBelowTwo.Lower170.Wire.Transfer
open GoldbachBelowTwo.Distribution
open GoldbachBelowTwo.Distribution.TransferEuler.Inputs
open GoldbachBelowTwo.Rows170

/-- The actual analytic inputs required by the 190-row transfer assembly.

`cert` contains the rough and per-row integral enclosures for all 190 rows.
`hRem` contains the PP-chart remainder realization for the same row family.
Both are data-bearing proof objects and must be supplied by their producers.
-/
structure Rows170Certificate190 where
  hM : MertensRSPremise
  hPP : TransferPPStatement deepColumn
  cert : RowIntegralCert
  hRem : Rows170PPRealization w₀Deep cert.θR cert.θ cert.θ2001₁ cert.θ2001₀
    cert.w₁ cert.w₂ cert.D₂ cert.D₃ cert.D₄

/-- Assemble the eventual row premise from a genuine 190-row certificate package. -/
noncomputable def assembleRows170PremisesEv (C : Rows170Certificate190) :
    Rows170PremisesEv :=
  (rows170Premises_of_transfer C.hM C.hPP C.cert C.hRem).toEv

/-- The shipped certificate still has the full 190-row support. -/
theorem rows190_support : Rows170.rows.length = 190 := Rows170.rows_length

@[simp] theorem assembleRows170PremisesEv_eRow (C : Rows170Certificate190) :
    (assembleRows170PremisesEv C).eRow = eRowBudget := by
  rfl

@[simp] theorem assembleRows170PremisesEv_eRough (C : Rows170Certificate190) :
    (assembleRows170PremisesEv C).eRough = ηRowTransfer C.cert + δRowTransfer := by
  rfl

@[simp] theorem assembleRows170PremisesEv_err (C : Rows170Certificate190) :
    (assembleRows170PremisesEv C).err = fun k => ηRowTransfer C.cert + δRowTransfer := by
  rfl

@[simp] theorem assembleRows170PremisesEv_threshold (C : Rows170Certificate190) :
    (assembleRows170PremisesEv C).N₁ = E 7 14000 := by
  rfl

/-- The error budget in the assembled object is exactly the transfer budget proved for `cert`.
No rounded replacement value is introduced here. -/
theorem assembleRows170PremisesEv_budget (C : Rows170Certificate190) :
    18 * (assembleRows170PremisesEv C).eRough +
      (Rows170.rows.map (fun r => (r.amp : ℝ) * (assembleRows170PremisesEv C).err r.1)).sum
      ≤ 18 * (assembleRows170PremisesEv C).eRow := by
  exact (assembleRows170PremisesEv C).err_budget

/-- Every row lower bound in the assembled object comes from the transfer theorem. -/
theorem assembleRows170PremisesEv_row_lower (C : Rows170Certificate190)
    (r : Rows170.Row) (hr : r ∈ Rows170.rows) (N : ℕ) (hN : Even N)
    (hN₁ : (assembleRows170PremisesEv C).N₁ ≤ N) :
    ((r.price : ℝ) - (assembleRows170PremisesEv C).err r.1) * H N ≤
      (r.sign : ℝ) * rowSum r.1 N := by
  exact (assembleRows170PremisesEv C).row_lower r hr N hN hN₁

/-- The rough-count lower bound in the assembled object comes from the transfer theorem. -/
theorem assembleRows170PremisesEv_rough_lower (C : Rows170Certificate190)
    (N : ℕ) (hN : Even N) (hN₁ : (assembleRows170PremisesEv C).N₁ ≤ N) :
    ((roughPrice : ℝ) - (assembleRows170PremisesEv C).eRough) * H N ≤ roughCount N := by
  exact (assembleRows170PremisesEv C).rough_lower N hN hN₁

end GoldbachBelowTwo.Lower170.Wire
