import Article169.Q01
import Article169.Q07
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Budget
open Tables

/-- Standard prices are in units of 1 / (7 * 10^16). Plain rows use
a tolerance of 3.3 * 10^(-7). A switch uses the same root twice, with
opposite signs, so the root errors cancel in the difference. -/
def den : ℝ := 70000000000000000
def toll : ℝ := 23100000000 / den
def mainPrice : ℝ := 903154464659726230 / den
def nextPrice : ℝ := 748416846058846259 / den
def baseCount (N : ℕ) : ℝ :=
  ((primes N).filter (fun p => rough N (N-p))).card
def nextCount (N : ℕ) : ℝ :=
  ((primes N).filter (fun p => Q01.roughNext N (N-p))).card

def waive (skip : Bool) (r : Row) : Bool := skip && r.key == [9,9]
def charge (skip : Bool) (r : Row) : ℤ :=
  if r.key == [2001] then 0 else if waive skip r then r.price else 23100000000
def slope (r : Row) : ℤ :=
  if r.key == [] then -1 else if r.key == [2001] then 1 else 0
def totalUnits (f : Row → ℤ) (xs : List Row) : ℤ :=
  (xs.map fun r => (r.amp:ℤ) * f r).sum

theorem ledger :
    totalUnits slope rows = -126792453 ∧
    totalUnits (charge false) rows = 166391451903600000000 - 53207547 * 23100000000 ∧
    totalUnits (charge true) rows = 389204281481365182700 - 53207547 * 23100000000 := by
  decide +kernel

theorem selectors : ∀ r ∈ rows,
    (r.key = [] → r.sign = 1 ∧ r.price = 903154464659726230) ∧
    (r.key = [2001] → r.sign = 1 ∧ r.price = -154737618600879971) ∧
    (r.key = [9,9] → r.sign = 1 ∧ r.price = 39386702385100) := by
  decide +kernel

def debit (skip : Bool) (x : ℝ) (r : Row) : ℝ :=
  (charge skip r:ℝ) / den + (slope r:ℝ)*x

theorem accounting (skip : Bool) (x : ℝ) (xs : List Row) :
    error (debit skip x) xs =
      (totalUnits (charge skip) xs:ℝ)/den + (totalUnits slope xs:ℝ)*x := by
  induction xs with
  | nil => simp [error,totalUnits]
  | cons r rs ih =>
    have h (f : Row → ℤ) : totalUnits f (r::rs) = (r.amp:ℤ) * f r + totalUnits f rs := by
      simp [totalUnits]
    have k : error (debit skip x) (r::rs) =
        (r.amp:ℝ)*debit skip x r + error (debit skip x) rs := by simp [error]
    rw [k, ih, h, h]
    simp only [debit,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

def reserve (skip : Bool) : ℝ := if skip then 309 / 10^7 else 132 / 10^7

theorem paid (skip : Bool) {x : ℝ} (hx : 0 ≤ x) :
    error (debit skip x) rows ≤ 18 * 10^7 * reserve skip := by
  rw [accounting,ledger.1]
  cases skip
  · rw [ledger.2.1]
    norm_num [den,reserve]
    linarith
  · rw [ledger.2.2]
    norm_num [den,reserve]
    linarith

theorem switch_eq (N : ℕ) (r : Row) (hk : r.key = [2001]) (hs : r.sign = 1) :
    rowSum N r = nextCount N - baseCount N := by
  have e : rowSum N r = rowSum N Q01.sw := by
    unfold rowSum term incidence
    simp [hk,hs,Q01.sw]
  rw [e]
  exact Q01.switch_count N

theorem free99 (N : ℕ) (r : Row) (hk : r.key = [9,9]) (hs : r.sign = 1) :
    0 ≤ rowSum N r := by
  unfold rowSum
  apply Finset.sum_nonneg
  intro p _
  simp only [term,incidence,hk,hs]
  split
  · simp
  · exact le_rfl

abbrev active (skip : Bool) (r : Row) : Prop :=
  r.key ≠ [] ∧ r.key ≠ [2001] ∧ waive skip r = false

theorem sizes :
    (rows.filter fun r => decide (active false r)).length = 189 ∧
    (rows.filter fun r => decide (active true r)).length = 188 := by
  decide +kernel
/-- A surplus at the first cutoff is recorded once and also debited to
the difference row. The *net* slope is negative for the error sum. -/
theorem row_result {N : ℕ} (hp : 0 < H N) (skip : Bool)
    (hb : (mainPrice - toll) * H N ≤ baseCount N)
    (hn : (nextPrice - toll) * H N ≤ nextCount N)
    (ha : ∀ r ∈ rows, active skip r →
      ((r.price:ℝ) / den - toll) * H N ≤ rowSum N r) :
    RowEstimates N (reserve skip) := by
  let x : ℝ := baseCount N / H N - (mainPrice - toll)
  have hx : 0 ≤ x := sub_nonneg.mpr ((le_div_iff₀ hp).mpr hb)
  have eq : x * H N = baseCount N - (mainPrice - toll) * H N := by
    dsimp [x]
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  refine ⟨debit skip x, ?_, paid skip hx⟩
  intro r hr
  obtain ⟨hr₀,hr₁,hr₂⟩ := selectors r hr
  by_cases h : r.key = []
  · obtain ⟨hs,hp'⟩ := hr₀ h
    have e : rowSum N r = baseCount N := Q07.root_rowSum N r h hs
    rw [e]
    simp [debit,charge,slope,waive,h,hp',den]
    unfold mainPrice toll den at eq
    linarith only [eq]
  by_cases k : r.key = [2001]
  · obtain ⟨hs,hp'⟩ := hr₁ k
    rw [switch_eq N r k hs]
    simp [debit,charge,slope,k,hp',den]
    unfold mainPrice toll den at eq
    unfold nextPrice toll den at hn
    linarith only [eq,hn]
  by_cases b : waive skip r = true
  · have hk := b
    simp only [waive,Bool.and_eq_true,beq_iff_eq] at hk
    have hk' : r.key = [9,9] := hk.2
    have nn := free99 N r hk' (hr₂ hk').1
    simp [debit,charge,slope,k,h,b,den,nn]
  · have bf : waive skip r = false := Bool.eq_false_iff.mpr b
    have z := ha r hr ⟨h,k,bf⟩
    simpa [debit,charge,slope,k,h,bf,den,toll] using z

theorem standard_fees :
    reserve false + 1/10^5 + 1/10^5 + 1/10^99 ≤ fee := by
  norm_num [reserve,fee]

theorem reduced_fees :
    reserve true + 5/10^6 + 4/10^6 + 1/10^99 ≤ 1/25000 := by
  norm_num [reserve]

end Article169.Budget
