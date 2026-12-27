import Finish67
import Barrier67

/-! Joint accounting for three direct lower-sieve rows. All copies in
coarse regroupings use the same observation. The direct obstruction refers
to the ideal prices, never to an upper bound on the observations. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 11000
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.Rows68
open Finset Filter Sift Tables Book52 Charge55 R64A15
variable {N : ℕ}

abbrev a := R66A04.row04
abbrev b := R66A05.row
abbrev c := R66A06.row

section Projection
variable (row : Row)

private def isHit (r : Row) : Bool :=
  decide (r.key = row.key ∧ r.sign = row.sign ∧ r.amp = row.amp ∧
    r.before = row.before ∧ r.price = row.price)

private theorem hit_eq {r : Row} (h : isHit row r = true) : r = row := by
  obtain ⟨a,b,c,d,e⟩ := of_decide_eq_true h
  cases r
  cases row
  simp only at a b c d e ⊢
  congr

private def hideRow (f : Row → ℝ) (r : Row) := if isHit row r then 0 else f r

private def parts (coarseRow : Bool) (r : Row) :=
  if coarseRow then (if merged r then fine r else []) else [r]

private def piece (b : Bool) (f : Row → ℝ) (r : Row) := ((parts b r).map f).sum

private def copies (xs : List Row) : ℕ := (xs.filter (isHit row)).length

private def units (b : Bool) (xs : List Row) : ℕ :=
  (xs.map fun r ↦ r.amp * copies row (parts b r)).sum

private theorem split_sum (xs : List Row) (f : Row → ℝ) :
    (xs.map f).sum = (xs.map (hideRow row f)).sum + (copies row xs:ℝ)*f row := by
  induction xs with
  | nil => simp [copies]
  | cons r rs ih =>
    cases h : isHit row r
    · simp only [List.map_cons,List.sum_cons,ih,hideRow,h,Bool.false_eq_true,ite_false,
        copies,List.filter_cons]
      ring
    · have h' : f r = f row := congrArg f (hit_eq row h)
      simp only [List.map_cons,List.sum_cons,ih,hideRow,h,ite_true,copies,List.filter_cons,
        List.length_cons,Nat.cast_add,Nat.cast_one,h']
      ring

private theorem split_total (b : Bool) (xs : List Row) (f : Row → ℝ) :
    Book52.total (piece b f) xs = Book52.total (piece b (hideRow row f)) xs +
      (units row b xs:ℝ)*f row := by
  induction xs with
  | nil => simp [Book52.total,units]
  | cons r rs ih =>
    change (r.amp:ℝ)*piece b f r + Book52.total (piece b f) rs =
      ((r.amp:ℝ)*piece b (hideRow row f) r + Book52.total (piece b (hideRow row f)) rs) +
        ((r.amp * copies row (parts b r) + units row b rs : ℕ):ℝ)*f row
    rw [ih,Nat.cast_add,Nat.cast_mul]
    rw [show piece b f r = piece b (hideRow row f) r + (copies row (parts b r):ℝ)*f row from
      split_sum row (parts b r) f]
    ring

end Projection

def debit (N : ℕ) (six : Bool) (f : Row → ℝ) :=
  12.6792453 * ((Budget.mainPrice - Budget.toll)*H N - sift N ordinary) +
  5.3207547 * ((Budget.nextPrice - Budget.toll)*H N - sift N shifted) -
  (Book52.total (piece false f) (marked.filter (keep six)) +
    Book52.total (piece true f) (dropped six)) / 10^7

def multiplicity (six : Bool) (r : Row) :=
  units r false (marked.filter (keep six)) + units r true (dropped six)

theorem weights (six : Bool) :
    multiplicity six a = 86037735 ∧ multiplicity six b = 70188679 ∧
    multiplicity six c = 39622642 := by
  cases six <;> decide +kernel

private theorem take_out (N : ℕ) (six : Bool) (f : Row → ℝ) (r : Row) :
    debit N six f = debit N six (hideRow r f) - (multiplicity six r : ℝ) / 10^7 * f r := by
  unfold debit multiplicity
  rw [split_total r false _ f, split_total r true _ f,Nat.cast_add]
  ring

def remainder (N : ℕ) (six : Bool) :=
  debit N six (hideRow c (hideRow b (hideRow a (marginAt N))))

def gap (N : ℕ) (x y z : ℝ) :=
  8.6037735 * ((basic a:ℝ) * (H N / Budget.den) - x) +
  7.0188679 * ((basic b:ℝ) * (H N / Budget.den) - y) +
  3.9622642 * ((basic c:ℝ) * (H N / Budget.den) - z)

theorem accounting (N : ℕ) (six : Bool) :
    Rows64.deficit N six = remainder N six + gap N (obs N a) (obs N b) (obs N c) := by
  have e : Rows64.deficit N six = debit N six (marginAt N) := by
    rw [debit, show piece false (marginAt N) = marginAt N by
      funext r; simp [piece,parts], show piece true (marginAt N) = carry N by
      funext r; by_cases h : merged r = true <;> simp [piece,parts,carry,h]]
    rfl
  obtain ⟨ha,hb,hc⟩ := weights six
  rw [e,take_out N six _ a,take_out N six _ b,take_out N six _ c,ha,hb,hc,
    show hideRow a (marginAt N) b = marginAt N b by rfl,
    show hideRow b (hideRow a (marginAt N)) c = marginAt N c by rfl]
  unfold remainder gap marginAt
  push_cast
  ring

/-- The actual observations give a joint upper bound on the lost amount. -/
theorem actual (hn : threshold ≤ N) (he : Even N) (six : Bool) :
    Rows64.deficit N six ≤ remainder N six + 0.676914164608 * H N + 37 * totalErr N := by
  have h : 0 ≤ R66A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := mul_le_mul_of_nonneg_right
    (show (1:ℝ) + 2/10^10000 ≤ 1.000001 by
      have h₁ : (2:ℝ)/10^10000 ≤ 2/10^7 := div_le_div_of_nonneg_left (by norm_num)
        (by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide))
      linarith only [h₁]) h
  rw [accounting, gap,show basic a = 10169978613197900 by decide,
    show basic b = 6286776744654700 by decide,show basic c = 4672160954549900 by decide,Budget.den]
  push_cast
  unfold a b c
  linarith only [R66A04.explicit_lower hn he,R66A05.explicit_lower hn he,
    R66A06.explicit_lower hn he,hp,h,R66A05.cost_le N,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → ∀ six : Bool,
    Rows64.deficit N six < remainder N six + 0.676914164609 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he six
  linarith only [actual hn he six,Band55.small_error hn hb,P13.hpos (above hn)]

/-- The joint gap for the permitted direct prices, before paying for errors. -/
theorem direct (hn : threshold ≤ N) (he : Even N) (D F G : Finset ℕ → ℝ)
    (hd : ∀ t ∈ Scheme53.eligible N [0,4],
      (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (hf : ∀ t ∈ Scheme53.eligible N [2,4], (modulus t:ℝ) * F t ≤ (N:ℝ)^(0.4999:ℝ))
    (hg : ∀ t ∈ Scheme53.eligible N [4,6], (modulus t:ℝ) * G t ≤ (N:ℝ)^(0.4999:ℝ)) :
    0.620489173935565586795 * H N <
      gap N (R66A04.direct N D) (Barrier67.directCredit N F) (R66A06.directCredit N G) := by
  have h := R66A04.direct_gap hn he false D hd
  rw [show target false a = basic a by rfl, div_mul_eq_mul_div, mul_div_assoc] at h
  unfold a at h
  unfold gap a b c
  linarith only [h,Barrier67.direct_gap hn he F hf,R66A06.direct_gap hn he G hg]

/-- Necessary compensation if all three entries are paid only by these prices. -/
theorem necessary (hn : threshold ≤ N) (he : Even N) (D F G : Finset ℕ → ℝ)
    (hd : ∀ t ∈ Scheme53.eligible N [0,4],
      (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ))
    (hf : ∀ t ∈ Scheme53.eligible N [2,4], (modulus t:ℝ) * F t ≤ (N:ℝ)^(0.4999:ℝ))
    (hg : ∀ t ∈ Scheme53.eligible N [4,6], (modulus t:ℝ) * G t ≤ (N:ℝ)^(0.4999:ℝ))
    (h : remainder N false +
      gap N (R66A04.direct N D) (Barrier67.directCredit N F) (R66A06.directCredit N G) ≤
        0.00613919354727 * H N) :
    remainder N false < -0.614349980388295586795 * H N := by
  linarith only [h,direct hn he D F G hd hf hg]

theorem count (hn : threshold ≤ N) (he : Even N)
    (h : remainder N false + 37 * totalErr N ≤ -0.67077497106073 * H N)
    (ha : Credit65.Groups N (1/10^5)) (hu : Pricing.Upper N (1/10^5)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply Credit65.standard hn _ ha hu
  linarith only [h,actual hn he false]

end Article169.Rows68
#print axioms Article169.Rows68.weights
#print axioms Article169.Rows68.accounting
#print axioms Article169.Rows68.actual
#print axioms Article169.Rows68.eventual
#print axioms Article169.Rows68.direct
#print axioms Article169.Rows68.necessary
#print axioms Article169.Rows68.count
