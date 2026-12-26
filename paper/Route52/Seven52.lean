import Route52.Book52

/-! Integer budget for seven upgrades. The row [6,7] can use its earlier price. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.Seven52
open Tables Sift Joint Book52
variable {N : ℕ}

inductive Plan
  | seven
  | loose
  | waive
  | double
  deriving DecidableEq

def ticks : Plan → ℤ
  | .seven => 280
  | .loose => 330
  | .waive => 330
  | .double => 40

def skip (s : Plan) (r : Row) : Bool :=
  (s == .waive && r.key == [9,9]) ||
  (s == .double && (r.key == [8,8] || r.key == [9,9]))

def quote (s : Plan) (r : Row) : ℤ :=
  if s != .double && r.key == [6,7] then r.before else r.price

def target (s : Plan) (r : Row) : ℤ :=
  if skip s r then 0 else quote s r - ticks s * 70000000

def feeR : Plan → ℝ
  | .seven => 197 / 10^7
  | .loose => 21686 / 10^9
  | .waive => 39369 / 10^9
  | .double => 41741 / 10^9

def netUnits : Plan → ℤ
  | .seven => -88292359718027043874934030
  | .loose => -88292384112626675374934030
  | .waive => -88292606925456253140116730
  | .double => -88292640461623569855424030

theorem cert (s : Plan) : unitsAt (target s) marked = netUnits s ∧
    (∀ r ∈ marked, skip s r = true → r.sign = 1 ∧ r.key ≠ [2001]) ∧
    (marked.filter fun r => !(skip s r)).length =
      (match s with | .waive => 188 | .double => 187 | _ => 189) ∧
    (marked.filter fun r => quote s r != r.before).length =
      (if s = .double then 8 else 7) := by
  cases s <;> decide +kernel

def main (s : Plan) := Budget.mainPrice - (ticks s:ℝ) / 10^9
def next (s : Plan) := Budget.nextPrice - (ticks s:ℝ) / 10^9

theorem budget (s : Plan) :
    R-18*feeR s ≤ 12.6792453 * main s + 5.3207547 * next s +
      (unitsAt (target s) marked:ℝ)/Budget.den/10^7 := by
  rw [(cert s).1]
  cases s <;> norm_num [R,feeR,main,next,ticks,Budget.mainPrice,Budget.nextPrice,
    Budget.den,netUnits]

def Input (s : Plan) (N : ℕ) : Prop :=
  main s * H N ≤ sift N ordinary ∧ next s * H N ≤ sift N shifted ∧
    ∀ r ∈ marked, skip s r = false →
      ((quote s r:ℝ)/Budget.den - (ticks s:ℝ)/10^9) * H N ≤ obs N r

theorem pooled (s : Plan) (hn : threshold ≤ N) (h : Input s N) : Pooled N (feeR s) := by
  refine Book52.pooled N (P13.hpos (above hn)) (target s) _ _ _ h.1 h.2.1 ?_ (budget s)
  intro r hr
  cases hs : skip s r with
  | true =>
    obtain ⟨hsg,hk⟩ := (cert s).2.1 r hr hs
    simp only [target,hs,ite_true,Int.cast_zero,zero_div,zero_mul,obs,row_pool]
    refine Finset.sum_nonneg fun p _ => ?_
    simp only [term,incidence,hsg,beq_iff_eq,ite_eq_right hk]
    split <;> simp
  | false =>
    have hr' := h.2.2 r hr hs
    simp only [target,hs,Bool.false_eq_true,ite_false,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    unfold Budget.den at hr' ⊢
    linarith only [hr']

theorem count (s : Plan) (hn : threshold ≤ N) (h : Input s N) {ea eb : ℝ}
    (ha : Groups N ea) (hb : Pricing.Upper N eb) (he : 1/10^98 ≤ ea)
    (hf : feeR s + ea + eb + 1/10^98 ≤ 1/25000) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  from_groups hn (pooled s hn h) ha hb he hf

theorem seven (hn : threshold ≤ N) (h : Input .seven N)
    (ha : Groups N (1/10^5)) (hb : Pricing.Upper N (1/10^5)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  count .seven hn h ha hb (by norm_num) (by norm_num [feeR])

theorem loose (hn : threshold ≤ N) (h : Input .loose N)
    (ha : Groups N (9/10^6)) (hb : Pricing.Upper N (9/10^6)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  count .loose hn h ha hb (by norm_num) (by norm_num [feeR])

theorem waive (hn : threshold ≤ N) (h : Input .waive N)
    (ha : Groups N (3/10^7)) (hb : Pricing.Upper N (3/10^7)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  count .waive hn h ha hb (by norm_num) (by norm_num [feeR])

theorem scaled (s : Plan) (hn : threshold ≤ N) (h : Input s N) {ea eb c : ℝ}
    (ha : Groups N ea) (hb : Pricing.Upper N eb) (he : 1/10^98 ≤ ea)
    (hf : feeR s + ea + eb + c + 1/10^98 ≤ 1/25000 + 3439258/10^12) :
    c * H N < (D b170 N:ℝ) := by
  obtain ⟨k,hk⟩ := pooled s hn h
  have h₁ := group_loss hn he ha
  unfold Angular at h₁
  have h₂ := Pricing.to_upper hn hb
  have hp := P13.hpos (above hn)
  linarith only [hk,h₁,h₂,mul_le_mul_of_nonneg_right hf hp.le,
    mul_lt_mul_of_pos_right margin.1 hp,hp,finite_joint hn k]

theorem two_diagonals (hn : threshold ≤ N) (h : Input .double N)
    (ha : Groups N (8/10^7)) (hb : Pricing.Upper N (8/10^7)) :
    (98:ℝ)/10^9 * H N < (D b170 N:ℝ) :=
  scaled .double hn h ha hb (by norm_num) (by norm_num [feeR])

end Article169.Seven52
