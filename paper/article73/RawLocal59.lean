import Init
/-! Local *arithmetic* of the diagonal in the GRH variant of R59.
The input to this calculation is the squared norm after finite Fourier
orthogonality; no assertion about Eisenstein series is made here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
namespace GoldbachBelowTwo.Hydra051.RawLocal59

/-- At a prime p, `weight p b` is the number of units modulo p^b. -/
def weight (p : Nat) : Nat → Nat
  | 0 => 1
  | b+1 => p^(b+1) - p^b

/-- For b < a, a whole fibre of units modulo p^b over a unit mod p^r
has nonzero exponential sum only for b - r ≤ h, r = min b (a-b). -/
def rows (p a h : Nat) : Nat → Nat
  | 0 => 1
  | b+1 => rows p a h b +
    if b+1 - min (b+1) (a-(b+1)) ≤ h then weight p (b+1) else 0

theorem cutoff {a b h : Nat} (hb : b < a) :
    b - min b (a-b) ≤ h ↔ b ≤ (a+h)/2 := by omega

/-- The complete interior sum telescopes; it costs no divisor function of q. -/
theorem rows_eq {p a : Nat} (hp : 0 < p) (h b : Nat) (hb : b < a) :
    rows p a h b = p^(min b ((a+h)/2)) := by
  induction b with
  | zero => simp [rows]
  | succ b ih =>
    rw [rows, ih (by omega)]
    by_cases hl : b+1 ≤ (a+h)/2
    · rw [ite_eq_left ((cutoff hb).mpr hl), Nat.min_eq_left hl, Nat.min_eq_left (show b ≤ (a+h)/2 by omega), weight]
      exact Nat.add_sub_of_le (Nat.pow_le_pow_right hp (by omega))
    · rw [ite_eq_right (mt (cutoff hb).mp hl), Nat.add_zero, Nat.min_eq_right (show (a+h)/2 ≤ b by omega),
        Nat.min_eq_right (show (a+h)/2 ≤ b+1 by omega)]

/-- Last row: bound on the squared modulus of the Ramanujan polynomial.
The term with h+1=a is not zero. -/
def lastRow (p a h : Nat) : Nat :=
  if h+1 < a then 0 else if h+1 = a then p^(2*(a-1)) else (h-a+1)^2 * p^(2*a)

/-- Scaled by p^(2a); division is deferred until the real-valued estimate. -/
def mass (p a h : Nat) : Nat := p^a * rows p a h (a-1) + lastRow p a h

def loss (a h : Nat) : Nat := (a-h+1)/2

theorem root_discount (a h : Nat) : (a+1)/2 - min h ((a+1)/2) ≤ loss a h := by
  unfold loss
  omega

/-- Strictly below the boundary the formula is exact, not just an upper bound. -/
theorem interior {p a h : Nat} (hp : 0 < p) (hl : h+1 < a) :
    mass p a h = p^(2*a - loss a h) := by
  rw [mass, rows_eq hp h (a-1) (by omega), lastRow, ite_eq_left hl, Nat.add_zero, ← Nat.pow_add]
  congr 1
  unfold loss
  omega

theorem boundary {p a h : Nat} (hp : 0 < p) (he : h+1 = a) :
    p * mass p a h = (p+1) * p^(2*a - loss a h) := by
  rw [mass, rows_eq hp h (a-1) (by omega), lastRow, ite_eq_right (by omega), ite_eq_left he,
    ← Nat.pow_add, Nat.mul_add, Nat.add_mul, Nat.one_mul]
  have hx : a + min (a-1) ((a+h)/2) = 2*a - loss a h := by unfold loss; omega
  have hy : 2*a - loss a h = 2*(a-1)+1 := by unfold loss; omega
  rw [hx, hy, Nat.pow_succ p (2*(a-1)), Nat.mul_comm p (p^(2*(a-1)))]

/-- The factor above p^(-⌈(a-h)₊/2⌉) is at most (1+1/p)(h+1)^2. -/
theorem mass_bound {p a : Nat} (hp : 0 < p) (ha : 0 < a) (h : Nat) :
    p * mass p a h ≤ (p+1) * ((h+1)^2 * p^(2*a - loss a h)) := by
  have hfac : 0 < (h+1)^2 := Nat.pow_pos (by omega)
  have hmul (x : Nat) : x ≤ (h+1)^2 * x := by
    rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ hfac
  by_cases hl : h+1 < a
  · rw [interior hp hl]
    exact Nat.mul_le_mul (by omega) (hmul _)
  by_cases he : h+1 = a
  · rw [boundary hp he]
    exact Nat.mul_le_mul_left _ (hmul _)
  have hm : min (a-1) ((a+h)/2) = a-1 := by omega
  have hd : loss a h = 0 := by unfold loss; omega
  rw [mass, rows_eq hp h (a-1) (by omega), hm, lastRow, ite_eq_right hl, ite_eq_right he,
    hd, Nat.sub_zero, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_comm (p * ((h+1)^2 * p^(2*a))) ]
  apply Nat.add_le_add
  · rw [← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ, show (a+(a-1)).succ = 2*a by omega]
    exact hmul _
  · exact Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))

example : mass 3 1 0 = 4 := by decide
example : mass 3 4 2 = 2187 := by decide
#print axioms rows_eq
#print axioms interior
#print axioms boundary
#print axioms mass_bound
#print axioms root_discount
end GoldbachBelowTwo.Hydra051.RawLocal59
