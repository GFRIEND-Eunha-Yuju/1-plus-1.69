import Article169.Threshold
import Article169.P04
import Article169.P19

noncomputable section
set_option autoImplicit false
namespace Article169

/-- Log coordinates are multiples of 10^(-8). Prices are in units of 10^(-18)
after division by H and the maximum weight. -/
structure Cell where
  a : ℕ
  z : ℕ
  lo : ℕ
  hi : ℕ
  quad : Bool

def coord (a : ℕ) : ℝ := (a:ℝ) / 10^8
def unitPrice (v : ℕ) : ℝ := (v:ℝ) / 10^18

def chain : ℕ → List Cell → ℕ → Bool
  | a, [], z => a == z
  | a, r :: rs, z => (a == r.a) && decide (a < r.z) &&
    decide (r.hi + 7759728389600 < r.lo) &&
    decide (r.hi * 10^9 < r.lo * 998870632) && chain r.z rs z

theorem covers {rs : List Cell} {a z : ℕ} (hc : chain a rs z = true)
    {x : ℝ} (ha : coord a ≤ x) (hz : x < coord z) :
    ∃ r ∈ rs, coord r.a ≤ x ∧ x ≤ coord r.z ∧
      unitPrice r.hi + 0.0000077597283896 < unitPrice r.lo ∧
      unitPrice r.hi < 0.998870632 * unitPrice r.lo := by
  induction rs generalizing a with
  | nil =>
    simp [chain] at hc
    subst a
    exact (not_lt_of_ge ha hz).elim
  | cons r rs ih =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨h, _⟩, hgap⟩, hratio⟩, ht⟩ := hc
    subst a
    by_cases hx : x ≤ coord r.z
    · refine ⟨r, List.mem_cons_self, ha, hx, ?_, ?_⟩
      · have e : (r.hi:ℝ) + 7759728389600 < r.lo := by exact_mod_cast hgap
        unfold unitPrice
        linarith only [e]
      · have e : (r.hi:ℝ) * 10^9 < r.lo * 998870632 := by exact_mod_cast hratio
        unfold unitPrice
        linarith only [e]
    · obtain ⟨s, hs, h⟩ := ih ht (le_of_not_ge hx)
      exact ⟨s, List.mem_cons_of_mem _ hs, h⟩

theorem combine_chain {a b c : ℕ} {s t : List Cell}
    (h : chain a s b = true) (k : chain b t c = true) : chain a (s ++ t) c = true := by
  induction s generalizing a with
  | nil =>
    simp [chain] at h
    subst a
    exact k
  | cons r s ih =>
    simp only [List.cons_append, chain, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

def Cell.weight (r : Cell) (N : ℕ) : ℕ → ℝ :=
  if r.quad then P19.quadW N else P19.triW N

def Cell.cap (r : Cell) (N : ℕ) : ℝ :=
  if r.quad then Real.log N / 4 else Real.log N

/-- The two separate analytic inequalities required at this specific cell. -/
def Prices (N : ℕ) (w : ℕ → ℝ) (M lo hi : ℝ) : Prop :=
  lo * (M * H N) ≤ freeSum N w ∧ wedgeSum bAll N w ≤ hi * (M * H N)

theorem weighted_transfer {N : ℕ} {w : ℕ → ℝ} {M lo hi c : ℝ}
    (hN : 4 ≤ N) (hM : 0 < M) (hw : ∀ p ∈ primes N, 0 ≤ w p ∧ w p ≤ M)
    (h : Prices N w M lo hi) (hg : hi + c < lo) :
    c * H N < (D bAll N:ℝ) := by
  have hh := P13.hpos (show 2 ≤ N by omega)
  have h1 := mul_lt_mul_of_pos_right hg (mul_pos hM hh)
  apply lt_of_mul_lt_mul_left _ hM.le
  linarith only [h1, h.1, h.2, P04.weighted bAll N w M hM.le hw]

theorem Cell.bound (r : Cell) {N : ℕ} (hN : 4 ≤ N) :
    0 < r.cap N ∧ ∀ p ∈ primes N, 0 ≤ r.weight N p ∧ r.weight N p ≤ r.cap N := by
  have hp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  unfold Cell.cap Cell.weight
  split
  · exact ⟨by positivity, P19.quad hN⟩
  · exact ⟨hp, P19.weight hN⟩

end Article169
