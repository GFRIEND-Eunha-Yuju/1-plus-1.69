import HeckeAudit207
/-! The first nonzero positive mode, possibly not the first mode, eliminates
    all bad-index issues in the local Hecke relation. No newform assumption. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open Review207.Budget Finset
namespace GoldbachBelowTwo.Hydra051.Satake
variable {q m p : ℕ} {a u : ℕ → ℂ}

/-- Prime operator applied to an index divisible by that prime. -/
theorem step (h : H q a u) (hp : p.Prime) (hq : p.Coprime q) (hm : 0 < m) :
    a p * u (p*m) = u (p*(p*m)) + u m := by
  rw [h p (p*m) hp.pos hq (mul_pos hp.pos hm),
      Nat.gcd_eq_left (dvd_mul_right p m), hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp only [one_pow, Nat.div_one]
  rw [← mul_assoc, sq, Nat.mul_div_cancel_left _ (mul_pos hp.pos hp.pos)]

/-- Every prime factor of a minimal nonvanishing mode divides the level. -/
theorem bad_support (h : H q a u) (hm : 0 < m) (hne : u m ≠ 0)
    (hmin : ∀ b : ℕ, 0 < b → b < m → u b = 0)
    (hp : p.Prime) (hq : p.Coprime q) : ¬ p ∣ m := by
  rintro ⟨b, rfl⟩
  have hb := Nat.pos_of_mul_pos_left hm
  have small : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
  have h0 := hmin b hb small
  by_cases d : p ∣ b
  · obtain ⟨c, rfl⟩ := d
    have hc := Nat.pos_of_mul_pos_left hb
    have hc' : c < p*c := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hc
    have e := step h hp hq hc
    rw [h0, hmin c hc (hc'.trans small), mul_zero, add_zero] at e
    exact hne e.symm
  · exact hne ((h.single hp.pos hq hb (hp.coprime_iff_not_dvd.mpr d)).trans
        (by rw [h0,mul_zero]))

/-- No hypothesis on u(1), and no condition on coefficients at bad indices. -/
theorem anchor (h : H q a u) (nz : ∃ m, 0 < m ∧ u m ≠ 0) :
    ∃ m, 0 < m ∧ u m ≠ 0 ∧ ∀ n : ℕ, 0 < n → n.Coprime q → n.Coprime m := by
  classical
  let m := Nat.find nz
  obtain ⟨hm, hne⟩ := Nat.find_spec nz
  have min' : ∀ b : ℕ, 0 < b → b < m → u b = 0 := by
    intro b hb hlt
    by_contra hn
    exact Nat.find_min nz hlt ⟨hb,hn⟩
  refine ⟨m,hm,hne,fun n _ hn => Nat.coprime_of_dvd ?_⟩
  exact fun _ hp hd => bad_support h hm hne min' hp (hn.of_dvd_left hd)

/-- The exact input needed for local root bounds and multiplicativity. -/
theorem relations (h : H q a u) (nz : ∃ m, 0 < m ∧ u m ≠ 0) :
    (∃ m, 0 < m ∧ u m ≠ 0 ∧ ∀ n : ℕ, 0 < n → n.Coprime q → u (n*m) = a n * u m) ∧
    a 1 = 1 ∧
    (∀ x y : ℕ, 0 < x → 0 < y → x.Coprime q → y.Coprime q → x.Coprime y →
      a (x*y) = a x * a y) ∧
    (∀ p : ℕ, p.Prime → p.Coprime q → ∀ k : ℕ,
      a (p^(k+2)) = a p * a (p^(k+1)) - a (p^k)) := by
  obtain ⟨m,hm,hn,hc⟩ := anchor h nz
  have e : ∀ n : ℕ, 0 < n → n.Coprime q → u (n*m) = a n * u m :=
    fun n hp hq => h.single hp hq hm (hc n hp hq)
  refine ⟨⟨m,hm,hn,e⟩, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hn
    rw [← e 1 one_pos (Nat.coprime_one_left q), one_mul, one_mul]
  · intro x y hx hy xq yq xy
    apply mul_right_cancel₀ hn
    rw [← e _ (mul_pos hx hy) (xq.mul_left yq), mul_assoc x y m,
        h.single hx xq (mul_pos hy hm) (xy.mul_right (hc x hx xq)),
        e y hy yq, mul_assoc]
  · intro p hp hq k
    have pe (j : ℕ) := e (p^j) (pow_pos hp.pos j) (hq.pow_left j)
    have s := step h hp hq (mul_pos (pow_pos hp.pos k) hm)
    have pow (j : ℕ) : p * (p^j*m) = p^(j+1)*m := by rw [pow_succ', mul_assoc]
    rw [pow k, pow (k+1), pe (k+1), pe (k+2), pe k] at s
    apply mul_right_cancel₀ hn
    rw [sub_mul,mul_assoc,s,add_sub_cancel_right]
end GoldbachBelowTwo.Hydra051.Satake
