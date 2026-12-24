import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.Independent.R11
namespace PrimeStep
def lower (q p m : ℕ) (f : ℕ → ℂ) : ℂ :=
  if p ∣ q then 0 else if p ∣ m then f (m/p) else 0

def Recurs (q : ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ (p h n : ℕ), p.Prime → 0 < h → 0 < n →
    F (p*h) n + lower q p h (fun m => F m n) =
    F h (p*n) + lower q p n (F h)

theorem Recurs.add {q : ℕ} {F G : ℕ → ℕ → ℂ} (u : Recurs q F) (v : Recurs q G) :
    Recurs q (fun h n => F h n + G h n) := by
  intro p h n hp hh hn
  specialize u p h n hp hh hn
  specialize v p h n hp hh hn
  unfold lower at *
  split_ifs at * <;> linear_combination u + v

theorem first {q : ℕ} {F G : ℕ → ℕ → ℂ} (u : Recurs q F) (v : Recurs q G)
    (e : ∀ n, 0 < n → F 1 n = G 1 n) :
    ∀ h n, 0 < h → 0 < n → F h n = G h n := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind m ih =>
    intro n hm hn
    by_cases em : m = 1
    · exact em.symm ▸ e n hn
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd em
    obtain ⟨d,rfl⟩ := hpm
    have hd : 0 < d := Nat.pos_of_ne_zero fun z => by simp [z] at hm
    have lt : d < p*d := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
    have L : lower q p d (fun z => F z n) = lower q p d (fun z => G z n) := by
      unfold lower
      split_ifs with _ he
      · rfl
      · exact ih (d/p) (lt_trans (Nat.div_lt_self hd hp.one_lt) lt) n
          (Nat.div_pos (Nat.le_of_dvd hd he) hp.pos) hn
      · rfl
    have R : lower q p n (F d) = lower q p n (G d) := by
      unfold lower
      split_ifs with _ he
      · rfl
      · exact ih d lt (n/p) hd (Nat.div_pos (Nat.le_of_dvd hn he) hp.pos)
      · rfl
    suffices F (p*d) n + lower q p d (fun z => F z n) = G (p*d) n + lower q p d (fun z => F z n) from add_right_cancel this
    rw [u p d n hp hd hn,L,v p d n hp hd hn,R,ih d lt (p*n) hd (Nat.mul_pos hp.pos hn)]
end PrimeStep
end GoldbachBelowTwo.Hydra051.Independent.R11

