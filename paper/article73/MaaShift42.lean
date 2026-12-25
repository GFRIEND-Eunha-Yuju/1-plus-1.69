import EndForum41

/-! The Maaß field of `Joint41.Chart` from an equality of functions.
Translate the finite symmetric sums first; uniqueness then reads any nonzero signed mode
at a suitable height. No pointwise nonvanishing assumption on the Whittaker kernel. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review200.PrintedRaw (line poly)

namespace GoldbachBelowTwo.Hydra051.MaaShift42
open Forum40 FoldPairs.EKBlock

/-- Translation by `+t` multiplies the signed W coefficients by `e(m*t)`.
This statement preserves the original order of summation, even before proving positivity. -/
theorem sym150_shift {x : ℝ} {a : ℤ → ℂ} {u : ℍ → ℂ} (ha : Sym150 x a u) (t : ℝ) :
    Sym150 x (fun m ↦ eAdd ((m : ℝ) * t) * a m) (fun w ↦ u (Review205.shift t • w)) := by
  intro y hy z
  have move : Review205.shift t • line y hy z = line y hy (z + t) :=
    Review208.line_shift hy z t
  have finite (s : Finset ℤ) :
      poly 0 (mode150 x (fun m ↦ eAdd ((m : ℝ) * t) * a m) y) s z =
        poly 0 (mode150 x a y) s (z + t) := by
    unfold poly
    apply congrArg ((0 : ℂ) + ·)
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_add, Kl.eAdd_add]
    by_cases hm : m = 0
    · simp [mode150, hm]
    simp only [mode150, ite_eq_right hm]
    ring
  simpa only [move, finite] using ha y hy (z + t)

variable {F G : Maa} {L : HolData} {q : ℕ}

/-- Two charts and any common positive eigenvalue list. The zero mode is not identifiable:
`mode150` sets it to zero independently of the value in `rhoW`. -/
theorem rhoW_shift {σ τ : SL2R} {t : ℝ} (ef : Expansion F σ) (eg : Expansion G τ)
    (hev : F.ev = G.ev) (hp : ∀ i, 0 < G.ev i)
    (hs : ∀ i (w : ℍ), G.form i (τ • w) = F.form i (σ • (Review205.shift t • w)))
    (i : ℕ) (m : ℤ) (hm : m ≠ 0) :
    G.rhoW i τ m = eAdd ((m : ℝ) * t) * F.rhoW i σ m := by
  have h : Sym150 (G.ev i) (G.rhoW i τ) (fun w ↦ F.form i (σ • (Review205.shift t • w))) := by
    simpa only [hs] using eg i
  have h' := sym150_shift (ef i) t
  rw [hev] at h'
  exact sym_unique (hp i) hm h h'

/-- Test equality of the matrices, not equivalence of their cusps, also at level one. -/
theorem untwist_right (q n : ℕ) :
    untwist q (sigmaCusp q 1) n = eAdd (-((n : ℝ) / q)) := by
  by_cases hz : q = 0
  · simp [untwist, hz, eAdd]
  have hp : 0 < q := Nat.pos_of_ne_zero hz
  have hne : sigmaCusp q 1 ≠ 1 := by
    intro h
    have e := congrArg (fun g ↦ ent g 1 0) h
    have hn : Real.sqrt (q : ℝ) ≠ 0 := by positivity
    simp [ent, coe_sigmaCusp q 1 hp, hn] at e
  exact ite_eq_right hne

/-- Exactly the last conjunct of `Joint41.Chart`, using only positivity from the basis. -/
theorem maa_of_pos (ef : Expansion F 1) (eg : Expansion G (sigmaCusp q 1))
    (hev : F.ev = G.ev) (hp : ∀ i, 0 < G.ev i)
    (hs : ∀ i (w : ℍ), G.form i (sigmaCusp q 1 • w) =
      F.form i (Review205.shift (1 / (q : ℝ)) • w)) :
    ∀ i (n : ℕ), 0 < n → untwist q (sigmaCusp q 1) n * G.rhoW i (sigmaCusp q 1) n =
      F.rhoW i 1 n := by
  intro i n hn
  have h := rhoW_shift (t := 1 / (q : ℝ)) ef eg hev hp
    (fun j w ↦ by rw [one_smul]; exact hs j w) i (n : ℤ) (by exact_mod_cast hn.ne')
  rw [untwist_right, h, Int.cast_natCast, mul_one_div, ← mul_assoc, ← Kl.eAdd_add, neg_add_cancel]
  simp [eAdd]

/-- Direct insertion with the right basis already quantified in `Joint41.Chart`. -/
theorem maa_of_basis (ef : Expansion F 1) (eg : Expansion G (sigmaCusp q 1))
    (hev : F.ev = G.ev) (hb : (table G L).BasisAt q)
    (hs : ∀ i (w : ℍ), G.form i (sigmaCusp q 1 • w) =
      F.form i (Review205.shift (1 / (q : ℝ)) • w)) :
    ∀ i (n : ℕ), 0 < n → untwist q (sigmaCusp q 1) n * G.rhoW i (sigmaCusp q 1) n =
      F.rhoW i 1 n :=
  maa_of_pos ef eg hev hb.pos hs

/-- Coordinate version of the displacement for callers using `RaySum.xShift`. -/
theorem shift_eq_xShift (t : ℝ) (w : ℍ) :
    Review205.shift t • w = FoldPairs.RaySum.xShift w t := by
  apply UpperHalfPlane.ext
  rw [Review205.shift_action]
  simp [FoldPairs.RaySum.xShift]

#print axioms sym150_shift
#print axioms rhoW_shift
#print axioms untwist_right
#print axioms maa_of_pos
#print axioms maa_of_basis
#print axioms shift_eq_xShift
end GoldbachBelowTwo.Hydra051.MaaShift42
