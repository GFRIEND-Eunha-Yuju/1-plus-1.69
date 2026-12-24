import SeriesBridge
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 5000000
set_option Elab.async false
namespace GoldbachBelowTwo.Hydra051.StrictPair

theorem transfer {r q A B u v k : ℕ} (hq : 0 < q) (hr : r^A < q^B)
    (ha : A = u*k) (hb : B ≤ v*k) : r^u < q^v := by
  by_contra! e
  apply hr.not_ge
  calc
    _ ≤ q^(v*k) := Nat.pow_le_pow_right hq hb
    _ = (q^v)^k := pow_mul q v k
    _ ≤ (r^u)^k := Nat.pow_le_pow_left e k
    _ = r^A := by rw [← pow_mul, ha]

/-- No real-to-integer rounding. The same two factors satisfy both strict bounds. -/
theorem descend {r q : ℕ} (hq : Nat.Prime q)
    (hr : r^100000000000000 < q^69719243072854) : r^500000 < q^349999 :=
  transfer (k := 200000000) hq.pos hr rfl (by decide)

def pairs : Prop := ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
    ∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p+q) ∨
    ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p+r*q ∧
      r^100000000000000 < q^69719243072854 ∧ r^500000 < q^349999)
open Cut59 Z216.Fold.Print.T17
theorem same_factors
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : SeriesBridge.KY35) (fo : SeriesBridge.Forum2) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    pairs := by
  obtain ⟨T, ok⟩ := Cut59.exact_series T24 ky fo sieve R27 M28 H28 grh ks
  refine ⟨T, ?_⟩
  intro N e he
  obtain ⟨p,hp,hn,h⟩ := (ok N e he).2
  refine ⟨p,hp,hn,?_⟩
  rcases h with a|⟨r,q,hr,hq,l,w,ineq⟩
  · exact Or.inl a
  · exact Or.inr ⟨r,q,hr,hq,l,w,ineq,descend hq ineq⟩

#print axioms same_factors
end GoldbachBelowTwo.Hydra051.StrictPair
