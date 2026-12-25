import Stock68
import Power61
import WindowRows61
/-! Standard continuous rows. The identification is by a single permutation
of the actual seed × sign, not by matching Gram matrices. No division at mode 0. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter MeasureTheory GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review161 Review200.PrintedRaw DirichletCharacter Audit236
namespace GoldbachBelowTwo.Hydra051.Standard69
open FoldPairs FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum
open RealCut68 Projective59 PhaseRows61 MixedBlock60 PairRead60 WindowRows61
variable {q : ℕ} [NeZero q] {t : ℝ}

def label (q : ℕ) [NeZero q] : IndexB q × Bool ≃ Both q :=
  Equiv.prodCongr ((turnI q).trans (seedEquiv q)) (Equiv.refl Bool)

theorem wave (i : IndexB q × Bool) (t : ℝ) :
    ReadLine.actual q t (label q i) =
      fun z : ℍ => Regular60.E (turnI q i.1) z (spectral (branch i t)) := by
  funext z
  exact Regular60.wave (turnI q i.1) (branch i t) z

theorem coeff (ht : 0 < t) (i : IndexB q × Bool) {d : ℤ} (hd : d ≠ 0) :
    rawI q t (label q i) d = std q t i d := by
  have hb : branch i t ≠ 0 := by unfold branch; split <;> simp [ht.ne']
  apply (div_eq_iff (scale_ne t hd)).mpr
  rw [mul_comm]
  change observe critical (seed (turnI q i.1)) 1 d (branch i t) = wCol (std q) d t i
  rw [atI]
  exact Regular60.read _ 1 hb hd

theorem live (ht : 0 < t) (i : IndexB q × Bool) (reg : RegularRow q t i)
    (power : PosPower (std q t i)) :
    Live q (1/4+t^2) (rawI q t (label q i)) (ReadLine.actual q t (label q i)) := by
  rw [wave]
  obtain ⟨diff,p,s,sym⟩ := reg
  obtain ⟨M,C,bound⟩ := power
  refine ⟨⟨M,C,fun n hn => ?_⟩,p,s,Invariant61.ray (turnI q i.1) (branch i t),diff,?_⟩
  · rw [coeff ht i (Int.natCast_ne_zero.mpr hn.ne')]
    exact bound n hn
  · intro y hy
    have modes : mode150 (1/4+t^2) (rawI q t (label q i)) y =
        mode150 (1/4+t^2) (std q t i) y := by
      funext d
      by_cases hd : d = 0
      · simp [mode150,hd]
      · simp only [mode150,if_neg hd,coeff ht i hd]
    rw [modes]
    exact sym y hy

theorem standardRows (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
    0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (reg : ∀ᵐ t : ℝ, 0 < t → ∀ i, RegularRow q t i) :
    ∀ᵐ t : ℝ, 0 < t → ∀ i, Live q (1/4+t^2) (rawI q t i) (ReadLine.actual q t i) := by
  filter_upwards [reg, Power61.of_grh grh q] with t h p ht i
  obtain ⟨j,rfl⟩ := (label q).surjective i
  exact live ht j (h ht j) (p ht j)

#print axioms standardRows
end GoldbachBelowTwo.Hydra051.Standard69
