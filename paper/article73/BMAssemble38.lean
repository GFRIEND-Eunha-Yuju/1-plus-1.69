import BMWidth38
import BMConj38
import BMScale38
import BMSection38
import BMCanonical38
import BMExtend38
import BMWindow38
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 100000
noncomputable section
open scoped UpperHalfPlane Classical
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral Review208
open Review200.PrintedRaw Scalar208
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals whittaker)
namespace GoldbachBelowTwo.Hydra051.Bridge38

/-- A projective cover, without a formula for the cardinality or an analytic hypothesis. -/
theorem cover (q : ℕ) (hq : 0 < q) :
    ∃ σ : Review205.Seeds q → SL2R, (∀ i, IsScalingMatrix q (σ i)) ∧
      (∀ i, i.val = Review205.orbit q (σ i)) ∧ Covers q σ := by
  apply seed_section
  intro u
  obtain ⟨w,hw,hd⟩ := width_dvd q hq u.c
  exact scale_lift u w hw hd (conj_iff q u)

/-- Use one series for all heights. The extension chosen here has its values
fixed on the entire critical line, not just a.e. separately at each point. -/
theorem assemble {C e : ℝ} {q : ℕ} (hq : 0 < q)
    (cont : ∀ S : Review205.Seeds q, ∀ p : ℍ,
       ∃ g, ExtendsHalf (Review205.heightSeries S.val p) g)
    (rows : ∀ᵐ t : ℝ, ∀ S : Review205.Seeds q,
       HasRows (Review205.wave critical S t) t (fun d => canonical S d t))
    (diag : ∀ [Fintype (Review205.Seeds q)], ∀ n : ℕ, 0 < n →
       positiveBM C e q (root q) n (fun i t => whittaker n
         (fun S : Review205.Seeds q => observe critical S 1 (n:ℤ)) i t)) :
    HeightDiagonals C e q := by
  let := finite_seeds hq
  let fi := Fintype.ofFinite (Review205.Seeds q)
  obtain ⟨σ,hσ,hseed,hcover⟩ := cover q hq
  choose E hE hcrit using fun S => realize S (cont S)
  refine ⟨Review205.Seeds q, fi, σ, hσ, E, canonical, hcover, ?_, ?_, ?_⟩
  · intro i p
    refine ⟨(hE i p).1, fun s => ?_⟩
    rw [(hE i p).2 s, hseed i]
    exact (coset_hasSum (hσ i) p s).tsum_eq.symm
  · intro i y hy
    filter_upwards [rows] with t ht
    obtain ⟨A,hs,hw⟩ := ht i
    apply height_of_series (A:=A) _ hw y hy
    intro v
    rw [hcrit i t v]
    exact hs v
  · intro n hn
    have ec : (fun i : Review205.Seeds q => canonical i (n:ℤ)) =
        (fun i t => whittaker n (fun S : Review205.Seeds q => observe critical S 1 (n:ℤ)) i t) := by
      funext i t
      rw [canonical, Int.natAbs_natCast]
    rw [ec]
    exact @diag fi n hn

#print axioms cover
#print axioms assemble
end GoldbachBelowTwo.Hydra051.Bridge38
