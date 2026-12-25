import Article66
import EKHolSupply051
import EKHolJoint051
/-! Calibrate the long bar using ordinary truncated traces at infinity.
    There is no unconditional-summability or pointwise-weight hypothesis. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
noncomputable section
open scoped Classical ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17
open Z216.Fold.Print (holo)
namespace GoldbachBelowTwo.Hydra051.Split67
open FoldPairs.EKBlock

def longMass (G : HolData) (h l : ℕ) (k : Weights false) : ℂ :=
  ((k.val-1).factorial:ℂ) *
    conj (∑ i, psiQ k.val (G.form k.val i) 1 h * psiQ k.val (G.form k.val i) 1 l) *
    (Real.sqrt ((h:ℝ)*l):ℂ)

/-- Nonholomorphic cutoffs need not coincide. Only their difference has to vanish.
    The two row families must be fixed before varying the frequency and the test. -/
def InfinityPair (q h : ℕ) (G K : HolData) : Prop :=
  (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (G.form k.val i)) ∧
  ∀ l : ℕ, 0 < l → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ Set.Ioi 0 → ∃ A B : ℕ → ℂ,
    Tendsto (fun j => A j + ∑ k ∈ below false j, longMass G h l k * holo f k.val)
      atTop (𝓝 (geomII q h l f)) ∧
    Tendsto (fun j => B j + ∑ k ∈ below false j, massII K h l k * holo f k.val)
      atTop (𝓝 (geomII q h l f)) ∧
    Tendsto (fun j => A j - B j) atTop (𝓝 0)

theorem separate (a : Weights false → ℂ)
    (e : ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
      Tendsto (fun j => ∑ k ∈ below false j, a k * holo f k.val) atTop (𝓝 0))
    (k : Weights false) : a k = 0 := by
  obtain ⟨u,B,g,hu,ok,hg,bound⟩ := test_supply
  have hb := bound a (e g hg.1 hg.2.1 hg.2.2)
  refine peel_unique hu a hb ?_ k
  filter_upwards [peel_summable hu (a:=a) hb, self_mem_nhdsWithin] with x hs hx
  have tx := ok x hx
  have z := e (u x) tx.1 tx.2.1 tx.2.2
  exact (tendsto_nhds_unique (hs.hasSum.comp (below_top false)) z) ▸ hs.hasSum

theorem calibrate {q h : ℕ} {G K : HolData} (hh : 0 < h) (pair : InfinityPair q h G K) :
    LongBar66.CalibrationII q h G K := by
  intro k
  refine ⟨pair.1 k, ?_⟩
  intro l hl
  have eq := separate (fun i => longMass G h l i - massII K h l i) (by
    intro f hf hc ht
    obtain ⟨A,B,hA,hB,hAB⟩ := pair.2 l hl f hf hc ht
    have lim := (hA.sub hB).sub hAB
    rw [sub_self, sub_zero] at lim
    apply lim.congr'
    filter_upwards with j
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring) k
  have hn : (Real.sqrt ((h:ℝ)*l):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hk : ((k.val-1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k.val-1)).ne'
  exact mul_left_cancel₀ hk (mul_right_cancel₀ hn (sub_eq_zero.mp eq))

#print axioms separate
#print axioms calibrate
end GoldbachBelowTwo.Hydra051.Split67
