import Split67
import EKHolCap051
/-! Compare two standard left-conjugated traces. No unconstrained sequence of
    non-holomorphic remainders, no summability assumption, no common row type.
    The same negative windows control all positive frequencies and all tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups ComplexConjugate ContDiff
open Filter MeasureTheory Topology GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Audit236 Z216.Fold.Print.T17 Z216.Fold.Print
namespace GoldbachBelowTwo.Hydra051.RealCut68
open FoldPairs FoldPairs.EKBlock FoldPairs.RaySum
variable {T F : Maa} {H K : HolData} {z h n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {r : ℝ → X → ℤ → ℂ} {s : ℝ → Y → ℤ → ℂ}

def densityII (h : ℕ) (r : ℝ → X → ℤ → ℂ) (l : ℤ) : ℝ → ℂ :=
  product (wCol r h) (wCol r l)

def totalII (T : Maa) (H : HolData) (dt : (table T H).Discrete)
    (z h : ℕ) (r : ℝ → X → ℤ → ℂ) : Prop :=
  ∀ l : ℕ, 0 < l → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ Set.Ioi 0 →
    Tendsto (jointII T H dt (densityII h r l) h l f) atTop (𝓝 (geomII z h l f))

variable (hz : 0 < z) (hh : 0 < h)
    (cmp : Windows T F h (fun j => densityII h r (Review101.idx true (j+1)))
      (fun j => densityII h s (Review101.idx true (j+1))))
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (base : (table F K).BasisAt z)
    (dt : (table T H).Discrete)
    (rows : ∀ᵐ t : ℝ, 0 < t → (∀ i, ContWRow z (1/4+t^2) (r t i)) ∧
      (∀ i, ContWRow z (1/4+t^2) (s t i)))
    (tt : totalII T H dt z h r) (tf : totalII F K base.discrete z h s)
include hz hh cmp et ef ct base dt rows tt tf

theorem readII (k : Weights false) (l : ℕ) (hl : 0 < l) :
    holMix H k.val h 1 l = holMix K k.val h 1 l := by
  have ha := Windows.contII_of_rows (L := wCol r h) (K := wCol s h) (r := r) (s := s) cmp hz rows
  have hc : densityII h r l =ᵐ[plusMeasure] densityII h s l := by
    filter_upwards [ha] with t ht
    exact ht l hl
  have eq := Split67.separate (fun i => massII H h l i - massII K h l i) (by
    intro f hd hs hp
    have lim := (tt l hl f hd hs hp).sub (tf l hl f hd hs hp)
    rw [sub_self] at lim
    apply lim.congr'
    filter_upwards with j
    simp only [jointII, discII_cap hz cmp hh hl et ef ct base dt,
      contII_cap hc, sub_mul, Finset.sum_sub_distrib]
    ring) k
  have hn : (Real.sqrt ((h:ℝ)*l):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hk : ((k.val-1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k.val-1)).ne'
  exact mul_left_cancel₀ hk (mul_right_cancel₀ hn (sub_eq_zero.mp eq))

/-- Transfer to every mixed strict cutoff with the original two bases. -/
theorem mixed (hn : 0 < n)
    (cH : ∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i))
    (cK : ∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (K.form k.val i))
    (b : Bool) (f : ℝ → ℂ) (j : ℕ) :
    (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table T H) z h n f k.val i) =
      (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i) :=
  hol_cap_if T F b (fun _ => crossH_of_II T F hz hn cH cK
    (readII hz hh cmp et ef ct base dt rows tt tf)) f j

#print axioms readII
#print axioms mixed
end GoldbachBelowTwo.Hydra051.RealCut68
