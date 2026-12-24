import Law11
import Iff10
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
namespace Sampling
open H10 Moves R10.Kuz
variable {q h n : ℕ} {f g : ℝ → ℂ}

def White (f : ℝ → ℂ) : Prop := ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0
def node (q h n : ℕ) (c : AdmC q) :=
  4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c.val * Real.sqrt q)

theorem inj [NeZero q] (hh : 0 < h) (hn : 0 < n) : Function.Injective (node q h n) := by
  intro a b e
  have hq := NeZero.pos q
  have ha := a.property.1
  have hb := b.property.1
  unfold node at e
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  have t := mul_left_cancel₀ (show 4 * Real.pi * Real.sqrt ((h:ℝ) * n) ≠ 0 by positivity) e
  exact Subtype.ext (Nat.cast_injective (mul_right_cancel₀ (Real.sqrt_pos.2 (Nat.cast_pos.mpr hq)).ne' t.symm))

theorem real_smooth {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => (w x:ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hw

theorem mul_test {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hf : FoldPairs.test f) :
    FoldPairs.test (fun x => w x * f x) :=
  ⟨hw.mul hf.1,hf.2.1.mul_left,tsupport_mul_subset_right.trans hf.2.2⟩

theorem const_test (a : ℂ) (hf : FoldPairs.test f) : FoldPairs.test (a • f) :=
  mul_test (w:=fun _ => a) contDiff_const hf

def tooth (a b x : ℝ) := (x-a)^2 / ((x-a)^2 + (x-b)^2)
theorem denom {a b : ℝ} (e : a ≠ b) (x : ℝ) : 0 < (x-a)^2 + (x-b)^2 := by
  by_cases k : x = a
  · subst x
    have h := sub_ne_zero.mpr e
    positivity
  · have h := sub_ne_zero.mpr k
    positivity

def part (a b : ℝ) (f : ℝ → ℂ) := fun x => (tooth a b x:ℂ) * f x
theorem smooth {a b : ℝ} (e : a ≠ b) (hf : FoldPairs.test f) : FoldPairs.test (part a b f) := by
  apply mul_test _ hf
  apply real_smooth
  unfold tooth
  apply ContDiff.div
  · fun_prop
  · fun_prop
  · exact fun x => (denom e x).ne'

theorem white (a b : ℝ) (r : White f) : White (part a b f) := by
  intro x
  have p : 0 ≤ tooth a b x := by unfold tooth; positivity
  simpa [part,(r x).2] using mul_nonneg p (r x).1

theorem partition {a b : ℝ} (e : a ≠ b) : part a b f + part b a f = f := by
  funext x
  have t : tooth a b x + tooth b a x = 1 := by
    unfold tooth
    rw [add_comm ((x-b)^2) ((x-a)^2),← add_div,div_self (denom e x).ne']
  simp only [Pi.add_apply,part,← add_mul,← Complex.ofReal_add,t,Complex.ofReal_one,one_mul]

theorem smaller (hf : FoldPairs.test f) {c d : AdmC q} (hc : c ∈ moduli q h n hf)
    (hg : FoldPairs.test (part (node q h n c) (node q h n d) f)) :
    (moduli q h n hg).card < (moduli q h n hf).card := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    rw [mem_moduli] at hi ⊢
    exact right_ne_zero_of_mul hi
  · intro s
    have t := (mem_moduli q h n hg c).mp (s hc)
    simp [H10.cutoff,part,tooth,node] at t
#print axioms smaller
end Sampling
end R11
end GoldbachBelowTwo.Hydra051.Independent
