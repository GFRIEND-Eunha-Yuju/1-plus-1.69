import Bump11
import Point11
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

variable [NeZero q] {b : Bool}
def Atom (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) : Prop :=
  ∀ (c : AdmC q) (f : ℝ → ℂ), FoldPairs.test f → White f → UnitAt q h n c f →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      geoWeight q b h n c = side C H J b f h n

variable (u : Topa24) (s : Sieve) (hh : 0 < h) (hn : 0 < n) (w : Atom q b h n)
include u s hh hn w

theorem unit_valid (hf : FoldPairs.test f) (r : White f) {c : AdmC q} (e : UnitAt q h n c f) :
    Valid q b h n f := by
  intro D
  obtain ⟨C,H,J,a,y⟩ := w c f hf r e
  exact (frame u s b hh hn hf C H J a D).mp ((unit_geo b e).trans y)

theorem null_valid (hf : FoldPairs.test f) (r : White f)
    (z : ∀ d, H10.cutoff q h n f d = 0) : Valid q b h n f := by
  obtain ⟨c,g,tg,rg,eg⟩ := unit_exists (q:=q) hh hn
  have v := unit_valid u s hh hn w tg rg eg
  have t := B14.test_add hf tg
  have wr : White (f+g) := by
    intro x
    simp only [Pi.add_apply,Complex.add_re,Complex.add_im,(r x).2,(rg x).2,add_zero,and_true]
    exact add_nonneg (r x).1 (rg x).1
  have e : UnitAt q h n c (f+g) := by
    intro d
    change H10.cutoff q h n f d + H10.cutoff q h n g d = _
    rw [z d,zero_add,eg d]
  have a := add u s hh hn t (const_test (-1) tg) (unit_valid u s hh hn w t wr e)
    (scale u s hh hn (-1) tg v)
  simpa using a

theorem single_valid (hf : FoldPairs.test f) (r : White f)
    (one : (moduli q h n hf).card ≤ 1) : Valid q b h n f := by
  by_cases z : ∀ d, H10.cutoff q h n f d = 0
  · exact null_valid u s hh hn w hf r z
  push Not at z
  obtain ⟨c,hc⟩ := z
  let y := node q h n c
  let a := H10.cutoff q h n f c
  have ha : a ≠ 0 := hc
  have re : a = ((f y).re:ℂ) := by
    change f y = _
    exact Complex.ext rfl (r y).2
  have wr : White (a⁻¹ • f) := by
    intro x
    rw [re]
    simpa [Pi.smul_apply,smul_eq_mul,← Complex.ofReal_inv,(r x).2] using
      mul_nonneg (inv_nonneg.mpr (r y).1) (r x).1
  have e : UnitAt q h n c (a⁻¹ • f) := by
    intro d
    change a⁻¹ * H10.cutoff q h n f d = _
    by_cases k : d = c
    · subst d
      exact (inv_mul_cancel₀ ha).trans (by simp)
    · have nd : H10.cutoff q h n f d = 0 := by
        by_contra t
        exact k ((Finset.card_le_one.mp one) _ ((mem_moduli q h n hf d).mpr t)
          _ ((mem_moduli q h n hf c).mpr hc))
      simp [nd,k]
  have v := unit_valid u s hh hn w (const_test _ hf) wr e
  simpa only [smul_smul,mul_inv_cancel₀ ha,one_smul] using
    scale u s hh hn a (const_test _ hf) v

theorem recover (hf : FoldPairs.test f) (r : White f) : Valid q b h n f := by
  suffices ∀ m : ℕ, ∀ (g : ℝ → ℂ) (hg : FoldPairs.test g), White g →
      (moduli q h n hg).card ≤ m → Valid q b h n g from this _ f hf r le_rfl
  intro m
  induction m with
  | zero =>
    intro g hg z d
    exact single_valid u s hh hn w hg z (by omega)
  | succ m ih =>
    intro g hg z d
    by_cases small : (moduli q h n hg).card ≤ 1
    · exact single_valid u s hh hn w hg z small
    obtain ⟨a,ha,c,hc,ac⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
    have e := (inj hh hn).ne ac
    have l := smooth e hg
    have j := smooth e.symm hg
    have x := ih _ l (white _ _ z) (Nat.le_of_lt_succ ((smaller hg ha l).trans_le d))
    have y := ih _ j (white _ _ z) (Nat.le_of_lt_succ ((smaller hg hc j).trans_le d))
    simpa only [partition e] using add u s hh hn l j x y

#print axioms null_valid
#print axioms single_valid
#print axioms recover
end Sampling
end R11
end GoldbachBelowTwo.Hydra051.Independent
