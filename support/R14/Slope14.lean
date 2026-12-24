
import Printed13
import I14
import H13
import H18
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Ray
open Z216.Fold.Print.T17.LocalJ (coeff)
open BesselPort214.Ord.T17Paper (formula formula_zero extend_J)
variable {x t X Y : ℝ} {f : ℝ → ℂ}

theorem slope (ht : 1 ≤ t) :
    ∃ W : ℝ → ℂ, (∀ x, 0 < x → R75.Equation 1 t x (Green75.J t) W) ∧
      ‖W 1‖ ≤ 32 * t := by
  let w := 2*Complex.I*(t:ℂ)
  let c := 2 * (Real.pi:ℂ) * Complex.I / Complex.sinh (Real.pi*(t:ℂ))
  have hw : w.re = 0 := by simp [w]
  have hw2 : w^2 = -(4:ℂ) * (t:ℂ)^2 := by
    unfold w
    rw [mul_pow, mul_pow, Complex.I_sq]; ring
  refine ⟨fun x => c * (JEquation75.first w x - JEquation75.first (-w) x), ?_,?_⟩
  · intro x hx
    have p := JEquation75.single t hw hw2 hx
    have m := JEquation75.single (w := -w) t (by simp [hw]) (by rw [neg_sq, hw2]) hx
    constructor
    · change HasDerivAt (fun y => c * (besselJ w y - besselJ (-w) y)) _ x
      convert (p.1.sub m.1).const_mul c using 1; ring
    · change HasDerivAt _ (-(R75.pole 1 t x:ℂ) * (c * (besselJ w x - besselJ (-w) x)) / x) x
      convert (p.2.sub m.2).const_mul c using 1; ring
  have ht0 : 0 < t := by linarith
  have hc : conj (w + 1) = -w + 1 := by
    simp only [w,map_add,map_one,map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
    ring
  have hn : ‖coeff 0 (-w) 1‖ = ‖coeff 0 w 1‖ := by
    rw [I12.coeff_zero_norm zero_lt_one (by simp [hw]),I12.coeff_zero_norm zero_lt_one hw,
        ← hc,Complex.Gamma_conj,Complex.norm_conj]
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (by positivity)
  have hw' : ‖w‖ = 2*t := by simp [w,abs_of_pos ht0]
  have e := I12.first_bound (w:=-w) (by simp [hw])
  rw [norm_neg,hn] at e
  have a := (norm_sub_le (JEquation75.first w 1) (JEquation75.first (-w) 1)).trans (add_le_add (I12.first_bound hw) e)
  rw [hw',← two_mul] at a
  have hc' : ‖c‖ = 2 * Real.pi / Real.sinh (Real.pi*t) := by
    unfold c
    rw [norm_div,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat,
      ← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_of_nonneg hs.le,
      mul_one]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans ?_
  rw [hc']
  have s := I12.scale_bound ht
  rw [← I12.leading zero_lt_one ht0] at s
  have d : 16 / Real.sqrt t ≤ 16 := div_le_self (by norm_num) (Real.one_le_sqrt.mpr ht)
  have s' : 4 * Real.pi / Real.sinh (Real.pi*t) * (2 * ‖coeff 0 w 1‖) ≤ 16 := s.trans d
  calc
    _ = (4 * Real.pi / Real.sinh (Real.pi*t) * (2 * ‖coeff 0 w 1‖)) * ((2*t+1/2)*(2/3)) := by ring
    _ ≤ 16 * ((2*t+1/2)*(2/3)) := mul_le_mul_of_nonneg_right s' (by positivity)
    _ ≤ _ := by linarith

theorem bounded (ht : 1 ≤ t) :
    ∃ W : ℝ → ℂ, (∀ x, 0 < x → R75.Equation 1 t x (Green75.J t) W) ∧
      (∀ x, 0 < x → ‖Green75.J t x‖ ≤ 24) ∧
      ∀ x, 1 ≤ x → t ≤ 16*x → ‖W x‖ ≤ 800*x := by
  obtain ⟨W,he,hw⟩ := slope ht
  have v : ‖Green75.J t 1‖ ≤ 16 := J17.kernel_large zero_lt_one le_rfl ht
  have h : ‖W 1‖ ^ 2 / (4 * t ^ 2 + (1:ℝ) ^ 2) ≤ 256 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hw 2]
  have p (x : ℝ) (hx : 1 ≤ x) : I12.energy t (Green75.J t) W x ≤ 512 := by
    refine (I12.energy_anti he (show (1:ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)
      (show x ∈ Ioi 0 from mem_Ioi.mpr (zero_lt_one.trans_le hx)) hx).trans ?_
    unfold I12.energy
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) v 2]
  refine ⟨W,he,?_,?_⟩
  · intro x hx
    rcases le_total x 1 with e|e
    · exact (J17.kernel_large hx e ht).trans (by norm_num)
    have b := p x e
    unfold I12.energy at b
    nlinarith [show 0 ≤ ‖W x‖ ^ 2 / (4 * t ^ 2 + x ^ 2) by positivity]
  intro x hx htx
  have b := p x hx
  unfold I12.energy at b
  have a := (div_le_iff₀ (show 0 < 4 * t ^ 2 + x ^ 2 by positivity)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans b)
  nlinarith [pow_le_pow_left₀ (show 0 ≤ t by linarith) htx 2]

#print axioms slope
#print axioms bounded
end Ray
end R14
end GoldbachBelowTwo.Hydra051.Independent
