import Geometry17
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

open Projective59 SeriesBridge
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.External.Zhu.A10.NZSpec
open GoldbachBelowTwo.Spectral.R1 GoldbachBelowTwo.Spectral.R1b.MidFreq GoldbachBelowTwo.Zhu.A10.SepG GoldbachBelowTwo.V7Port.Lichtman

namespace Geometry17
open Reverse64.Phase
variable {q : ℕ} [NeZero q]

private theorem sigma_delta_inj {c : ℕ} (hc : 0 < c) (hd : c.Coprime q) :
    Set.InjOn Prod.snd (doubleCosetReps q 1 (sigmaCusp q 1) (c * Real.sqrt q)) := by
  rw [doubleCosetReps_sigmaOne (NeZero.pos q) hc hd, Finset.coe_image]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
  have hx' : x < c ∧ x.Coprime c := by simpa only [Kl.U, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_range] using hx
  have hy' : y < c ∧ y.Coprime c := by simpa only [Kl.U, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_range] using hy
  have he : crtD q c hd x = crtD q c hd y := by
    have H := congrArg (fun a : ℝ ↦ a * Real.sqrt q) hxy
    simp only [repOf, div_mul_cancel₀ _ (sqrt_pos_of q (NeZero.pos q)).ne'] at H
    exact_mod_cast H
  have ex := mul_crtD hc hd hx'.2
  have ey := mul_crtD hc hd hy'.2
  rw [he] at ex
  have e : (x : ZMod c) = (y : ZMod c) := by
    calc
      (x : ZMod c) = x * ((y : ZMod c) * (crtD q c hd y : ZMod c)) := by rw [ey, mul_one]
      _ = ((x : ZMod c) * (crtD q c hd y : ZMod c)) * y := by ring
      _ = (y : ZMod c) := by rw [ex, one_mul]
  have H := (ZMod.natCast_eq_natCast_iff x y c).mp e
  unfold Nat.ModEq at H
  rw [Nat.mod_eq_of_lt hx'.1, Nat.mod_eq_of_lt hy'.1] at H
  rw [H]

/-- A lower-right representative δ in [0,γ) occurs exactly once if it occurs at all. -/
theorem delta_inj (q : ℕ) [NeZero q] (γ : ℝ) :
    Set.InjOn Prod.snd (doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ) := by
  intro p hp r hr e
  have hγ : 0 < γ := hp.1.trans_lt hp.2.1
  obtain ⟨c,hc,hd,rfl⟩ := fricke_modulus.mp
    ((printed_modulus (q:=q) (γ:=γ)).mpr ⟨hγ,p,hp⟩)
  have hbij := reps_bij (fricke_shifts (NeZero.pos q)) hγ
  apply hbij.injOn hp hr
  apply sigma_delta_inj hc hd (hbij.mapsTo hp) (hbij.mapsTo hr)
  simp only [roll, e]

/-- Reindex any finite double-coset test by the printed δ representatives. -/
theorem sum_delta (q : ℕ) [NeZero q] (γ : ℝ) (F : ℝ × ℝ → ℂ) :
    (∑ p ∈ (reps_finite q γ).toFinset, F p) =
      ∑ d ∈ (reps_finite q γ).toFinset.image Prod.snd,
        F (Function.invFunOn Prod.snd (doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ) d) := by
  rw [Finset.sum_image (by simpa using delta_inj q γ)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Set.Finite.mem_toFinset] at hp
  rw [(delta_inj q γ).leftInvOn_invFunOn hp]

/-- Select the unique reduced α associated with each admissible δ. -/
def alpha (q : ℕ) [NeZero q] (γ δ : ℝ) : ℝ :=
  (Function.invFunOn Prod.snd (doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ) δ).1

/-- The δ sum with the two fractions in the order of the printed definition. -/
theorem printed_side (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) {f : ℝ → ℂ}
    (hf : FoldPairs.test f) :
    kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
      ∑ γ ∈ moduli q h n hf,
        (∑ δ ∈ (reps_finite q γ).toFinset.image Prod.snd,
          eAdd ((h:ℝ) * (alpha q γ δ / γ) + (Review101.idx b n:ℝ) * (δ / γ))) /
          (γ:ℂ) * f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ) := by
  rw [finite_side q b h n hf]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_image (by simpa using delta_inj q γ)]
  apply congrArg (fun z : ℂ ↦ z / (γ:ℂ) * f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ))
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Set.Finite.mem_toFinset] at hp
  rw [alpha, (delta_inj q γ).leftInvOn_invFunOn hp, add_div, mul_div_assoc, mul_div_assoc]

#print axioms delta_inj
#print axioms sum_delta
#print axioms printed_side
end Geometry17
end GoldbachBelowTwo.Hydra051.Independent
