import Kernels151
import B7Hol
import B8Wave
import B10
import B12Area
import B9Maass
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

variable {q : ℕ} [NeZero q]


open scoped Matrix
open Article4 FullTest
namespace Article5

/-- Raw basis and the two chart expansions at level q. Neither the
spectral square root nor the choice of the bases is fixed in advance. -/
structure Spectra (q : ℕ) [NeZero q] where
  F : Maa
  K : HolData
  spectrum : Tendsto F.ev atTop atTop
  positive : ∀ i, 0 < F.ev i
  cusp : ∀ i, IsMaassCuspForm q (spec (F.ev i)) (F.form i)
  gram : ∀ i j, (∫ z, F.form i z * conj (F.form j z) ∂areaAt q) = if i = j then 1 else 0
  complete : ∀ a : ℝ, 0 < a → ∀ u, IsMaassCuspForm q (spec a) u →
      (∀ i, F.ev i ≠ a → (∫ z, u z * conj (F.form i z) ∂areaAt q) = 0) ∧
      HasSum (fun i => (∫ z, u z * conj (F.form i z) ∂areaAt q) *
        (∫ z, F.form i z * conj (u z) ∂areaAt q)) (∫ z, u z * conj (u z) ∂areaAt q)
  pe : Petersson (areaAt q) q K
  t : ℕ → ℂ
  eig : ∀ i, 1/4 + t i ^ 2 = (F.ev i : ℂ)
  left : ∀ i, B9.Fourier (t i) (F.rhoW i 1) (fun w => F.form i ((1:SL2R) • w))
  right : ∀ i, B9.Fourier (t i) (F.rhoW i (fricke q (NeZero.pos q)))
    (fun w => F.form i (fricke q (NeZero.pos q) • w))
  A : B7.Columns K
  B : B7.Columns K
  holI : B7.Ordered K 1 A
  holW : B7.Ordered K (fricke q (NeZero.pos q)) B

def Spectra.frame (S : Spectra q) : Article4.Pair q :=
  ⟨S.F,S.K,(B12.basis_iff_area (NeZero.pos q)).mpr
    ⟨S.spectrum,S.positive,S.cusp,S.gram,S.complete⟩,
    B9.expansion_of_fourier (fun i => ⟨S.t i,S.eig i,S.left i⟩),
    B9.expansion_of_fourier (fun i => ⟨S.t i,S.eig i,S.right i⟩), S.pe⟩

def Spectra.maass (S : Spectra q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (i : ℕ) : ℂ :=
  conj (S.F.rhoW i 1 h) * S.F.rhoW i (fricke q (NeZero.pos q)) (Review101.idx b n) *
    ((Real.sqrt ((h:ℝ)*n) : ℂ) / Complex.cosh (Real.pi * S.t i)) * kernel151 b f (S.t i)

theorem Spectra.maass_eq (S : Spectra q) (b : Bool) (h n : ℕ) {f : ℝ → ℂ}
    (hf : FoldPairs.test f) :
    (∑' i, S.maass b h n f i) = ∑' i, Fricke64.wm q S.F b h n f i := by
  refine tsum_congr fun i => ?_
  have e := parameter_eq hf b (S.eig i)
  rw [maass,e.1,e.2]
  rfl

theorem Spectra.hol_eq (S : Spectra q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) :
    (if b then 0 else ∑' k, B7.qBlock S.A S.B h n f k) =
    (if b then 0 else ∑' k : Weights b, ∑ i, Fricke64.wk q S.F S.K h n f k.val i) := by
  cases b
  · exact B7.tsum_eq S.pe S.holI S.holW S.F hh hn f
  · rfl

/-- Both columns must describe the SAME family of incoming waves.
Allow an isometry, depending measurably or nonmeasurably on t. -/
structure Waves (q : ℕ) [NeZero q] where
  U : ℝ → Matrix (IndexB q) (IndexB q) ℂ
  hu : ∀ᵐ t : ℝ, (U t)ᴴ * U t = 1
  X : ℝ → IndexB q → ℤ → ℂ
  Y : ℝ → IndexB q → ℤ → ℂ
  hw : ∀ a, ∀ᵐ t : ℝ, Fourier t (B8.combined U t a) (X t a) ∧
      Fourier t (fun z ↦ B8.combined U t a (fricke q (NeZero.pos q) • z)) (Y t a)

def Waves.axis (W : Waves q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  (1/(4*Real.pi):ℂ) * ∫ t : ℝ, ∑ a,
     conj (W.X t a h) * W.Y t a (Review101.idx b n) *
       ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) * kernel151 b f t

theorem Waves.axis_eq (W : Waves q) (u : Topa24) (grh : Audit217.StandardGRH)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    W.axis b h n f = SeriesBridge.full b h n f (infinityW q) (frickeRows (infinityW q)) := by
  refine Eq.trans ?_ ((B8.wave_mix u grh b hh hn hf W.U W.hu W.X W.Y W.hw).2.trans
    (actual_cont _ _ (spatial_constructed q) b hh hn f))
  unfold axis
  apply congrArg ((1/(4*Real.pi):ℂ) * ·)
  apply integral_congr_ae
  filter_upwards [ae_value hf b] with t ht
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold B8.term
  exact congrArg (_ * ·) ht

def At151 (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) {f : ℝ → ℂ}
    (hf : FoldPairs.test f) : Prop :=
  ∃ (S : Spectra q) (W : Waves q) (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ),
    (∀ γ ∈ Geometry17.moduli q h n hf,
      B10.DeltaSystem q (fricke q (NeZero.pos q)) γ (Ds γ) (As γ)) ∧
    B10.rawSide q b h n hf Ds As = (∑' i, S.maass b h n f i) +
      W.axis b h n f + (if b then 0 else ∑' k, B7.qBlock S.A S.B h n f k)

theorem read_at (u : Topa24) (s : P39.Selected39) (grh : Audit217.StandardGRH)
    (ks : Exceptional17) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) (p : At151 q b h n hf) :
    Geometry17.finiteSide q b h n hf = mainValue (pick s q) b h n f := by
  obtain ⟨S,W,Ds,As,valid,e⟩ := p
  rw [B10.rawW b h n hf valid, S.maass_eq b h n hf,
    W.axis_eq u grh b hh hn hf, S.hol_eq b hh hn f] at e
  exact e.trans (main_eq u s grh ks S.frame (pick s q) b hh hn hf)

#print axioms read_at
end Article5
end GoldbachBelowTwo.Hydra051.Independent
