import NoGap8
import Pair8
import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace NoGap
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {f g F : ℝ → ℂ} {b : Bool} {c : ℂ} {h n : ℕ}

theorem converge (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (D : Pair q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Tendsto (truncation4 D.F D.K D.base b h n f) atTop (𝓝 (mainValue D b h n f)) := by
  have frames := P39.frames_of_selected s
  have bands := P39.bands_of_pascadi39 frames (P39.all_bases s)
  have hi := mixed_integrable (q:=q) (estimate24 u) g b hh hn hf
  obtain ⟨hm,hk⟩ := sums (estimate24 u) bands D.base D.ei D.ew D.hol
    b hf.1 hf.2.1 hf.2.2 hh hn
  unfold mainValue
  refine truncation4_limit D.base hm.hasSum hi ?_
  cases b
  · exact (hk rfl).hasSum
  · rfl

theorem main_linear (u : Topa24) (s : P39.Selected39) (grh : Audit217.StandardGRH)
    (D : Pair q)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (hF : FoldPairs.test F)
    (e : ∀ t : ℂ, t ≠ 0 ∨ b = true →
      transform b F 0 t = c * transform b f 0 t + transform b g 0 t)
    (a : ∀ k, holo F k = c * holo f k + holo g k) :
    mainValue D b h n F = c * mainValue D b h n f + mainValue D b h n g := by
  have i := converge u s grh D b hh hn hf
  have j := converge u s grh D b hh hn hg
  apply tendsto_nhds_unique (converge u s grh D b hh hn hF)
  refine ((i.const_mul c).add j).congr' (Eventually.of_forall ?_)
  intro m
  exact (trunc_linear u grh D hh hn hf hg hF e a m).symm

def Valid (D : Article4.Pair q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ hf : FoldPairs.test f, deltaSide q b h n hf = mainValue D b h n f

section
variable (u : Topa24) (s : P39.Selected39) (grh : Audit217.StandardGRH) (D : Article4.Pair q)
variable (hh : 0 < h) (hn : 0 < n)
include u s grh D hh hn

theorem add (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (pf : Valid D b h n f) (pg : Valid D b h n g) : Valid D b h n (f + g) := by
  intro ht
  trans deltaSide q b h n hf + deltaSide q b h n hg
  · exact B18.deltaSide_add q b h n hf hg
  rw [pf hf,pg hg]
  symm
  rw [← one_mul (mainValue _ _ _ _ f)]
  apply main_linear u s grh D hh hn hf hg ht
  · intro t he
    rw [one_mul]
    cases b
    · exact B15.transform_add hf hg (he.resolve_right (by decide))
    · exact B16.transform_true_add hf hg t
  · intro k
    rw [one_mul, B15.holo_add hf hg k]

theorem smul (c : ℂ) (hf : FoldPairs.test f)
    (pf : Valid D b h n f) : Valid D b h n (c • f) := by
  intro ht
  trans c * deltaSide q b h n hf
  · exact B18.deltaSide_smul q b h n c hf
  rw [pf hf]
  symm
  have step : ∀ a : ℂ, c * a = (c - 1) * a + a := fun a => by ring
  rw [step]
  apply main_linear u s grh D hh hn hf hf ht
  · intro t he
    rw [← step]
    cases b
    · exact B15.transform_smul f c (he.resolve_right (by decide))
    · exact B16.transform_true_smul c f t
  · intro k
    rw [← step, B15.holo_smul]
end

theorem on_piece (u : Topa24) (p : Page.One) (s : P39.Selected39)
    (grh : Audit217.StandardGRH) (D : Article4.Pair q) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    {X : ℝ} (hX : 0 < X) (hw : tsupport f ⊆ Icc X (4*X)) :
    Valid D b h n f := by
  let a := 3*X/4
  have ha : 0 < a := by unfold a; positivity
  have hU : B17.TestOn (Ioo a (8*a)) f := by
    refine ⟨hf, fun x hx => ?_⟩
    obtain ⟨hx1,hx2⟩ := hw hx
    unfold a
    exact ⟨by linarith,by linarith⟩
  refine B17.test_induction_on isOpen_Ioo (Valid D b h n) ?_ ?_ ?_ hU
  · intro v hv htest
    obtain ⟨S,H,J,p0,read⟩ := p q b h n hh hn a ha v htest hv.1.2 hv.2
    have hi := Page.wave_integrable u grh J b hh hn htest
    have eq := read (Page.unit J) hi _ _ (mt u s S p0 D b hh hn htest)
      (R7.D19.ht s S p0 D b hh hn htest)
    rw [Page.swap J b h n v hi,J.axis_eq b hh hn v,(actualWaves q).axis_eq u grh b hh hn htest] at eq
    refine (delta_eq q b h n htest).trans ((Geometry17.finite_side q b h n htest).symm.trans ?_)
    cases b <;> exact eq
  · exact fun v w hv hw => add u s grh D hh hn hv.1 hw.1
  · exact fun c v hv => smul u s grh D hh hn c hv.1

theorem scalar (u : Topa24) (p : Page.One) (s : P39.Selected39)
    (grh : Audit217.StandardGRH) (D : Article4.Pair q) : 
    ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, ∀ hf : FoldPairs.test f,
      Geometry17.finiteSide q b h n hf = mainValue D b h n f := by
  intro b h n hh hn f hf
  rw [← delta_eq q b h n hf]
  suffices Valid D b h n f from this hf
  obtain ⟨a,ha,m,he⟩ := B14.exists_dyadic hf
  rw [he]
  let g := fun i : ℕ => B14.piece (2 ^ i * a) f
  have term (i : ℕ) : Valid D b h n (g i) := by
    have pos : 0 < (2:ℝ)^i*a := by positivity
    exact on_piece u p s grh D b hh hn (B14.piece_test hf _) pos (B14.piece_window pos f)
  have step (r : ℕ) : FoldPairs.test (∑ i ∈ Finset.range (r + 1), g i) ∧
      Valid D b h n (∑ i ∈ Finset.range (r + 1), g i) := by
    induction r with
    | zero =>
      rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
      exact ⟨B14.piece_test hf _, term 0⟩
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hg : FoldPairs.test (g (r+1)) := B14.piece_test hf _
      exact ⟨B14.test_add ih.1 hg, add u s grh D hh hn ih.1 hg ih.2 (term _)⟩
  exact (step m).2


#print axioms scalar
end NoGap

end R8
end GoldbachBelowTwo.Hydra051.Independent
