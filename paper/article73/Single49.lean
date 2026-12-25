import Printed44
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
/-! A direct single-basis route. No second trace table, comparison windows,
  or growth assumption on arbitrary continuous rows. The input of the trace
  is the paired density of the actual cusp series, with both signs of t. -/
namespace Single49
section
variable (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (BM : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, 0 < q → ∀ n : ℕ, 0 < n →
    ∃ (ι : Type) (_ : Fintype ι) (J : ι ≃ Review205.Seeds q) (u : ι → ℝ → ℂ),
      Column J 1 n u ∧ ∀ᵐ t : ℝ, t ≠ 0 →
        (∑ i, (n:ℝ) / Real.cosh (Real.pi*t) * ‖u i t‖^2) ≤
          C * ((q:ℝ)*(n:ℝ)^2*(1+|t|))^e * Nat.gcd n (Scalar208.root q) / Scalar208.root q)
    (rows : ∀ q : ℕ, 1 ≤ q → ∀ᵐ t : ℝ, 0 < t → ∀ i : Both q,
       ∃ a, Bridge38.HasRows (actual q t i) t a)
    (fixed : ∀ d : ℝ, 0 < d → ∃ A B C D M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
        Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d ∧
        Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
        Joint41.Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           let x := Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h
           let y := Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h
           x ≤ rhs27 A d Y z 1 z h ∧ y ≤ rhs27 B d Y z 1 z h ∧
           x ≤ C * ((z:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*(7/64):ℝ) ∧
           y ≤ D * ((z:ℝ)*h*Y)^d * Y^2) ∧
        Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            FoldPairs.density z b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))

include BM rows in
theorem heights : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z := by
  intro e he
  obtain ⟨C,hC⟩ := pos_diag (off_diag BM) e he
  refine ⟨C,fun z hz => ?_⟩
  exact assemble hz (off_cont BM z hz) (unfold_rows (rows z hz)) (fun {_} => hC z hz)

include fixed

theorem frames : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q := by
  intro q hq
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := fixed 1 one_pos
  obtain ⟨F,K,hb,_⟩ := all q hq
  exact ⟨table F K,hb⟩

theorem points : Local27 ∧ Local28 := by
  constructor
  · intro d hd
    obtain ⟨A,B,_,_,_,_,_,_,all⟩ := fixed d hd
    refine ⟨A,B,?_⟩
    intro z hz Y hy n hn
    obtain ⟨F,K,hb,_,_,_,bd,ef,_,hk,_⟩ := all z hz
    have g : AtM (table F K) z 1 := ⟨hb,fun i => ef.read (hb.pos i) K⟩
    exact ⟨⟨_,g,(bd n hn Y hy).1⟩,⟨F,K,hk,(bd n hn Y hy).2.1⟩⟩
  · intro d hd
    obtain ⟨_,_,C,D,_,_,_,_,all⟩ := fixed d hd
    refine ⟨C,D,?_⟩
    intro z hz Y hy n hn
    obtain ⟨F,K,hb,_,_,_,bd,ef,_,hk,_⟩ := all z hz
    have g : AtM (table F K) z 1 := ⟨hb,fun i => ef.read (hb.pos i) K⟩
    exact ⟨⟨_,g,(bd n hn Y hy).2.2.1⟩,⟨F,K,hk,(bd n hn Y hy).2.2.2⟩⟩

theorem ordinary : Local39 := by
  apply regular_local
  apply phase_to_regular
  apply p9_of_infinity
  intro d hd
  obtain ⟨_,_,_,_,M,P,hM,_,all⟩ := fixed d hd
  refine ⟨Band41.budget M P,Band41.budget_pos hM P,?_⟩
  intro z hz R hr N hn a
  obtain ⟨F,K,hb,m26,h26,chart,_,ef,_,hk,_⟩ := all z hz
  refine ⟨F,K,hb,ef,hk,partner chart hb.discrete R hn,?_⟩
  have g : AtM (table F K) z 1 := ⟨hb,fun i => ef.read (hb.pos i) K⟩
  constructor
  · conv_lhs => rw [← restrict12_extend a,restrictForm _ _ _ hn,scaleH22 F K 1 R N hn]
    exact (mul_le_mul_of_nonneg_left (h26 R hr N hn (extend12 a)) (by positivity : 0 ≤ 4*Real.pi)).trans
      (Band41.band_cost hz hn (le_max_right _ _) a)
  · conv_lhs => rw [← restrict12_extend a,restrictForm _ _ _ hn,scaleM22 g R N hn]
    exact (mul_le_mul_of_nonneg_left (m26 R hr N hn (extend12 a)) (by norm_num : (0:ℝ) ≤ 4)).trans
      (Band41.band_cost hz hn (le_max_left _ _) a)

theorem exceptional (p : InfinityBlock44.Printed) : Local12 := by
  apply local12_of_p_local39 (ordinary fixed)
  apply Cut34.supply
  apply PhaseEndpoint43.oneCut_of_infinity
  intro e he
  obtain ⟨J,hj,H⟩ := Published43.price (InfinityBlock44.lift (frames fixed) p) he
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := fixed 1 one_pos
  refine ⟨J,hj,?_⟩
  intro z hz
  obtain ⟨F,K,hb,_,_,chart,_,ef,_⟩ := all z hz
  exact ⟨F,K,hb,ef,chart,H z hz F K hb ef⟩

include T24 BM rows

theorem paired : Paired151 := by
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨_,_,_,_,_,_,_,_,all⟩ := fixed 1 one_pos
  obtain ⟨F,K,hb,_,_,_,_,ef,er,hk,tr⟩ := all z hz
  have hm : TwoM (table F K) z :=
    ⟨⟨hb,fun i => ef.read (hb.pos i) K⟩,⟨hb,fun i => er.read (hb.pos i) K⟩⟩
  refine ⟨F,K,hm,fun _ => hk,fun j => mc17 hb.discrete (j:ℝ),mc17_nat_top hb.discrete,?_⟩
  obtain ⟨hi,eq⟩ := FoldPairs.fold (page_of_whole T24) (heights BM rows) hz hh hn b hf hc hs
  rw [eq]
  simpa only [add_sub_cancel_right] using (tr b f hf hc hs h n hh hn).sub (window_limit hi)

theorem exact_single49
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset 0 p (D.form i) = c • D.form i)
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset k.val p (K.form k.val i) = c • K.form k.val i)
    (t150 : Printed44.Rows)
    (p12 : InfinityBlock44.Printed) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have basis := frames fixed
  have gap := gap_from_values (Printed44.values t150 basis) basis
  obtain ⟨p27,p28⟩ := points fixed
  exact exact_local051 grh (page_of_whole T24) (heights BM rows)
    (Forum39.maaF (maLine Fma) gap basis) (Forum39.holF (holLine Fhol))
    (paired T24 BM rows fixed) (ordinary fixed) (exceptional fixed p12) p27 p28

#print axioms exact_single49
end
end Single49
end GoldbachBelowTwo.Hydra051
