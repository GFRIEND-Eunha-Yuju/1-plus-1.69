import BandCost57
/-! Rewire the endpoint through the right dyadic estimate, bypassing the stronger infinity-chart premise. The short range Narrow is still an input here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (raw)
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (endpoint)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals journal_iff_height)
open Z216.Fold.Print (realLine)
namespace Direct57
open Column51

theorem exact_rays
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : Columns)
    (ma : MaassRays) (ho : HoloRays) (tr : Kuznetsov151)
    (gap : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧ Bound150 B)
    (hOne : P26One)
    (frames : ∀ δ : ℝ, 0 < δ → ∃ c : Costs, ∀ z : ℕ, 1 ≤ z →
      ∃ (U : Maa) (K : HolData) (w : TwoM (table U K) z),
        Petersson (areaAt z) z K ∧
        (let A := table U K
         Band26 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z z |c.ml| δ ∧
         Band26 (mc17 w.right.basis.discrete) (mW A) (rm17 A (sigmaCusp z 1) false) z 1 |c.mr| δ ∧
         Point27 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z c.mp δ ∧
         Band26 (hc17 A) (wh17 A) (rh17 A 1) z z |c.hl| δ ∧
         Band26 (hc17 A) (wh17 A) (rh17 A (sigmaCusp z 1)) z 1 |c.hr| δ ∧
         Point27 (hc17 A) (wh17 A) (rh17 A 1) z c.hp δ)) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have s := (tr.one153_iff.mp (tr.one153_of_frames frames)).independent tr
  have g := gap_of_exceptional (tr.rows_iff.mp (tr.rows_of_book gap)) s
  have hl := levels hp bm ma ho g tr s
  have hv : LocalVisits := by
    intro d hd
    obtain ⟨C,G,H⟩ := hl d hd
    exact ⟨C,G,(H 1 le_rfl).1,fun b z hz => (H z hz).2.2 b⟩
  have hraw := visit_plus (by norm_num : (1:ℝ)/4 ≤ 877/2) (one_full hOne)
    hp.lemma24 (Bridge39.diag_of_bm bm) (visits_iff.mp hv)
  obtain ⟨T,hT⟩ := integer_next (standard_iff_critical.mpr (exact_strip.mpr grh))
    (Review200.Curve.core_of_plus hraw)
  refine ⟨T,fun N hN h => ?_⟩
  have hi : IntegerLiLiu 69719243072854 100000000000000 N := hT N hN h
  constructor
  · rw [exact_decimal051, add_sub_cancel_left]
    exact (integer_endpoint_rat 69719243072854 100000000000000 (by decide) N).mpr hi
  · exact (sharp_integer_iff 69719243072854 100000000000000 (by decide) N).mp hi

open Window Paper39 FixedP WitnessMove PrintedPoints
theorem local_columns
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : Columns)
    (me : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧ (∀ i, 975/4096 ≤ D.ev i))
    (he : ∀ q : ℕ, 1 ≤ q → ∃ H : HolData, Petersson (areaAt q) q H ∧ EigenH q H)
    (t : Paired151) (p39 : Local39)
    (h : Narrow)
    (t27 : Local27) (t28 : Local28) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have bands := move39 p39 t
  have tr := t.recover hp me bands
  have wh := supplyW (move28 t28 t) tr
  have ma := WindowGrowth.maass tr wh me
  have ho := WindowGrowth.holo tr wh he
  have p38 := supply38 (move27 t27 t)
  have hOne := Direct57.one h (by
    intro δ hd
    obtain ⟨D,F⟩ := bands δ hd
    refine ⟨D,fun q hq => ?_⟩
    exact ⟨tr.refBook hq,(tr.refFrames hq).1.right,(F q hq (sigmaCusp q 1) (Or.inr rfl)).1⟩)
  obtain ⟨em,gap⟩ := matched_basis ma tr
  apply Direct57.exact_rays grh hp bm em (source_holo ho) tr gap hOne
  intro d hd
  obtain ⟨C,L,hL,H⟩ := p38 d hd
  obtain ⟨D,F⟩ := bands d hd
  refine ⟨⟨Window.enlarge d D,Window.enlarge d D,FixedP.enlarge C d L,
    Window.enlarge d D,Window.enlarge d D,FixedP.enlarge C d L⟩,?_⟩
  intro q hq
  obtain ⟨m,h⟩ := H q hq
  obtain ⟨ml,hl⟩ := F q hq 1 (Or.inl rfl)
  obtain ⟨mr,hr⟩ := F q hq (sigmaCusp q 1) (Or.inr rfl)
  have w := (tr.refFrames hq).1
  exact ⟨tr.refM hq,tr.refH hq,w,(tr.refFrames hq).2,
    toBand (Paper39.maass hd w.left.basis ml) hq (Or.inl rfl) hd,
    toBand (Paper39.maass hd w.right.basis mr) hq (Or.inr rfl) hd,
    FixedP.maass hq hd hL (tr.basis hq) m,
    toBand (Paper39.holo hd hl) hq (Or.inl rfl) hd,
    toBand (Paper39.holo hd hr) hq (Or.inr rfl) hd,FixedP.holo hq hd hL h⟩


end Direct57
end GoldbachBelowTwo.Hydra051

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
open GoldbachBelowTwo.Zhu
namespace Direct57
open Single49 Column51 Axis53 Shift56
open Review207.Scalar216 (gap_iff_theta)
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
section
variable (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (columns : Columns)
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

include T24 columns fixed
theorem direct_columns
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset 0 p (D.form i) = c • D.form i)
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset k.val p (K.form k.val i) = c • K.form k.val i)
    (t150 : Printed44.Rows)
    (h : Narrow) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have basis := frames fixed
  have gap := gap_from_values (Printed44.values t150 basis) basis
  obtain ⟨p27,p28⟩ := points fixed
  exact Direct57.local_columns grh (page_of_whole T24) columns
    (Forum39.maaF (maLine Fma) gap basis) (Forum39.holF (holLine Fhol))
    (paired_columns T24 columns fixed) (ordinary fixed) h p27 p28

end

theorem exact_narrow57
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (raw : RawInput)
    (fixed : ∀ d : ℝ, 0 < d → ∃ A B M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
        Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d ∧
        Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
        Joint41.Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           let x := Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h
           let y := Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h
           x ≤ rhs27 A d Y z 1 z h ∧ y ≤ rhs27 B d Y z 1 z h ∧
           OldBlock z h (7/64) (Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false)) ∧
           OldBlock z h 0 (Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1))) ∧
        Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            FoldPairs.density z b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset 0 p (D.form i) = c • D.form i)
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset k.val p (K.form k.val i) = c • K.form k.val i)
    (ks : P26 firstValue)
    (hshort : Narrow) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have rows : Printed44.Rows := by
    intro q hq
    obtain ⟨D, hd, _⟩ := Fma q hq
    refine ⟨D, hd, ?_⟩
    intro i _
    exact gap_iff_theta.mp (ks_all53 ks q hq D hd i)
  refine direct_columns T24 (Axis53.recover raw) ?_ grh Fma Fhol rows hshort
  intro d hd
  obtain ⟨A,B,M,P,hM,hP,levels⟩ := fixed d hd
  obtain ⟨U,hU,tau⟩ := card_divisors_le_rpow (show 0 < d/4 by positivity)
  refine ⟨A,B,2*M*U^4,2*P*U^4,M,P,hM,hP,?_⟩
  intro z hz
  obtain ⟨F,K,base,ma,hol,chart,points,rest⟩ := levels z hz
  refine ⟨F,K,base,ma,hol,chart,?_,rest⟩
  intro h hh Y hY
  obtain ⟨x0,y0,mold,hold⟩ := points h hh Y hY
  refine ⟨x0,y0,?_,?_⟩
  · exact Shift56.lift hz hd hM hY hh hU tau ma (fun i => (weight_pos_of_pos (base.pos i)).le) mold
  · have hy := Shift56.lift hz hd hP hY hh hU tau hol (fun i => Nat.cast_nonneg _) hold
    simpa only [mul_zero,Real.rpow_zero,mul_one] using hy

end Direct57
end GoldbachBelowTwo.Hydra051
