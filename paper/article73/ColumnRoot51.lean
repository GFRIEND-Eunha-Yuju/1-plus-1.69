import ColumnBands51
import P26Bridge255
/-! Direct single-column route: no OnGrid, no simultaneous cusp list in the input. -/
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
namespace Column51

theorem levels (hp : Page152) (bm : Columns) (ma : MaassRays) (ho : HoloRays)
    (gap : GapAll) (tr : Kuznetsov151) (s : Independent areaAt) :
    ∀ δ : ℝ, 0 < δ → ∃ C G : ℝ, ∀ z : ℕ, 1 ≤ z →
      (0 ≤ C+G) ∧ (∃ B : Book, B.BasisAt z ∧ WhExp B z) ∧
      ∀ b : Bool, ∃ P : Z216.Fold.Print.Rows b, VisitRows P C G δ z := by
  intro δ hd
  obtain ⟨C,G,pages⟩ := s.pages hd
  refine ⟨C,G,fun z hz => ?_⟩
  obtain ⟨D,h,em,gm⟩ := ma z hz
  obtain ⟨H,p,eh,gh⟩ := ho z hz
  let A := projected D.ev D.form
  have w : TwoM (table A H) z := s.project hz (rebase s hz h H) H
  have u : Actual (table A H) z := w.actual hz em p eh
  have g := (arch_first u.basis).mpr (gap z hz)
  have page := pages z hz A H p u g
  have tests : Tests17 u.basis.discrete z C G δ :=
    ⟨page.m27,page.m26L,page.m26R,page.h27,page.h26L,page.h26R⟩
  have hc := row_coeff (rows_from_rays hz u p em eh gm gh)
  let pageAt : ℕ → Page := fun _ => from25 u.basis.discrete g
  obtain ⟨hpos,hclasses⟩ := book_both (A:=pageAt) (z:=z) (page.maass hz) (page.hol hz)
  refine ⟨hpos,⟨_,u.basis,u.wh⟩,fun b => ?_⟩
  obtain ⟨hm,hk⟩ := hclasses b
  refine ⟨rows pageAt b,Laws.common (A:=pageAt) (laws_both (coeff_laws hc) b),hm,hk,?_,
    Book.align (A:=pageAt) b u.basis (whExp_iff.mp u.wh)⟩
  intro X hx f hf h n hh hn
  obtain ⟨sm,sk⟩ := summable_pair hd hpos hp.lemma24 hm hk hx hf hh hn
  exact pair_of_series bm hz hh hn (atZero_bump hx hf) sm sk
    (for_bump hp hz u.both tests p tr hx hf hh hn)

theorem exact_rays
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : Columns)
    (ma : MaassRays) (ho : HoloRays) (tr : Kuznetsov151)
    (gap : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧ Bound150 B)
    (di : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
        ∃ (D : Family) (r : ℕ → ℤ → ℂ) (u : ℝ),
          PeterssonONB q D ∧ SeriesDI q D r ∧ 2*u ≤ 1 ∧
          lhs D r (endpoint q N) a ≤
            C * ((q:ℝ)*N)^ε * (2:ℝ)^(2*u) * (1+N/q) * ‖a‖^2)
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
  have he := tr.one12_iff.mp (tr.one12_of_di_endpoint di)
  have hw : Weighted14 := by
    intro η hη
    obtain ⟨J,hj,applyJ⟩ := (Audit255.normalized_iff_theorem12.mpr he).article.formula η hη
    obtain ⟨_,_,H⟩ := hl 1 one_pos
    refine ⟨J,hj,fun z hz => ?_⟩
    obtain ⟨B,hb,wh⟩ := (H z hz).2.1
    exact ⟨B,hb,wh,applyJ z hz B hb wh⟩
  have hraw := visit_plus (by norm_num : (1:ℝ)/4 ≤ 877/2) (one_full (weighted_one hw))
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
    (p12 : Local12)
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
  have price := residual tr (move12 p12 tr)
  have p38 := supply38 (move27 t27 t)
  have di := Short.recover ma price (by
    intro δ hd
    obtain ⟨D,F⟩ := bands δ hd
    refine ⟨D,fun q hq => ?_⟩
    exact ⟨tr.refBook hq,(tr.refFrames hq).1.right,(F q hq (sigmaCusp q 1) (Or.inr rfl)).1⟩)
  obtain ⟨em,gap⟩ := matched_basis ma tr
  apply exact_rays grh hp bm em (source_holo ho) tr gap (toEndpoint tr di)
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

#print axioms local_columns
end Column51
end GoldbachBelowTwo.Hydra051
