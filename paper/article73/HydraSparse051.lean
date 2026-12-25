import SparseRatio051
import Transfer051
/-! Sharp bounds from positive coefficients only on good-prime rays through
    the first nonzero coefficient. Constants may depend on the prime. -/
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
variable {z : ℕ} {A : Maa} {H : HolData}

/-- A sparse hypothesis uses positive modes only, including the anchor itself. -/
theorem Satake.SparseGrowth.congr_pos {u v : ℕ → ℂ} {θ : ℝ}
    (g : SparseGrowth z θ u) (he : ∀ n : ℕ, 0 < n → u n = v n) :
    SparseGrowth z θ v := by
  intro m hm hn hmin p hp hpq ε hε
  have hnu : u m ≠ 0 := by rwa [he m hm]
  have hminu : ∀ b : ℕ, 0 < b → b < m → u b = 0 := by
    intro b hb hbm
    rw [he b hb, hmin b hb hbm]
  obtain ⟨C,hC⟩ := g m hm hnu hminu p hp hpq ε hε
  refine ⟨C, fun k ↦ ?_⟩
  rw [← he _ (Nat.mul_pos hm (pow_pos hp.pos k))]
  exact hC k

def MSparse (q : ℕ) (A : Maa) : Prop := ∀ i, SparseGrowth q (7/64) (raw (fun n ↦ A.rhoW i 1 n))

def HSparse (q : ℕ) (H : HolData) : Prop := ∀ k : Weights false, ∀ j,
  SparseGrowth q 0 (raw (fun n ↦ ((4*Real.pi : ℝ) : ℂ) ^ (k.val/2) * psiQ k.val (H.form k.val j) 1 n))

def MaassRays : Prop := ∀ z : ℕ, 1 ≤ z → ∃ D : Family, PeterssonONB z D ∧
  (∀ i, ∃ a, GoodEigen 0 z (D.form i) a) ∧ MSparse z (projected D.ev D.form)

def HoloRays : Prop := ∀ z : ℕ, 1 ≤ z → ∃ H : HolData, Petersson (areaAt z) z H ∧
  EigenH z H ∧ HSparse z H

theorem rows_from_rays (hz : 1 ≤ z) (u : Actual (table A H) z) (p : Petersson (areaAt z) z H)
    (em : ∀ i, ∃ a, GoodEigen 0 z (A.form i) a) (eh : EigenH z H)
    (m : MSparse z A) (g : HSparse z H) : RowCoeff (table A H) z := by
  constructor
  · intro i
    obtain ⟨a,ha⟩ := em i
    have hf := u.basis.cusp i
    have hc : Continuous ((table A H).form i) := by
      have hu := hf.smooth.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
        (fun w => w.im_pos)
      simpa only [Function.comp_def,UpperHalfPlane.ofComplex_apply] using hu
    have he := bhm_of_modes hc (period_maass hf) ha (u.series i).1.modes
      (profileM_ne (u.series i).1 (u.basis.nz i))
    refine sharp_bhm_sparse (θ := 7/64) he ?_
    apply (m i).congr_pos
    intro n hn
    simp only [raw, mRow, table_wh A H i 1 (show (n:ℤ) ≠ 0 by omega)]
  · intro k hk h2 j
    let l : Weights false := ⟨k,hk,h2,rfl⟩
    obtain ⟨a,ha⟩ := eh l j
    have hf := (p l).cusp j
    have he : Continuous (H.form k j) := by
      obtain ⟨F,hF⟩ := hf
      change Continuous (H.form l.val j)
      rw [← hF]; exact ModularFormClass.continuous F
    have hs := p.read (charts hz).1 A l j
    have hb := bhm_of_modes he (period_holo hf) ha (hs.modes hk) ⟨1,one_pos,Complex.exp_ne_zero _⟩
    obtain ⟨b,hb',bd⟩ := sharp_bhm_sparse hb (g l j)
    exact ⟨b,hb',fun n hn hq => by simpa only [Real.rpow_zero, mul_one, HR] using bd n hn hq⟩

/-- Both the trace and the growth condition are used on actual physical rows.
Only the BHM witness in `row_coeff` is allowed to change on zero columns. -/
theorem pages_from_rays (hp : Page152) (bm : BM15) (ma : MaassRays) (ho : HoloRays)
    (gap : GapAll) (tr : Kuznetsov151) (s : Independent areaAt) : PageSystems := by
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
  have ft : Finite23 (areaAt z) z := by
    obtain ⟨ι,fi,⟨Q⟩⟩ := lists_bm bm hz
    intro b f hf hc hs h n hh hn
    obtain ⟨_,S,hS,hL⟩ := geom_finite (b:=b) (h:=h) (n:=n) hz hc hs
    obtain ⟨U,K,v,q,e⟩ := tr z hz b f hf hc hs h n hh hn S hS
    refine ⟨U,K,ι,fi,Q,v,q,?_⟩
    rw [hL]
    exact e.box hp bm hz hh hn hf hc hs u.both tests v Q
  have ph := Finite23.physical hp bm hz u.both tests p ft
  have ht := (physical_iff.mp ph).joint hz p
  have hc := row_coeff (rows_from_rays hz u p em eh gm gh)
  exact ⟨from25 u.basis.discrete g,u.basis,u.wh,hc,joint_iff.mp ht,page⟩

theorem exact_rays051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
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
  have b := journal_iff_height.mpr bm
  have hs := pages_from_rays hp b ma ho g tr s
  have he := tr.one12_iff.mp (tr.one12_of_di_endpoint di)
  obtain ⟨T,hT⟩ := integer_pages (standard_iff_critical.mpr (exact_strip.mpr grh)) hp
    (Audit234.jems15_direct b) hs he
  refine ⟨T,fun N hN h => ?_⟩
  have hi : IntegerLiLiu 69719243072854 100000000000000 N := hT N hN h
  constructor
  · rw [exact_decimal051, add_sub_cancel_left]
    exact (integer_endpoint_rat 69719243072854 100000000000000 (by decide) N).mpr hi
  · exact (sharp_integer_iff 69719243072854 100000000000000 (by decide) N).mp hi
end GoldbachBelowTwo.Hydra051
