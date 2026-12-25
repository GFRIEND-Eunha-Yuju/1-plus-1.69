import HydraExact051
/-! Local verification of the three changes of basis in Admission051 §7.
    Not a proof of the analytic bounds. None of the three supplied lists
    has to be the one obtained by choosing from the Kuznetsov identity. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (theta endpoint rate14)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051.Kuznetsov151
variable (tr : Kuznetsov151)

/-- A gap on any one complete book at each level suffices. -/
theorem rows_of_book (gap : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧ Bound150 B) :
    tr.Rows150 := by
  intro q hq
  obtain ⟨B, hB, h⟩ := gap q hq
  exact match_floor (tr.basis hq) hB h

/-- Pascadi Remark 1.4 at X=X₀, including the loss 2^(2θ).
    Even the basis, DI coefficients and θ may be picked after the test. -/
theorem one12_of_di_endpoint
    (estimate : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
        ∃ (D : Family) (r : ℕ → ℤ → ℂ) (u : ℝ),
          PeterssonONB q D ∧ SeriesDI q D r ∧ 2*u ≤ 1 ∧
          lhs D r (endpoint q N) a ≤
            C * ((q:ℝ)*N)^ε * (2:ℝ)^(2*u) * (1+N/q) * ‖a‖^2) : tr.One12 := by
  intro ε he
  obtain ⟨C,hC,H⟩ := estimate ε he
  refine ⟨2*C,1,by positivity,le_rfl,?_⟩
  intro q hq N hN a
  obtain ⟨D,r,u,hd,hr,hu,h⟩ := H q hq N hN a
  rw [div_one, ← tr.same_mass hq hd hr _ hN a]
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpow : (2:ℝ)^(2*u) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hu
  refine h.trans ?_
  calc
    _ ≤ C * ((q:ℝ)*N)^ε * 2 * (1+N/q) * ‖a‖^2 := by gcongr
    _ = rate14 (2*C) ε q N * ‖a‖^2 := by unfold rate14; ring

/-- A single pair of full bases per tolerance and level. The six estimates
    are transferred without changing any constant or any spectral cutoff. -/
theorem one153_of_frames
    (estimate : ∀ δ : ℝ, 0 < δ → ∃ c : Costs, ∀ z : ℕ, 1 ≤ z →
      ∃ (U : Maa) (K : HolData) (w : TwoM (table U K) z),
        Petersson (areaAt z) z K ∧
        (let A := table U K
         Band26 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z z |c.ml| δ ∧
         Band26 (mc17 w.right.basis.discrete) (mW A) (rm17 A (sigmaCusp z 1) false) z 1 |c.mr| δ ∧
         Point27 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z c.mp δ ∧
         Band26 (hc17 A) (wh17 A) (rh17 A 1) z z |c.hl| δ ∧
         Band26 (hc17 A) (wh17 A) (rh17 A (sigmaCusp z 1)) z 1 |c.hr| δ ∧
         Point27 (hc17 A) (wh17 A) (rh17 A 1) z c.hp δ)) : tr.One153 := by
  intro δ hδ
  obtain ⟨c,H⟩ := estimate δ hδ
  refine ⟨c, ?_⟩
  intro z hz
  obtain ⟨U,K,w,p,ml,mr,mp,hl,hr,hp⟩ := H z hz
  have d := (tr.refFrames hz).1
  have a := p.frame (charts hz).1 U
  have b := p.frame (charts hz).2.1 U
  have l := (tr.refFrames hz).2.frame (charts hz).1 (tr.refM hz)
  have r := (tr.refFrames hz).2.frame (charts hz).2.1 (tr.refM hz)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro T ht N hn f
    exact (d.left.cap w.left T N f).trans_le (ml T ht N hn f)
  · intro T ht N hn f
    exact (d.right.cap w.right T N f).trans_le (mr T ht N hn f)
  · intro T ht n hn
    exact (d.left.point w.left T hn).trans_le (mp T ht n hn)
  · intro T ht N hn f
    exact (l.cap a T N f).trans_le (hl T ht N hn f)
  · intro T ht N hn f
    exact (r.cap b T N f).trans_le (hr T ht N hn f)
  · intro T ht n hn
    exact (l.point a T hn).trans_le (hp T ht n hn)

#print axioms rows_of_book
#print axioms one12_of_di_endpoint
#print axioms one153_of_frames
end GoldbachBelowTwo.Hydra051.Kuznetsov151
