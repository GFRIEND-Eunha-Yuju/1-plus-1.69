import HydraPrint051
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
open Z216.Fold.Print (realLine)
namespace GoldbachBelowTwo.Hydra051
open Audit217
variable {z h n : ℕ} {B D : Book} {b : Bool} {f : ℝ → ℂ} {C G δ : ℝ} {v : ℂ}

/-- No large sieve, gap or Hecke operators are needed to get the two frames:
    specialize the same-sign identity at the zero function and h = n = 1. -/
theorem Kuznetsov151.source (tr : Kuznetsov151) (hz : 1 ≤ z) :
    ∃ U K, TwoM (table U K) z ∧ Petersson (areaAt z) z K := by
  have hs : tsupport (0 : ℝ → ℂ) ⊆ Set.Ioi 0 := by simp [tsupport]
  have hc : HasCompactSupport (0 : ℝ → ℂ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1:ℝ)) (b:=8))
    simp
  obtain ⟨S,hS⟩ := cutoff_all (b:=false) (h:=1) (n:=1) hz hc hs
  obtain ⟨U,K,w,p,_⟩ := tr z hz false 0 contDiff_const hc hs 1 1 one_pos one_pos S hS
  exact ⟨U,K,w,p rfl⟩

/-- The two numerical inequalities of T17 p.153, at the columns actually used.
    No basis existence in this input. The constants precede all levels and bases.
    Only positive frequencies occur; the cusp at infinity has denominator z. -/
def Sieve153 : Prop := ∀ δ : ℝ, 0 < δ → ∃ c : Costs, ∀ z : ℕ, 1 ≤ z →
    ∀ (U : Maa) (K : HolData) (w : TwoM (table U K) z), Petersson (areaAt z) z K →
    let A := table U K
    Band26 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z z |c.ml| δ ∧
    Band26 (mc17 w.right.basis.discrete) (mW A) (rm17 A (sigmaCusp z 1) false) z 1 |c.mr| δ ∧
    Point27 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z c.mp δ ∧
    Band26 (hc17 A) (wh17 A) (rh17 A 1) z z |c.hl| δ ∧
    Band26 (hc17 A) (wh17 A) (rh17 A (sigmaCusp z 1)) z 1 |c.hr| δ ∧
    Point27 (hc17 A) (wh17 A) (rh17 A 1) z c.hp δ

theorem Sieve153.independent (s : Sieve153) (tr : Kuznetsov151) : Independent areaAt := by
  constructor
  · intro δ hd
    obtain ⟨c,H⟩ := s δ hd
    refine ⟨c.ml,fun z hz T ht d hd' a => ?_⟩
    obtain ⟨U,K,w,p⟩ := tr.source hz
    exact ⟨table U K,w.left,fun _ => (H z hz U K w p).1 T ht (d/2) (by gcongr; exact_mod_cast hd') a⟩
  · intro δ hd
    obtain ⟨c,H⟩ := s δ hd
    refine ⟨c.mr,fun z hz T ht d hd' a => ?_⟩
    obtain ⟨U,K,w,p⟩ := tr.source hz
    exact ⟨table U K,w.right,fun _ => (H z hz U K w p).2.1 T ht (d/2) (by gcongr; exact_mod_cast hd') a⟩
  · intro δ hd
    obtain ⟨c,H⟩ := s δ hd
    refine ⟨c.mp,fun z hz T ht n hn _ _ => ?_⟩
    obtain ⟨U,K,w,p⟩ := tr.source hz
    exact ⟨table U K,w.left,fun _ => (H z hz U K w p).2.2.1 T ht n hn⟩
  · intro δ hd
    obtain ⟨c,H⟩ := s δ hd
    refine ⟨c.hl,fun z hz T ht d hd' a => ?_⟩
    obtain ⟨U,K,w,p⟩ := tr.source hz
    exact ⟨table U K,p.frame (charts hz).1 U,fun _ =>
      (H z hz U K w p).2.2.2.1 T ht (d/2) (by gcongr; exact_mod_cast hd') a⟩
  · intro δ hd
    obtain ⟨c,H⟩ := s δ hd
    refine ⟨c.hr,fun z hz T ht d hd' a => ?_⟩
    obtain ⟨U,K,w,p⟩ := tr.source hz
    exact ⟨table U K,p.frame (charts hz).2.1 U,fun _ =>
      (H z hz U K w p).2.2.2.2.1 T ht (d/2) (by gcongr; exact_mod_cast hd') a⟩
  · intro δ hd
    obtain ⟨c,H⟩ := s δ hd
    refine ⟨c.hp,fun z hz T ht n hn _ _ => ?_⟩
    obtain ⟨U,K,w,p⟩ := tr.source hz
    exact ⟨table U K,p.frame (charts hz).1 U,fun _ => (H z hz U K w p).2.2.2.2.2 T ht n hn⟩

/-- The numerical form does not assume a stronger base-independence statement.
    Use block isometry on the actual bases, then fill the mesh and point tails. -/
theorem sieve153_of_independent (s : Independent areaAt) : Sieve153 := by
  intro δ hd
  obtain ⟨a,ha⟩ := s.ml δ hd
  obtain ⟨b,hb⟩ := s.mr δ hd
  obtain ⟨c,hc⟩ := s.mp δ hd
  obtain ⟨d,hd'⟩ := s.hl δ hd
  obtain ⟨e,he⟩ := s.hr δ hd
  obtain ⟨f,hf⟩ := s.hp δ hd
  refine ⟨⟨a,b,max c (2*|a|),d,e,max f (2*|d|)⟩,fun z hz U K w p => ?_⟩
  let A := table U K
  have cut : ClosedCut (mc17 w.left.basis.discrete) (mRadius A) :=
    fun _ ht i => mc17_iff _ (w.left.basis.pos i) ht
  have l := p.frame (charts hz).1 U
  have r := p.frame (charts hz).2.1 U
  have ml := (w.left.mesh (ha z hz)).full cut (abs_nonneg _) hd.le
  have mr := (w.right.mesh (hb z hz)).full cut (abs_nonneg _) hd.le
  have hl := (l.mesh (hd' z hz)).full (cutH A) (abs_nonneg _) hd.le
  have hr := (r.mesh (he z hz)).full (cutH A) (abs_nonneg _) hd.le
  have mp := (w.left.tail (hc z hz)).full cut ml
    (fun i => (weight_pos_of_pos (w.left.basis.pos i)).le) hz hd.le
  have hp := (l.tail (hf z hz)).full (cutH A) hl (fun _ => Nat.cast_nonneg _) hz hd.le
  exact ⟨ml,mr,mp,hl,hr,hp⟩

theorem sieve153_iff (tr : Kuznetsov151) : Sieve153 ↔ Independent areaAt :=
  ⟨fun s => s.independent tr,sieve153_of_independent⟩

theorem integer_sieve (grh : StandardGRH) (hp : Page152) (bm : BM15) (he : P26Theorem12)
    (ma : MaassExist) (ho : HoloExist) (ks : Exceptional150) (tr : Kuznetsov151)
    (s : Sieve153) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ N = p + r*q ∧
          r^100000000000000 ≤ q^69719243072854) :=
  integer_print grh hp bm he ma ho ks tr ((sieve153_iff tr).mp s)

#check @integer_sieve
#print axioms Kuznetsov151.source
#print axioms Sieve153.independent
#print axioms sieve153_of_independent
#print axioms sieve153_iff
#print axioms integer_sieve
end GoldbachBelowTwo.Hydra051
