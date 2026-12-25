import Normalize65
/-! No shared witness is assumed between the two estimates or between the
Maaß and holomorphic sectors.  The constants are chosen before every level,
frequency and height. The trace supplies one common reference table. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
namespace GoldbachBelowTwo.Hydra051.Cut59
open WitnessMove

theorem point65 {q h : ℕ} (hq : 0 < q) (hh : 0 < h) {Y X Z : ℝ}
    {F : Maa} {K : HolData} (b : (table F K).BasisAt q) (i : Expansion F 1)
    (p : Petersson (areaAt q) q K) (r : OnePoint q Y h X Z) :
    Audit236.point (mc17 b.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h ≤ X ∧
    Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h ≤ Z := by
  obtain ⟨⟨D,g,a⟩, ⟨U,L,v,z⟩⟩ := r
  have u : AtM (table F K) q 1 := ⟨b, fun l ↦ i.read (b.pos l) K⟩
  exact ⟨(u.point g Y hh).trans_le a,
    ((p.frame (charts hq).1 F).point (v.frame (charts hq).1 U) Y hh).trans_le z⟩

theorem books65 (t : Scalar63) (r : Local27) (u : Local28) : PtBook62 := by
  intro d hd
  obtain ⟨A,B,s⟩ := r d hd
  obtain ⟨C,D,w⟩ := u d hd
  refine ⟨A,B,C,D,?_⟩
  intro q hq h hh Y hy
  obtain ⟨F,K,b,i,_,p⟩ := frame65 t q hq
  exact ⟨⟨F,K,b,i,p,point65 hq hh b i p (s q hq Y hy h hh)⟩,
    ⟨F,K,b,i,p,point65 hq hh b i p (w q hq Y hy h hh)⟩⟩

theorem local65 (s : PtBook62) : Local27 ∧ Local28 := by
  constructor
  · intro d hd
    obtain ⟨A,B,_,_,f⟩ := s d hd
    refine ⟨A,B,?_⟩
    intro q hq Y hy h hh
    obtain ⟨F,K,b,i,p,m,k⟩ := (f q hq h hh Y hy).1
    exact ⟨⟨table F K,⟨b,fun l ↦ i.read (b.pos l) K⟩,m⟩,⟨F,K,p,k⟩⟩
  · intro d hd
    obtain ⟨_,_,C,D,f⟩ := s d hd
    refine ⟨C,D,?_⟩
    intro q hq Y hy h hh
    obtain ⟨F,K,b,i,p,m,k⟩ := (f q hq h hh Y hy).2
    exact ⟨⟨table F K,⟨b,fun l ↦ i.read (b.pos l) K⟩,m⟩,⟨F,K,p,k⟩⟩

theorem points_iff65 (t : Scalar63) : PtBook62 ↔ Local27 ∧ Local28 :=
  ⟨local65,fun p ↦ books65 t p.1 p.2⟩

#print axioms point65
#print axioms books65
#print axioms points_iff65
end GoldbachBelowTwo.Hydra051.Cut59
