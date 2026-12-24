import Cited17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Anchor
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

/-- At each level it is enough to have one positive sign, h=n=1, and one test. -/
def Seed : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ (c : AdmC q) (f : ℝ → ℂ),
    FoldPairs.test f ∧ White f ∧ UnitAt q 1 1 c f ∧ Printed.InstanceAt q true false 1 1 f

theorem seed (v : Printed.Mixed) : Seed := by
  intro q hq
  obtain ⟨c,f,hf,w,e⟩ := unit_exists (q:=q) (h:=1) (n:=1) one_pos one_pos
  exact ⟨c,f,hf,w,e,v q false 1 one_pos c f hf w e⟩

theorem spaces (v : Seed) : Spatial.SpectralBases := by
  intro q hq
  obtain ⟨_,_,_,_,_,C,_⟩ := v q
  exact ⟨C⟩

def basis (v : Seed) : Original.Bases :=
  fun q _ => (spaces v q).some

theorem rows (q : ℕ) [NeZero q] :
    SpatialRows (infinityW q) (frickeRows (infinityW q)) :=
  Eventually.of_forall fun t i => C19.paired_all i t

/-- All spatial requirements of Concrete23 before the spectral identity. -/
theorem spatial (v : Seed) (q : ℕ) [NeZero q] :
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      SpatialRows (infinityW q) (frickeRows (infinityW q)) := by
  let A := (basis v).atQ q
  exact ⟨A.S.F, A.H, A.S.base A.H, A.S.exp,
    B9.expansion_of_fourier (fun i => ⟨A.S.t i,A.S.eig i,A.S.right i⟩),
    B2.hol_of_area A.area, rows q⟩

abbrev DI := ∀ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D

theorem iff_trace (s : DI) :
    Printed.Mixed ↔ Spatial.SpectralBases ∧ Concrete23 := by
  constructor
  · intro v
    let D := basis (seed v)
    exact ⟨spaces (seed v),Cited.trace ⟨D,s D⟩ v⟩
  rintro ⟨z,t⟩
  obtain ⟨D⟩ := Original.bases_iff.mpr z
  have u := (Rotate.theorem2 D).mp (s D)
  intro q hq b n hn c f hf _ _
  have a := (D.atQ q).area
  refine ⟨D q,(D.atQ q).H,(D.atQ q).J,a,?_⟩
  exact (Printed.equation_iff _ _ _ _ _ _ _ _).mpr
    ((Canon.mixed_chart D u).mp t q (D q) _ _ a b 1 n one_pos hn f hf)

theorem recover (v : Printed.Mixed) (s : Rotate.Infinity (basis (seed v))) :
    Concrete23 :=
  (Approx.iff_trace _ s).mp (Printed.mixed _ s v)

theorem data (v : Printed.Mixed) (s : Rotate.Infinity (basis (seed v)))
    (a : Printed.Same) : T17Data ∧ F07Data :=
  Approx.data _ s (Printed.mixed _ s v) (Printed.same _ s a)

theorem iff_published :
    original ↔ ∃ v : Printed.Mixed, Printed.Same ∧
      Rotate.Infinity (basis (seed v)) ∧ Ranges.Midpoint (basis (seed v)) ∧
      Ranges.SmallM (basis (seed v)) ∧ Ranges.SmallH (basis (seed v)) ∧ eigenvalues := by
  constructor
  · intro u
    obtain ⟨v,a⟩ := Printed.from_theorem23 u.2.1
    obtain ⟨s,_,⟨r,m,h⟩,k⟩ := (on_basis (basis (seed v))).mp u
    exact ⟨v,a,s,r,m,h,k⟩
  rintro ⟨v,a,s,r,m,h,k⟩
  exact (on_basis (basis (seed v))).mpr
    ⟨s,(Printed.iff_theorem23 _ s).mpr ⟨v,a⟩,⟨r,m,h⟩,k⟩

theorem target (v : Printed.Mixed)
    (s : Rotate.Infinity (basis (seed v))) (r : Ranges.Midpoint (basis (seed v)))
    (m : Ranges.SmallM (basis (seed v))) (h : Ranges.SmallH (basis (seed v)))
    (g : R7.GRH) (k : eigenvalues) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have mix := recover v s
  obtain ⟨l39,l38,m28,h28,ks⟩ := Numeric.six _ s r m h k mix
  exact Cut59.mixed23_b170 (estimate24 Proven.topa) (exact_residual.mpr mix)
    l39 l38 m28 h28 (d14_grh_iff.mpr g) ks

theorem of_journals
    (v : Printed.Mixed) (s : DI)
    (r : ∀ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∀ D : Original.Bases, G15.BHM215 D)
    (h : ∀ D : Original.Bases, G16.Hol D)
    (g : R7.GRH) (k : eigenvalues) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  let D := basis (seed v)
  have u := (Rotate.theorem2 D).mp (s D)
  obtain ⟨r',m',h'⟩ := (Ranges.iff_all D u).mp ⟨r D,m D,h D⟩
  exact target v u r' m' h' g k

#print axioms seed
#print axioms spaces
#print axioms rows
#print axioms spatial
#print axioms iff_trace
#print axioms recover
#print axioms data
#print axioms iff_published
#print axioms target
#print axioms of_journals
end Anchor
end R17
end GoldbachBelowTwo.Hydra051.Independent
