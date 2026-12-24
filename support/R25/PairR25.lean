import GramR25
import Z25U01
import Z25U03
import Z25U06
import Z25U13
import CuspPatch24
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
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
namespace R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace PairR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

def joint (A : Frame q true) (X : ℍ → ℂ) (b : ℝ → A.J.ι → ℂ) (S : Set ℝ) : Prop :=
  Integrable (fun p : ℝ × ℍ => SpectrumR25.mode A.J b p.1 p.2 * conj (X p.2))
    ((volume.restrict S).prod (areaAt q))
def total (A : Frame q true) (X : ℍ → ℂ) (o : Bool) :=
  (∑' i, ‖d A.C X i‖^2) + SpectrumR25.factor * ∫ t in SpectrumR25.side o, SpectrumR25.energy (e A.J X) t

theorem cross (A : Frame q true) (hx : Space23.Good q X) (a : ℕ → ℂ) (M : ℕ)
    (b : ℝ → A.J.ι → ℂ) (hf : joint A X b S) :
    (∫ z, SpectrumR25.series A a M b S z * conj (X z) ∂areaAt q) =
      (∑ i ∈ Finset.range M, a i * d A.C X i) +
      (SpectrumR25.factor:ℂ) * (∫ t in S, ∑ j, b t j * e A.J X t j) := by
  obtain ⟨hi,hd⟩ := Lemma08.positive_pair (areaAt q) X A.C.form (d A.C X) a M
    (fun i => hx.test _ (Part07.disc_reg A i).1 (Part07.disc_reg A i).2) (fun i => rfl)
  obtain ⟨hu,he⟩ := Lemma06.conj_atom (areaAt q) X (fun t j z => A.J.E j z (spectral t))
    (e A.J X) b (volume.restrict S) (ae_restrict_of_ae (pair_regular A hx)) (fun _ _ => rfl) hf
  simp only [SpectrumR25.series,SpectrumR25.disc,SpectrumR25.wave,SpectrumR25.mode,add_mul,mul_assoc (SpectrumR25.factor:ℂ)]
  rw [integral_add hi (hu.const_mul _),integral_const_mul,hd,he]

theorem bound (ho : SpectrumR25.Orthogonal A o) (hx : Space23.Good q X)
    (hd : Summable (fun i => ‖d A.C X i‖^2))
    (he : ∀ j, MemLp (fun t => e A.J X t j) 2 volume)
    (a : ℕ → ℂ) (M : ℕ) (b : ℝ → A.J.ι → ℂ) (hs : SpectrumR25.segment S) (hs' : S ⊆ SpectrumR25.side o)
    (hb : ∀ j, MemLp (fun t => b t j) 2 volume) (hf : joint A X b S) :
    Parse23.mass q X ≤ total A X o +
      (∫ z, ‖SpectrumR25.series A a M b S z-X z‖^2 ∂areaAt q) := by
  obtain ⟨hy,hu⟩ := GramR25.gram ho a M b hs hs' (fun j => (hb j).restrict S)
  rw [Lemma01.diff_energy hx.two hy,cross A hx a M b hf]
  have hcross := Lemma03.cross_le a (d A.C X) b (e A.J X) (volume.restrict S) M
    (fun j => (hb j).restrict S) (fun j => (he j).restrict S) SpectrumR25.pos.le
  have cap : SpectrumR25.cost (d A.C X) M (e A.J X) S ≤ total A X o :=
    add_le_add (hd.sum_le_tsum _ (fun i _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_left (Lemma13.energy_mono _ he hs') SpectrumR25.pos.le)
  unfold Parse23.mass at hu ⊢
  rw [hu]
  unfold SpectrumR25.cost SpectrumR25.energy at cap ⊢
  linarith only [cap,hcross]

#print axioms cross
#print axioms bound
end PairR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
