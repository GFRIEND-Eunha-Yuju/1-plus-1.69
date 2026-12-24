import StripR29
import Z29U31
import Z29U37
import Z29U38
import Z29U39
import Z29U40
import Z29U41
import Z29U42
import Z29U43
import Z29U44
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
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
namespace R29
open R28
open R27
open R26
open R25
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
namespace AnnularR29
open R18.ClassicalTrace FanR29 Lemma14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {f g : ℍ → ℂ}
variable {a b : ℝ}

open GeoR29 PlateR29
attribute [local instance] Packet24.finite_area CollarR26.finite_x
variable (P : Fans J) {H : ℍ → ℂ}

open StackR29
open StripR29
variable (D : AtlasR27.Atlas q J.ι) (hD : D.ν = VolumeR27.cyl J.ι) (ho : OrbitR27.Orbits J D)
theorem rows (hi : Space23.invariant q H) (hc : Continuous H) (u : ℝ) :
    ∑ i, rowAvg P H i u = ∑ l, avg J H l u := by
  refine Lemma20.regroup P.e _ _ ?_
  intro l
  simp only [rowAvg,wid,Equiv.symm_apply_apply,SeparationR29.unpack P hi,avg]
  rw [Lemma20.integral_dx]
  exact Lemma18.segments (fun x => H (EdgeR27.point J l x (2*Real.pi*u)))
    (Lemma42.hor_continuous J hc l _) (Lemma42.hor_periodic J hi l _) (P.n l) (P.pos l) (P.c l)

include hD ho
theorem finite (hi : Space23.invariant q H) (hc : Continuous H) (ha : Integrable H (areaAt q)) (N : ℕ) :
    tower P H N = ∫ w in AtlasR27.D D N, H w ∂areaAt q := by
  refine Lemma39.seq_eq _ _ _ (tend P ha) (Lemma31.core_limit D ha) ?_ N
  intro m n hm
  rw [Lemma31.core_diff D ha hm,Lemma44.orbit_shell_eq J D ho H hi ha m n]
  have hAvg : ∀ l, Continuous (avg J H l) := fun l => Lemma37.horizontal J l hc
  have hRow : ∀ i, Continuous (rowAvg P H i) :=
    fun i => Lemma43.row_cont_xy hc i.val (wid P i) (P.pos _)
  have hw : Continuous StripR29.weight := by unfold StripR29.weight; fun_prop
  unfold tower
  rw [← Finset.sum_sub_distrib]
  simp_rw [delta P hc _ hm]
  refine Eq.trans ?_ (Lemma38.shell_average J D hD (avg J H) hAvg m n hm).symm
  rw [Lemma39.param_sum _ _ _ _ hw hRow]
  refine Eq.trans ?_ (Lemma39.param_sum m n _ _ hw hAvg).symm
  simp_rw [rows P hi hc]

theorem compare (hi : Space23.invariant q H) (hc : Continuous H) (N : ℕ) :
    tower P H N = ∫ w in AtlasR27.D D N, H w ∂areaAt q := by
  obtain ⟨K,hK,hD',hk⟩ := Lemma41.agree J D (FanR29.height P (EdgeR27.level N)) N
  obtain ⟨G,hg,gi,ga,e⟩ := Lemma40.bounded_agree K hK hc hi
  refine Eq.trans ?_ ((finite P D hD ho gi hg ga N).trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    apply setIntegral_congr_fun (PlateR29.compact _).measurableSet
    exact fun w hw => (e (hk i w hw.1 hw.2)).symm
  · exact integral_congr_ae (hD'.mono fun _ h => e h)
#print axioms rows
#print axioms finite
#print axioms compare
end AnnularR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
