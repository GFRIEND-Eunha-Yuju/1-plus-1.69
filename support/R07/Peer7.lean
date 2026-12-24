import Prices7
import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

theorem gap (s : Large) (k : First) : Exceptional17 := by
  intro q hq
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let A := fixed s q
  exact ⟨table A.S.F A.H,fun i => spec (A.S.F.ev i), A.S.base A.H,
    fun i _ hi => B6.signed_root hi ((B6.ks_sqrt_iff _).mp (get_gap k q A.S i hi))⟩

/-- Only the transform estimate, mixed identity, large sieve, GRH and
first eigenvalue estimate are needed for the trace conclusion. -/
theorem peer_concrete (u : Topa24) (v : Value) (s : Large)
    (g : Audit217.StandardGRH) (k : First) : Concrete23 :=
  (value_iff_concrete u s g (gap s k)).mp v

theorem peer_b170 (u : Topa24) (v : Value) (s : Large) (r : Single)
    (m : Lower) (h : Upper) (g : Audit217.StandardGRH) (k : First) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  Page.one_b170 u (one s v) (large_di s) (get_point s r) (get_maass s m)
    (get_hol s h) g (get_gap k)

theorem peer_strict (u : Topa24) (v : Value) (s : Large) (r : Single)
    (m : Lower) (h : Upper) (g : Audit217.StandardGRH) (k : First) :
    StrictPair.pairs :=
  Page.one_strict u (one s v) (large_di s) (get_point s r) (get_maass s m)
    (get_hol s h) g (get_gap k)

/-- A direct check of the older existential formulation using the new
large-sieve and first-eigenvalue inputs. -/
theorem older_iff (u : Topa24) (s : Large) (g : Audit217.StandardGRH) (k : First) :
    Page.One ↔ Concrete23 :=
  (value_iff_one u s g (gap s k)).symm.trans (value_iff_concrete u s g (gap s k))

#print axioms peer_concrete
#print axioms peer_b170
#print axioms peer_strict
#print axioms older_iff
#print StrictPair.pairs
#print Review207.Scalar216.CuspValues
end R7
end GoldbachBelowTwo.Hydra051.Independent
