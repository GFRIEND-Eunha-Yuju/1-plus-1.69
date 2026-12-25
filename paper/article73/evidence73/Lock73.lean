import Article73
import evidence72.Lock72
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 150000
open Lean Lean.Elab.Command
noncomputable section
open scoped UpperHalfPlane Matrix MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine holo)
namespace GoldbachBelowTwo.Hydra051.Lock73
open Window Paper39 FixedP FoldPairs Transfer37 Review208 Bridge38 Bridge39 Bridge40
open Forum40 Bridge41 Joint41 Single49 Column51 LockTrace60 LockFree62
open Lock64 WitnessMove PrintedPoints
open Lock65 Review189 Review161 PairRead60 GoldbachBelowTwo.Zhu
open FoldPairs.EKBlock FoldPairs.RaySum FoldPairs.ReadLine

open Cut59

open Lock72
run_cmd liftTermElabM do
  let env ← getEnv
  let root := ``Cut59.exact_article73
  let some idx := env.getModuleIdxFor? root | throwError "missing owner {root}"
  unless env.header.moduleNames[idx.toNat]? == some `Article73 do throwError "wrong owner"
  let .thmInfo th ← getConstInfo root | throwError "not theorem {root}"
  let mut v := th.type
  for (n,ref) in #[(`T24, ``expectedT), (`trace, ``Lock64.traceExpected), (`sieve, ``expect39),
      (`R27, ``expect27), (`M28, ``expectM), (`H28, ``expectH), (`grh, ``allowed), (`ks, ``Lock64.gapExpected)] do
    let .forallE k x b bi := v | throwError "missing binder {n}"
    unless k == n && bi == BinderInfo.default && !x.hasLooseBVars do
      throwError "unexpected or dependent binder {k}, expected {n}"
    let .defnInfo d ← getConstInfo ref | throwError "expected definition {ref}"
    unless ← Meta.isDefEq x d.value do throwError "changed binder {n} vs {ref}"
    IO.println s!"BINDER Article73 {n} defeq {ref} PASS"
    v := b
  let .defnInfo spec ← getConstInfo ``LockTrace60.requested | throwError "no target"
  unless !v.hasLooseBVars && v.isAppOf ``Exists do throwError "unexpected endpoint"
  unless ← Meta.isDefEq v spec.value do throwError "expanded endpoint drift"
  IO.println "ENDPOINT Article73 expanded defeq PASS"
  for (p,child,modu) in #[(root, ``Cut59.exact_direct62, `Direct62),
      (root, ``Fricke64.scalar64, `SignedLimit64),
      (root, ``Cut59.local39_of_scalar73, `Article73),
      (root, ``Cut59.bands65, `Normalize65),
      (root, ``Cut59.py_of_scalar63, `ScalarRoot63),
      (root, ``Cut59.source_of_py62, `Petrow62),
      (root, ``Cut59.paired_of_source62, `Source62),
      (root, ``Cut59.books65, `LocalPoint65),
      (root, ``Cut59.local27_of_raw72, `P38Raw72),
      (root, ``Cut59.local28_of_raw72, `Article72),
      (``Cut59.local39_of_scalar73, ``Cut59.frame65, `Normalize65),
      (``Cut59.bands65, ``Cut59.frame65, `Normalize65),
      (``Cut59.py_of_scalar63, ``MaaSum63.hm, `MaaSum63),
      (``Cut59.py_of_scalar63, ``HolSum63.hk, `HolSum63),
      (``Cut59.py_of_scalar63, ``Gauge62.integrable_of_rep, `AxisInt63),
      (``Cut59.py_of_scalar63, ``Cut59.rows63, `ScalarRoot63),
      (``Cut59.local28_of_raw72, ``Cut59.maa72, `Michel72),
      (``Cut59.local28_of_raw72, ``Cut59.hol72, `BHM72),
      (``Cut59.maa72, ``Cut59.michel_fixed72, `Michel72),
      (``Cut59.hol72, ``Cut59.bhmPoint72, `BHM72),
      (``Cut59.local27_of_raw72, ``Cut59.p38_hol_term72, `P38Raw72),
      (``Cut59.books65, ``Cut59.point65, `LocalPoint65)] do
    let some owner := env.getModuleIdxFor? child | throwError "missing owner {child}"
    unless env.header.moduleNames[owner.toNat]? == some modu do throwError "wrong owner {child}"
    let .thmInfo _ ← getConstInfo child | throwError "not theorem {child}"
    let .thmInfo a ← getConstInfo p | throwError "not theorem {p}"
    unless a.value.getUsedConstants.contains child do throwError "missing direct edge {p} → {child}"
    IO.println s!"PROOF {p} → {child}"
  IO.println "PASS exact_article73 inputs=7+GRH T24,trace,sieve,R27,M28,H28,grh,ks=defeq expanded-endpoint=defeq direct-edges=22"
#print axioms Cut59.exact_article73
end GoldbachBelowTwo.Hydra051.Lock73
