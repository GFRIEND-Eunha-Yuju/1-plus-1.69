import Article74
import evidence73.Lock73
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
namespace GoldbachBelowTwo.Hydra051.Lock74
open Window Paper39 FixedP FoldPairs Transfer37 Review208 Bridge38 Bridge39 Bridge40
open Forum40 Bridge41 Joint41 Single49 Column51 LockTrace60 LockFree62
open Lock64 WitnessMove PrintedPoints
open Lock65 Review189 Review161 PairRead60 GoldbachBelowTwo.Zhu
open FoldPairs.EKBlock FoldPairs.RaySum FoldPairs.ReadLine

open Cut59

open Lock72
open Projective59
/-- Independent expansion: same input series at both observation charts. -/
def expectedPrint : Prop := ∀ (z : ℕ) [NeZero z], ∀ b : Bool, ∀ g : ℝ → ℂ,
    ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
    ∀ m n : ℕ, 0 < m → 0 < n → ∃ (D : Maa) (P : HolData) (_B : (table D P).BasisAt z)
    (v w : ℝ → IndexB z → ℤ → ℂ),
    Expansion D 1 ∧ Expansion D (fricke z (NeZero.pos z)) ∧ Petersson (areaAt z) z P ∧
    (∃ A : IndexB z → Series, (∀ i, ContinuesCosets (seed i) (A i)) ∧
      ∀ᵐ u : ℝ, ∀ i, (∀ x, AnalyticAt ℂ (A i x) (spectral u)) ∧
       AtT (fun x => A i ((1 : SL2R) • x)) (fun j _ => v u i j) u ∧
       AtT (fun x => A i (fricke z (NeZero.pos z) • x)) (fun j _ => w u i j) u) ∧
    kloostermanSide z 1 (fricke z (NeZero.pos z)) m (Review101.idx b n) g =
      (∑' j, conj (D.rhoW j 1 m) * D.rhoW j (fricke z (NeZero.pos z)) (Review101.idx b n) *
       ((Real.sqrt ((m:ℝ)*n):ℂ) / Complex.cosh (Real.pi * spec (D.ev j))) *
       transform b g (realLine false g 0) (spec (D.ev j))) +
      (1 / (4 * Real.pi) : ℂ) * (∫ u : ℝ, (∑ i : IndexB z, conj (v u i m) * w u i (Review101.idx b n) *
       ((Real.sqrt ((m:ℝ)*n):ℂ) / (Real.cosh (Real.pi*u):ℂ))) * Scalar208.kernel b g u) +
      (if b then 0 else ∑' k : Weights b, ∑ j, ((k.val-1).factorial:ℂ) *
       conj ((table D P).psi k.val j 1 m) * (table D P).psi k.val j (fricke z (NeZero.pos z)) n *
       (Real.sqrt ((m:ℝ)*n):ℂ) * holo g k.val)

run_cmd liftTermElabM do
  let env ← getEnv
  let root := ``Cut59.exact_article74
  let some idx := env.getModuleIdxFor? root | throwError "missing owner {root}"
  unless env.header.moduleNames[idx.toNat]? == some `Article74 do throwError "wrong owner"
  let .thmInfo th ← getConstInfo root | throwError "not theorem {root}"
  let mut v := th.type
  for (n,ref) in #[(`T24, ``expectedT), (`trace, ``expectedPrint), (`sieve, ``expect39),
      (`R27, ``expect27), (`M28, ``expectM), (`H28, ``expectH), (`grh, ``allowed), (`ks, ``Lock64.gapExpected)] do
    let .forallE k x b bi := v | throwError "missing binder {n}"
    unless k == n && bi == BinderInfo.default && !x.hasLooseBVars do
      throwError "unexpected or dependent binder {k}, expected {n}"
    let .defnInfo d ← getConstInfo ref | throwError "expected definition {ref}"
    unless ← Meta.isDefEq x d.value do throwError "changed binder {n} vs {ref}"
    IO.println s!"BINDER Article74 {n} defeq {ref} PASS"
    v := b
  let .defnInfo spec ← getConstInfo ``LockTrace60.requested | throwError "no target"
  unless !v.hasLooseBVars && v.isAppOf ``Exists do throwError "unexpected endpoint"
  unless ← Meta.isDefEq v spec.value do throwError "expanded endpoint drift"
  IO.println "ENDPOINT Article74 expanded defeq PASS"
  for (p,child,modu) in #[(root, ``Cut59.exact_article73, `Article73),
      (root, ``T17Bridge74.toFormula, `Article74),
      (``T17Bridge74.toFormula, ``T17Bridge74.density_eq, `Article74),
      (``T17Bridge74.toFormula, ``Reverse64.side, `Reverse64),
      (``T17Bridge74.density_eq, ``T17Bridge74.read, `Article74),
      (``T17Bridge74.density_eq, ``T17Bridge74.factor, `Article74),
      (``T17Bridge74.read, ``BMRead71.read, `BMRead71),
      (``T17Bridge74.read, ``Regular60.wave, `Regular60),
      (``Cut59.exact_article73, ``Fricke64.scalar64, `SignedLimit64),
      (``Cut59.exact_article73, ``Cut59.local39_of_scalar73, `Article73)] do
    let some owner := env.getModuleIdxFor? child | throwError "missing owner {child}"
    unless env.header.moduleNames[owner.toNat]? == some modu do throwError "wrong owner {child}"
    let .thmInfo _ ← getConstInfo child | throwError "not theorem {child}"
    let .thmInfo a ← getConstInfo p | throwError "not theorem {p}"
    unless a.value.getUsedConstants.contains child do throwError "missing direct edge {p} → {child}"
    IO.println s!"PROOF {p} → {child}"
  IO.println "PASS exact_article74 inputs=7+GRH T24,trace,sieve,R27,M28,H28,grh,ks=defeq expanded-endpoint=defeq direct-edges=10"
#print axioms Cut59.exact_article74
end GoldbachBelowTwo.Hydra051.Lock74
