import Article72
import evidence65.Lock65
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
namespace GoldbachBelowTwo.Hydra051.Lock72
open Window Paper39 FixedP FoldPairs Transfer37 Review208 Bridge38 Bridge39 Bridge40
open Forum40 Bridge41 Joint41 Single49 Column51 LockTrace60 LockFree62
open Lock64 WitnessMove PrintedPoints
open Lock65 Review189 Review161 PairRead60 GoldbachBelowTwo.Zhu
open FoldPairs.EKBlock FoldPairs.RaySum FoldPairs.ReadLine

open Cut59

def expectedTrace : Prop := ∀ (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)],
  ∀ b : Bool, ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
  ∀ m n : ℕ, 0 < m → 0 < n → ∃ (D : Maa) (P : HolData) (B : (table D P).BasisAt q),
  Expansion D 1 ∧ Expansion D (sigmaCusp q 1) ∧ Petersson (areaAt q) q P ∧
  Tendsto (fun j : ℕ =>
    ((∑ i ∈ mc17 B.discrete (j:ℝ), mBook (table D P) q b m n g (realLine false g 0) i) +
      (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table D P) q m n g k.val i)) +
    (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
       (∑ i : Both q, conj (contScale t m * (col q 1 m t i / contScale t m)) *
        readAt (sigmaOne q) t (Review101.idx b n)
          (Review205.wave Review208.critical i.1 (if i.2 then -t else t))) * Scalar208.kernel b g t)
    atTop (𝓝 (geom q b m n g))

def expectKS : Prop :=
  sSup {t : ℝ | ∃ q : ℕ, 1 ≤ q ∧ t = Real.sqrt (1/4-sInf (Review207.Scalar216.CuspValues q))} ≤ 7/64

def expect39 : Prop := ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ z : ℕ, 1 ≤ z → ∀ a : SL2R,
  a = 1 ∨ a = sigmaCusp z 1 → ∀ K : ℝ, 1/2 ≤ K → ∀ N : ℝ, 1/2 ≤ N →
  ∀ r : ℕ → ℂ, (∀ m, r m ≠ 0 → N < (m:ℝ) ∧ (m:ℝ) ≤ 2*N) →
  (∀ (P : Book) (b : AtM P z a),
    form22 (mc17 b.basis.discrete K) (mW P) (fun i m => P.rho i a m) N r ≤
    |C| * (K^2 + N^(1+d)/z) * (∑' m, ‖r m‖^2)) ∧
  (∀ (F : Maa) (H : HolData), Petersson (areaAt z) z H →
    form22 (hc17 (table F H) K) (holWeight (table F H)) (holColumn F H a) N r ≤
    |C| * (K^2 + N^(1+d)/z) * (∑' m, ‖r m‖^2))

def expect27 : Prop := ∀ e : ℝ, 0 < e → ∃ c u : ℝ, 1 ≤ u ∧
    ∀ z : ℕ, 1 ≤ z → ∀ (D : Maa) (P : HolData) (B : (table D P).BasisAt z),
    Expansion D 1 → Petersson (areaAt z) z P → ∀ Y : ℝ, u ≤ Y → ∀ m : ℕ, 0 < m →
    (∑ j ∈ mc17 B.discrete Y, mW (table D P) j * ‖(table D P).rho j 1 m‖^2) ≤
      |c| * (Y^2 + ((z:ℝ)*m*Y)^e * Real.sqrt (z.gcd m) * Real.sqrt m / z) ∧
    (∑ j ∈ hc17 (table D P) Y, ((j.1.val-1).factorial : ℝ) / (4*Real.pi*m)^(j.1.val-1) *
      ‖PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 (P.form j.1.val j.2))‖^2) ≤
      |c| * (Y^2 + ((z:ℝ)*m*Y)^e * Real.sqrt (z.gcd m) * Real.sqrt m / z)

def expectM : Prop := ∀ d : ℝ, 0 < d → ∃ c : ℝ, 0 < c ∧
  ∀ z : ℕ, 1 ≤ z → ∀ F : Family, PeterssonONB z F →
  (∀ j, ∃ a, GoodEigen 0 z (F.form j) a) →
  ∀ r : ℕ → ℤ → ℂ, (∀ j, r j 0 = 0) →
  (∀ j (w : ℍ), HasSum (fun l : ℤ ↦ r j l * W0 (Complex.I * spec (F.ev j))
    (4 * Real.pi * |(l : ℝ)| * w.im) * eAdd ((l : ℝ) * w.re)) (F.form j w)) →
  ∀ Y : ℝ, 1 ≤ Y → ∀ m : ℕ, 1 ≤ m → ∀ s : Finset ℕ,
  (∀ j, j ∈ s ↔ ‖spec (F.ev j)‖ ≤ Y) →
    (∑ j ∈ s, (m : ℝ) * ‖r j m‖ ^ 2 / (Complex.cosh (Real.pi * spec (F.ev j))).re) ≤
      c * ((m : ℝ) * z * Y) ^ d * Y ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ)

def expectH : Prop := ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
    ∀ (D : Weights false → ℕ) (U : (k : Weights false) → Fin (D k) → ℍ → ℂ),
    (∀ k, Frame (areaAt q) q k.val (U k)) → ∀ T : ℝ, 1 ≤ T → ∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ below false (⌊T⌋₊ + 1),
      ((k.val - 1).factorial : ℝ) / (4 * Real.pi) ^ (k.val - 1) *
      ∑ j : Fin (D k), (n : ℝ) * ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (U k j)) /
        (n : ℂ) ^ (k.val / 2)‖ ^ 2) ≤ C * ((q : ℝ) * T * n) ^ d * T ^ 2

run_cmd liftTermElabM do
  let env ← getEnv
  let root := ``Cut59.exact_article72
  let some idx := env.getModuleIdxFor? root | throwError "missing owner {root}"
  unless env.header.moduleNames[idx.toNat]? == some `Article72 do throwError "wrong owner"
  let .thmInfo th ← getConstInfo root | throwError "not theorem {root}"
  let mut v := th.type
  for (n,ref) in #[(`T24, ``expectedT), (`trace, ``expectedTrace), (`sieve, ``expect39),
      (`R27, ``expect27), (`M28, ``expectM), (`H28, ``expectH), (`grh, ``allowed), (`ks, ``expectKS)] do
    let .forallE k x b bi := v | throwError "missing binder {n}"
    unless k == n && bi == BinderInfo.default && !x.hasLooseBVars do
      throwError "unexpected or dependent binder {k}, expected {n}"
    let .defnInfo d ← getConstInfo ref | throwError "expected definition {ref}"
    unless ← Meta.isDefEq x d.value do throwError "changed binder {n} vs {ref}"
    IO.println s!"BINDER Article72 {n} defeq {ref} PASS"
    v := b
  let .defnInfo spec ← getConstInfo ``LockTrace60.requested | throwError "no target"
  unless !v.hasLooseBVars && v.isAppOf ``Exists do throwError "unexpected endpoint"
  unless ← Meta.isDefEq v spec.value do throwError "expanded endpoint drift"
  IO.println "ENDPOINT Article72 expanded defeq PASS"
  for (p,child,modu) in #[(root, ``Cut59.exact_direct72, `Direct72),
      (root, ``Cut59.source72, `Canonical72),
      (root, ``Cut59.local39_of_raw72, `P39Raw72),
      (root, ``Cut59.local27_of_raw72, `P38Raw72),
      (root, ``Cut59.local28_of_raw72, `Article72),
      (root, ``KSReal58.p26_iff_real, `KSReal58),
      (``Cut59.local28_of_raw72, ``Cut59.maa72, `Michel72),
      (``Cut59.local28_of_raw72, ``Cut59.hol72, `BHM72),
      (``Cut59.maa72, ``Cut59.michel_fixed72, `Michel72),
      (``Cut59.hol72, ``Cut59.bhmPoint72, `BHM72),
      (``Cut59.local39_of_raw72, ``Cut59.frame39_of_source72, `P39Raw72),
      (``Cut59.local27_of_raw72, ``Cut59.p38_hol_term72, `P38Raw72),
      (``Cut59.exact_direct72, ``Cut59.source72, `Canonical72),
      (``Cut59.exact_direct72, ``Cut59.exact_direct62, `Direct62),
      (``Cut59.exact_direct72, ``Cut59.paired_of_source62, `Source62),
      (``Cut59.exact_direct72, ``Cut59.books72, `Direct72),
      (``Cut59.books72, ``Cut59.point65, `LocalPoint65),
      (``Cut59.source72, ``RealCut68.standard, `Stock68)] do
    let some owner := env.getModuleIdxFor? child | throwError "missing owner {child}"
    unless env.header.moduleNames[owner.toNat]? == some modu do throwError "wrong owner {child}"
    let .thmInfo _ ← getConstInfo child | throwError "not theorem {child}"
    let .thmInfo a ← getConstInfo p | throwError "not theorem {p}"
    unless a.value.getUsedConstants.contains child do throwError "missing direct edge {p} → {child}"
    IO.println s!"PROOF {p} → {child}"
  IO.println "PASS exact_article72 inputs=7+GRH T24,trace,sieve,R27,M28,H28,grh,ks=defeq expanded-endpoint=defeq direct-edges=18"
#print axioms Cut59.exact_article72
end GoldbachBelowTwo.Hydra051.Lock72
