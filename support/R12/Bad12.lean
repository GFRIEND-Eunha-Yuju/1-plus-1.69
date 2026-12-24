import Perm12
import I09
import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Bad
open InvPair
variable {q p : ℕ} {κ τ : ℂ} {f g : ℍ → ℂ}
theorem paired (hq : 0 < q) (hp : 0 < p) (hd : p ∣ q) :
    ∃ e : Equiv.Perm (Sheets q p), ∀ (t : Sheets q p) (z : ℍ),
      (e t).2.val • (H13.starBranch q p hp (e t).1 •
        (t.2.val • (H13.upper p hp t.1 • z))) = z := by
  obtain ⟨e,he⟩ := InvPair.pair hq hp hd
  refine ⟨e,fun t z => ?_⟩
  have k : rev hp (e t) • (fwd hp t • z) = z := by rw [he,inv_smul_smul]
  simpa only [rev,fwd,InvPair.cast,mul_smul,StripMatrix57.cast_smul] using k

theorem adjoint (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q)
    (hf : IsMaassCuspForm q κ f) (hg : IsMaassCuspForm q τ g) :
    (∫ z, heckeOp 0 q p f z * conj (g z) ∂areaAt q) =
      ∫ z, f z * conj (heckeOp 0 q p (fun w => g (fricke q hq • w)) (fricke q hq • z))
        ∂areaAt q := by
  obtain ⟨e,he⟩ := paired hq hp.pos hd
  have h := I09.paired_adjoint hq (fun i => H13.upper p hp.pos i)
    (fun i => H13.starBranch q p hp.pos i) e he f g (nice hf) (nice hg) hf.invariant hg.invariant
  have left (z : ℍ) : heckeOp 0 q p f z * conj (g z) =
      (Real.sqrt p : ℂ)⁻¹ * ((∑ i : Fin p, f (H13.upper p hp.pos i • z)) * conj (g z)) := by
    rw [H13.hecke_bad hp hd,Finset.sum_range, mul_assoc]
  have right (z : ℍ) :
      f z * conj (heckeOp 0 q p (fun w => g (fricke q hq • w)) (fricke q hq • z)) =
        (Real.sqrt p : ℂ)⁻¹ * (f z * conj (∑ i : Fin p, g (H13.starBranch q p hp.pos i • z))) := by
    have ew : (fun w : ℍ => g (fricke q hq • w)) = fun w : ℍ => g ((fricke q hq)⁻¹ • w) := by
      funext w
      rw [FrickePoint43.inv_action hq]
    rw [ew,H13.hecke_fricke_bad hq hp hd, Finset.sum_range, map_mul,map_inv₀,
      Complex.conj_ofReal,mul_left_comm]
  simp_rw [left,right]
  rw [integral_const_mul,integral_const_mul,h]
#print axioms paired
#print axioms adjoint
end Bad
end R12
end GoldbachBelowTwo.Hydra051.Independent
