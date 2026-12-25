import IntegratedRows051
/-! A height-one, positive-frequency specialization of P, (1.4). No arbitrary
Fourier table and no common choice before the test vector are requested. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Scalar216 (endpoint)
open Geo208.BookSieve.Grid212
open Audit255.Paper12 (lhs lhs_eq)
namespace GoldbachBelowTwo.Hydra051.Cut34

/-- Only coefficients obtained by projecting the actual exceptional functions.
No `Book.rho` field, abstract `SeriesDI` table or choice of test height occurs. -/
def one (q : ℕ) (B : Book) (hb : B.BasisAt q) {N : ℝ} (a : Vector12 N) : ℝ :=
  ∑ i ∈ (B.fullList hb.discrete).E, (endpoint q N)^(2 * Real.sqrt (1/4 - B.ev i)) *
    ‖∑ n : ↥(band12 N), a n * di q (B.ev i) (B.form i) n.val‖^2

/-- The sole numerical input in this lemma: one projected estimate only at the
endpoint. This is an external inequality, not proved by the change of basis. -/
def OneCut : Prop := ∀ ε : ℝ, 0 < ε → ∃ J : ℝ, 0 < J ∧
  ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
    ∃ (B : Book) (hb : B.BasisAt q),
      one q B hb a ≤ J * ((q:ℝ)*N)^ε * (1+N/q) * ‖a‖^2

theorem mass {q : ℕ} (hq : 1 ≤ q) {B : Book} (hb : B.BasisAt q)
    {D : Family} (ho : PeterssonONB q D) {r : ℕ → ℤ → ℂ} (hr : SeriesDI q D r)
    {N : ℝ} (hn : 1/2 ≤ N) (a : Vector12 N) :
    lhs D r (endpoint q N) a = one q B hb a := by
  have hd := hb.canonical.onb_full ho
  rw [lhs_eq D r _ hn, (hr.band hq hd N).mass (exBasis_of_full hd)]
  refine (hb.full.weighted_eq hd (endpoint q N) N (extend12 a)).trans ?_
  unfold one
  refine sum_congr rfl fun i _ => ?_
  have e := restrict12_sum hn (extend12 a) (fun n => di q (B.ev i) (B.form i) n.toNat)
  simp only [Int.toNat_natCast, restrict12_extend] at e
  rw [e]
  rfl

/-- Arbitrary legal bases and series, all scales up to the endpoint, unchanged J. -/
theorem supply (p : OneCut) : P26Theorem12 := by
  intro ε he
  obtain ⟨J,hj,H⟩ := p ε he
  refine ⟨J,1,hj,one_pos,?_⟩
  intro X hx N hn a q hq _ D ho r hr hX
  rw [one_mul] at hX
  obtain ⟨B,hb,price⟩ := H q hq N hn a
  refine le_trans ?_ ((mass hq hb ho hr hn a).trans_le price)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hx.le hX (by positivity)) (sq_nonneg _)

#print axioms mass
#print axioms supply
end GoldbachBelowTwo.Hydra051.Cut34
