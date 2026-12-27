import Close91
import B90N20

/-! A numerical projection of the failure branch. Its abstract witness is
not an integer N. In particular, rowSum is constrained by the proven
lower bound and the fee identity, not by the full arithmetic of the rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
namespace Article169.Projection91
open B90N20
open A90N09.Coupled (pairWave)
variable {N : ℕ}

structure Extra where
  rowSum : ℝ
  fee : ℝ
  credits : ℝ
  bonus : ℝ
  mass : ℝ
  w6 : ℝ
  fifth : ℝ

def record (N : ℕ) : Extra where
  rowSum := Budget64.S N
  fee := Budget64.rowFee N
  credits := B90N04.discount N + B90N04.slack N
  bonus := A90N12.bonus N + A90N14.prefixCredit N
  mass := B90N09.mass N
  w6 := pairWave N 6
  fifth := B90N09.rank N 5

def conditions (s : Data) (t : Detail) (e : Extra) : Prop :=
  66.841536565495886736*s.h < e.rowSum ∧
  e.fee = (R - e.rowSum/s.h)/18 ∧ e.fee < 1.528047928021373745 ∧
  6.76311355135144893*s.h < 2*t.mass - t.first ∧
  4*s.plus - 0.721751861167831*s.h ≤ t.pair - t.early ∧
  t.wing ≤ (8.000000000000000016 * 0.6598996726923891996726917293 + 1/10^99)*s.h ∧
  t.core ≤ (8.000000000000000016 * 0.002210369061007841 + 1/10^99)*s.h ∧
  t.tail ≤ (8.000000000000000016 * 0.53785589500964260589500910475 + 1/10^99)*s.h ∧
  0.764291303193787836134*s.h + 2/3*s.plus < s.d + s.b ∧
  s.sw ≤ 3.291285003446*s.h ∧
  1.014141592608*s.h + s.cr ≤ s.d + s.b + s.loss ∧
  0.300785990433387674*s.h ≤ s.d + s.cost ∧
  0 ≤ e.credits ∧ 0 ≤ e.bonus ∧
  3*s.w4 + e.mass = 2*e.w6 + 12*e.fifth ∧
  e.mass ≤ 5.706844817370738607*s.h ∧
  0.764287863935787836134*s.h + 2/3*s.plus < s.b ∧
  0.407458094115564081072*s.h + 16/3*s.plus < s.w4 ∧
  0.300782551175387674*s.h ≤ s.cost ∧
  s.receipts + e.credits < 0.50160274603694684925*s.h ∧
  0.097509403267228839*s.h + e.bonus < s.surv

theorem project (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    conditions (actual N) (observed N) (record N) := by
  have h := Best91.signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := Close91.forced hn he hd
  rw [add_assoc] at h4 h5
  exact ⟨B90N11.positive hn he,rfl,(B90N11.rows hn he).2,
    B90N06.joint_lower hn he,B90N06.net hn he,Fine91.wing_cap hn he,
    Fine91.core_cap hn he,Best91.tail_bound hn he,h,B90N15.triples_bound hn he,
    B90N15.balance hn he,B90N15.signed hn he,
    add_nonneg (B90N04.discount_nn hn he) (B90N04.slack_nn hn he),
    add_nonneg (A90N12.bonus_nn hn he) (A90N14.prefix_nn hn),
    B90N09.four_six hn,B90N09.mass_bound hn he,h1,h2,h3,h4,h5⟩

def exampleData : Extra :=
  ⟨67,(R-67)/18,0.01,0.01,2.48,11.92,0⟩

theorem compatible : conditions witness sample exampleData := by
  norm_num [conditions,Data.cost,Data.loss,Data.receipts,witness,sample,exampleData,
    C89N08.mainRate,R]

theorem countermodel : ∃ s : Data, ∃ t : Detail, ∃ e : Extra,
    s.h = 1 ∧ s.d = 0 ∧ s.failure ∧ s.bounds ∧ commonPhase s ∧
      density s t ∧ anchor s t ∧ conditions s t e :=
  ⟨witness,sample,exampleData,rfl,rfl,failed,upper,coherent,detailed.1,detailed.2,compatible⟩

#print axioms project
#print axioms compatible
#print axioms countermodel
end Article169.Projection91

