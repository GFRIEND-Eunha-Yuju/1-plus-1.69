import Tight83
import Merge83
import Island83

/-! Explicit sufficient inequalities and the simultaneous constraints
on a counterexample. No window estimate is assumed for the obstruction. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Close83
open Finset Real Charge55 Window78
variable {N : ℕ}

def rowBill (N : ℕ) := Pool76.bill N - Ledger77.refund N
def rowLimit (N : ℕ) := max (65.201091951056 * H N - 2 * (H N / 10^143))
  (66.58703872888374 * H N + 66.587100635461 * (H N / log N) +
    A81N17.returned N - 18.00000000000018 * totalErr N)

def pairLimit (N : ℕ) := 0.201645558753963809836547621716121422 * H N +
  6.191978599049586524147227031460674157 * (H N / log N) + Select83.refunds N

def markedLimit (N : ℕ) := Close82.markedLimit N +
  (B81N19.book N - min (B81N10.cost N) (B81N19.book N)) + Merge83.uplift N

def rankLimit (N : ℕ) := 0.200563997899778955 * H N +
  6.189014563191332845 * (H N / log N) + Rank83.net N

def islandLimit (N : ℕ) := 0.083842753033857 * H N + 0.634271780913277 * (H N / log N) +
  A81N14.returned N + B81N14.carry N + A78N03.credit N 0.222 + A79N08.choice N +
  A81N14.shortfall N + B81N14.excess true N + B81N14.free N + B81N14.singles N

def Remaining (N : ℕ) : Prop :=
  rowBill N ≤ rowLimit N ∨ cost N + Select83.charge N ≤ pairLimit N ∨
  Close82.markedCost N ≤ markedLimit N ∨
  B81N14.remaining N + 3.00000000000004 * totalErr N ≤ rankLimit N ∨
  A81N14.residual N + 4.00000000000004 * totalErr N ≤ islandLimit N ∨
  Close82.Remaining N

theorem point (hn : threshold ≤ N) (he : Even N) (h : Remaining N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rcases h with h|h|h|h|h|h
  · unfold rowBill rowLimit at h
    linarith only [h,Tight83.row_margin hn he]
  · unfold pairLimit at h
    linarith only [h,Select83.effective hn he]
  · unfold markedLimit at h
    linarith only [h,Merge83.joined hn he]
  · unfold rankLimit at h
    linarith only [h,Rank83.joint hn he]
  · unfold islandLimit at h
    linarith only [h,Island83.island_short hn he]
  exact Close82.point hn he h

theorem printed (h : ∀ N : ℕ, Even N → threshold ≤ N → Remaining N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (h : Remaining N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D GoldbachBelowTwo.b170 N:ℝ) ∧
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rw [← Nero.e] at hn
  rw [← Nero.h, ← Nero.d]
  have hd := point hn he h
  exact ⟨hd,(Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) hd)⟩



/-- All three net bills must exceed their respective thresholds. -/
def Over (N : ℕ) (a b c : ℝ) : Prop :=
  a * H N + Select83.refunds N < cost N ∧
  b * H N + Window79.shortGain N < shortNet N ∧
  c * H N < B81N14.remaining N

theorem losses (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.201170574187343809836547621716121422 * H N + Select83.refunds N <
      cost N + A81N16.pairErr N ∧
    0.00185884849041234 * H N + Window79.shortGain N < shortNet N + A81N16.shortErr N ∧
    0.200563997899778955 * H N < B81N14.remaining N + 3.00000000000004 * totalErr N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hk := A81N16.kept_nn hn he
  have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170]))
  refine ⟨?_,?_,?_⟩
  · linarith only [hd,hh,hk,Select83.tilted hn he]
  · linarith only [hd,hh,hk,hc,A81N16.short_precise hn he]
  linarith only [hd,hh,Tight83.net_nn hn he,Rank83.joint hn he]

theorem plain (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (hc : ¬ ∃ p z, Page81.Candidate N p z) :
    Over N 0.20097075053654380053 0.00169051540138233256 0.20000599789977894756 := by
  have herr := Floor82.plain_error hn he (.inl ⟨hc,rfl⟩)
  obtain ⟨hp,hq⟩ := Tight83.budgets hn herr
  obtain ⟨a,b,c⟩ := losses hn he hd
  exact ⟨by linarith only [a,hp,P13.hpos (above hn)],by linarith only [b,hq],
    by linarith only [c,herr]⟩

theorem alternative (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2) ∨
    Over N 0.20057475053654379483 0.001294515401382328 0.1997089978997789436 := by
  rcases Range83.unique hn he with herr|hs
  · obtain ⟨hp,hq⟩ := Tight83.medium hn herr
    obtain ⟨a,b,c⟩ := losses hn he hd
    exact Or.inr ⟨by linarith only [a,hp,P13.hpos (above hn)],by linarith only [b,hq],
      by linarith only [c,herr]⟩
  exact Or.inl hs

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N < 1.619180301 ∧
    rowLimit N < rowBill N ∧ pairLimit N < cost N + Select83.charge N ∧
    markedLimit N < Close82.markedCost N ∧
    rankLimit N < B81N14.remaining N + 3.00000000000004 * totalErr N ∧
    islandLimit N < A81N14.residual N + 4.00000000000004 * totalErr N ∧
    ¬ Close82.Remaining N := by
  have hf : ¬ Remaining N := fun h => (not_lt.mpr hd) (point hn he h)
  unfold Remaining at hf
  push Not at hf
  exact ⟨Prime82.pooled N he hn,(Floor82.improved hn he).2,hf⟩
#print axioms printed
#print axioms plain
#print axioms alternative
#print axioms obstruction
