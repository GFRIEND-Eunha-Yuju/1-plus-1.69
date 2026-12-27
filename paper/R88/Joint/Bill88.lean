import Reduce88
import A88N10
import A88N13
import A88N14
import A88N16

/-! Net estimates for the old panel and for the two remaining triple
regions. All the estimates up through the obstruction are unconditional. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Bill88
open Finset Real Charge55
open Close86 (gap)
open A88N04 (three)
open Reduce88 (survivor)
open Cut87 (bill)
variable {N : ℕ}

def saved (N : ℕ) := A88N11.signedSaving N + bill N (A88N11.removed N)
def reserve (N : ℕ) := Panel87.credit N + A88N14.unusedError N
def net (N : ℕ) (s : Finset ℕ) := bill N s - reserve N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saved N :=
  add_nonneg (A88N11.signedSaving_nn hn he) (A88N11.removed_nn N)

theorem floor (hn : threshold ≤ N) (he : Even N) :
    0.0003075 * H N + 0.356 * A78N17.plus00 N + Balance87.credit N ≤ reserve N := by
  unfold reserve Panel87.credit
  linarith only [A88N13.credit_floor hn he,A88N14.unused_nn N]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + saved N ≤ 0.8073792 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold saved
  linarith only [A88N10.zero_bill hn he,A88N11.marked hn he,A88N11.panel_split N,ht]

theorem left (hn : threshold ≤ N) (he : Even N) :
    0.309524307657205341 * H N + A88N14.unusedError N < Close87.left N + 0.178 * gap N := by
  unfold Close87.left
  linarith only [A88N14.signed hn he]

theorem paid (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ Close87.net N + 0.0766926958864 * H N := by
  have hs : C86N01.first N 0.16675 0.16935 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h1 : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have hx : bill N (Cut87.tailRows N 39000) ≤ bill N (Panel87.middle N) +
      bill N (C86N01.first N 0.16675 0.16935) := Cut87.cut N _ _ hs
  have hi : bill N (Panel87.middle N) ≤ bill N (Panel87.remaining N) +
      bill N (C86N10.core N 0.2945) := Cut87.cut N _ _ (filter_subset _ _)
  have hp : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  have hr : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  have hp' : bill N (Cut87.strip N 39000) ≤ bill N (Cut87.tailRows N 39000) +
      bill N (C86N04.peak N) := Cut87.cut N _ _
        (Subset.trans (filter_subset _ _) (filter_subset _ _))
  unfold Close87.left Close87.net
  linarith only [h1,h2,hx,hi,hp,hr,hp',A88N10.central hn he]

theorem panel (hn : threshold ≤ N) (he : Even N) :
    0.232831611770805341 * H N + A88N14.unusedError N < Close87.net N + 0.178 * gap N := by
  linarith only [left hn he,paid hn he]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.168580116770805341 * H N < net N (three N) + 0.178 * gap N := by
  unfold net reserve
  linarith only [left hn he,Reduce88.separate hn he,A88N10.central hn he,A88N04.quartic hn he]

theorem residual (hn : threshold ≤ N) (he : Even N) :
    0.091291247986103125 * H N < net N (survivor N) + 0.178 * gap N := by
  unfold net
  have h := triples hn he
  unfold net at h
  linarith only [h,Reduce88.remove_prefix hn he]

#print axioms absolute
#print axioms panel
#print axioms triples
#print axioms residual
end Article169.Bill88
