import Article169.CellTable
import Article169.P06
import Article169.P07
import Article169.P16
import Article169.P18
noncomputable section
set_option autoImplicit false
namespace Article169
open P19

def Statement41 := ∀ N : ℕ, Even N → 4 ≤ N → 0 < D bAll N
def PublishedFinite := ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4*10^18 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

def CellEstimates := ∀ r ∈ Finite.cells, ∀ N : ℕ, Even N → 4 ≤ N →
  coord r.a ≤ Real.log N → Real.log N ≤ coord r.z →
  ∃ S : ℝ, r.cap N * H N ≤ S ∧
    unitPrice r.lo * S ≤ freeSum N (r.weight N) ∧
    wedgeSum bAll N (r.weight N) ≤ unitPrice r.hi * S

def triangleLower : ℝ :=
  (11.2273 - 9.03054 - 2.16659 - 0.025 * 980^2 * Real.exp (3.01 - 0.020*980) -
   0.00325 - 0.00306 - 0.00066 - 0.000003 - 0.0000001) / 2

def factor : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant)

theorem factor_gt : 1 < factor := by
  have h : Real.eulerMascheroniConstant < Real.log 2 :=
    lt_trans Real.eulerMascheroniConstant_lt_two_thirds (lt_trans (by norm_num) Real.log_two_gt_d9)
  unfold factor
  rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)]
  exact (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)).mp h

def BridgeEstimates := ∀ N : ℕ, Even N → 4 ≤ N → 980 ≤ Real.log N → Real.log N ≤ 4600 →
  Prices N (triW N) (Real.log N) (triangleLower * factor) (P16.price 0.2501 (Real.log N))
def TailEstimates := ∀ N : ℕ, Even N → 4 ≤ N → 4600 ≤ Real.log N →
  Prices N (fun _ => 1) 1 (0.0420627 * factor) (P16.price 0.501 (Real.log N))

theorem finite_cells (hc : CellEstimates) (N : ℕ) (he : Even N) (hn : 4 ≤ N)
    (ha : 42.83 ≤ Real.log N) (hz : Real.log N < 980) :
    0.0000077597283896 * H N < (D bAll N:ℝ) := by
  obtain ⟨r,hm,hl,hu,hg,_⟩ := covers Finite.valid
    (show coord 4283000000 ≤ Real.log N by norm_num [coord]; linarith only [ha])
    (show Real.log N < coord 98000000000 by norm_num [coord]; exact hz)
  obtain ⟨s,hs,hlo,hhi⟩ := hc r hm N he hn hl hu
  obtain ⟨hm',hw⟩ := r.bound hn
  have hp := lt_of_lt_of_le (mul_pos hm' (P13.hpos (show 2 ≤ N by omega))) hs
  have hb := P04.weighted bAll N (r.weight N) (r.cap N) hm'.le hw
  apply lt_of_mul_lt_mul_left _ hm'.le
  linarith only [mul_lt_mul_of_pos_right hg hp, hs, hlo, hhi, hb]

theorem bridge (hb : BridgeEstimates) (N : ℕ) (he : Even N) (hn : 4 ≤ N)
    (ha : 980 ≤ Real.log N) (hz : Real.log N ≤ 4600) :
    0.003944384343 * H N < (D bAll N:ℝ) := by
  apply weighted_transfer hn (by linarith only [ha]) (weight hn) (hb N he hn ha hz)
  have ht : (10849562275:ℝ)/10^12 < triangleLower := P07.triangular
  have ht' : 0 < triangleLower := lt_trans (by norm_num) ht
  linarith only [P16.middle ha, ht, mul_lt_mul_of_pos_left factor_gt ht']

theorem tail (ht : TailEstimates) (N : ℕ) (he : Even N) (hn : 4 ≤ N)
    (ha : 4600 ≤ Real.log N) : 0.02824985926 * H N < (D bAll N:ℝ) := by
  refine weighted_transfer hn (by norm_num : (0:ℝ) < 1)
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) (ht N he hn ha) ?_
  linarith only [P16.large ha, factor_gt]

theorem quantitative (hc : CellEstimates) (hb : BridgeEstimates) (ht : TailEstimates)
    (N : ℕ) (he : Even N) (hn : 4 ≤ N) (ha : 42.83 ≤ Real.log N) :
    0.0000077597283896 * H N < (D bAll N:ℝ) := by
  have hh := P13.hpos (show 2 ≤ N by omega)
  rcases lt_or_ge (Real.log N) 980 with h|h
  · exact finite_cells hc N he hn ha h
  rcases le_or_gt (Real.log N) 4600 with k|k
  · exact lt_trans (mul_lt_mul_of_pos_right (by norm_num) hh) (bridge hb N he hn h k)
  · exact lt_trans (mul_lt_mul_of_pos_right (by norm_num) hh) (tail ht N he hn k.le)

theorem quantitative_printed (hc : CellEstimates) (hb : BridgeEstimates) (ht : TailEstimates)
    (N : ℕ) (he : Even N) (hn : 4 ≤ N) (ha : 42.83 ≤ Real.log N) :
    0.00000775972 * H N < (D bAll N:ℝ) :=
  lt_trans (mul_lt_mul_of_pos_right (by norm_num) (P13.hpos (show 2 ≤ N by omega)))
    (quantitative hc hb ht N he hn ha)

theorem all_even (hf : PublishedFinite) (hc : CellEstimates) (hb : BridgeEstimates)
    (ht : TailEstimates) : Statement41 := by
  intro N he hn
  rcases lt_or_ge (Real.log N) 42.83 with h|h
  · obtain ⟨p,q,hp,hq,hs⟩ := hf N he hn (P06.verified_region hn (by linarith))
    exact P06.pair bAll hp hq hs
  · exact positive_count (by omega) (by norm_num) (quantitative hc hb ht N he hn h)

theorem exponent_all (h : Statement41) (N : ℕ) (he : Even N) (hn : 4 ≤ N) :
    LL (2499/2500) N :=
  (P02.D_iff (by norm_num [bAll]) (by norm_num [bAll]) N).mp (h N he hn)
end Article169
