import Gap98
import A97N19

/-! Direct prime pricing of the entire return.  The exclusions are
charged to discarded composite outputs, independent of the prime price. -/
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.A99N19
open Real Finset
open A94N19 (tight)
open Composite94 (wide)
open A93N11 (shell strip mid outer)
open Distinct94 (outputs accepted)
open Square94 (rest repeated)
open A97N11 (shellCash shellBest shellOffer primePrice)
open A96N19 (lowPrice)
open A97N19 (wideSurplus shellSurplus)
open C86N05 (rem)
variable {N : ℕ}

/-- The discarded nonprimes have multiplicity at most two on the shell. -/
theorem exclusions_bound (hn : threshold ≤ N) :
    A95N19.exclusions N ≤ 2 * (H N / 10^150) := by
  have hs : tight N ⊆ Distinct94.T N := subset_union_left
  have hw : wide N ⊆ Distinct94.W N := subset_union_left
  have ht : (tight N).card ≤ 2 * ((tight N).image (rem N)).card := by
    have h : (tight N).card ≤ (((tight N).image (rem N)) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn (fun x ↦ (rem N x, decide (x.1 < x.2)))
      · exact fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
      intro x hx y hy e
      have hd : decide (x.1 < x.2) = decide (y.1 < y.2) := congrArg Prod.snd e
      have hu : x.1 < x.2 ↔ y.1 < y.2 := by simpa using hd
      rcases A94N10.unique (mem_sdiff.mp (Distinct94.T_sub N (hs hx))).1
        (mem_sdiff.mp (Distinct94.T_sub N (hs hy))).1 (congrArg Prod.fst e) with h|h
      · exact h
      rw [h] at hu ⊢
      change y.2 < y.1 ↔ y.1 < y.2 at hu
      exact Prod.ext (show y.2 = y.1 by omega) (show y.1 = y.2 by omega)
    rwa [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h
  have hd := Disjoint.mono (image_mono (f:=rem N) hw) (image_mono (f:=rem N) hs)
    (Distinct94.separate hn)
  have hsub : (wide N).image (rem N) ∪ (tight N).image (rem N) ⊆
      rest N ∪ repeated N ∪ (outputs N \ accepted N) := by
    intro m hm
    have h : m ∈ outputs N ∧ ¬ m.Prime := by
      rcases mem_union.mp hm with h|h
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact ⟨mem_image_of_mem _ (mem_union_left _ (hw hx)),(mem_filter.mp hx).2.2.1⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨mem_image_of_mem _ (mem_union_right _ (hs hx)),(mem_filter.mp hx).2.2.1⟩
    by_cases ha : m ∈ accepted N
    · refine mem_union_left _ ?_
      by_cases hq : Squarefree m
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h.2⟩,hq⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ha,hq⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h.1,ha⟩)
  have hi := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_union_of_disjoint hd,card_image_of_injOn
    ((Composite94.residue_injective hn).mono (hw.trans (Distinct94.W_sub N)))] at hi
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hi
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hu hv
  linarith only [hu,hv,A95N19.bill_eq hn,Square94.tiny hn,Distinct94.tail hn]

/-- The fixed deduction in the alternative shell score exceeds the
actual loss in moving between the two lower prices. -/
theorem shell_shift (hn : threshold ≤ N) (he : Even N) :
    (lowPrice N - A94N19.lowPrice N) * (shell N).card +
      6e-26 * H N ≤ 0.0000000000000001157149279125 * H N := by
  have hp : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  have h : lowPrice N - A94N19.lowPrice N ≤ 0.000000000000999999999 * (CN N / log N) := by
    have h₀ := A95N11.low_price hn he
    rw [mul_div_assoc] at h₀
    unfold lowPrice A95N11.rate
    linarith only [h₀]
  have hu := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (shell N).card)).trans
    (mul_le_mul_of_nonneg_left (Shell93.volume hn).2 (by positivity))
  rw [show 0.000000000000999999999 * (CN N / log N) *
      (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      0.000000000000999999999 * 0.00011571492796754957585811 * H N by unfold H; ring] at hu
  linarith only [hu,P13.hpos (above hn)]

def reserve (N : ℕ) := shellCash N + 2 * A97N11.fee N -
  (lowPrice N * (shell N).card - (tight N).card + shellBest N)

theorem reserve_ge (hn : threshold ≤ N) (he : Even N) :
    max 0 (6e-26 * H N + (A94N19.gain N - 0.0000000000000001157149279125 * H N) -
      shellBest N) ≤ reserve N := by
  have h₁ : lowPrice N * (shell N).card - (tight N).card + shellOffer N - 2 * A97N11.fee N ≤
      shellCash N := by
    unfold shellCash
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    unfold A95N11.net
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    unfold lowPrice tight shellOffer A94N19.negativeSaved
    exact le_of_eq (by ring)
  have h₂ : A94N19.best N - 2 * (H N / 10^241) ≤ shellCash N :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [A94N19.best_eq] at h₂
  have h := shell_shift hn he
  rw [sub_mul] at h
  unfold reserve
  have hb : 6e-26 * H N + (A94N19.gain N - 0.0000000000000001157149279125 * H N) ≤
      shellCash N + 2 * A97N11.fee N -
        (lowPrice N * (shell N).card - (tight N).card) := by
    unfold A97N11.fee
    linarith only [h,h₂,P13.hpos (above hn)]
  refine max_le ?_ (by linarith only [hb])
  unfold shellBest
  rw [sub_nonneg,add_max,max_le_iff]
  constructor <;> linarith only [h₁,hb,P13.hpos (above hn)]

theorem earned_eq (hn : threshold ≤ N) :
    A97N19.earned N = A97N12.unspent N := by
  have h := A97N19.exact_risk hn
  have h' := A97N12.net_identity hn
  unfold A97N19.ground lowPrice at h
  unfold A97N12.base at h'
  unfold A97N19.earned
  linarith only [h,h']

/-- Exact reconciliation. All area and sieve density terms cancel. -/
theorem price_identity (hn : threshold ≤ N) :
    A98N12.recovered N + reserve N / 2 =
      primePrice N + (B95N17.bad N).card + A95N19.exclusions N +
        H N / 10^98 + A97N11.fee N + 6 * (H N / 10^100) := by
  rw [A98N12.recovered,← earned_eq hn]
  unfold A97N19.earned A97N19.baseReturn wideSurplus shellSurplus
    A97N11.gain A97N11.rebate A97N11.best reserve primePrice
  ring

theorem priced (hn : threshold ≤ N) (he : Even N) :
    A98N12.recovered N + reserve N / 2 <
      (D b170 N : ℝ) + 1.17e-98 * H N := by
  rw [price_identity hn]
  unfold A97N11.fee
  linarith only [A97N11.prime_lower hn he,B95N17.bad_tiny hn,exclusions_bound hn,
    P13.hpos (above hn)]

theorem near_zero (hn : threshold ≤ N) (he : Even N) :
    Gap98.rest N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N : ℝ) + 1.17e-98 * H N := by
  rw [← Gap98.split]
  have hs : 0 ≤ reserve N := (le_max_left _ _).trans (reserve_ge hn he)
  linarith only [priced hn he,hs]

theorem rest_bound (hn : threshold ≤ N) (he : Even N) :
    Gap98.rest N < (D b170 N : ℝ) + 1.17e-98 * H N := by
  linarith only [near_zero hn he,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

#print axioms price_identity
#print axioms priced
#print axioms near_zero
#print axioms rest_bound
end Article169.A99N19
