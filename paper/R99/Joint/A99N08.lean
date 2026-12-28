import Gap98

/-! Exact cancellation of the wide and shell row optimizations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A99N08
open Real Finset
open A97N11 (joint shellCash shellBest shellOffer fee)
open A94N19 (tight back screened)
open A95N11 (net rate)
open A93N11 (shell)
open Composite94 (wide)
open A95N19 (exclusions)
open Distinct94 (outputs accepted)
open C86N05 (rem)
variable {N : ℕ}

def shellNet (N : ℕ) :=
  rate * (CN N / log N) * (shell N).card - (tight N).card + shellBest N

theorem wide_eq (N : ℕ) :
    A97N12.primary N + A96N11.supplement N + A97N11.rebate N =
      joint N + H N / 10^98 := by
  have h := A97N12.primary_eq N
  unfold A96N11.supplement A97N11.rebate A97N11.best net
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  unfold wide Composite94.saved at h
  linarith only [h]

theorem exact (hn : threshold ≤ N) :
    Gap98.rest N = ((B95N17.bad N).card:ℝ) + exclusions N +
      joint N + H N / 10^98 + shellNet N / 2 := by
  unfold Gap98.rest A97N12.clipped A97N11.gain shellNet
  linarith only [wide_eq N,A97N12.secondary_eq hn]

lemma shell_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ shellNet N := by
  have h1 := A97N12.secondary_eq hn
  have h2 := A97N11.shell_le hn he
  have hs : 0 ≤ A97N12.secondary N := by
    unfold A97N12.secondary
    have h3 : B95N11.shellGain N ≤ B95N11.bonus N := le_max_left _ _
    exact add_nonneg (add_nonneg
      ((A96N17.kept_nn _ _ _).trans (A97N12.score_ge _ _ _))
      ((A96N17.kept_nn _ _ _).trans (A97N12.score_ge _ _ _))) (sub_nonneg.mpr h3)
  unfold shellNet
  linarith only [h1,h2,hs]

theorem floor (hn : threshold ≤ N) (he : Even N) :
    ((B95N17.bad N).card:ℝ) + exclusions N + joint N + H N / 10^98 ≤ Gap98.rest N := by
  rw [exact hn]
  exact le_add_of_nonneg_right (div_nonneg (shell_nn hn he) (by norm_num))

lemma shell_scale (hn : threshold ≤ N) (he : Even N) :
    (rate * (CN N / log N) - A94N19.lowPrice N) * (shell N).card ≤
      0.0000000000000001157149279125 * H N := by
  have h := A97N12.scale_le hn
  unfold A95N19.area A97N12.exactVol rate at h
  have hs : CN N / log N * (shell N).card ≤ 0.00011571492796755 * H N := by
    linarith only [h,A96N11.scale hn,P13.hpos (above hn)]
  have hl := A95N11.low_price hn he
  rw [mul_div_assoc] at hl
  have hu := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  unfold rate
  linarith only [hu,hs,P13.hpos (above hn)]

theorem shell_cap (hn : threshold ≤ N) (he : Even N) :
    shellNet N ≤ shellCash N + 2 * A97N11.fee N := by
  have h := le_max_right (0:ℝ) (max
    ((∑ x ∈ shell N, net N x) + A96N11.score N (A93N11.strip N,A93N11.outer N) +
      A96N11.score N (A93N11.mid N,A93N11.strip N) - 2 * A97N11.fee N)
    (A94N19.best N - 2 * (H N / 10^241)))
  change _ ≤ shellCash N at h
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  rw [shellNet,shellBest,add_max,max_le_iff]
  constructor
  · unfold net at h1
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h1
    unfold shellOffer A94N19.negativeSaved tight
    linarith only [h1]
  · unfold A97N11.fee
    linarith only [h2,A94N19.best_eq N,shell_scale hn he,P13.hpos (above hn)]

#print axioms exact
#print axioms floor
#print axioms shell_cap

lemma tight_double (N : ℕ) : (tight N).card ≤ 2 * ((tight N).image (rem N)).card := by
  have h : (tight N).card ≤ (((tight N).image (rem N)) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun x ↦ (rem N x,decide (x.1 < x.2)))
    · exact fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    intro x hx y hy he
    have hd : decide (x.1 < x.2) = decide (y.1 < y.2) := congrArg Prod.snd he
    have ht : x.1 < x.2 ↔ y.1 < y.2 := by simpa using hd
    rcases A94N10.unique (mem_sdiff.mp (mem_filter.mp hx).1).1
      (mem_sdiff.mp (mem_filter.mp hy).1).1 (congrArg Prod.fst he) with e|e
    · exact e
    rw [e] at ht ⊢
    change y.2 < y.1 ↔ y.1 < y.2 at ht
    exact Prod.ext (show y.2 = y.1 by omega) (show y.1 = y.2 by omega)
  rwa [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h

theorem exclusions_cap (hn : threshold ≤ N) : exclusions N ≤ 2 * (H N / 10^150) := by
  have hw : wide N ⊆ Distinct94.W N := subset_union_left
  have ht : tight N ⊆ Distinct94.T N := subset_union_left
  have hd := Disjoint.mono (image_mono (f:=rem N) hw) (image_mono (f:=rem N) ht)
    (Distinct94.separate hn)
  have hs : (wide N).image (rem N) ∪ (tight N).image (rem N) ⊆
      (Square94.rest N ∪ Square94.repeated N) ∪ (outputs N \ accepted N) := by
    intro m hm
    have hh : m ∈ outputs N ∧ ¬m.Prime := by
      rcases mem_union.mp hm with h|h
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact ⟨mem_image_of_mem _ (mem_union_left _ (hw hx)),(mem_filter.mp hx).2.2.1⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨mem_image_of_mem _ (mem_union_right _ (ht hx)),(mem_filter.mp hx).2.2.1⟩
    by_cases ha : m ∈ accepted N
    · apply mem_union_left
      by_cases hq : Squarefree m
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hh.2⟩,hq⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ha,hq⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hh.1,ha⟩)
  have hc := ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  rw [card_union_of_disjoint hd,card_image_of_injOn
    ((Composite94.residue_injective hn).mono (show wide N ⊆ Extent94.box N from filter_subset _ _))] at hc
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hc
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (tight_double N)
  push_cast at hu hv
  linarith only [hu,hv,A95N19.bill_eq hn,Distinct94.tail hn,Square94.tiny hn]

theorem cap (hn : threshold ≤ N) (he : Even N) :
    Gap98.rest N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + 1.17e-98 * H N := by
  have hp := A97N11.prime_lower hn he
  have h := shell_cap hn he
  unfold A97N11.primePrice at hp
  unfold A97N11.fee at h
  linarith only [exact hn,h,hp,exclusions_cap hn,B95N17.bad_tiny hn,P13.hpos (above hn)]

theorem zero (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    Gap98.rest N < 1.17e-98 * H N := by
  have h := cap hn he
  rw [hz,Nat.cast_zero] at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

#print axioms exclusions_cap
#print axioms cap
#print axioms zero

open A97N11 (cuts gross award)
open A96N11 (Block cell)
variable {b : Block}

theorem single (hb : b ∈ cuts N) : gross N b ≤ joint N := by
  have hs : A97N11.stable N {b} := by
    rw [A97N11.stable,coe_singleton]
    exact Set.pairwiseDisjoint_singleton _ _
  have h := A97N11.value_le (singleton_subset_iff.mpr hb)
  rwa [A97N11.stable_value hs,sum_singleton] at h

theorem nonnegative (N : ℕ) : 0 ≤ joint N := by
  have hs : A97N11.stable N ∅ := by simp [A97N11.stable]
  have h := A97N11.value_le (empty_subset (A97N11.cuts N))
  rwa [A97N11.stable_value hs,sum_empty] at h

theorem baseline (hn : threshold ≤ N) (he : Even N) :
    H N / 10^98 + (B95N17.bad N).card + exclusions N ≤ Gap98.rest N := by
  linarith only [floor hn he,nonnegative N]

/-- A surviving semiprime must be coprime to the target.
Repeated factors and shared primes are paid by distinct terms of the rest. -/
def survivors (N : ℕ) (b : Block) :=
  (cell N b).filter fun x ↦ screened N x ∧ Squarefree (rem N x) ∧
    ((rem N x).primeFactorsList.length = 2 → (rem N x).Coprime N)

lemma remove (hn : threshold ≤ N) (hb : b ∈ cuts N) :
    (((cell N b).filter (screened N)).card:ℝ) ≤
      (survivors N b).card + exclusions N + (B95N17.bad N).card := by
  let U := (cell N b).filter fun x ↦ rem N x ∈ B95N17.bad N
  have hi : U.card ≤ (B95N17.bad N).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun _ hx ↦ (mem_filter.mp hx).2
    exact (Composite94.residue_injective hn).mono ((filter_subset _ _).trans
      (A97N11.cell_sub hb))
  have hs : (cell N b).filter (screened N) ⊆
      (survivors N b ∪ A95N19.wideRepeat N) ∪ U := by
    intro x hx
    obtain ⟨hc,hx⟩ := mem_filter.mp hx
    have hw : x ∈ wide N := mem_filter.mpr ⟨A97N11.cell_sub hb hc,hx⟩
    by_cases hq : Squarefree (rem N x)
    · by_cases hu : rem N x ∈ B95N17.bad N
      · exact mem_union_right _ (mem_filter.mpr ⟨hc,hu⟩)
      refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc,hx,hq,fun hl ↦ ?_⟩))
      have hr : rem N x ∈ Square94.rest N := by
        rw [A95N19.exact_cover hn]
        exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hw,hq⟩))
      have hg := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans hx.1)
      rw [Nat.coprime_iff_gcd_eq_one]
      have hk : ¬1 < (rem N x).gcd N := fun hk ↦
        hu (mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hl⟩,hk⟩)
      omega
    exact mem_union_left _ (mem_union_right _
      (mem_sdiff.mpr ⟨hw,fun h ↦ hq (mem_filter.mp h).2⟩))
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card hs).trans
    (card_union_le _ _)).trans (Nat.add_le_add (card_union_le _ _) hi))
  push_cast at hh
  unfold exclusions
  linarith only [hh,Nat.cast_nonneg (α:=ℝ) (A95N19.unbalanced N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N19.shellRepeat N).card]

def demand (N : ℕ) (b : Block) : ℝ :=
  rate * (CN N / log N) * (cell N b).card + (∑ x ∈ cell N b, back N x) + award N b

theorem local_floor (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N) :
    demand N b + 8.99e-99 * H N ≤ Gap98.rest N + (survivors N b).card := by
  have h := single hb
  unfold gross net A97N11.fee at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold demand
  linarith only [h,remove hn hb,floor hn he,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0)
    (hb : b ∈ cuts N) :
    demand N b < (survivors N b).card + 2.71e-99 * H N := by
  linarith only [local_floor hn he hb,zero hn he hz]

#print axioms baseline
#print axioms local_floor
#print axioms forced
end Article169.A99N08
