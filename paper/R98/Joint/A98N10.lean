import A97N13

/-! On the R97 strip, localizing both composite charges exhausts the
screened sites, apart from the four already bounded exceptional sets. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A98N10
open Finset Real
open C86N05 (rem)
open A96N13 (hits rect)
open A97N13 (stripe outputs quads higher stripFleet exceptions)
variable {N : ℕ}

theorem distinct (hn : threshold ≤ N) :
    (hits N (stripe N)).card + (A97N13.primes N).card ≤
      (outputs N (stripe N)).card := by
  let R := hits N (stripe N)
  have hs : R ⊆ Extent94.box N := (filter_subset _ _).trans
    (A97N13.box_sub (A97N13.stripe_sub N))
  have h1 : R.image (rem N) ⊆ outputs N (stripe N) := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hr,ht⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hr,Or.inl ht⟩,rfl⟩
  have h2 : A97N13.primes N ⊆ outputs N (stripe N) :=
    fun _ hm ↦ ((A97N13.membership hn).mp (mem_filter.mp hm).1).2.1
  have hd : Disjoint (R.image (rem N)) (A97N13.primes N) := by
    refine disjoint_left.mpr fun m hm hp ↦ ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hx).2.2.1 (mem_filter.mp hp).2
  have h := card_le_card (union_subset h1 h2)
  rw [card_union_of_disjoint hd,card_image_of_injOn ((Composite94.residue_injective hn).mono hs)] at h
  exact h

theorem saturation (hn : threshold ≤ N) :
    ((hits N (stripe N)).card:ℝ) - (quads N).card - (higher N).card ∈
      Set.Icc 0 (4 * (H N / 10^150)) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (distinct hn)
  rw [Nat.cast_add] at h
  have he : (A97N13.primes N).card + (exceptions N).card = (stripFleet N).card :=
    card_filter_add_card_filter_not Nat.Prime
  rw [← A97N13.risk_count hn] at he
  have hc := congrArg (Nat.cast (R:=ℝ)) he
  rw [Nat.cast_add] at hc
  constructor
  · linarith only [A97N13.localized hn]
  linarith only [A97N13.split_bound hn,h,hc]

#print axioms saturation

open A90N09.Joint (payment moduli cutPrimes)
open B90N03.Lower (mass lw)
open Product86 (exceptionSet)
open Annulus94 (small tall support)
open A88N05 (region PrimeBand)
open A94N19 (back screened live)
open A95N11 (net rate)
open A96N11 (adjusted extra)
open A97N13 (variation)
variable {S T : Finset ℕ}

theorem transfer (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, payment N (lw N) x) ≤
    (mass N + 1/10^45 * CN N / log N) * (region S T N).card + H N / 10^241 := by
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (Annulus94.eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (Annulus94.eligible hn (ht hm)).2 _ h⟩
  have h : (∑ x ∈ region S T N, payment N (lw N) x) ≤
      (∑ q ∈ moduli N, lw N q * A88N05.corrected S T N (exceptionSet N) q) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl
      (B90N03.Lower.distribution S T hn hb (Annulus94.range_sub hn hs) hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((A88N05.onAP S T N q).card:ℝ) * lw N q ≤ _
    rw [← abs_mul]
    linarith only [le_abs_self (lw N q * (((A88N05.onAP S T N q).card:ℝ) -
      A88N05.corrected S T N (exceptionSet N) q))]
  rw [B90N03.Lower.collect] at h

  linarith only [h,(abs_le.mp (A94N11.exceptional_cost S T hn he)).2]

def missed (N : ℕ) := (rect N (stripe N)).filter fun x ↦
  (screened N x ∨ (rem N x).Prime ∨ rem N x ≤ 1) ∧ payment N (lw N) x ≠ 1

theorem variation_bound (hn : threshold ≤ N) (he : Even N) :
    variation N (stripe N) ≤ ((missed N).card:ℝ) + 3e-45 * H N := by
  have hs := (A97N13.stripe_sub N).trans (filter_subset _ _)
  have ht := (Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)
  have hb := A88N05.band_above hn (by norm_num : (0.166633:ℝ) ≤ 0.58824)
  have h := A96N11.block_bound hn he hs ht (A97N13.stripe_band hn) hb
  have eq : A96N11.score N (stripe N,tall N) =
      extra N * (rect N (stripe N)).card + variation N (stripe N) := by
    change max (A96N11.offer N (stripe N) (tall N)) (A96N11.offer N (tall N) (stripe N)) = _
    rw [A96N11.offer_eq,A96N11.offer_eq,A97N13.rect_swap,variation,add_max]
    rfl
  rw [eq] at h
  change (∑ x ∈ rect N (stripe N), net N x) + _ ≤
    (∑ x ∈ rect N (stripe N), live N x) + _ at h
  have hp : (∑ x ∈ rect N (stripe N), live N x) ≤
      (∑ x ∈ rect N (stripe N), (payment N (lw N) x + back N x -
        (if screened N x then (1:ℝ) else 0))) + (missed N).card := by
    rw [missed,← sum_boole,← sum_add_distrib]
    refine sum_le_sum fun x hx ↦ ?_
    have hx' := (mem_filter.mp hx).2
    have hb' : 0 ≤ payment N (lw N) x + back N x := by
      unfold back
      linarith only [le_max_right (0:ℝ) (-payment N (lw N) x)]
    by_cases hf : payment N (lw N) x = 1
    · have hv := hf
      unfold live back
      rw [hv]
      split_ifs <;> norm_num <;> unfold screened at * <;> grind
    simp only [hf,ne_eq,not_false_eq_true,and_true]
    unfold live
    by_cases hsc : screened N x
    · rw [ite_eq_left (Or.inl hsc),ite_eq_right (show ¬((rem N x).Prime ∨ rem N x ≤ 1) from fun k ↦ k.elim hsc.2.1 (not_le.mpr hsc.1)),ite_eq_left hsc]; linarith only [hb']
    simp only [hsc,false_or,ite_false]; split <;> linarith only [hb']
  have hu := transfer hn he hs ht hb
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  have hv := mul_le_mul_of_nonneg_left (A97N13.vol_upper hn)
    (by positivity : 0 ≤ CN N / log N)
  rw [show CN N / log N * ((1.00236328305655439164 + 1/10^33) * ((N:ℝ)/log N)) =
    (1.00236328305655439164 + 1/10^33) * H N by unfold H; ring] at hv
  unfold net extra at h
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h hp
  unfold rect at h hp hv
  rw [mul_div_assoc] at hu
  rw [mul_div_assoc] at h
  linarith only [h,hp,hv,hu,P13.hpos (above hn)]

#print axioms variation_bound
end Article169.A98N10
