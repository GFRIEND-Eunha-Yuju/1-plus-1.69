import Local99
import B95N08

/-! Total variation of the raw lower-sieve rows on a fixed partner band.
Clipping the negative payments removes all slack except the sieved primes
and the two endpoint remainders. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A100N19
open Finset Real
open A88N05 (region PrimeBand)
open Annulus94 (support small tall)
open A90N09.Joint (payment cutPrimes moduli z)
open B90N03.Lower (lw mass)
open A94N19 (row screened live back)
open A96N11 (adjusted extra offer)
open C86N05 (rem)
open A93N08 (factors)
open Product86 (exceptionSet)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.B95N08.lower_expand from B95N08
variable {N : ℕ} {S T : Finset ℕ}

theorem clipped_payment (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ region S T N) :
    payment N (lw N) x + back N x = B90N03.test N x := by
  rw [A94N08.sift_value,back]
  by_cases h : (factors N x).Nonempty
  · have hl : payment N (lw N) x ≤ B90N03.test N x := (Annulus94.test_bounds hn hx).1
    rw [A94N08.sift_value,ite_eq_left h] at hl
    rw [ite_eq_left h,max_eq_right (neg_nonneg.mpr hl),add_neg_cancel]
  · rw [ite_eq_right h,Article169.B95N08.lower_expand hn hx,not_nonempty_iff_eq_empty.mp h]
    simp [sum_filter,DMinus,descPrimes,riCond]

def seen (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if (rem N x).Prime ∨ rem N x ≤ 1 then B90N03.test N x else 0

def tax (N : ℕ) := 1/10^45 * CN N / log N
def drift (N : ℕ) (x : ℕ × ℕ) := mass N - tax N - payment N (lw N) x

theorem site (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ region S T N) :
    adjusted N x = seen N x + drift N x := by
  have he : B90N03.test N x - (if screened N x then (1:ℝ) else 0) = seen N x := by
    by_cases h : (rem N x).Prime ∨ rem N x ≤ 1
    · rw [seen,ite_eq_left h,ite_eq_right (show ¬screened N x from fun hs ↦
        h.elim hs.2.1 (not_le.mpr hs.1)),sub_zero]
    · rw [seen,ite_eq_right h,screened,and_iff_right (lt_of_not_ge (not_or.mp h).2),
        and_iff_right (not_or.mp h).1]
      unfold B90N03.test siftInd
      split_ifs <;> norm_num
  unfold adjusted extra A95N11.net drift tax
  linarith only [he,clipped_payment hn hx]

theorem discrepancy (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    -(2 * tax N * (region S T N).card + H N / 10^241) ≤
      ∑ x ∈ region S T N, drift N x ∧
    (∑ x ∈ region S T N, drift N x) ≤ H N / 10^241 := by
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (Annulus94.eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (Annulus94.eligible hn (ht hm)).2 _ h⟩
  have h : |(∑ x ∈ region S T N, payment N (lw N) x) -
      ∑ q ∈ moduli N, lw N q * A88N05.corrected S T N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (B90N03.Lower.distribution S T hn hb (Annulus94.range_sub hn hs) hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP S T N q).card:ℝ) * lw N q - _| ≤ _
    rw [mul_comm _ (lw N q),← mul_sub,abs_mul]
  rw [B90N03.Lower.collect] at h
  obtain ⟨ha,hd⟩ := abs_le.mp h
  obtain ⟨hl,hu⟩ := abs_le.mp (A94N11.exceptional_cost S T hn he)
  unfold drift tax
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  constructor <;> linarith only [ha,hd,hl,hu]

theorem drift_variation (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ r ∈ S, |row N T (drift N) r|) ≤
      2 * tax N * (region S T N).card + 2 * (H N / 10^241) := by
  let p := fun r ↦ 0 ≤ row N T (drift N) r
  let U := S.filter fun r ↦ ¬p r
  have h₁ := (discrepancy hn he ((filter_subset p S).trans hs) ht hb).2
  have hu : U ⊆ S := filter_subset _ _
  have h₂ := (discrepancy hn he (hu.trans hs) ht hb).1
  have hc : region U T N ⊆ region S T N :=
    filter_subset_filter _ (product_subset_product hu (Subset.refl T))
  have ht' : 0 ≤ tax N := by
    have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
    exact div_nonneg (mul_nonneg (by norm_num) hcn) (log_natCast_nonneg N)
  have hm := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hc))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht')
  have ee : (∑ r ∈ S, |row N T (drift N) r|) =
      (∑ x ∈ region (S.filter p) T N, drift N x) - ∑ x ∈ region U T N, drift N x := by
    rw [← sum_filter_add_sum_filter_not S p,← A94N19.rows,← A94N19.rows,
      sub_eq_add_neg,← sum_neg_distrib]
    exact congrArg₂ (· + ·)
      (sum_congr rfl fun _ hr ↦ abs_of_nonneg (mem_filter.mp hr).2)
      (sum_congr rfl fun _ hr ↦ abs_of_neg (lt_of_not_ge (mem_filter.mp hr).2))
  linarith only [ee,h₁,h₂,hm]

def observed (N : ℕ) (x : ℕ × ℕ) : ℝ := if (rem N x).Prime then 1 else 0

theorem observed_sum (N : ℕ) (S T : Finset ℕ) :
    (∑ x ∈ region S T N, observed N x) = ((A88N05.survivors S T N).card:ℝ) := by
  unfold observed A88N05.survivors
  rw [sum_boole]

theorem live_excess (hn : threshold ≤ N) {F : Finset (ℕ × ℕ)}
    (hf : F ⊆ Extent94.box N) :
    (∑ x ∈ F, live N x) ≤ (∑ x ∈ F, observed N x) + 2 := by
  let U := F.filter fun x ↦ rem N x ≤ 1
  have hc : U.card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono ((filter_subset _ _).trans hf)
  rw [card_range] at hc
  have hr : (U.card:ℝ) ≤ 2 := by exact_mod_cast hc
  refine le_trans ?_ (add_le_add le_rfl hr)
  unfold U
  rw [← sum_boole,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  unfold live observed
  by_cases h : (rem N x).Prime <;> by_cases k : rem N x ≤ 1 <;> simp [h,k]

theorem seen_lower (hn : threshold ≤ N) (hs : S ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, observed N x) ≤
    (∑ x ∈ region S T N, seen N x) + 4 * (H N / 10^220) := by
  have h := A99N12.Fine.small_pairs S T hn (Annulus94.range_sub hn hs) hb
  refine le_trans ?_ (add_le_add le_rfl h)
  unfold A88N05.survivors
  rw [filter_filter,← sum_boole,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hp : (rem N x).Prime
  · rw [observed,ite_eq_left hp,seen,ite_eq_left (Or.inl hp)]
    by_cases hz : rem N x ≤ z N
    · rw [ite_eq_left (And.intro hp hz)]
      unfold B90N03.test siftInd
      split <;> norm_num
    have hnq : ∀ p ∈ cutPrimes N, ¬p ∣ rem N x := by
      intro p hq hd
      have he := ((Nat.dvd_prime hp).mp hd).resolve_left (Sift.is_prime N _ p hq).ne_one
      exact hz (he ▸ (show p ≤ z N from Nat.le_floor (S10.small_lt_z hn hq).le))
    rw [B90N03.test,siftInd,ite_eq_left hnq,ite_eq_right (fun h ↦ hz h.2),add_zero]
  · simp only [observed,false_and,hp, ite_false, add_zero]
    unfold seen B90N03.test siftInd
    split_ifs <;> norm_num

theorem cost_bound (hn : threshold ≤ N) {F : Finset (ℕ × ℕ)}
    (hf : F ⊆ Extent94.box N) : 2 * tax N * F.card ≤ 2.50553e-45 * H N := by
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hpos := div_nonneg hcn (log_natCast_nonneg N)
  have h := A97N12.scale_le hn
  unfold A95N19.area A97N12.exactVol A95N11.rate at h
  have hc : (F.card:ℝ) ≤ (Extent94.box N).card + ((A93N11.shell N).card:ℝ)/2 :=
    (Nat.cast_le.mpr (card_le_card hf)).trans (le_add_of_nonneg_right (by positivity))
  rw [tax,mul_div_assoc]
  linarith only [h,mul_le_mul_of_nonneg_left hc hpos,P13.hpos (above hn)]

theorem box_sub (hs : S ⊆ small N) (ht : T ⊆ tall N) :
    region S T N ⊆ Extent94.box N :=
  filter_subset_filter _ (product_subset_product hs ht)

theorem adjusted_lower (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ small N) (ht : T ⊆ tall N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, observed N x) ≤
      (∑ x ∈ region S T N, adjusted N x) + 2.50554e-45 * H N := by
  have hs' : S ⊆ support N := hs.trans (filter_subset _ _)
  have ht' := ht.trans ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
  rw [sum_congr (s₂:=region S T N) rfl (fun _ hx ↦ site hn hx),sum_add_distrib]
  linarith only [seen_lower hn hs' hb,(discrepancy hn he hs' ht' hb).1,
    cost_bound hn (box_sub hs ht),P13.hpos (above hn)]

def optimized (N : ℕ) (T : Finset ℕ) (r : ℕ) :=
  max (row N T (adjusted N) r) (Clip94.choose N T r)

theorem sum_optimized (N : ℕ) (S T : Finset ℕ) :
    (∑ r ∈ S, optimized N T r) =
      (∑ x ∈ region S T N, A95N11.net N x) + offer N S T := by
  rw [← A94N19.rows,A96N11.offer,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  unfold optimized A96N11.bid
  ring

/-- Even a separate interpolation between the raw and optimized bid on
every row cannot amplify the positive or negative transfer errors. -/
theorem total_variation (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ small N) (ht : T ⊆ tall N) (hb : PrimeBand T N)
    (f : ℕ → ℝ) (hf : ∀ r ∈ S, row N T (adjusted N) r ≤ f r ∧ f r ≤ optimized N T r) :
    (∑ r ∈ S, |f r - row N T (observed N) r|) ≤ 2.50555e-45 * H N := by
  let p := fun r ↦ row N T (observed N) r ≤ f r
  let U := S.filter p
  let V := S.filter fun r ↦ ¬p r
  have hu : U ⊆ S := filter_subset _ _
  have hv : V ⊆ S := filter_subset _ _
  have hu' : U ⊆ support N := (hu.trans hs).trans (filter_subset _ _)
  have ht' := ht.trans ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
  have h₁ : (∑ r ∈ U, |f r - row N T (observed N) r|) ≤
      A99N12.Fine.fee N + 2 := by
    have h : (∑ r ∈ U, |f r - row N T (observed N) r|) ≤
        ∑ r ∈ U, (optimized N T r - row N T (observed N) r) := by
      refine sum_le_sum fun r hr ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (show p r from (mem_filter.mp hr).2))]
      exact sub_le_sub (hf r (hu hr)).2 le_rfl
    rw [sum_sub_distrib,sum_optimized,A94N19.rows] at h
    linarith only [h,A99N12.Fine.offer_bound hn he hu' ht' hb,
      live_excess hn (box_sub (hu.trans hs) ht)]
  have h₂ : (∑ r ∈ V, |f r - row N T (observed N) r|) ≤ 2.50554e-45 * H N := by
    have h : (∑ r ∈ V, |f r - row N T (observed N) r|) ≤
        ∑ r ∈ V, (row N T (observed N) r - row N T (adjusted N) r) := by
      refine sum_le_sum fun r hr ↦ ?_
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
        (le_of_not_ge (show ¬p r from (mem_filter.mp hr).2)))]
      exact sub_le_sub le_rfl (hf r (hv hr)).1
    rw [sum_sub_distrib,A94N19.rows,A94N19.rows] at h
    linarith only [h,adjusted_lower hn he (hv.trans hs) ht hb]
  rw [← sum_filter_add_sum_filter_not S p]
  refine (add_le_add h₁ h₂).trans ?_
  unfold A99N12.Fine.fee
  linarith only [A99N12.four_tiny hn,P13.hpos (above hn)]

theorem exclusions_small (hn : threshold ≤ N) :
    A95N19.exclusions N ≤ 2 * (H N / 10^300) := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have h : (10:ℝ)^150 ≤ (N:ℝ)^A99N01.σ := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
    push_cast
    unfold A99N01.σ
    linarith only [Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hn' : 0 ≤ A95N19.exclusions N := by unfold A95N19.exclusions; positivity
  linarith only [mul_le_mul_of_nonneg_left h hn',A99N01.power hn]

open A97N11 (cuts award)
open A96N11 (Block cell)
open A99N08 (demand survivors)

theorem bid_upper (hn : threshold ≤ N) (he : Even N) {b : Block} (hb : b ∈ cuts N) :
    demand N b - (survivors N b).card <
      (∑ x ∈ cell N b, observed N x) + 1.051e-219 * H N := by
  have hu := Boundary99.cut_bound hn he hb
  unfold A99N12.Fine.fee at hu
  linarith only [Local99.raw N b,A99N08.remove hn hb,hu,
    live_excess hn (A97N11.cell_sub hb),exclusions_small hn,
    (Power99.small hn).2.2,A99N12.four_tiny hn,P13.hpos (above hn)]

theorem bid_lower (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ small N) (ht : T ⊆ tall N) (hb : PrimeBand T N) :
    ((A88N05.survivors S T N).card:ℝ) - 2.50554e-45 * H N ≤
      demand N (S,T) - (survivors N (S,T)).card := by
  have ho : offer N S T ≤ award N (S,T) := by
    simp only [award,ite_eq_left hb,A96N11.score]
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hs' : survivors N (S,T) ⊆ (cell N (S,T)).filter (screened N) :=
    fun x hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have h := Local99.raw N (S,T)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs')
  unfold A97N11.gross at h
  simp only [cell] at h hc
  have hl := adjusted_lower hn he hs ht hb
  rw [observed_sum] at hl
  have hu : (∑ x ∈ region S T N, adjusted N x) ≤ ∑ r ∈ S, optimized N T r := by
    rw [← A94N19.rows]
    exact sum_le_sum fun _ _ ↦ le_max_left _ _
  rw [sum_optimized] at hu
  linarith only [ho,hc,h,hl,hu]

/-- A local success at any requested level forces prime remainders
in that very cell, even if the better orientation was chosen afterwards. -/
theorem necessary (hn : threshold ≤ N) (he : Even N) {b : Block} (hb : b ∈ cuts N)
    {c : ℝ} (hm : (survivors N b).card + (c + 1.101e-219) * H N ≤ demand N b) :
    (c + 5e-221) * H N < ((A88N05.survivors b.1 b.2 N).card : ℝ) := by
  have h := bid_upper hn he hb
  rw [cell,observed_sum] at h
  linarith only [h,hm]

theorem positive_needs_prime (hn : threshold ≤ N) (he : Even N) {b : Block}
    (hb : b ∈ cuts N)
    (hm : (survivors N b).card + 1.101e-219 * H N ≤ demand N b) :
    ∃ x ∈ cell N b, (rem N x).Prime := by
  have h := necessary hn he hb (c:=0) (by simpa using hm)
  have hp : 0 < ((A88N05.survivors b.1 b.2 N).card : ℝ) :=
    lt_trans (mul_pos (by norm_num) (P13.hpos (above hn))) h
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨x,mem_filter.mp hx⟩

def band (N : ℕ) : Block := (small N,tall N)

theorem band_valid (hn : threshold ≤ N) :
    band N ∈ cuts N ∧
    1.25270225388437821462 * ((N:ℝ)/log N) < ((cell N (band N)).card:ℝ) := by
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (Subset.refl _),
    mem_powerset.mpr (Subset.refl _)⟩,Or.inr ?_⟩,Extent94.volume hn⟩
  exact A88N05.band_above hn (by norm_num)

theorem band_bounds (hn : threshold ≤ N) (he : Even N) :
    ((Cover94.primeBox N).card:ℝ) - 2.50554e-45 * H N ≤
      demand N (band N) - (survivors N (band N)).card ∧
    demand N (band N) - (survivors N (band N)).card <
      ((Cover94.primeBox N).card:ℝ) + 1.051e-219 * H N := by
  refine ⟨bid_lower hn he (Subset.refl _) (Subset.refl _)
    (A88N05.band_above hn (by norm_num)),?_⟩
  have h := bid_upper hn he (band_valid hn).1
  rw [cell,observed_sum] at h
  exact h

/-- A sandwich for the existential criterion, without fixing which cut wins.
For the left direction use the entire small-by-tall rectangle. -/
theorem local_window (hn : threshold ≤ N) (he : Even N) (c : ℝ) :
    ((c + 2.50555e-45) * H N ≤ ((Cover94.primeBox N).card:ℝ) →
      ∃ b ∈ cuts N, (survivors N b).card + (c + 1.101e-219) * H N ≤ demand N b) ∧
    ((∃ b ∈ cuts N, (survivors N b).card + (c + 1.101e-219) * H N ≤ demand N b) →
      (c + 5e-221) * H N < ((Cover94.primeBox N).card:ℝ)) := by
  constructor
  · intro hp
    exact ⟨band N,(band_valid hn).1,by
      linarith only [hp,(band_bounds hn he).1,P13.hpos (above hn)]⟩
  rintro ⟨b,hb,hm⟩
  have hsub : A88N05.survivors b.1 b.2 N ⊆ Cover94.primeBox N :=
    filter_subset_filter _ (A97N11.cell_sub hb)
  exact (necessary hn he hb hm).trans_le (Nat.cast_le.mpr (card_le_card hsub))

theorem band_variation (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ small N, |optimized N (tall N) r -
      ((A88N05.survivors {r} (tall N) N).card:ℝ)|) ≤ 2.50555e-45 * H N := by
  have h := total_variation hn he (Subset.refl _) (Subset.refl _)
    (A88N05.band_above hn (by norm_num)) (optimized N (tall N))
    (fun _ _ ↦ ⟨le_max_left _ _,le_rfl⟩)
  simpa only [row,observed_sum] using h

/-- Exact raw identity. The live-minus-observed term counts the two endpoints,
the live-minus-seen term records the loss to the small-prime sieve. -/
theorem raw_identity (hn : threshold ≤ N) (S T : Finset ℕ) :
    (∑ r ∈ S, row N T (adjusted N) r) =
      ((A88N05.survivors S T N).card:ℝ) +
      (∑ x ∈ region S T N, (live N x - observed N x)) -
      (∑ x ∈ region S T N, (live N x - seen N x)) +
      ∑ x ∈ region S T N, drift N x := by
  rw [A94N19.rows,← observed_sum,sum_sub_distrib,sum_sub_distrib,
    sum_congr (s₂:=region S T N) rfl (fun _ hx ↦ site hn hx),sum_add_distrib]
  ring

/-- Summing only the favorable deviations still cannot cover the
Local99.positive threshold. Each row can choose its best bid separately. -/
theorem positive_variation (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ small N) (ht : T ⊆ tall N) (hb : PrimeBand T N) :
    (∑ r ∈ S, max 0 (optimized N T r -
      ((A88N05.survivors {r} T N).card:ℝ))) < 1.051e-219 * H N := by
  let p := fun r ↦ 0 ≤ optimized N T r - row N T (observed N) r
  let U := S.filter p
  have hu : U ⊆ S := filter_subset _ _
  have hu' : U ⊆ support N := (hu.trans hs).trans (filter_subset _ _)
  have ht' := ht.trans ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
  have eq : (∑ r ∈ S, max 0 (optimized N T r -
      ((A88N05.survivors {r} T N).card:ℝ))) =
      ∑ r ∈ U, (optimized N T r - row N T (observed N) r) := by
    unfold U
    rw [sum_filter]
    refine sum_congr rfl fun r _ ↦ ?_
    unfold row
    rw [observed_sum,max_def]
  have h := A99N12.Fine.offer_bound hn he hu' ht' hb
  unfold A99N12.Fine.fee at h
  rw [eq,sum_sub_distrib,sum_optimized,A94N19.rows]
  linarith only [h,live_excess hn (box_sub (hu.trans hs) ht),
    A99N12.four_tiny hn,P13.hpos (above hn)]
end Article169.A100N19
