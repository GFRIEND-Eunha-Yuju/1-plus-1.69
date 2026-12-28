import Local99

/-! Exact test for an improvement over the empty family.
For a fixed prime band the other coordinate can be filled completely:
the clipped row contributions are nonnegative. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A100N10
open Finset Real
open Annulus94 (small tall)
open A88N05 (PrimeBand region)
open A94N19 (row back screened)
open A95N11 (net rate)
open A96N11 (Block cell adjusted offer bid)
open A97N11 (cuts award gross)
open A99N12.Fine (shellCash)
open Boundary99 (best estimate saving)
variable {N : ℕ} {S T R : Finset ℕ} {b : Block} {p : ℝ}

/-- The three row tests, including the option to take zero. -/
def scan (N : ℕ) (S T : Finset ℕ) : ℝ :=
  ∑ r ∈ S, max (row N T (adjusted N) r) (Clip94.choose N T r)

theorem scan_mono (hs : R ⊆ S) : scan N R T ≤ scan N S T := by
  apply sum_le_sum_of_subset_of_nonneg hs
  intro r _ _
  exact le_trans (le_max_left (0:ℝ) _) (le_max_right _ _)

theorem scan_eq (N : ℕ) (S T : Finset ℕ) :
    scan N S T = (∑ x ∈ region S T N, net N x) + offer N S T := by
  rw [← A94N19.rows, offer, ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [bid, add_sub_cancel]

theorem scan_rev (N : ℕ) (S T : Finset ℕ) :
    scan N T S = (∑ x ∈ region S T N, net N x) + offer N T S := by
  rw [scan_eq, A94N19.swapped N S T (net N)]
  intro x
  have hb : back N x.swap = back N x := by
    simp only [back, A90N09.Joint.payment, Prod.fst_swap, Prod.snd_swap, Nat.mul_comm x.2 x.1]
  have hs : screened N x.swap ↔ screened N x := by
    simp only [screened, C86N05.rem, Prod.fst_swap, Prod.snd_swap, Nat.mul_comm x.2 x.1]
  unfold net
  rw [hb, if_congr hs rfl rfl]

def raw (N : ℕ) (b : Block) := (∑ x ∈ cell N b, net N x) + award N b

theorem forward (ht : PrimeBand T N) : scan N S T ≤ raw N (S,T) := by
  rw [scan_eq, raw]
  refine add_le_add le_rfl ?_
  simp only [award, ite_eq_left ht, A96N11.score]
  split
  · exact le_max_left _ _
  exact le_rfl

theorem backward (hs : PrimeBand S N) : scan N T S ≤ raw N (S,T) := by
  rw [scan_rev, raw]
  refine add_le_add le_rfl ?_
  simp only [award, ite_eq_left hs, A96N11.score]
  split
  · exact le_max_right _ _
  exact le_rfl

/-- Exact reduction of all one-block upper tests to two one-dimensional scans. -/
theorem all_cuts_iff :
    (∀ b ∈ cuts N, raw N b ≤ p) ↔
    (∀ T ⊆ tall N, PrimeBand T N → scan N (small N) T ≤ p) ∧
    (∀ S ⊆ small N, PrimeBand S N → scan N (tall N) S ≤ p) := by
  constructor
  · intro h
    constructor
    · intro T ht hT
      exact (forward hT).trans (h _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_powerset.mpr (Subset.refl _),mem_powerset.mpr ht⟩, Or.inr hT⟩))
    intro S hs hS
    exact (backward hS).trans (h _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powerset.mpr hs,mem_powerset.mpr (Subset.refl _)⟩, Or.inl hS⟩))
  rintro ⟨f,g⟩ ⟨S,T⟩ hb
  obtain ⟨hp,hb⟩ := mem_filter.mp hb
  obtain ⟨hs,ht⟩ := mem_product.mp hp
  have s : S ⊆ small N := mem_powerset.mp hs
  have t : T ⊆ tall N := mem_powerset.mp ht
  have a (h : PrimeBand T N) := (scan_mono (N:=N) (T:=T) s).trans (f T t h)
  have d (h : PrimeBand S N) := (scan_mono (N:=N) (T:=S) t).trans (g S s h)
  simp only [raw, cell, award]
  split
  · rename_i hS
    split
    · rename_i hT
      rw [A96N11.score, add_max, max_le_iff]
      exact ⟨by simpa only [scan_eq] using a hT, by simpa only [scan_rev N S T] using d hS⟩
    simpa only [scan_rev N S T] using d hS
  rename_i hS
  simpa only [scan_eq] using a (hb.resolve_left hS)

theorem singleton_eq (N : ℕ) (b : Block) :
    estimate N {b} = raw N b - A99N12.Fine.fee N + shellCash N / 2 := by
  have h : A97N11.stable N {b} := by simp [A97N11.stable]
  rw [estimate,A97N11.stable_value h,sum_singleton,card_singleton,Nat.cast_one,
    one_mul,gross,saving,raw,sub_add_sub_cancel]

theorem floor (N : ℕ) : shellCash N / 2 ≤ best N := by
  have h := Boundary99.le_best (empty_subset (cuts N))
  have e : A97N11.stable N ∅ := by simp [A97N11.stable]
  simpa only [estimate,A97N11.stable_value e,sum_empty,card_empty,Nat.cast_zero,
    zero_mul,zero_add] using h

theorem lower (hb : b ∈ cuts N) : raw N b - A99N12.Fine.fee N + shellCash N / 2 ≤ best N := by
  rw [← singleton_eq]
  exact Boundary99.le_best (singleton_subset_iff.mpr hb)

theorem no_profit_iff :
    best N = shellCash N / 2 ↔ ∀ b ∈ cuts N, raw N b ≤ A99N12.Fine.fee N := by
  constructor
  · intro e b hb
    linarith only [lower hb,e]
  intro h
  obtain ⟨P,hp,hv⟩ := Boundary99.attained N
  have hu : (∑ b ∈ P, gross N b) ≤ ∑ _b ∈ P, -saving N := by
    refine sum_le_sum fun b hb ↦ ?_
    have hh := h b (hp hb)
    unfold raw at hh
    unfold gross saving
    linarith only [hh]
  rw [sum_const,nsmul_eq_mul,mul_neg] at hu
  have ho : 0 ≤ A97N11.overlap N P := sum_nonneg fun _ _ ↦ le_max_left _ _
  unfold estimate A97N11.value at hv
  exact le_antisymm (by linarith only [hv,hu,ho]) (floor N)

/-- No choice of overlapping or disjoint blocks gives positive profit precisely
when every fixed-band scan in both directions fails to cover the single fee. -/
theorem failure_iff :
    best N = shellCash N / 2 ↔
    (∀ T ⊆ tall N, PrimeBand T N → scan N (small N) T ≤ A99N12.Fine.fee N) ∧
    (∀ S ⊆ small N, PrimeBand S N → scan N (tall N) S ≤ A99N12.Fine.fee N) :=
  no_profit_iff.trans all_cuts_iff

/-- Any strict family profit has a single-block witness, with a nonempty cell. -/
theorem profit_iff (hn : threshold ≤ N) :
    shellCash N / 2 < best N ↔
    ∃ b ∈ cuts N, (cell N b).Nonempty ∧ shellCash N / 2 < estimate N {b} := by
  constructor
  · intro h
    have hnop : ¬ ∀ b ∈ cuts N, raw N b ≤ A99N12.Fine.fee N :=
      fun e ↦ (ne_of_gt h) (no_profit_iff.mpr e)
    push Not at hnop
    obtain ⟨b,hb,hq⟩ := hnop
    refine ⟨b,hb,?_,by rw [singleton_eq]; linarith only [hq]⟩
    by_contra hem
    have hzero : cell N b = ∅ := not_nonempty_iff_eq_empty.mp hem
    have hf : 0 ≤ A99N12.Fine.fee N := by
      have hp := P13.hpos (above hn)
      unfold A99N12.Fine.fee
      positivity
    have emp (S T : Finset ℕ) (he : region S T N = ∅) : scan N S T = 0 := by
      refine sum_eq_zero fun r hr ↦ ?_
      have sub : region {r} T N ⊆ region S T N :=
        filter_subset_filter _ (product_subset_product (singleton_subset_iff.mpr hr) (Subset.refl _))
      have hrow : region {r} T N = ∅ := Subset.antisymm (sub.trans (le_of_eq he)) (empty_subset _)
      simp [row, Clip94.choose, Clip94.score, hrow, Annulus94.cost,Annulus94.reject]
    have rev : region b.2 b.1 N = ∅ := by
      have e := A94N19.swapped N b.1 b.2 (fun _ ↦ (1:ℝ)) (fun _ ↦ rfl)
      unfold cell at hzero
      simpa [hzero] using e
    have a := emp b.1 b.2 hzero
    have c := emp b.2 b.1 rev
    rw [scan_eq] at a
    rw [scan_rev] at c
    unfold cell at hzero
    rw [hzero,sum_empty,zero_add] at a c
    simp [raw,cell,hzero,award,A96N11.score,a,c] at hq
    exact (not_lt.mpr hf) hq
  rintro ⟨b,hb,_,h⟩
  exact h.trans_le (Boundary99.le_best (singleton_subset_iff.mpr hb))

open Composite94 (wide saved)
open A96N11 (extra)

/-- The whole box is admissible, including both directions. -/
def broad (N : ℕ) : Block := (small N,tall N)

theorem broad_cut (hn : threshold ≤ N) : broad N ∈ cuts N :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (Subset.refl _),
    mem_powerset.mpr (Subset.refl _)⟩, Or.inl (A95N11.small_band hn)⟩

theorem broad_nonempty (hn : threshold ≤ N) : (cell N (broad N)).Nonempty := by
  have hp : (0:ℝ) < N := by
    by_contra! h
    have hN : N = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    simpa [hN] using A95N10.logpos hn
  have hl := A95N10.logpos hn
  have h : (0:ℝ) < (Extent94.box N).card :=
    lt_trans (by positivity) (A97N12.Lower.volume hn)
  exact card_pos.mp (Nat.cast_pos.mp h)

def liftRows (N : ℕ) (S T : Finset ℕ) : ℝ :=
  ∑ r ∈ S, max 0 (Clip94.choose N T r - row N T (adjusted N) r)

def liftBox (N : ℕ) :=
  max (liftRows N (small N) (tall N)) (liftRows N (tall N) (small N))

theorem lift_nn (N : ℕ) : 0 ≤ liftBox N :=
  le_trans (sum_nonneg fun _ _ ↦ le_max_left _ _) (le_max_left _ _)

theorem award_eq (hn : threshold ≤ N) :
    award N (broad N) = extra N * (Extent94.box N).card + liftBox N := by
  have ht : PrimeBand (tall N) N := A88N05.band_above hn (by norm_num)
  have e : ((region (tall N) (small N) N).card:ℝ) = (Extent94.box N).card := by
    simpa [Extent94.box] using A94N19.swapped N (small N) (tall N) (fun _ ↦ (1:ℝ)) (fun _ ↦ rfl)
  simp only [award,broad,ite_eq_left (A95N11.small_band hn),ite_eq_left ht,A96N11.score,
    A96N11.offer_eq,e,liftBox,liftRows,add_max]
  rfl

theorem scale (hn : threshold ≤ N) :
    1.252702253884378214645309667221051967729 * H N <
      CN N / log N * (Extent94.box N).card := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (A97N12.Lower.volume hn) (div_pos hc hl))
  unfold H
  ring

/-- A positive one-block award after the new transfer cost.
The screened composite count is still charged in the full net return. -/
theorem award_floor (hn : threshold ≤ N) (he : Even N) :
    1.25270225388437821464530841451879808335e-21 * H N + liftBox N <
      award N (broad N) - A99N12.Fine.fee N := by
  rw [award_eq hn]
  have h := mul_le_mul_of_nonneg_right (A96N11.extra_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (Extent94.box N).card)
  rw [mul_assoc] at h
  unfold A99N12.Fine.fee
  linarith only [h,scale hn,P13.hpos (above hn)]

/-- Exact signed return of the broad block, before paying the transfer cost. -/
theorem broad_eq (N : ℕ) :
    raw N (broad N) + (wide N).card =
      rate * (CN N / log N) * (Extent94.box N).card + saved N + award N (broad N) := by
  change (∑ x ∈ Extent94.box N, net N x) + award N (broad N) + (wide N).card = _
  unfold net wide saved
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  ring

theorem broad_lower (hn : threshold ≤ N) (he : Even N) :
    6.946456282888364453383836369567007018558 * H N + saved N + liftBox N <
      raw N (broad N) - A99N12.Fine.fee N + (wide N).card := by
  have h := broad_eq N
  unfold rate at h
  rw [mul_assoc] at h
  linarith only [h,scale hn,award_floor hn he,P13.hpos (above hn)]

theorem best_lower (hn : threshold ≤ N) (he : Even N) :
    6.946456282888364453383836369567007018558 * H N + saved N + liftBox N +
      shellCash N / 2 < best N + (wide N).card := by
  linarith only [broad_lower hn he,lower (broad_cut hn)]

open C86N05 (rem)

/-- Remove shared primes for *every* factor count, not only semiprimes. -/
def shared (N : ℕ) := (wide N).filter fun x ↦ ¬ (rem N x).Coprime N
def clean (N : ℕ) := (A95N19.keptWide N).filter fun x ↦ (rem N x).Coprime N

theorem large_divisor (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ shared N) :
    ∃ p ∈ B95N17.large N, p ∣ rem N x := by
  obtain ⟨hw,hc⟩ := mem_filter.mp hx
  obtain ⟨p,hp,hd,hN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  refine ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,hN,(Nat.zero_lt_of_lt (above hn)).ne'⟩,?_⟩,hd⟩
  have hr : x ∈ region (Annulus94.support N) (Annulus94.support N) N :=
    Composite94.wide_sub hn (mem_filter.mp hw).1
  obtain ⟨h,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,ht⟩ := mem_product.mp h
  have hd' := Nat.dvd_sub hN hd
  unfold rem at hd'
  rw [Nat.sub_sub_self hu] at hd'
  have each {t : ℕ} (ht' : t ∈ Annulus94.support N) (hd : p ∣ t) : (N:ℝ)^(1/6:ℝ) < p := by
    obtain ⟨_,pt,hcut⟩ := mem_filter.mp ht'
    rw [(Nat.prime_dvd_prime_iff_eq hp pt).mp hd]
    exact hcut
  exact (hp.dvd_mul.mp hd').elim (each hs) (each ht)

theorem shared_bound (hn : threshold ≤ N) :
    ((shared N).card:ℝ) ≤ 5*(N:ℝ)/(N:ℝ)^(1/6:ℝ) := by
  let s (p : ℕ) := (range N).filter fun e ↦ p ∣ e+1
  have pos {x : ℕ × ℕ} (hx : x ∈ shared N) : 1 < rem N x :=
    (mem_filter.mp (mem_filter.mp hx).1).2.1
  have h : (shared N).card ≤ ((B95N17.large N).biUnion s).card := by
    apply card_le_card_of_injOn (fun x ↦ rem N x - 1)
    · intro x hx
      obtain ⟨p,hy,hd⟩ := large_divisor hn hx
      have hp := pos hx
      have hu : rem N x ≤ N := Nat.sub_le _ _
      exact mem_biUnion.mpr ⟨p,hy,mem_filter.mpr ⟨mem_range.mpr (show rem N x-1 < N by omega),
        by rw [Nat.sub_add_cancel hp.le]; exact hd⟩⟩
    intro x hx y hy hxy
    have a := pos hx
    have b := pos hy
    change rem N x - 1 = rem N y - 1 at hxy
    exact Composite94.residue_injective hn (mem_filter.mp (mem_filter.mp hx).1).1
      (mem_filter.mp (mem_filter.mp hy).1).1 (by omega)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (h.trans card_biUnion_le)
  rw [Nat.cast_sum] at hu
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  refine hu.trans (le_trans (b:=∑ _p ∈ B95N17.large N, (N:ℝ)/(N:ℝ)^(1/6:ℝ)) ?_ ?_)
  · refine sum_le_sum fun p h ↦ ?_
    unfold s
    rw [Nat.card_multiples]
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left hp.le (by positivity)
      (mem_filter.mp h).2.le)
  rw [sum_const,nsmul_eq_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast B95N17.large_card hn) (by positivity)

theorem shared_tiny (hn : threshold ≤ N) : ((shared N).card:ℝ) ≤ H N / 10^300 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  have h : 5*(N:ℝ)/(N:ℝ)^(1/6:ℝ) * 10^150 ≤ Sector.tiny N := by
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by norm_num) hp.ne',log_rpow hp,log_pow]
    push_cast
    linarith only [D89N06.tiny_log_fine hn,Grid80.tall hn,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  linarith only [shared_bound hn,h,Sector.tiny_bound hn]

theorem clean_bound (hn : threshold ≤ N) :
    ((wide N).card:ℝ) ≤ (clean N).card + A95N19.exclusions N + H N / 10^300 := by
  have sub : wide N ⊆ (clean N ∪ shared N) ∪ A95N19.wideRepeat N := by
    intro x hx
    by_cases hm : x ∈ A95N19.keptWide N
    · refine mem_union_left _ ?_
      by_cases hc : (rem N x).Coprime N
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,hc⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx,hc⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hm⟩)
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card sub).trans
    (card_union_le _ _)).trans (Nat.add_le_add (card_union_le _ _) (le_refl _)))
  push_cast at hi
  unfold A95N19.exclusions
  linarith only [hi,shared_tiny hn,Nat.cast_nonneg (α:=ℝ) (A95N19.unbalanced N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N19.shellRepeat N).card]

theorem count (hn : threshold ≤ N) (he : Even N) :
    6.946456282888364453383836369567007018557 * H N + saved N + liftBox N +
      shellCash N / 2 + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + (clean N).card := by
  linarith only [best_lower hn he,Power99.boundary hn he,clean_bound hn,P13.hpos (above hn)]

theorem article
    (h : ∀ N : ℕ, Even N → threshold ≤ N → ((clean N).card:ℝ) ≤
      6.946452843630364453383836369567007018557 * H N + saved N + liftBox N +
      shellCash N / 2 + (A93N10.hits N).card + (A95N18.supplement N).card) :
    Statement312 := by
  intro N he hn
  linarith only [count hn he,h N he hn]

/-- Sharp comparison for the actual singleton, before any size estimates. -/
theorem broad_profit_iff :
    shellCash N / 2 < estimate N {broad N} ↔
    ((wide N).card:ℝ) + A99N12.Fine.fee N <
      rate * (CN N / log N) * (Extent94.box N).card + saved N + award N (broad N) := by
  rw [singleton_eq,← broad_eq]
  constructor <;> intro h <;> linarith only [h]

theorem profit_of_clean (hn : threshold ≤ N) (he : Even N)
    (h : ((clean N).card:ℝ) ≤
      6.946456282888364453383836369567007018557 * H N + saved N + liftBox N) :
    shellCash N / 2 < best N := by
  linarith only [best_lower hn he,clean_bound hn,A99N08.exclusions_cap hn,
    P13.hpos (above hn),h]

/-- The same global charge for discarded remainders suffices on any cut. -/
theorem clean_cut (hn : threshold ≤ N) (hb : b ∈ cuts N) :
    (((cell N b).filter (screened N)).card:ℝ) ≤
      (cell N b ∩ clean N).card + A95N19.exclusions N + H N / 10^300 := by
  let F := (cell N b).filter (screened N)
  have hf : F ⊆ wide N := filter_subset_filter _ (A97N11.cell_sub hb)
  have hc : clean N ⊆ wide N := (filter_subset _ _).trans (A95N19.keptWide_sub N)
  have hi : F.card + (clean N).card ≤ (wide N).card + (cell N b ∩ clean N).card := by
    rw [← card_union_add_card_inter]
    refine Nat.add_le_add (card_le_card (union_subset hf hc)) (card_le_card ?_)
    intro x hx
    obtain ⟨ha,hb'⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp ha).1,hb'⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr hi
  push_cast at h
  unfold F at h
  linarith only [h,clean_bound hn]

theorem clean_local (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N) :
    A99N08.demand N b - (cell N b ∩ clean N).card + shellCash N / 2 +
      (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + 1.10011e-219 * H N := by
  have e : A99N08.demand N b - (((cell N b).filter (screened N)).card:ℝ) = raw N b := by
    rw [Local99.raw,gross,sub_add_cancel,raw]
  have h := lower hb
  unfold A99N12.Fine.fee at h
  linarith only [h,e,clean_cut hn hb,Power99.boundary hn he,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) (hb : b ∈ cuts N) :
    A99N08.demand N b + shellCash N / 2 +
      (A93N10.hits N).card + (A95N18.supplement N).card <
      ((cell N b ∩ clean N).card:ℝ) + (3439258/10^12 + 1.10011e-219) * H N := by
  linarith only [h,clean_local hn he hb]

end Article169.A100N10
