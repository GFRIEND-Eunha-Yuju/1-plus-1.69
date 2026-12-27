import Projection91
import B90N01
import B90N03

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A92N01
open Finset Real
open B90N09 (mass primeMass box good rough rank)
open A90N09.Coupled (pairWave band)
open A90N09 (edge refund)
open C86N05 (rem)
open B90N01 (fees)
open Close86 (gap)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N : ℕ}

/-- Actual distinct prime remainders on the projected support. -/
def outputs (N : ℕ) := (good N).image (rem N)

theorem same_product {a b c d : ℕ} (ha : a.Prime) (_hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (he : a*b = c*d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hv : a ∣ c*d := he ▸ dvd_mul_right a b
  rcases ha.dvd_mul.mp hv with h|h
  · have heq := (Nat.prime_dvd_prime_iff_eq ha hc).mp h
    subst c
    exact Or.inl ⟨rfl,Nat.mul_left_cancel ha.pos he⟩
  have heq := (Nat.prime_dvd_prime_iff_eq ha hd).mp h
  subst d
  rw [Nat.mul_comm c a] at he
  exact Or.inr ⟨rfl,Nat.mul_left_cancel ha.pos he⟩

theorem orientations (N : ℕ) : (good N).card ≤ 2 * (outputs N).card := by
  let f : ℕ × ℕ → Bool × ℕ := fun x ↦ (decide (x.1 ≤ x.2),rem N x)
  have h : (good N).card ≤ ((univ : Finset Bool) ×ˢ outputs N).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      exact mem_product.mpr ⟨mem_univ _,mem_image.mpr ⟨x,hx,rfl⟩⟩
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    obtain ⟨hx,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hy,hv⟩ := mem_filter.mp (mem_filter.mp hy).1
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hc,hd⟩ := mem_product.mp hy
    change a*b ≤ N at hu
    change c*d ≤ N at hv
    have hp : N - a*b = N - c*d := congrArg Prod.snd he
    have hs : decide (a ≤ b) = decide (c ≤ d) := congrArg Prod.fst he
    have ho : a ≤ b ↔ c ≤ d := by simpa using hs
    have heq : a*b = c*d := by omega
    rcases same_product (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
      (mem_filter.mp hc).2.1 (mem_filter.mp hd).2.1 heq with h|h
    · exact Prod.ext h.1 h.2
    exact Prod.ext (show a = c by omega) (show b = d by omega)
  simpa using h

theorem prime_upper (N : ℕ) : primeMass N ≤ 2 * (outputs N).card := by
  have h : primeMass N ≤ ((good N).card:ℝ) := by
    rw [B90N09.primeMass,← mul_one ((good N).card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ ↦ by unfold rough siftInd; split <;> norm_num
  exact h.trans (by exact_mod_cast orientations N)

def failedCount (N : ℕ) := ((B90N03.minusRows N).card:ℝ) + (B90N03.fives N).card

theorem partition (hn : threshold ≤ N) :
    mass N = primeMass N + failedCount N := by
  rw [failedCount,← B90N03.negative_count,← B90N03.falsePlus_eq hn,add_comm]
  exact B90N03.rough_eq N

theorem refund_leaves (hn : threshold ≤ N) : failedCount N ≤ refund N edge := by
  have h := B90N03.unused_nn hn
  unfold B90N03.unused at h
  rw [failedCount,← B90N03.negative_count,← B90N03.falsePlus_eq hn]
  linarith only [h]

theorem sandwich (hn : threshold ≤ N) :
    2 * (B b170 N:ℝ) + failedCount N ≤ mass N + H N / 10^98 ∧
    mass N ≤ 2 * (outputs N).card + failedCount N := by
  constructor <;> linarith only [partition hn,B90N09.prime_lower hn,prime_upper N]

theorem fee_mass (hn : threshold ≤ N) (he : Even N) :
    fees N + 0.00601004745540286459 * H N + 0.089 * failedCount N <
      0.089 * mass N + 0.178 * gap N + 0.089 * (H N / 10^98) := by
  linarith only [B90N01.total hn he,(sandwich hn).1]

theorem output_floor (hn : threshold ≤ N) (he : Even N) :
    3.95568 * H N ≤ 2 * (outputs N).card + refund N edge := by
  have h : 3.95568 * H N ≤ mass N := B90N03.Lower.floor hn he
  linarith only [h,(sandwich hn).2,refund_leaves hn]

#print axioms orientations
#print axioms sandwich
#print axioms fee_mass
#print axioms output_floor

def missed (N : ℕ) := ((primes N).filter fun p ↦ Two (N-p)) \ outputs N

theorem cover (N : ℕ) : (missed N).card + (outputs N).card = D12 N := by
  have hs : outputs N ⊆ (primes N).filter fun p ↦ Two (N-p) := by
    intro p hp
    obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    have h1 : a.Prime := (mem_filter.mp ha).2.1
    have h2 : b.Prime := (mem_filter.mp hb).2.1
    have hv := Nat.mul_pos h1.pos h2.pos
    change a*b ≤ N at hu
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (show N-a*b < N by omega),hp⟩,Or.inr ?_⟩
    change ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-(N-a*b) = r*q
    rw [Nat.sub_sub_self hu]
    rcases le_total a b with h|h
    · exact ⟨a,b,h1,h2,h,rfl⟩
    exact ⟨b,a,h2,h1,h,Nat.mul_comm _ _⟩
  exact card_sdiff_add_card_eq_card hs

theorem cover_real (N : ℕ) :
    ((missed N).card:ℝ) + (outputs N).card = (D b170 N:ℝ) + B b170 N := by
  exact_mod_cast (cover N).trans (P01.split b170 N)

theorem mass_upper (hn : threshold ≤ N) :
    mass N + 2 * (missed N).card ≤
      2 * (B b170 N:ℝ) + 2 * (D b170 N:ℝ) + failedCount N := by
  linarith only [(sandwich hn).2,cover_real N]

/-- A constraint in the original coordinates, independent of the choice of the extra fields. -/
def consistent (s : B90N20.Data) : Prop :=
  3.95568 * s.h ≤ 2 * s.b + 2 * s.d + s.refund

theorem actual (hn : threshold ≤ N) (he : Even N) :
    consistent (B90N20.actual N) := by
  change 3.95568 * H N ≤ 2 * (B b170 N:ℝ) + 2 * (D b170 N:ℝ) + refund N edge
  linarith only [output_floor hn he,cover_real N,Nat.cast_nonneg (α:=ℝ) (missed N).card]

theorem reject : ¬ consistent B90N20.witness := by
  norm_num [consistent,B90N20.witness]

theorem mass_floor (hn : threshold ≤ N) (he : Even N) :
    3.95568235258488664439 * H N ≤ mass N := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr := (A88N05.band_ready _ hn hb).range
  have hc : B90N03.Lower.Compatible (band N) (band N) N :=
    fun _ h ↦ ⟨fun _ hm ↦ B90N03.Lower.units hn ha hm h,fun _ ht ↦ B90N03.Lower.units hn ha ht h⟩
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hh := mul_le_mul_of_nonneg_left (B90N03.Lower.volume hn)
    (by positivity : 0 ≤ 5.545175999999 * CN N / log N)
  rw [show 5.545175999999 * CN N / log N * (0.7133556 * ((N:ℝ)/log N)) =
      3.9556823525848866444 * H N by unfold H; ring] at hh
  have hs := hh.trans (B90N03.Lower.switched _ _ hn he hb hr hc)
  have hw : (∑ p ∈ B90N09.box N, A90N09.Joint.payment N (B90N03.Lower.lw N) p) ≤ mass N := by
    refine sum_le_sum fun x hx ↦ ?_
    rw [B90N03.Lower.payment_eq _ _ hn hx]
    exact B90N03.Lower.lower hn _
  linarith! only [hs,hw,P13.hpos (above hn)]

/-- Keep both the unused moment budget and the stronger zero price. -/
def fund (N : ℕ) := fees N + B90N04.slack N +
  (B90N04.zeroExtra N - A90N01.crossFee N) + (B89N15.unmarked N - B89N01.fullRank N)

theorem fund_ge (hn : threshold ≤ N) (he : Even N) : fees N ≤ fund N := by
  have ha : A90N01.crossFee N ≤ B90N04.zeroExtra N := le_max_left _ _
  unfold fund
  linarith only [ha,A90N01.rank_recovery hn,B90N04.slack_nn hn he]

theorem fund_cap (hn : threshold ≤ N) (he : Even N) :
    fund N + 0.00750679700873704490 * H N <
      0.178 * (B b170 N:ℝ) + 0.178 * gap N := by
  have h := B90N04.no_margin hn he
  unfold B89N15.retained at h
  have c := A88N14.credit hn
  unfold A88N14.reserve Balance87.productSlack at c
  have ht := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at ht
  unfold fund B90N01.fees B90N01.side
  linarith only [h,c,ht]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    fund N + 0.00750679700873704489 * H N + 0.089 * failedCount N <
      0.089 * mass N + 0.178 * gap N := by
  linarith only [fund_cap hn he,(sandwich hn).1,P13.hpos (above hn)]

theorem wave_window (hn : threshold ≤ N) :
    8 * (B b170 N:ℝ) - 4 * (H N / 10^98) ≤ pairWave N 4 + mass N - 4 * rank N 5 ∧
    pairWave N 4 + mass N - 4 * rank N 5 + 8 * (missed N).card ≤
      8 * (B b170 N:ℝ) + 8 * (D b170 N:ℝ) := by
  have h := B90N09.identity hn (k:=4) (by decide)
  unfold B90N09.clean at h
  rw [B90N09.spill_four hn] at h
  norm_num only [Nat.cast_ofNat] at h
  constructor <;> linarith only [h,B90N09.prime_lower hn,prime_upper N,cover_real N]

#print axioms mass_upper
#print axioms actual
#print axioms reject
#print axioms mass_floor
#print axioms fund_ge
#print axioms joint
#print axioms wave_window

open A88N05 (region survivors abovePrimes)
open A90N09.Joint (payment weight z)
open A90N09 (rate rate_nn rate_le)

/-- Beyond this exact exponent both orientations are bad. -/
def cut : ℝ := 699998 / 1699998
def strip (N : ℕ) := band N \ abovePrimes N cut
abbrev thin (N : ℕ) := region (strip N) (band N) N
abbrev boundary (N : ℕ) := survivors (strip N) (band N) N

theorem log_gap :
    log ((1-edge)/edge) - log ((1-cut)/cut) ≤ 4.001e-22 := by
  have hp : 0 < (1-edge)/edge := by norm_num [edge]
  have hq : 0 < (1-cut)/cut := by norm_num [cut]
  rw [← log_div hp.ne' hq.ne']
  exact (log_le_sub_one_of_pos (div_pos hp hq)).trans (by norm_num [edge,cut])

theorem thin_volume (hn : threshold ≤ N) :
    ((thin N).card:ℝ) ≤ 8.01e-22 * ((N:ℝ)/log N) := by
  let T := abovePrimes N cut
  have sub : T ⊆ band N := by
    intro p hp
    obtain ⟨hu,hr,hp⟩ := mem_filter.mp hp
    have ht := rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by have := above hn; omega)) (by norm_num [edge,cut] : edge ≤ cut)
    exact mem_filter.mpr ⟨hu,hr,ht.trans_lt hp⟩
  have hs : thin N ⊆ B90N09.box N \ region T T N := by
    intro x hx
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hm⟩,
      fun h ↦ hout (mem_product.mp (mem_filter.mp h).1).1⟩
  have hsub : region T T N ⊆ B90N09.box N :=
    filter_subset_filter _ (product_subset_product sub sub)
  have hh := Nat.add_le_add_right (card_le_card hs) (region T T N).card
  rw [card_sdiff_add_card_eq_card hsub] at hh
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_add] at hc
  have hlow := A86N05.band_lower hn (a:=cut) (by norm_num [cut]) (by norm_num [cut])
  rw [← C89N05.region_eq_band hn (by norm_num [cut] : 0.41175 ≤ cut)] at hlow
  have hu := C89N05.region_card hn (a:=edge) (by norm_num [edge]) (by norm_num [edge])
  have hl : 210 / log N ≤ 210 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hd : (2 * log ((1-edge)/edge) + 90 / log N) -
      (2 * log ((1-cut)/cut) - 120 / log N) ≤ 8.01e-22 := by
    rw [show 210 / log N = 90 / log N + 120 / log N by ring] at hl
    linarith only [log_gap,hl]
  have h := mul_le_mul_of_nonneg_right hd
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N))
  rw [sub_mul] at h
  linarith! only [h,hc,hlow,hu]

theorem boundary_cap (hn : threshold ≤ N) (he : Even N) :
    ((boundary N).card:ℝ) ≤ 6.41e-21 * H N := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb := A88N05.band_above hn (show 0.166633 ≤ edge by norm_num [edge])
  have hr : strip N ⊆ Ioc (Product85.w N) N :=
    Subset.trans sdiff_subset (A88N05.band_ready _ hn hb).range
  have hc : A90N09.Joint.Flex.Compatible (strip N) (band N) N :=
    fun _ h ↦ ⟨fun _ hm ↦ A90N09.units hn ha (mem_sdiff.mp hm).1 h,
      fun _ ht ↦ A90N09.units hn ha ht h⟩
  have h : ((boundary N).card:ℝ) ≤
      ((boundary N).filter (fun x ↦ rem N x ≤ z N)).card +
        ∑ x ∈ boundary N, payment N (weight N) x := by
    rw [← sum_boole,← sum_add_distrib,← mul_one ((boundary N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    split
    · exact le_add_of_nonneg_right (A90N09.pay_nn hn (mem_filter.mp hx).1)
    · rename_i hz
      rw [zero_add,A90N09.Joint.Flex.prime_eq _ _ hn hx (lt_of_not_ge hz)]
  have hv : (∑ x ∈ boundary N, payment N (weight N) x) ≤
      ∑ x ∈ thin N, payment N (weight N) x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hx _ ↦ A90N09.pay_nn hn hx)
  have ht := mul_le_mul_of_nonneg_left (thin_volume hn) (rate_nn N)
  rw [show rate N * (8.01e-22 * ((N:ℝ)/log N)) =
      8.000000000000000016 * 8.01e-22 * H N by unfold rate H; ring] at ht
  linarith! only [h,hv,ht,A90N09.Joint.Flex.small_pairs _ _ hn hr hb,
    A90N09.Joint.Flex.switched _ _ hn he hb hr hc,
    mul_le_mul_of_nonneg_right (rate_le N) (Nat.cast_nonneg (α:=ℝ) (thin N).card),
    P13.hpos (above hn)]

theorem classify (hn : threshold ≤ N) {r q : ℕ}
    (hr : r ∈ band N) (hq : q ∈ band N) (hrq : r ≤ q) (hm : r*q ≤ N)
    (hp : (N-r*q).Prime) :
    N-r*q ∈ A90N13.badRows N ∪ (boundary N).image (rem N) := by
  have h1 : r.Prime := (mem_filter.mp hr).2.1
  have h2 : q.Prime := (mem_filter.mp hq).2.1
  by_cases hi : r ∈ abovePrimes N cut
  · have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
    have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr h1.pos
    have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr h2.pos
    have hu := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hi).2.2
    rw [log_rpow hN] at hu
    have hv := log_le_log (mul_pos hr' hq') (show (r:ℝ)*q ≤ N by exact_mod_cast hm)
    rw [log_mul hr'.ne' hq'.ne'] at hv
    have hh := Nat.mul_pos h1.pos h2.pos
    refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (show N-r*q < N by omega),hp⟩,r,q,h1,h2,hrq,Nat.sub_sub_self hm,?_⟩)
    rw [← log_lt_log_iff (rpow_pos_of_pos hq' _) hr',log_rpow hq']
    unfold cut at hu
    unfold b170
    linarith only [hu,hv]
  exact mem_union_right _ (mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hr,hi⟩,hq⟩,hm⟩,hp⟩,rfl⟩)

theorem reverse (hn : threshold ≤ N) (he : Even N) :
    ((outputs N).card:ℝ) ≤ (B b170 N:ℝ) + 6.41e-21 * H N := by
  have hs : outputs N ⊆ A90N13.badRows N ∪ (boundary N).image (rem N) := by
    intro p hp
    obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    change r*q ≤ N at hm
    change (N-r*q).Prime at hp
    change N-r*q ∈ _
    rcases le_total r q with h|h
    · exact classify hn hr hq h hm hp
    rw [Nat.mul_comm] at hm hp ⊢
    exact classify hn hq hr h hm hp
  have h : (outputs N).card ≤ B b170 N + (boundary N).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  exact (show ((outputs N).card:ℝ) ≤ (B b170 N:ℝ) + (boundary N).card by exact_mod_cast h).trans
    (add_le_add le_rfl (boundary_cap hn he))

theorem tracking (hn : threshold ≤ N) (he : Even N) :
    |mass N - failedCount N - 2 * (B b170 N:ℝ)| ≤ 1.282e-20 * H N := by
  apply abs_le.mpr
  constructor <;> linarith only [(sandwich hn).1,(sandwich hn).2,reverse hn he,P13.hpos (above hn)]

#print axioms thin_volume
#print axioms boundary_cap
#print axioms reverse
#print axioms tracking

end Article169.A92N01
