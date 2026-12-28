import Pooled92
/-! Refine A92N08 on the same short quartics. The slope is the reciprocal
of the left endpoint, so the linear correction cancels the denominator
of the prime interval estimate. The mesh has width 2e-8. For the four
coordinates the size cutoff 0.105 excludes indices from 898390 onwards.
We keep the resulting binomial correction in both cumulative sums,
which price a quadratic envelope for the Buchstab factor. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A93N15
open Finset Real Sift Charge55 Anchor57 GoldbachBelowTwo.Sieve
open A92N08 (short bill)
open V04 (size)
open R74Quartic (wt)

variable {N : ℕ} {t : Finset ℕ}
local notation "z₄" => (0.079899 : ℝ)
section Simplex
open R74Quartic (band)
open private Article169.A76N10.cut from A76N10
local notation "δ" => (0.00000002:ℝ)
local notation "μ" => (0.000000229802053:ℝ)
def tilt (i : ℕ) := min (2:ℝ) (1+11.49*((i+1:ℕ):ℝ)*δ)
def slice (N i q : ℕ) : ℝ :=
  if i * δ ≤ size N q - ordinary ∧ size N q - ordinary < (i+1:ℕ)*δ then tilt i else 0
def fit (N j : ℕ) (t : Finset ℕ) : ℝ :=
  if Quartic70.excess N t < j*δ then 1 + 11.49 * max 0 (Quartic70.excess N t) else 0
def volume (N k j : ℕ) : ℝ :=
  ∑ t ∈ (band N).powersetCard k, fit N j t * wt t
private theorem prime (hn : threshold ≤ N) (q : ℕ) (hq : q ∈ band N) : q.Prime :=
  (Prime55.facts hn (mem_filter.mp hq).1).1
private theorem fit_nn (N j : ℕ) (t : Finset ℕ) : 0 ≤ fit N j t := by
  unfold fit; split <;> positivity
private theorem slice_nn (N i q : ℕ) : 0 ≤ slice N i q := by
  unfold slice tilt; split <;> positivity

theorem interval (hn : threshold ≤ N) (i : ℕ) :
    (∑ q ∈ band N, slice N i q * Z13.a q) ≤ μ := by
  let a := ordinary + i*δ
  let b := ordinary + (i+1:ℕ)*δ
  have ha : 0.01 ≤ a := by unfold a ordinary; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hab : a ≤ b := by unfold a b; push_cast; linarith
  have hpos : 0 < a := by linarith only [ha]
  have hs : (band N).filter (fun q ↦ i*δ ≤ size N q - ordinary ∧
      size N q - ordinary < (i+1:ℕ)*δ) ⊆ primes (Cut.z N b) \ primes (Cut.z N a) := by
    intro q hq
    obtain ⟨hq,hl,hu⟩ := mem_filter.mp hq
    have hp := prime hn q hq
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_ceil.mpr ((Article169.A76N10.cut hn hp).mpr ?_)),hp⟩,?_⟩
    · unfold b; linarith only [hu]
    · intro h
      have hh : size N q < a := (Article169.A76N10.cut hn hp).mp
        (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1))
      unfold a at hh; linarith only [hl,hh]
  simp only [slice,ite_mul,zero_mul,← sum_filter,Z13.a,← mul_sum]
  have ht : 0 ≤ tilt i := by unfold tilt; positivity
  refine le_trans (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs (fun q hq _ ↦
    one_div_nonneg.mpr (sub_nonneg.mpr (by
      exact_mod_cast (mem_filter.mp (mem_sdiff.mp hq).1).2.one_le)))).trans
      (BL09.interval_sharp hn ha hab)) ht) ?_
  have h := Real.log_le_sub_one_of_pos (div_pos (hpos.trans_le hab) hpos)
  have hq : tilt i * (b/a - 1) ≤ 0.000000229800053 := by
    rw [show b/a - 1 = (b-a)/a by field_simp,← mul_div_assoc,div_le_iff₀ hpos,
      show b-a = δ by unfold b a; push_cast; ring]
    have hu : tilt i ≤ 1+11.49*((i+1:ℕ):ℝ)*δ := min_le_right _ _
    push_cast at hu
    unfold a ordinary
    linarith only [hu,Nat.cast_nonneg (α:=ℝ) i]
  have ht2 : tilt i ≤ 2 := min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_left h ht,hq,ht2]

local notation "L" => (898390:ℕ)
theorem peel {k j : ℕ} (ht : t ∈ (band N).powersetCard (k+1)) :
    ((k+1:ℕ):ℝ) * fit N j t ≤
      ∑ i ∈ range (min j L), ∑ q ∈ t, slice N i q * fit N (j-i) (t.erase q) := by
  rw [sum_comm,← (mem_powersetCard.mp ht).2,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq ↦ ?_
  have nn (i : ℕ) (_ : i ∈ range (min j L)) := mul_nonneg (slice_nn N i q) (fit_nn N (j-i) (t.erase q))
  by_cases hf : Quartic70.excess N t < j*δ
  · have hg (p : ℕ) (hp : p ∈ t) : 0 ≤ size N p - ordinary :=
      sub_nonneg.mpr (BM19.band_size ((mem_powersetCard.mp ht).1 hp)).1
    let i := ⌊(size N q - ordinary) / δ⌋₊
    have hl : i*δ ≤ size N q - ordinary :=
      (le_div_iff₀ (by norm_num : 0 < δ)).mp (Nat.floor_le (div_nonneg (hg q hq) (by norm_num)))
    have hu : size N q - ordinary < (i+1:ℕ)*δ := by
      rw [Nat.cast_add,Nat.cast_one]
      exact (div_lt_iff₀ (by norm_num : 0 < δ)).mp (Nat.lt_floor_add_one _)
    have he : Quartic70.excess N (t.erase q) + (size N q - ordinary) = Quartic70.excess N t :=
      sum_erase_add _ _ hq
    have hn : 0 ≤ Quartic70.excess N (t.erase q) :=
      sum_nonneg fun p hp ↦ hg p (mem_of_mem_erase hp)
    have hij : i < j := by
      have hh : (i:ℝ) < j := by linarith only [hl,he,hf,hn]
      exact_mod_cast hh
    have hil : i < L := by
      have hmax := (BM19.band_size ((mem_powersetCard.mp ht).1 hq)).2
      have hlt : (i:ℝ) < (L:ℝ) := by
        unfold ordinary at hl
        norm_num only [Nat.cast_ofNat]
        linarith only [hl,hmax]
      exact_mod_cast hlt
    have hrest : Quartic70.excess N (t.erase q) < (j-i:ℕ)*δ := by
      rw [Nat.cast_sub hij.le]
      linarith only [hl,he,hf]
    refine le_trans ?_ (single_le_sum nn (mem_range.mpr (lt_min hij hil)))
    have hfg := hg q hq
    have hnn : 0 ≤ Quartic70.excess N t := by linarith only [hn,he,hfg]
    have hm : 1 + 11.49 * (size N q - ordinary) ≤ tilt i := by
      refine le_min ?_ ?_
      · have hmax := (BM19.band_size ((mem_powersetCard.mp ht).1 hq)).2
        unfold ordinary
        linarith only [hmax]
      · linarith only [hu]
    rw [fit,ite_eq_left hf,slice,ite_eq_left (And.intro hl hu),fit,ite_eq_left hrest,
      max_eq_right hnn,max_eq_right hn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
    linarith only [he,mul_nonneg hfg hn]
  · rw [fit,ite_eq_right hf]
    exact sum_nonneg nn

theorem step (hn : threshold ≤ N) (k j : ℕ) :
    ((k+1:ℕ):ℝ) * volume N (k+1) j ≤ ∑ i ∈ range (min j L), μ * volume N k (j-i) := by
  have h := sum_le_sum (s:=(band N).powersetCard (k+1)) fun t ht ↦
    mul_le_mul_of_nonneg_right (peel (j:=j) ht) (by unfold wt; positivity : 0 ≤ wt t)
  simp only [mul_assoc,← mul_sum,sum_mul] at h
  rw [sum_comm (t:=range (min j L))] at h
  refine h.trans (sum_le_sum fun i _ ↦ ?_)
  have hm := R74Marked.mark (prime hn) (fun q _ ↦ slice_nn N i q) k (fit N (j-i))
    (fun t _ ↦ fit_nn N (j-i) t)
  have hx := hm.trans (mul_le_mul_of_nonneg_right (interval hn i)
    (show 0 ≤ volume N k (j-i) from sum_nonneg fun t _ ↦
      mul_nonneg (fit_nn _ _ _) (by unfold wt; positivity)))
  simpa only [sum_mul,mul_assoc,volume,wt] using hx

#print axioms interval
#print axioms peel
#print axioms step

private theorem staircase (k j : ℕ) :
    (∑ i ∈ range j, ((j-i+k).choose k:ℝ)) ≤ ((j+k+1).choose (k+1):ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ',Nat.sub_zero,show j+1+k = j+k+1 by omega,
      Nat.choose_succ_succ (j+k+1) k,Nat.cast_add]
    simp only [Nat.succ_sub_succ_eq_sub]
    linarith only [ih]

/-- At most one coordinate can exceed the band cutoff in the short simplex. -/
def cutCount (k j : ℕ) : ℝ :=
  ((j+k).choose k:ℝ) - k * ((j-L).choose k:ℝ)

private theorem tail_sum (k r : ℕ) :
    (r.choose (k+1):ℝ) ≤ ∑ i ∈ range r, ((r-i).choose k:ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ',Nat.sub_zero,Nat.choose_succ_succ r k,Nat.cast_add]
    simp only [Nat.succ_sub_succ_eq_sub]
    have hm : (r.choose k : ℝ) ≤ ((r+1).choose k:ℝ) := by
      exact_mod_cast Nat.choose_le_choose k (Nat.le_succ r)
    linarith only [ih,hm]

private theorem truncated (k j : ℕ) (hj : j ≤ 2*L) :
    (∑ i ∈ range (min j L), cutCount k (j-i)) ≤ cutCount (k+1) j := by
  unfold cutCount
  rw [sum_sub_distrib,← mul_sum]
  have h := staircase k j
  rw [show j+(k+1) = j+k+1 by omega,Nat.cast_add,Nat.cast_one]
  have he : min j L + (j-L) = j := by omega
  have hh := sum_range_add (fun i ↦ ((j-i+k).choose k:ℝ)) (min j L) (j-L)
  rw [he] at hh
  have h1 : ((j-L).choose (k+1):ℝ) ≤
      ∑ i ∈ range (j-L), ((j-(min j L+i)+k).choose k:ℝ) := by
    refine (tail_sum k (j-L)).trans (sum_le_sum fun i _ ↦ ?_)
    exact_mod_cast Nat.choose_le_choose k (show j-L-i ≤ j-(min j L+i)+k by omega)
  have h2 : ((j-L).choose (k+1):ℝ) ≤
      ∑ i ∈ range (min j L), ((j-i-L).choose k:ℝ) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (show j-L ≤ min j L by omega)) (fun _ _ _ ↦ Nat.cast_nonneg _))
    refine (tail_sum k (j-L)).trans_eq (sum_congr rfl fun i _ ↦ ?_)
    rw [show j-L-i = j-i-L by omega]
  linarith only [h,hh,h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) k)]

theorem clipped (hn : threshold ≤ N) (k j : ℕ) (hj : j ≤ 2*L) :
    volume N k j ≤ cutCount k j * μ^k / (k.factorial:ℝ) := by
  induction k generalizing j with
  | zero =>
    simp only [cutCount,Nat.cast_zero,zero_mul,sub_zero]
    have hx := R74Quartic.layer hn 0
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Nat.choose_zero_right,mul_one] at hx ⊢
    refine le_trans ?_ hx
    refine sum_le_sum fun t ht ↦ mul_le_of_le_one_left (by unfold wt; positivity) ?_
    have e : t = ∅ := card_eq_zero.mp (mem_powersetCard.mp ht).2
    rw [e]
    unfold fit
    split <;> simp [Quartic70.excess]
  | succ k ih =>
    have h := (step hn k j).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih (j-i) (by omega))
      (by norm_num : 0 ≤ μ))
    rw [← mul_sum,← sum_div,← sum_mul] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (truncated k j hj)
        (by positivity : 0 ≤ μ^k)) (Nat.cast_nonneg _)) (by norm_num : 0 ≤ μ))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (↑(k+1:ℕ):ℝ) by positivity)
    refine h'.trans_eq ?_
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have hpos : (0:ℝ) < (↑(k+1:ℕ):ℝ) := by positivity
    field_simp


#print axioms clipped
/-- Summing over the available logarithmic room gives bounds for two moments. -/
def cum (f : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range (j+1), f i
def F (N : ℕ) (t : Finset ℕ) (j : ℕ) := fit N j t
def gap (N : ℕ) (t : Finset ℕ) (j : ℕ) := max 0 (j*δ - Quartic70.excess N t)
def slope (N : ℕ) (t : Finset ℕ) := 1 + 11.49 * max 0 (Quartic70.excess N t)

private theorem cum_succ (f : ℕ → ℝ) (j : ℕ) :
    cum f (j+1) = cum f j + f (j+1) := sum_range_succ _ _

theorem moments (hx : 0 ≤ Quartic70.excess N t) (j : ℕ) :
    gap N t j * slope N t ≤ δ * cum (F N t) j ∧
    gap N t j ^ 2 * slope N t ≤ 2 * δ ^ 2 * cum (cum (F N t)) j := by
  have hnn (k : ℕ) : 0 ≤ cum (F N t) k := sum_nonneg fun _ _ ↦ fit_nn _ _ _
  have hs : 0 ≤ slope N t := by unfold slope; positivity
  induction j with
  | zero =>
    have eg : gap N t 0 = 0 := by simp [gap, max_eq_left (neg_nonpos.mpr hx)]
    rw [eg, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact ⟨mul_nonneg (by norm_num) (hnn _),
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ hnn _)⟩
  | succ j ih =>
    by_cases hu : Quartic70.excess N t < (↑(j+1:ℕ):ℝ)*δ
    · have e : gap N t (j+1) = (↑(j+1:ℕ):ℝ)*δ - Quartic70.excess N t :=
        max_eq_right (sub_nonneg.mpr hu.le)
      have d : gap N t (j+1) ≤ gap N t j + δ := by
        rw [e,Nat.cast_add,Nat.cast_one]
        linarith only [le_max_right (0:ℝ) (j*δ - Quartic70.excess N t),
          show gap N t j = max 0 (j*δ - Quartic70.excess N t) from rfl]
      have h1 : gap N t (j+1) * slope N t ≤ δ * cum (F N t) (j+1) := by
        rw [cum_succ,show F N t (j+1) = slope N t by unfold F fit; rw [ite_eq_left hu]; rfl]
        linarith only [ih.1,mul_le_mul_of_nonneg_right d hs]
      refine ⟨h1,?_⟩
      have hh : gap N t (j+1)^2 ≤ gap N t j^2 + 2*δ*gap N t (j+1) := by
        have hp : 0 ≤ gap N t (j+1) := le_max_left _ _
        linarith only [sq_nonneg (gap N t (j+1) - gap N t j),
          mul_le_mul_of_nonneg_right d hp]
      rw [cum_succ]
      linarith only [ih.2,h1,mul_le_mul_of_nonneg_right hh hs]
    · have e : gap N t (j+1) = 0 := max_eq_left (sub_nonpos.mpr (not_lt.mp hu))
      rw [e, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact ⟨mul_nonneg (by norm_num) (hnn _),
        mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ hnn _)⟩

private theorem missing (k j : ℕ) :
    ((j-L).choose (k+1):ℝ) ≤ ∑ i ∈ range (j+1), ((i-L).choose k:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ]
    by_cases h : j < L
    · rw [show j.succ-L = 0 by omega, Nat.choose_zero_succ,Nat.cast_zero]
      exact add_nonneg (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [show j.succ-L = (j-L).succ by omega, Nat.choose_succ_succ,Nat.cast_add]
    have hm : ((j-L).choose k:ℝ) ≤ ((j-L).succ.choose k:ℝ) := by
      exact_mod_cast Nat.choose_le_choose k (Nat.le_succ (j-L))
    linarith only [ih,hm]

private theorem cum_bound {g : ℕ → ℝ} {k : ℕ}
    (h : ∀ i : ℕ, i ≤ 2*L →
      g i ≤ (((i+k).choose k:ℝ) - 4*((i-L).choose k:ℝ)) * μ^4 / (4:ℕ).factorial)
    (j : ℕ) (hj : j ≤ 2*L) :
    cum g j ≤ (((j+(k+1)).choose (k+1):ℝ) - 4*((j-L).choose (k+1):ℝ)) *
      μ^4 / (4:ℕ).factorial := by
  refine (sum_le_sum (s:=range (j+1)) fun i hi ↦
    h i (le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hj)).trans ?_
  rw [← sum_div,← sum_mul,sum_sub_distrib,← mul_sum,← Nat.cast_sum,
    Nat.sum_range_add_choose,Nat.add_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (Nat.cast_nonneg _)
  linarith only [missing k j]

#print axioms moments
#print axioms cum_bound

local notation "J" => (1093560:ℕ)
local notation "α₀" => (1.7509983:ℝ)
local notation "α₁" => (2.598763:ℝ)
local notation "α₂" => (140.9959:ℝ)

/-- Quadratic majorant as a function of the unused logarithmic size.
The two negative high-degree terms are absorbed at the right endpoint. -/
private theorem envelope (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 0.0218712) :
    cBuchstab * z₄ ≤ (1.75099829 + α₁*y + α₂*y^2) *
      (1 + 11.49*(0.0218712-y)) * (0.499899 - (4*ordinary + (0.0218712-y))) := by
  have h2 := sq_nonneg y
  have h3 := mul_le_mul_of_nonneg_left hu h2
  have h4 := mul_le_mul_of_nonneg_left hu (pow_nonneg hy 3)
  unfold ordinary
  linarith only [BP15.constant_upper,hy,h2,h3,h4]

def priceWeight (N : ℕ) (t : Finset ℕ) :=
  α₀ * F N t J + α₁ * δ * cum (F N t) J + α₂ * (2*δ^2) * cum (cum (F N t)) J

theorem short_factor (hn : threshold ≤ N) (ht : t ∈ short N) :
    Kernel53.factor true N z₄ (BE07.radius N t) ≤ priceWeight N t := by
  obtain ⟨hw,hlim⟩ := mem_filter.mp ht
  have hc := (mem_powersetCard.mp hw).2
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have he : 4 * ordinary + Quartic70.excess N t = ∑ q ∈ t, size N q := by
    rw [Quartic70.excess,sum_sub_distrib,sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat,
      add_sub_cancel]
  let s := (0.499899 - (4 * ordinary + Quartic70.excess N t)) / z₄
  have hs : log (Kernel53.level N z₄ (BE07.radius N t)) / log (Core53.z N z₄) = s := by
    rw [Quartic70.level_eq hn hw,Core53.z,log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hp : 1.625 ≤ s := by unfold s; rw [le_div_iff₀ (by norm_num : 0 < z₄)]; linarith only [he,hlim]
  have hp' : 0 < s := by linarith only [hp]
  have hu : s ≤ 3 := by
    have hl := (Quartic70.size_sum hw).1
    unfold s ordinary
    rw [div_le_iff₀ (by norm_num : 0 < z₄)]
    linarith only [hl]
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hp' hu]
  have hl := (Quartic70.size_sum hw).1

  have hu' : Quartic70.excess N t < 0.0218712 := by
    unfold ordinary at he
    linarith only [he,hlim]
  let y := 0.0218712 - Quartic70.excess N t
  have hy : 0 ≤ y := sub_nonneg.mpr hu'.le
  have ey : 0.0218712 - y = Quartic70.excess N t := sub_sub_cancel _ _
  have hb : cBuchstab / s ≤ (1.75099829 + α₁*y + α₂*y^2) * slope N t := by
    rw [div_le_iff₀ hp']
    unfold s slope
    rw [max_eq_right hl,← mul_div_assoc,le_div_iff₀ (by norm_num : 0 < z₄)]
    have hx := envelope y hy (sub_le_self _ hl)
    rw [ey] at hx
    exact hx
  have hj : Quartic70.excess N t < (J:ℝ)*δ := by norm_num; linarith only [hu']
  have eg : gap N t J = y := by
    unfold gap y
    rw [max_eq_right (sub_nonneg.mpr hj.le)]
    norm_num
  have ef : F N t J = slope N t := by unfold F fit; rw [ite_eq_left hj]; rfl
  have hs1 : 1 ≤ slope N t := by unfold slope; rw [max_eq_right hl]; linarith only [hl]
  obtain ⟨h1,h2⟩ := moments hl J
  rw [eg] at h1 h2
  unfold priceWeight
  rw [ef]
  linarith only [hb,h1,h2,hs1,QuarticEnvelope74.residual]

#print axioms short_factor

private theorem cum_mass (N : ℕ) (f : Finset ℕ → ℕ → ℝ) (j : ℕ) :
    (∑ t ∈ (band N).powersetCard 4, cum (f t) j * wt t) =
      cum (fun i ↦ ∑ t ∈ (band N).powersetCard 4, f t i * wt t) j := by
  simp only [cum,sum_mul]
  rw [sum_comm]

theorem short_mass (hn : threshold ≤ N) :
    (∑ t ∈ short N, priceWeight N t * wt t) ≤ 0.000012184788636679 := by
  have hnn (t : Finset ℕ) : 0 ≤ priceWeight N t := by
    have h1 (i : ℕ) : 0 ≤ F N t i := fit_nn _ _ _
    have h2 (i : ℕ) : 0 ≤ cum (F N t) i := sum_nonneg fun _ _ ↦ h1 _
    have h3 : 0 ≤ cum (cum (F N t)) J := sum_nonneg fun _ _ ↦ h2 _
    have hx := h1 J
    have hy := h2 J
    unfold priceWeight
    positivity
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun t ↦
    (∑ q ∈ t, size N q) ≤ 0.37) (Quartic70.window N))
    (f:=fun t ↦ priceWeight N t * wt t)
    (fun t _ _ ↦ mul_nonneg (hnn t) (by unfold wt; positivity))).trans ?_
  change (∑ t ∈ (band N).powersetCard 4, priceWeight N t * wt t) ≤ _
  simp only [priceWeight,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  rw [cum_mass N (F N),cum_mass N (fun t ↦ cum (F N t))]
  simp_rw [cum_mass N (F N)]
  have h0 := clipped hn 4
  simp only [cutCount,Nat.cast_ofNat] at h0
  have h1 := cum_bound h0
  have h2 := cum_bound h1
  have hj : J ≤ 2*L := by norm_num
  have hu := (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h0 J hj) (by norm_num : 0 ≤ α₀))
    (mul_le_mul_of_nonneg_left (h1 J hj) (by norm_num : 0 ≤ α₁ * δ)))
    (mul_le_mul_of_nonneg_left (h2 J hj) (by norm_num : 0 ≤ α₂ * (2*δ^2))))
  simp only [mul_assoc] at hu
  refine hu.trans ?_
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

#print axioms short_mass
end Simplex

theorem short_price (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ short N, Ideal53.price true N (modulus t) z₄ (BE07.radius N t) (T09.X N)) ≤
      0.000171247836830 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z₄).le
  have ha := short_mass hn
  have hu := mul_le_mul ha
    (Quartic70.scale hn he) hx (by norm_num)
  refine le_trans ?_ (hu.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (short_factor hn ht) (by unfold wt; positivity : 0 ≤ wt t)) hx
    unfold Ideal53.price
    unfold wt at h ⊢
    convert h using 1
    ring
  · linarith only [P13.hpos (above hn)]

theorem short_bound (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ 0.000171247842863 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hc : z₄ ≤ ordinary := by norm_num [ordinary]
  have h := A85N12.localized a (s := short N) (D := BE07.radius N) (k := 4)
    hn he le_rfl hc (fun _ ht ↦ Quartic70.eligible hn (mem_filter.mp ht).1)
    (fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2)
    (fun _ ht ↦ Quartic70.support hn (mem_filter.mp ht).1) true
  refine le_trans ?_ ((add_le_add (short_price hn he) h).trans ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => (Cut70.monotone N _ hc).trans
      ((Test53.tests hn he (by norm_num : (0:ℝ) < z₄) _ (BE07.radius N t)).2.trans ?_)
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  · have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
    unfold A85N12.fee
    linarith only [ha,A85N12.split_net a,hx 1,hx 2,hx 3,hx 4,P13.hpos (above hn)]


#print axioms short_price
#print axioms short_bound

open A90N18 (Y)
open Reverse92 (score)
open A92N18 (scored)
open Best92 (reserve reserve_nn anchor)

/-- Preserve both the logarithmic term of the anchor and the overcount
from replacing the crowded rows by all short quartics. -/
def refund (N : ℕ) : ℝ :=
  2.97614037911739442 * (H N / log N) + (bill N - Union92.crowded N) / 6

theorem refund_pos (hn : threshold ≤ N) : 0 < refund N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (div_pos (P13.hpos (above hn)) hl))
    (div_nonneg (sub_nonneg.mpr (Union92.crowded_le hn)) (by norm_num))

theorem lower_refund (hn : threshold ≤ N) (he : Even N) :
    1.532975395917134478434 * H N + 2 * reserve N + 2 * H N / 10^107 +
      2 * refund N < score N := by
  unfold score reserve refund
  have h := anchor hn he
  unfold scored at h
  linarith only [h,
    A92N06.boost hn he,Union92.combined hn,short_bound hn he,B90N08.cross_lower hn he,
    A92N16.wing_bound hn he,Fine91.core_cap hn he,
    A92N16.tail_bound hn he,(B89N19.moments hn he).2,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    1.532975395917134478434 * H N + 2 * reserve N + 2 * H N / 10^107 < score N := by
  linarith only [lower_refund hn he,refund_pos hn]

theorem fresh (hn : threshold ≤ N) (he : Even N) :
    0.766487697958567239217 * H N + reserve N + refund N < ((B90N16.fresh N).card:ℝ) := by
  have h := lower_refund hn he
  unfold score at h
  linarith only [h,B90N16.fresh_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.766487697958567239217 * H N + reserve N + refund N + (B90N16.spare N).card < (D12 N:ℝ) := by
  rw [← B90N16.two_split N,Nat.cast_add,add_comm ((B90N16.spare N).card:ℝ)]
  exact add_lt_add_left (fresh hn he) _

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.766487697958567239217 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,reserve_nn hn,refund_pos hn,Nat.cast_nonneg (α:=ℝ) (B90N16.spare N).card]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    0.053132095787224913217 * H N + reserve N + refund N + (B90N16.spare N).card <
      (D b170 N:ℝ) + A90N09.Coupled.pairWave N 4 / 8 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,Ledger90.wave hn he]

/-- Signed margin at the requested exponent, including the remaining cost. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.053128656529224913217 * H N + reserve N + refund N +
        (B90N16.spare N).card - A90N09.Coupled.pairWave N 4 / 8) < (D b170 N:ℝ) := by
  linarith only [wave hn he]

#print axioms margin

/-- A counterexample at the requested exponent forces this residual pair wave. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.053128656529224913217 * H N + reserve N + refund N + (B90N16.spare N).card <
      A90N09.Coupled.pairWave N 4 / 8 := by
  linarith only [wave hn he,hd]

#print axioms obstruction
#print axioms refund_pos
#print axioms lower_refund
#print axioms lower
#print axioms fresh
#print axioms signed
#print axioms chen
#print axioms wave

end Article169.A93N15
