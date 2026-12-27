import Best91
import B90N05
import Close91

/-! A fourth price restricted by the logarithmic size of six further hits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A92N08
open Finset Real Sift Charge55 Anchor57 GoldbachBelowTwo.Sieve
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt more pair_eq)
open Clip90 (saved)
open Tail90 (tailT)
open V04 (size)
open B90N08 (cross crossAt units)
open R74Quartic (wt)
open private Article169.Anchor90.occupancy from Anchor90
variable {N p : ℕ} {t : Finset ℕ}
local notation "z₄" => (0.079899 : ℝ)

def short (N : ℕ) := (Quartic70.window N).filter fun t ↦ (∑ q ∈ t, size N q) ≤ 0.37
def bill (N : ℕ) : ℝ :=
  ∑ t ∈ short N, V04.restricted N ordinary (fun _ ↦ 1) (modulus t)

theorem short_factor (hn : threshold ≤ N) (ht : t ∈ short N) :
    Kernel53.factor true N z₄ (BE07.radius N t) ≤ 1.875282 * (1 + 8 * Quartic70.excess N t) := by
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
  have hu' : Quartic70.excess N t ≤ 0.021872 := by
    unfold ordinary at he
    linarith only [he,hlim]
  have hp2 := mul_nonneg hl (sub_nonneg.mpr hu')
  have hb : cBuchstab / s ≤ 1.8752819 * (1 + 8 * Quartic70.excess N t) := by
    rw [div_le_iff₀ hp']
    unfold s
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num : 0 < z₄)]
    unfold ordinary
    linarith only [BP15.constant_upper,hl,hp2]
  linarith only [hb,hl,QuarticEnvelope74.residual]

/-! Bound the mass by summing over the unused logarithmic size, removing
one distinct prime at each step. Only a uniform interval bound is needed. -/
section Simplex
open R74Quartic (band)
open private Article169.A76N10.cut from A76N10
local notation "δ" => (0.0000001:ℝ)
local notation "μ" => (0.000001149004:ℝ)
def tilt (i : ℕ) := min (2:ℝ) (1+8*((i+1:ℕ):ℝ)*δ)
def slice (N i q : ℕ) : ℝ :=
  if i * δ ≤ size N q - ordinary ∧ size N q - ordinary < (i+1:ℕ)*δ then tilt i else 0
def fit (N j : ℕ) (t : Finset ℕ) : ℝ :=
  if Quartic70.excess N t < j*δ then 1 + 8 * max 0 (Quartic70.excess N t) else 0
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
  have hq : tilt i * (b/a - 1) ≤ 0.000001149001 := by
    rw [show b/a - 1 = (b-a)/a by field_simp,← mul_div_assoc,div_le_iff₀ hpos,
      show b-a = δ by unfold b a; push_cast; ring]
    have hu : tilt i ≤ 1+8*((i+1:ℕ):ℝ)*δ := min_le_right _ _
    push_cast at hu
    unfold a ordinary
    linarith only [hu,Nat.cast_nonneg (α:=ℝ) i]
  have ht2 : tilt i ≤ 2 := min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_left h ht,hq,ht2]

theorem peel {k j : ℕ} (ht : t ∈ (band N).powersetCard (k+1)) :
    ((k+1:ℕ):ℝ) * fit N j t ≤
      ∑ i ∈ range j, ∑ q ∈ t, slice N i q * fit N (j-i) (t.erase q) := by
  rw [sum_comm,← (mem_powersetCard.mp ht).2,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq ↦ ?_
  have nn (i : ℕ) (_ : i ∈ range j) := mul_nonneg (slice_nn N i q) (fit_nn N (j-i) (t.erase q))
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
    have hrest : Quartic70.excess N (t.erase q) < (j-i:ℕ)*δ := by
      rw [Nat.cast_sub hij.le]
      linarith only [hl,he,hf]
    refine le_trans ?_ (single_le_sum nn (mem_range.mpr hij))
    have hfg := hg q hq
    have hnn : 0 ≤ Quartic70.excess N t := by linarith only [hn,he,hfg]
    have hm : 1 + 8 * (size N q - ordinary) ≤ tilt i := by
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
    ((k+1:ℕ):ℝ) * volume N (k+1) j ≤ ∑ i ∈ range j, μ * volume N k (j-i) := by
  have h := sum_le_sum (s:=(band N).powersetCard (k+1)) fun t ht ↦
    mul_le_mul_of_nonneg_right (peel (j:=j) ht) (by unfold wt; positivity : 0 ≤ wt t)
  simp only [mul_assoc,← mul_sum,sum_mul] at h
  rw [sum_comm (t:=range j)] at h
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

theorem simplex (hn : threshold ≤ N) (k j : ℕ) :
    volume N k j ≤ ((j+k).choose k:ℝ) * μ^k / (k.factorial:ℝ) := by
  induction k generalizing j with
  | zero =>
    have hx := R74Quartic.layer hn 0
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Nat.choose_zero_right,mul_one] at hx ⊢
    refine le_trans ?_ hx
    refine sum_le_sum fun t ht ↦ mul_le_of_le_one_left (by unfold wt; positivity) ?_
    have e : t = ∅ := card_eq_zero.mp (mem_powersetCard.mp ht).2
    rw [e]
    unfold fit
    split <;> simp [Quartic70.excess]
  | succ k ih =>
    have h := (step hn k j).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih (j-i))
      (by norm_num : 0 ≤ μ))
    rw [← mul_sum,← sum_div,← sum_mul] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (staircase k j)
        (by positivity : 0 ≤ μ^k)) (Nat.cast_nonneg _)) (by norm_num : 0 ≤ μ))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (↑(k+1:ℕ):ℝ) by positivity)
    refine h'.trans_eq ?_
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ,show j+k.succ = j+k+1 by omega]
    have hpos : (0:ℝ) < (↑(k+1:ℕ):ℝ) := by positivity
    field_simp

theorem short_mass (hn : threshold ≤ N) :
    (∑ t ∈ short N, (1+8*Quartic70.excess N t) * wt t) ≤ 0.000006924269834 := by
  have h : (∑ t ∈ short N, (1+8*Quartic70.excess N t) * wt t) ≤ volume N 4 218712 := by
    refine le_trans (b:=∑ t ∈ short N, fit N 218712 t * wt t) ?_
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun t _ _ ↦ mul_nonneg (fit_nn _ _ _) (by unfold wt; positivity)))
    refine sum_le_sum fun t ht ↦ ?_
    obtain ⟨hw,hs⟩ := mem_filter.mp ht
    have he : Quartic70.excess N t < (↑(218712:ℕ):ℝ)*δ := by
      rw [Quartic70.excess,sum_sub_distrib,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hw).2]
      norm_num only [Nat.cast_ofNat,ordinary]
      linarith only [hs]
    rw [fit,ite_eq_left he,max_eq_right (Quartic70.size_sum hw).1]
  refine (h.trans (simplex hn 4 218712)).trans ?_
  have hnum : (218712+4:ℕ).choose 4 = 95345250258421034795 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  rw [hnum]
  norm_num [Nat.factorial]

#print axioms simplex
#print axioms short_mass
end Simplex

theorem short_price (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ short N, Ideal53.price true N (modulus t) z₄ (BE07.radius N t) (T09.X N)) ≤
      0.000182493610266 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z₄).le
  have ha := short_mass hn
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1.875282))
    (Quartic70.scale hn he) hx (by norm_num)
  refine le_trans ?_ (hu.trans ?_)
  · rw [mul_sum,sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (short_factor hn ht) (by unfold wt; positivity : 0 ≤ wt t)) hx
    unfold Ideal53.price
    unfold wt at h ⊢
    convert h using 1 <;> ring
  · linarith only [P13.hpos (above hn)]

theorem short_bound (hn : threshold ≤ N) (he : Even N) :
    bill N ≤ 0.000182493616299 * H N := by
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

#print axioms short_factor
#print axioms short_price
#print axioms short_bound

/-- The sixth hit outside the anchors forces an improved sieve level. -/
theorem six_size (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) (hb : 6 ≤ more N p) :
    (∑ q ∈ start N p, size N q) ≤ 0.37 := by
  let F := (N-p).primeFactors
  let A := start N p
  have ht : p < N := by have := (mem_filter.mp hp).2.1; omega
  have hsub : A ⊆ F := fun _ h ↦ BM19.start_subset ht h
  have hcard : A.card + more N p ≤ F.card :=
    (Article169.Anchor90.occupancy hn hp).1.trans (card_le_card (filter_subset _ _))
  have hm : 6 ≤ (F \ A).card := by
    have := card_sdiff_add_card_eq_card hsub
    omega
  have h2 : ((F \ A).card:ℝ)*0.105 ≤ ∑ q ∈ F \ A, size N q := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q h ↦ B90N05.outside hn hp (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
  have hx := add_le_add h2 (le_refl (∑ q ∈ A, size N q))
  rw [sum_sdiff hsub] at hx
  have hsum : ∑ q ∈ F, size N q ≤ 1 := BG02.sum_size (above hn) (Nat.sub_le N p)
  change (∑ q ∈ A, size N q) ≤ _
  have h6 : (6:ℝ) ≤ ((F \ A).card:ℝ) := by exact_mod_cast hm
  linarith only [hx,hsum,h6]

def hit (N p : ℕ) : ℝ := if (start N p).card = 4 ∧ 6 ≤ more N p then 1 else 0
def crowded (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, hit N p

theorem crowded_le (hn : threshold ≤ N) : crowded N ≤ bill N := by
  simp only [bill,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s:=short N)]
  refine sum_le_sum fun p hp ↦ ?_
  rw [sum_boole]
  unfold hit
  split
  · rename_i hab
    have ht : start N p ∈ short N :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _,hab.1⟩,six_size hn hp hab.2⟩
    have hd : modulus (start N p) ∣ N-p :=
      (Q10.forall_dvd_iff_prod_dvd _ _ (fun q hq ↦
        (Prime55.facts hn (mem_filter.mp (mem_filter.mp hq).1).1).1)).mp
          (fun _ hq ↦ (mem_filter.mp hq).2)
    exact_mod_cast (show 1 ≤ ((short N).filter fun t ↦ modulus t ∣ N-p).card from
      card_pos.mpr ⟨start N p,mem_filter.mpr ⟨ht,hd⟩⟩)
  · exact Nat.cast_nonneg _

private theorem high :
    ∀ a ∈ Icc 4 11, ∀ b ∈ range 7, 100*a+120*b ≤ 1148 →
    2*a.choose 2 + a*b ≤ a + 3*(a+b-2) + 7*a.choose 4 +
      (if a = 4 ∧ 6 ≤ b then 1 else 0) := by decide +kernel

theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + crossAt N p / 6 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by
  by_cases ha : (start N p).card < 4
  · have h := B90N08.row hn hp
    rw [Nat.choose_eq_zero_of_lt ha,Nat.cast_zero] at h ⊢
    have hh : 0 ≤ hit N p := by unfold hit; split <;> norm_num
    linarith only [h,hh]
  have ho := (Article169.Anchor90.occupancy hn hp).1
  have hb := B90N08.budget hp
  have h := high (start N p).card (mem_Icc.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) hb
  have hw : p ∉ wing N Y := by
    intro h'
    have hh : marksAt N p Y = 1 := (mem_filter.mp h').2
    omega
  have hr : 2*(start N p).card.choose 2 + (start N p).card * more N p ≤
      (start N p).card + 3 * Anchor90.excess N p + 7 * (start N p).card.choose 4 +
      (if (start N p).card = 4 ∧ 6 ≤ more N p then 1 else 0) := by
    unfold Anchor90.excess
    omega
  have hh := (Nat.cast_le (α:=ℝ)).mpr hr
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hh
  have hz : 3 - (start N p).card = 0 := by omega
  unfold pairAt crossAt units hit
  rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1),hz,zero_mul,
    zero_mul,Nat.cast_zero]
  linarith only [hh]

/-- In sixths of a row charge, after subtracting the original cross units.
The first two positive anchor multiplicities use distinct prices. -/
def liftUnits (a b : ℕ) : ℕ :=
  if a = 0 then 18 * (b-2)
  else if a = 1 then (b-1)*(12-b)
  else if a = 2 then b*(7-b)
  else if a = 4 then 6*(5-b)
  else 0

def liftAt (N p : ℕ) : ℝ := liftUnits (start N p).card (more N p)
def liftSum (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, liftAt N p
theorem lift_nn (N : ℕ) : 0 ≤ liftSum N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private theorem extra_units :
    ∀ a ∈ range 5, ∀ b ∈ range 10, 100*a+120*b ≤ 1148 → 2 ≤ a+b →
      6*(2*a.choose 2 + a*b) + units a b + liftUnits a b ≤
        6*(a + 3*(a+b-2) + 7*a.choose 4 + (if a = 4 ∧ 6 ≤ b then 1 else 0)) := by
  decide +kernel

theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + crossAt N p / 6 + liftAt N p / 6 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by
  by_cases h : (start N p).card < 5 ∧ 2 ≤ (start N p).card + more N p
  · have hb := B90N08.budget hp
    have ho := (Article169.Anchor90.occupancy hn hp).1
    have ht := extra_units (start N p).card (mem_range.mpr h.1) (more N p)
      (mem_range.mpr (by omega)) hb h.2
    have hw : p ∉ wing N Y := by
      intro hw
      have hh : marksAt N p Y = 1 := (mem_filter.mp hw).2
      omega
    have hx : (start N p).card + more N p - 2 ≤ Anchor90.excess N p :=
      Nat.sub_le_sub_right ho _
    have hr := (Nat.cast_le (α:=ℝ)).mpr ht
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
      Nat.cast_one,Nat.cast_zero] at hr
    unfold pairAt crossAt liftAt hit
    rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1)]
    linarith only [hr,Nat.cast_le (α:=ℝ) |>.mpr hx]
  · have hz : liftUnits (start N p).card (more N p) = 0 := by
      unfold liftUnits
      split_ifs <;> simp only [Nat.mul_eq_zero] <;> omega
    rw [liftAt,hz,Nat.cast_zero,zero_div,add_zero]
    exact row hn hp

#print axioms lift_nn
#print axioms multi_row

theorem combined (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) + cross N / 6 + liftSum N / 6 ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved cross crowded liftSum
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h

theorem weighted (hn : threshold ≤ N) :
    2 * ((V20.survivors N).card:ℝ) - M N Y + (A90N08.pairs N - J12a.bandCount N 0)/3 +
      cross N / 18 + liftSum N / 18 + B90N05.paid N Y ≤ 2 * (D12 N:ℝ) + (2 * ((wing N Y).card:ℝ) + (tailT N).card)/3 +
      2 * ((core N Y).card:ℝ) + 7/3 * Quartic70.fourth N + crowded N / 3 +
      2 * H N / 10^107 := by
  linarith only [B90N05.chen_cut hn Y,Clip90.split N Y,combined hn]

theorem retained (hn : threshold ≤ N) (he : Even N) :
    0.7645630084643508361 * H N + 2/3 * A78N17.plus00 N +
    3.3815567756723429 * (H N / log N) + liftSum N / 36 + B90N05.paid N Y / 2 < (D12 N:ℝ) := by
  linarith only [B90N06.joint hn he,weighted hn,B90N08.cross_lower hn he,B90N06.net hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn),crowded_le hn,short_bound hn he]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.7645630084643508361 * H N + 2/3 * A78N17.plus00 N +
    3.3815567756723429 * (H N / log N) < (D12 N:ℝ) := by
  linarith only [retained hn he,lift_nn N,B90N05.paid_nn N Y]

#print axioms retained

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7645630084643508361 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms six_size
#print axioms crowded_le
#print axioms row
#print axioms combined
#print axioms weighted
#print axioms signed
#print axioms chen


theorem log_cut :
    log ((1-0.476125682264802226145)/0.476125682264802226145) ≤ 0.095569946150791685184 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476125682264802226145) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.000003439258008 * H N < (D 0.908854788536263 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.908854788536263, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.908854788536263) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.476125682264802226145,P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.908854788536263 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p908854788536263 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.908854788536263 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)

#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p908854788536263

open A90N09.Coupled (pairWave)

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.4096317362800680808 * H N + 16/3 * A78N17.plus00 N +
    27.0524542053787432 * (H N / log N) + 2/9 * liftSum N + 4 * B90N05.paid N Y < pairWave N 4 := by
  have h := retained hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,hd,Ledger90.wave hn he]

#print axioms forced
theorem log_pos_cut :
    log ((1-0.476125575033030616713)/0.476125575033030616713) ≤ 0.095570376058041903495 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476125575033030616713) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    0.000000000000008 * H N < (D 0.908854397813084 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.908854397813084, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.908854397813084) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_pos_cut
  linarith only [h,h',A90N09.refund_nn hn 0.476125575033030616713,P13.hpos (above hn)]

theorem one_plus_1p908854397813084 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.908854397813084 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms count_pos
#print axioms one_plus_1p908854397813084
end Article169.A92N08
