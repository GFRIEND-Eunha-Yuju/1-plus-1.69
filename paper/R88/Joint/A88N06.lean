import Close87
import C86N10
import C86N11
import A79N07

/-! Two-dimensional price for the unmarked portion of Panel87.  The
third prime is counted at the logarithmic height left by the first two.
All finite numerical inequalities are checked by the kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A88N06
open Finset Real Wider51 LeanLab.PNTPort BV
open Product85 (payment w)
open A86N09 (weight z)
open V04 (size)
open Sift Charge55
open A85N11 (adjusted)
open Next75A03 (interval)
open C86N10 (Good region partners big survivors largeSurvivors prime_eq dominates switch_bound core)
open private Article169.A85N10.pos_interval from A85N10
open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.A79N07.bare_le Article169.A79N07.high_nn from A79N07
variable {N i j p r s : ℕ} {S : Finset ℕ}

def valid (i j : ℕ) : Prop :=
  338 ≤ i ∧ i ≤ 588 ∧ i ≤ j ∧ 900 ≤ i+j+2 ∧ i+2*j < 2000

def depth (i j : ℕ) := 2000 - (i+j+2)
def gross (i j : ℕ) := 500*(i+1) - 116500 - (294500 - 500*(j+1))
def rebate (j : ℕ) := 613850 - 832*j
def paymentAt (i j : ℕ) := (if 589 ≤ j then rebate (j+1) else 0) + rebate (2000-(i+j))
def units (t : Bool) (i j : ℕ) := if t then gross i j - paymentAt i j else gross i j

def cents (t : Bool) (i j : ℕ) : ℕ :=
  if (i ≤ j ∧ 900 ≤ i+j+2 ∧ i+2*j < 2000) then
    16006000000 * units t i j / (i * j * depth i j) + 1 else 0

private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

private theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,sum_range_succ]

def total (t : Bool) := accum (fun i => accum (fun j => cents t (338+i) (338+j)) 493) 251
set_option maxHeartbeats 250000000 in
theorem exact_gross : total false ≤ 401916470000 := by decide +kernel
set_option maxHeartbeats 250000000 in
theorem exact_tail : total true ≤ 269501230000 := by decide +kernel

#print axioms exact_tail

section Switch
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

private theorem per_row (hn : threshold ≤ N) {d : ℕ} (hd : 600 ≤ d)
    (hr : 0 < r) (hrd : log r ≤ (1 - (d:ℝ)/2000) * log N) :
    ((partners N r).card:ℝ) * log N ≤ 2000.04 / d * N * (r:ℝ)⁻¹ := by
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hd0 : (600:ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (d:ℝ) := by linarith
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hl : (d:ℝ)/2000 * log N ≤ log ((N:ℝ)/r) := by
    rw [log_div hN.ne' hr0.ne']
    linarith only [hrd]
  have hx : 10^38 ≤ log ((N:ℝ)/r) := by
    linarith only [hl,Grid80.tall hn,mul_le_mul_of_nonneg_right hd0 (log_natCast_nonneg N)]
  have hp := A86N16.prime_count (x := (N:ℝ)/r)
    (by linarith only [hx,log_le_sub_one_of_pos (div_pos hN hr0)])
    hx (partners N r) (by
      intro i hi
      obtain ⟨hi,hri⟩ := mem_filter.mp hi
      refine ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(le_div_iff₀ hr0).mpr ?_⟩
      rw [mul_comm]
      exact_mod_cast hri)
  rw [div_eq_mul_inv (N:ℝ) (r:ℝ)] at hp hl
  rw [show 2000.04 / (d:ℝ) * N * (r:ℝ)⁻¹ = 2000.04 * N * (r:ℝ)⁻¹ / d by ring,
    le_div_iff₀ hpos]
  linarith only [hp,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (partners N r).card)]

theorem switch_height (hn : threshold ≤ N) (he : Even N) (hS : Good N S)
    {d : ℕ} (hd : 600 ≤ d) (hs : ∀ r ∈ S, log r ≤ (1 - (d:ℝ)/2000) * log N) :
    ((largeSurvivors N S).card:ℝ) ≤
      16004 / d * H N * (∑ r ∈ S, (r:ℝ)⁻¹) + H N / 10^241 := by
  have eq : ((region N S).card:ℝ) = ∑ r ∈ S, ((partners N r).card:ℝ) := by
    rw [region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have h := sum_le_sum (s:=S) (fun r hr =>
    per_row hn hd ((Nat.zero_le _).trans_lt (hS r hr).1) (hs r hr))
  rw [← sum_mul,← mul_sum,← eq] at h
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have e : ((largeSurvivors N S).card:ℝ) =
      ∑ t ∈ largeSurvivors N S, payment N (weight N) t := by
    unfold largeSurvivors
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht =>
      prime_eq hn (mem_filter.mp ht).1 (mem_filter.mp ht).2)]
    simp
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg
    (show largeSurvivors N S ⊆ region N S from fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1)
    (fun t ht _ => le_trans (by unfold siftInd; split <;> norm_num) (dominates hn ht))).trans
    ((switch_bound hn he hS).trans (add_le_add ?_ le_rfl))
  have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mpr h)
    (show 0 ≤ 8.001618 * CN N / log N by positivity)
  refine h1.trans ?_
  rw [show (8.001618 * CN N / log N) * (2000.04 / d * N * (∑ r ∈ S, (r:ℝ)⁻¹) / log N)
    = (8.001618 * 2000.04 / d) * H N * (∑ r ∈ S, (r:ℝ)⁻¹) by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
      (P13.hpos (above hn)).le) (sum_nonneg fun _ _ => by positivity)

end Switch

def slice (N i : ℕ) := interval N ((i:ℝ)/2000) (((i:ℝ)+1)/2000)
def products (N i j : ℕ) := ((slice N i ×ˢ slice N j).image fun u => u.1*u.2).filter (· ≤ N)

private theorem indices (h : valid i j) : 338 ≤ i ∧ 338 ≤ j ∧ 600 ≤ depth i j ∧
    (depth i j:ℝ) = 2000 - ((i:ℝ)+j+2) := by
  unfold valid at h
  unfold depth
  exact ⟨by omega,by omega,by omega,by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩

private theorem facts (hn : threshold ≤ N) (hr : r ∈ slice N i) :
    r.Prime ∧ (i:ℝ)/2000 ≤ size N r ∧ size N r < ((i:ℝ)+1)/2000 :=
  Article169.A85N10.pos_interval hn hr

theorem ready (hn : threshold ≤ N) (h : valid i j) :
    Good N (products N i j) ∧
    ∀ m ∈ products N i j, log m ≤ (1 - (depth i j:ℝ)/2000) * log N := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  obtain ⟨hi,hj,_,hd⟩ := indices h
  have hi' : (338:ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (338:ℝ) ≤ j := by exact_mod_cast hj
  have both (m : ℕ) (hm : m ∈ products N i j) :
      (w N < m ∧ m ≤ N ∧ ∀ q, A86N09.weight N q ≠ 0 → m.Coprime q) ∧
      log m ≤ (1 - (depth i j:ℝ)/2000) * log N := by
    obtain ⟨hm,hN⟩ := mem_filter.mp hm
    obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.mp hm
    obtain ⟨hr,hs⟩ := mem_product.mp hrs
    obtain ⟨pr,hl,hu⟩ := facts hn hr
    obtain ⟨ps,hl',hu'⟩ := facts hn hs
    obtain ⟨hw,hc⟩ := C86N10.eligible hn pr ((le_div_iff₀ hL).mp (by linarith only [hl,hi'] :
      0.166633 ≤ size N r))
    have hc' := (C86N10.eligible hn ps ((le_div_iff₀ hL).mp (by linarith only [hl',hj'] :
      0.166633 ≤ size N s))).2
    refine ⟨⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),hN,
      fun q hq => (hc q hq).mul_left (hc' q hq)⟩,?_⟩
    change log ((r*s:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero),hd]
    linarith only [(div_lt_iff₀ hL).mp hu,(div_lt_iff₀ hL).mp hu']
  exact ⟨fun m hm => (both m hm).1,fun m hm => (both m hm).2⟩

private theorem harmonic (hn : threshold ≤ N) (hi : 338 ≤ i) :
    (∑ r ∈ slice N i, (r:ℝ)⁻¹) ≤ 1.00000001 / i := by
  have hi' : (338:ℝ) ≤ i := by exact_mod_cast hi
  have hx := C86N10.harm (S:=slice N i) hn
    (show 0.01 ≤ (i:ℝ)/2000 by linarith only [hi'])
    (show (i:ℝ)/2000 ≤ ((i:ℝ)+1)/2000 by linarith) (by
      intro r hr
      obtain ⟨pr,hl,hu⟩ := facts hn hr
      exact ⟨pr,hl,hu.le⟩)
  refine hx.trans ?_
  rw [div_le_div_iff₀ (by linarith only [hi']) (by linarith only [hi'])]
  nlinarith only [hi']

private theorem img (S : Finset (ℕ × ℕ)) :
    (∑ m ∈ S.image (fun u => (u.1*u.2:ℕ)), (m:ℝ)⁻¹) ≤ ∑ u ∈ S, ((u.1*u.2:ℕ):ℝ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [image_insert,sum_insert hx]
    by_cases ht : x.1*x.2 ∈ S.image (fun u => u.1*u.2)
    · rw [insert_eq_of_mem ht]
      exact ih.trans (le_add_of_nonneg_left (by positivity))
    rw [sum_insert ht]
    exact add_le_add le_rfl ih

theorem product_mass (hn : threshold ≤ N) (h : valid i j) :
    (∑ m ∈ products N i j, (m:ℝ)⁻¹) ≤ (1.00000001 / i) * (1.00000001 / j) := by
  have hs := indices h
  refine le_trans ?_ (mul_le_mul (harmonic hn hs.1) (harmonic hn hs.2.1)
    (sum_nonneg fun _ _ => by positivity) (by positivity))
  rw [sum_mul]; simp only [mul_sum]; rw [← sum_product']
  unfold products
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)) ?_
  refine le_trans (img _) ?_
  refine sum_le_sum fun u _ => ?_
  simp [Nat.cast_mul,mul_inv_rev,mul_comm]

#print axioms product_mass
def panel (N i j : ℕ) := range (z N+1) ∪
  (largeSurvivors N (products N i j)).image (fun t => N-t.1*t.2)

private theorem bounds (h : valid i j) : 0 < i * j * depth i j ∧
    i * j * depth i j ≤ 8000000000 := by
  obtain ⟨hi,hj,hd,_⟩ := indices h
  unfold valid at h
  exact ⟨by have : 0 < i := by omega
            have : 0 < j := by omega
            have : 0 < depth i j := by omega
            positivity,
    Nat.mul_le_mul (Nat.mul_le_mul (by omega : i ≤ 2000) (by omega : j ≤ 2000))
      (by unfold depth; omega : depth i j ≤ 2000)⟩

theorem panel_bound (hn : threshold ≤ N) (he : Even N) (h : valid i j) :
    ((panel N i j).card:ℝ) ≤ 16006 / ((i:ℝ)*j*depth i j) * H N := by
  have hc := (card_union_le (range (z N+1))
    ((largeSurvivors N (products N i j)).image (fun t => N-t.1*t.2))).trans
      (Nat.add_le_add (card_range _).le card_image_le)
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hc'
  obtain ⟨hs,hl⟩ := ready hn h
  have hp := P13.hpos (above hn)
  obtain ⟨hi,hj,hd,_⟩ := indices h
  have hu := switch_height hn he hs hd hl
  have hx := mul_le_mul_of_nonneg_left (product_mass hn h)
    (show 0 ≤ 16004 / (depth i j:ℝ) * H N by positivity)
  have hi0 : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
  have hj0 : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0 : 0 < (depth i j:ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℝ := (i:ℝ)*j*depth i j
  have hm : 0 < m := by unfold m; positivity
  have hm' : m ≤ 8000000000 := by unfold m; exact_mod_cast (bounds h).2
  have hz : 0 ≤ H N / m := by positivity
  have hz' : H N ≤ 8000000000 * (H N / m) := by
    simpa only [mul_div_cancel₀ _ hm.ne'] using mul_le_mul_of_nonneg_right hm' hz
  rw [show 16004 / (depth i j:ℝ) * H N * (1.00000001 / i * (1.00000001 / j)) =
    (16004 * 1.00000001^2) * (H N / m) by unfold m; ring] at hx
  unfold panel
  rw [show 16006 / ((i:ℝ)*j*depth i j) * H N = 16006 * (H N / m) by unfold m; ring]
  linarith only [hc',hu,hx,Product86.cutoff_small hn,hz,hz']

def debit (t : Bool) (N i j p : ℕ) : ℝ :=
  if valid i j then if p ∈ panel N i j then (units t i j:ℝ)/10^6 else 0 else 0

theorem debit_nn (t : Bool) (N i j p : ℕ) : 0 ≤ debit t N i j p := by
  unfold debit
  split_ifs <;> positivity

theorem debit_price (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (t : Bool) (i j : ℕ) :
    (∑ p ∈ S, debit t N i j p) ≤ (cents t i j:ℝ) * (H N / 10^12) := by
  have hp := P13.hpos (above hn)
  by_cases h : valid i j
  · simp only [debit,ite_eq_left h,← sum_filter,sum_const,nsmul_eq_mul]
    have hc : ((S.filter (· ∈ panel N i j)).card:ℝ) ≤ ((panel N i j).card:ℝ) :=
      Nat.cast_le.mpr (card_le_card (fun _ hu => (mem_filter.mp hu).2))
    refine (mul_le_mul_of_nonneg_right (hc.trans (panel_bound hn he h)) (by positivity :
      0 ≤ (units t i j:ℝ)/10^6)).trans ?_
    have hr : 16006000000 * units t i j < i*j*depth i j * cents t i j := by
      rw [cents,ite_eq_left h.2.2]
      exact Nat.lt_mul_div_succ _ (bounds h).1
    have ht : 16006000000 * (units t i j:ℝ) ≤ (i:ℝ)*j*depth i j * (cents t i j:ℝ) := by
      exact_mod_cast hr.le
    have hd : 0 < (i:ℝ)*j*depth i j := by exact_mod_cast (bounds h).1
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right ht hp.le]
  simp only [debit,ite_eq_right h,sum_const_zero]
  positivity

#print axioms debit_price

def loadAt (t : Bool) (N p : ℕ) : ℝ :=
  ∑ i ∈ range 251, ∑ j ∈ range 493, debit t N (338+i) (338+j) p

theorem grid_price (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (t : Bool) :
    ∑ p ∈ S, loadAt t N p ≤ (total t:ℝ) * (H N / 10^12) := by
  unfold total loadAt
  simp only [accum_eq,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => debit_price hn he _ _ _ _

theorem load_ge (t : Bool) (h : valid i j) (hp : p ∈ panel N i j) :
    (units t i j:ℝ)/10^6 ≤ loadAt t N p := by
  have hu : j < 831 := by unfold valid at h; omega
  have hi : i-338 ∈ range 251 := mem_range.mpr (by unfold valid at h; omega)
  have hj : j-338 ∈ range 493 := mem_range.mpr (by unfold valid at h; omega)
  have h1 := (indices h).1
  have h2 := (indices h).2.1
  unfold loadAt
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => debit_nn _ _ _ _ _) hi)
  refine le_trans ?_ (single_le_sum (fun _ _ => debit_nn _ _ _ _ _) hj)
  rw [Nat.add_sub_of_le h1,Nat.add_sub_of_le h2,debit,ite_eq_left h,ite_eq_left hp]

/-- Total fee before the high tickets and positive part after payment. -/
def expense (t : Bool) (N p : ℕ) : ℝ :=
  if t then max 0 (C86N11.remAt N p) else adjusted N p

private theorem sub_le (a b : ℕ) : (a:ℝ) - b ≤ ((a-b:ℕ):ℝ) := by
  by_cases h : b ≤ a
  · exact (Nat.cast_sub h).symm.le
  rw [tsub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  exact sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h))

private theorem row_gross (hn : threshold ≤ N) (hp : p ∈ A79N07.bare N)
    (eq : adjusted N p = Balance78.weight N p) (hr : r ∈ (N-p).primeFactors)
    (hs : s ∈ (N-p).primeFactors) (hne : r ≠ s)
    (hu : size N r < ((i:ℝ)+1)/2000) (hv : size N s < ((j:ℝ)+1)/2000) :
    adjusted N p ≤ (gross i j:ℝ)/10^6 := by
  have hw := Article169.A79N07.bare_le hn hp
  have hc := sum_le_sum_of_subset_of_nonneg (f:=Base57.pay N)
    (show ({r,s} : Finset ℕ) ⊆ (N-p).primeFactors from
      insert_subset hr (singleton_subset_iff.mpr hs)) (fun _ _ _ => BG01.pay_nonneg _ _)
  rw [sum_pair hne] at hc
  unfold Base57.score Base57.cost at hw
  have hx : 0.2945 - size N r ≤ Base57.pay N r := le_max_right _ _
  have hy : 0.2945 - size N s ≤ Base57.pay N s := le_max_right _ _
  have he : ((294500 - 500*(j+1):ℕ):ℝ) ≤ 10^6 * Base57.pay N s := by
    by_cases hj : 500*(j+1) ≤ 294500
    · rw [Nat.cast_sub hj]; push_cast
      linarith only [hy,hv]
    rw [tsub_eq_zero_of_le (le_of_not_ge hj),Nat.cast_zero]
    exact mul_nonneg (by norm_num) (BG01.pay_nonneg _ _)
  have h1 := sub_le (500*(i+1)) 116500
  have h2 := sub_le (500*(i+1)-116500) (294500-500*(j+1))
  have h3 : (500:ℝ) * ((i:ℝ)+1) - 116500 - ((294500-500*(j+1):ℕ):ℝ) ≤ gross i j := by
    unfold gross
    push_cast at h1
    linarith only [h1,h2]
  linarith only [hw,hc,hx,hu,he,h3,eq]

private theorem ticket_lower {x : ℝ} (hx : 0.2945 ≤ x) (hu : x ≤ (j:ℝ)/2000) :
    (rebate j:ℝ)/10^6 ≤ B76N01.ticket (178/107) x := by
  unfold B76N01.ticket Base57.y rebate
  rw [max_eq_left (sub_nonpos.mpr hx)]
  by_cases hj : 832*j ≤ 613850
  · rw [Nat.cast_sub hj]; push_cast
    refine le_max_of_le_right ?_
    linarith only [hu,Nat.cast_nonneg (α:=ℝ) j]
  rw [tsub_eq_zero_of_le (le_of_not_ge hj),Nat.cast_zero,zero_div]
  exact le_max_left _ _

private theorem row_ticket (hn : threshold ≤ N) (hp : p ∈ core N 0.16935)
    (h : valid i j) (hr : r ∈ (N-p).primeFactors)
    (hs : s ∈ (N-p).primeFactors) (hne : r ≠ s)
    (hl : (i:ℝ)/2000 ≤ size N r) (hl' : (j:ℝ)/2000 ≤ size N s)
    (hu : size N r < 0.2945) (hv : size N s < ((j:ℝ)+1)/2000)
    (hb : size N r + 2 * size N s < 1) :
    (paymentAt i j:ℝ)/10^6 ≤ A79N07.high N p := by
  obtain ⟨_,_,hc,hd,he,_⟩ := C86N10.facts hn hp
  obtain ⟨u,hu',hne'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r,s}:Finset ℕ).card < (N-p).primeFactors.card by rw [card_pair hne,hc]; decide)
  have eq : (N-p).primeFactors = insert u {r,s} := by
    refine (eq_of_subset_of_card_le (insert_subset hu' (insert_subset hr (singleton_subset_iff.mpr hs))) ?_).symm
    rw [card_insert_of_notMem hne',card_pair hne,hc]
  rw [eq,sum_insert hne',sum_pair hne] at hd he
  have hu0 : 0.2945 ≤ size N u := by linarith only [hd,hu,hb]
  have hu1 : size N u ≤ ((2000 - (i+j) : ℕ):ℝ)/2000 := by
    rw [Nat.cast_sub (by unfold valid at h; omega)]
    push_cast
    linarith only [hl,hl',he]
  rw [A79N07.high,B76N01.paid,eq,sum_insert hne',sum_pair hne,
    ite_eq_left hu0,ite_eq_right (not_le.mpr hu),zero_add,paymentAt,Nat.cast_add,add_div,add_comm]
  refine add_le_add (ticket_lower hu0 hu1) ?_
  by_cases hj : 589 ≤ j
  · have h1 : (589:ℝ) ≤ j := by exact_mod_cast hj
    have h2 : 0.2945 ≤ size N s := by linarith only [h1,hl']
    rw [ite_eq_left hj,ite_eq_left h2]
    exact ticket_lower h2 (by push_cast; exact hv.le)
  rw [ite_eq_right hj,Nat.cast_zero,zero_div]
  exact ite_nonneg (le_max_left _ _) le_rfl

#print axioms row_ticket

def blank (N : ℕ) := (Panel87.remaining N).filter fun p => Base60.b N p = 0
def marked (N : ℕ) := (B86N11.thin N).filter fun p => Base60.b N p = 1

theorem blank_geometry (hn : threshold ≤ N) (hp : p ∈ blank N) :
    p ∈ core N 0.16935 ∧ p ∈ A79N07.bare N ∧
    (∃ r ∈ (N-p).primeFactors, size N r < 0.2945) ∧
    ∀ q ∈ (N-p).primeFactors, size N q < 0.55 := by
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hu,h⟩ := Panel87.shape hn hp
  obtain ⟨_,h3,hmin,hr,hq⟩ := h.resolve_right (fun h => by omega)
  have ht : p ∈ B86N11.thin N := mem_filter.mpr ⟨hl,by omega⟩
  refine ⟨mem_filter.mpr ⟨ht,hb,?_⟩,mem_filter.mpr ⟨mem_filter.mpr
    ⟨(C86N11.row hn ht).1,h3⟩,hb⟩,hr,hq⟩
  intro r h
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
  have hn0 := Nat.minFac_pos (N-p)
  have he := Nat.minFac_le_of_dvd pr.two_le hd
  exact hmin.trans (div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hn0)
    (by exact_mod_cast he)) (log_natCast_nonneg N))

private theorem locate {x y : ℝ} (hx : 0.16935 ≤ x) (hx' : x < 0.2945)
    (hxy : x ≤ y) (hl : 0.4499999 < x+y) (hu : x+2*y < 1) :
    ∃ i j : ℕ, valid i j ∧ (i:ℝ)/2000 ≤ x ∧ x < ((i:ℝ)+1)/2000 ∧
      (j:ℝ)/2000 ≤ y ∧ y < ((j:ℝ)+1)/2000 := by
  let i := ⌊2000*x⌋₊
  let j := ⌊2000*y⌋₊
  have hi : (i:ℝ) ≤ 2000*x := Nat.floor_le (by linarith)
  have hj : (j:ℝ) ≤ 2000*y := Nat.floor_le (by linarith)
  have ui : 2000*x < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have uj : 2000*y < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨i,j,?_,by linarith,by linarith,by linarith,by linarith⟩
  have ha : 337 < i := by exact_mod_cast (show (337:ℝ) < i by linarith)
  have h1 : 338 ≤ i := by omega
  have h2 : i < 589 := by exact_mod_cast (show (i:ℝ) < 589 by linarith)
  have h3 : i ≤ j := Nat.floor_mono (by linarith : 2000*x ≤ 2000*y)
  have h4 : 899 < i+j+2 := by exact_mod_cast (show (899:ℝ) < i+j+2 by linarith)
  have h5 : i+2*j < 2000 := by exact_mod_cast (show (i:ℝ)+2*j < 2000 by linarith)
  exact ⟨h1,by omega,h3,by omega,h5⟩

private theorem panel_mem (hn : threshold ≤ N) (hp : p ∈ core N 0.16935) {q : ℕ}
    (pr : r.Prime) (ps : s.Prime) (pq : q.Prime)
    (hrs : size N r ≤ size N s) (hsq : size N s ≤ size N q)
    (hl : 0.9999999 < size N r + size N s + size N q) (heq : r*s*q = N-p)
    (hr : r ∈ slice N i) (hs : s ∈ slice N j) : p ∈ panel N i j := by
  by_cases hz : p ≤ z N
  · exact mem_union_left _ (mem_range.mpr (by omega))
  obtain ⟨hm,pp⟩ := mem_filter.mp (C86N10.facts hn hp).1
  have hil := mem_range.mp hm
  have hm' : r*s ≤ N := (Nat.le_mul_of_pos_right _ pq.pos).trans (heq.le.trans (Nat.sub_le _ _))
  have hq' : q < N := lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.pos ps.pos)).trans heq.le)
    (Nat.sub_lt (pp.pos.trans hil) pp.pos)
  have hq : q ∈ big N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hq',pq⟩,
    (lt_div_iff₀ (show 0 < log N by linarith only [Grid80.tall hn])).mp
      (show 0.33333329 < size N q by linarith only [hl,hrs,hsq])⟩
  have hm : r*s ∈ products N i j := mem_filter.mpr
    ⟨mem_image.mpr ⟨(r,s),mem_product.mpr ⟨hr,hs⟩,rfl⟩,hm'⟩
  have eq : N-r*s*q = p := by omega
  refine mem_union_right _ (mem_image.mpr ⟨(r*s,q),?_,eq⟩)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hm,hq⟩,
    heq.le.trans (Nat.sub_le _ _)⟩,show (N-r*s*q).Prime by rwa [eq]⟩,
    show z N < N-r*s*q by omega⟩

theorem pointwise (hn : threshold ≤ N) (hp : p ∈ blank N) (t : Bool) :
    expense t N p ≤ loadAt t N p := by
  obtain ⟨hc,hbare,⟨u,hu,hu'⟩,hmax⟩ := blank_geometry hn hp
  obtain ⟨r,s,q,pr,ps,pq,ha,hrs,hsq,hl,hb,heq,hmin,hr,hs,hne⟩ := C86N10.triple hn hc
  have hx := (hmin u hu).trans_lt hu'
  have hq : q ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨pq,heq ▸ (dvd_mul_left q (r*s)),by rw [← heq]; exact (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos).ne'⟩
  have hbot : 0.4499999 < size N r + size N s := by linarith only [hl,hmax q hq]
  have htop : size N r + 2*size N s < 1 := by linarith only [hb,hsq]
  obtain ⟨i,j,hij,hi,hi',hj,hj'⟩ := locate ha hx hrs hbot htop
  have hm := panel_mem hn hc pr ps pq hrs hsq hl heq
    (show r ∈ slice N i from Article169.Next75A03.mem_interval hn pr hi hi')
    (show s ∈ slice N j from Article169.Next75A03.mem_interval hn ps hj hj')
  have hprice := row_gross hn hbare (C86N11.row hn (mem_filter.mp hc).1).2.2.2.2 hr hs hne hi' hj'
  refine le_trans ?_ (load_ge t hij hm)
  cases t
  · exact hprice
  have ht := row_ticket hn hc hij hr hs hne hi hj hx hj' htop
  change max 0 (adjusted N p - A79N07.high N p) ≤ ((gross i j - paymentAt i j:ℕ):ℝ)/10^6
  refine max_le (by positivity) ?_
  linarith only [sub_le (gross i j) (paymentAt i j),ht,hprice]

theorem triangle (hn : threshold ≤ N) (he : Even N) (t : Bool) :
    ∑ p ∈ blank N, expense t N p ≤ (total t:ℝ) * (H N / 10^12) :=
  (sum_le_sum fun _ hp => pointwise hn hp t).trans (grid_price hn he _ t)

theorem gross_bound (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (blank N) ≤ 0.40191647 * H N := by
  have h : Cut87.bill N (blank N) ≤ (total false:ℝ) * (H N / 10^12) := triangle hn he false
  have hc : (total false:ℝ) ≤ 401916470000 := by exact_mod_cast exact_gross
  linarith only [h,mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le]

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ blank N, max 0 (C86N11.remAt N p)) ≤ 0.26950123 * H N := by
  have h : (∑ p ∈ blank N, max 0 (C86N11.remAt N p)) ≤ (total true:ℝ) * (H N / 10^12) :=
    triangle hn he true
  have hc : (total true:ℝ) ≤ 269501230000 := by exact_mod_cast exact_tail
  linarith only [h,mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le]

#print axioms gross_bound
#print axioms tail_bound

/-! Transfer the residual price to the whole unmarked peak problem.
The four coverings may overlap, so only positive parts are used. -/
def zeroTail (N : ℕ) := (C86N11.pending N).filter fun p => Base60.b N p = 0
def peakRest (N : ℕ) := ∑ p ∈ C86N11.pending N \ zeroTail N, C86N11.remAt N p
def corner (N : ℕ) := C86N05.part N (C86N05.node 39000)
def edge (N : ℕ) := C86N01.first N 0.16675 0.16935
def posBill (N : ℕ) (S : Finset ℕ) := ∑ p ∈ S, max 0 (C86N11.remAt N p)

theorem covered (hn : threshold ≤ N) :
    zeroTail N ⊆ blank N ∪ C86N02.single N ∪ corner N ∪ edge N := by
  intro p hp
  obtain ⟨ht,hb⟩ := mem_filter.mp hp
  have he := (mem_filter.mp ht).1
  by_cases hx : p ∈ edge N
  · exact mem_union_right _ hx
  refine mem_union_left _ ?_
  by_cases hy : p ∈ corner N
  · exact mem_union_right _ hy
  refine mem_union_left _ ?_
  by_cases hz : p ∈ C86N02.single N
  · exact mem_union_right _ hz
  refine mem_union_left _ (mem_filter.mpr ⟨?_,hb⟩)
  have hpeak : p ∉ C86N04.peak N := by
    intro h
    exact Nat.zero_ne_one (hb.symm.trans (mem_filter.mp (mem_filter.mp h).1).2.1)
  have hc : p ∉ core N 0.2945 := by
    intro h
    obtain ⟨r,hr⟩ := card_pos.mp (C86N11.bare_tail hn ht hb).2
    exact (mem_filter.mp hr).2.not_ge ((mem_filter.mp h).2.2 r (mem_filter.mp hr).1)
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hz⟩,hy⟩,hpeak⟩,hx⟩,hc⟩

private theorem pos_union (N : ℕ) (S T : Finset ℕ) :
    posBill N (S ∪ T) ≤ posBill N S + posBill N T := by
  unfold posBill
  exact (le_add_of_nonneg_right (sum_nonneg (s:=S ∩ T) (f:=fun p => max 0 (C86N11.remAt N p))
    fun _ _ => le_max_left _ _)).trans (sum_union_inter (s₁:=S) (s₂:=T) (f:=fun p => max 0 (C86N11.remAt N p))).le

private theorem pos_le {S : Finset ℕ} (hs : S ⊆ B86N11.thin N) :
    posBill N S ≤ Cut87.bill N S := by
  exact sum_le_sum fun p hp => max_le (mem_filter.mp (mem_filter.mp (hs hp)).1).2.le
    (sub_le_self _ (Article169.A79N07.high_nn N p))

theorem corner_bound (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (corner N) ≤ 0.0125428218864 * H N := by
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  change C86N05.total N (C86N05.node 39000) ≤ _
  rw [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]]
  norm_num
  exact h

theorem zero_tail_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ zeroTail N, C86N11.remAt N p) + C86N02.saved N ≤
      0.3754266658864 * H N := by
  have h0 : (∑ p ∈ zeroTail N, C86N11.remAt N p) ≤
      posBill N (blank N ∪ C86N02.single N ∪ corner N ∪ edge N) :=
    (sum_le_sum fun _ _ => le_max_right (0:ℝ) _).trans
      (sum_le_sum_of_subset_of_nonneg (covered hn) fun _ _ _ => le_max_left _ _)
  have h1 : posBill N (blank N) ≤ 0.26950123 * H N := tail_bound hn he
  have h2 : posBill N (C86N02.single N) + C86N02.saved N ≤ 0.08314 * H N :=
    (add_le_add (pos_le (filter_subset _ _)) le_rfl).trans (C86N02.single_upper hn he)
  have h3 : posBill N (corner N) ≤ 0.0125428218864 * H N :=
    (pos_le (filter_subset _ _)).trans (corner_bound hn he)
  have h4 : posBill N (edge N) ≤ 0.010242614 * H N :=
    (pos_le (Subset.trans (filter_subset _ _) (filter_subset _ _))).trans (C86N01.first_paid hn he)
  linarith only [h0,h1,h2,h3,h4,pos_union N (blank N) (C86N02.single N),
    pos_union N (blank N ∪ C86N02.single N) (corner N),
    pos_union N (blank N ∪ C86N02.single N ∪ corner N) (edge N)]

theorem residual_price (hn : threshold ≤ N) (he : Even N) :
    C86N11.residual N + C86N02.saved N ≤ peakRest N + 0.3754266658864 * H N := by
  have hs : zeroTail N ⊆ C86N11.pending N := filter_subset _ _
  rw [C86N11.residual,← sum_sdiff hs,peakRest,add_assoc]
  exact add_le_add le_rfl (zero_tail_price hn he)

theorem peak_price (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N + C86N11.back N + C86N02.saved N ≤ peakRest N + 0.6981826658864 * H N := by
  linarith only [C86N11.settle hn,C86N11.Peak.price hn he,residual_price hn he]

open private Article169.A81N07.small_price from A81N07
open private Article169.A86N11.errors from A86N11
open A81N07 (stage u)

theorem marked_one (hn : threshold ≤ N) (hp : p ∈ marked N) :
    p ∈ B86N11.thin N ∧ Base60.b N p = 1 ∧ adjusted N p ≤ 0.178 := by
  obtain ⟨ht,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hs⟩ := mem_filter.mp ht
  have hu : u N p = 0 := by omega
  refine ⟨ht,hb,?_⟩
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  rcases (A85N11.active hn hf ha).2 with h|h|h
  · rw [h.2]
    have he : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
    have ht := Article169.A81N07.small_price hn hf
    rw [hu, Nat.cast_zero] at ht
    unfold Balance78.weight
    linarith only [he,ht]
  · simpa [hu] using h.2.2
  linarith only [h.2.2]

theorem marked_bound (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (marked N) + 0.178 * C86N11.missing N ≤ 0.509083916 * H N := by
  have hs : B86N11.thin N ⊆ stage N := fun _ hp => (C86N11.row hn hp).2.2.1
  have ht : marked N ⊆ B86N11.thin N := fun _ hp => (marked_one hn hp).1
  have hp : Cut87.bill N (marked N) ≤ 0.178 * ∑ p ∈ B86N11.thin N, (Base60.b N p:ℝ) := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => by positivity)
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,hb,ha⟩ := marked_one hn hp
    rwa [hb,Nat.cast_one,mul_one]
  have ha := C86N11.Side.count hn he
  rw [← sum_sdiff hs] at ha
  unfold C86N11.missing
  linarith only [hp,ha,P13.hpos (above hn)]

theorem panel_price (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Panel87.credit N + 0.178 * C86N11.missing N ≤ 0.911000386 * H N := by
  have hs : blank N ⊆ Panel87.remaining N := filter_subset _ _
  have hsub : Panel87.remaining N \ blank N ⊆ marked N := by
    intro p hp
    obtain ⟨hp,hx⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hu,h⟩ := Panel87.shape hn hp
    have hb := (h.resolve_left (fun h => hx (mem_filter.mpr ⟨hp,h.1⟩))).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb⟩
  have hx : Cut87.bill N (Panel87.remaining N) ≤
      Cut87.bill N (marked N) + Cut87.bill N (blank N) := by
    unfold Cut87.bill
    rw [← sum_sdiff hs]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg hsub
      fun p hp _ => (mem_filter.mp (mem_filter.mp (marked_one hn hp).1).1).2.le) le_rfl
  unfold Close87.net
  linarith only [hx,gross_bound hn he,marked_bound hn he]

theorem net_bound (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Panel87.credit N ≤ 0.908530654 * H N := by
  linarith only [panel_price hn he,C86N11.missing_incidence hn,(Article169.A86N11.errors hn he).2,
    P13.hpos (above hn)]

#print axioms zero_tail_price
#print axioms peak_price
#print axioms net_bound

/-- Full charge on level one is counted only once; in particular the
four-factor peak is already included in the one-mark estimate. -/
theorem left_charge (hn : threshold ≤ N) (he : Even N) :
    C86N02.rest N + 0.178 * C86N11.missing N ≤ 0.9895088218864 * H N := by
  let A := Cut87.plain N \ marked N
  let B := A \ corner N
  let C := B \ edge N
  have ha : C86N02.rest N ≤ Cut87.bill N A + Cut87.bill N (marked N) :=
    Cut87.cut N (Cut87.plain N) (marked N) (filter_subset _ _)
  have hb : Cut87.bill N A ≤ Cut87.bill N B + Cut87.bill N (corner N) :=
    Cut87.cut N A (corner N) (filter_subset _ _)
  have hc : Cut87.bill N B ≤ Cut87.bill N C + Cut87.bill N (edge N) :=
    Cut87.cut N B (edge N) (Subset.trans (filter_subset _ _) (filter_subset _ _))
  have hd := Cut87.cut N C (core N 0.2945) (filter_subset _ _)
  have hs : C \ core N 0.2945 ⊆ blank N := by
    intro p hp
    obtain ⟨hc,hcore⟩ := mem_sdiff.mp hp
    obtain ⟨hb,hedge⟩ := mem_sdiff.mp hc
    obtain ⟨ha,hy⟩ := mem_sdiff.mp hb
    obtain ⟨hp,hx⟩ := mem_sdiff.mp ha
    have ht : p ∈ B86N11.thin N := (mem_sdiff.mp hp).1
    have hu := (mem_filter.mp ht).2
    have hz : Base60.b N p = 0 := by
      by_contra hn'
      exact hx (mem_filter.mpr ⟨ht,by omega⟩)
    have hpeak : p ∉ C86N04.peak N := fun h =>
      Nat.zero_ne_one (hz.symm.trans (mem_filter.mp (mem_filter.mp h).1).2.1)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hp,hy⟩,hpeak⟩,hedge⟩,hcore⟩,hz⟩
  have ht : Cut87.bill N (C \ core N 0.2945) ≤ Cut87.bill N (blank N) :=
    sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  have he' : Cut87.bill N (edge N) ≤ 0.010242614 * H N := C86N01.first_paid hn he
  have hf : Cut87.bill N (core N 0.2945) ≤ 0.055723 * H N := C86N10.closed_slice hn he
  linarith only [ha,hb,hc,hd,ht,he',hf,corner_bound hn he,marked_bound hn he,gross_bound hn he]

/- A side label and seven middle labels cannot occur together. -/
open private Article169.B76N16.sizes Article169.B76N16.Y Article169.B76N16.sides
  Article169.B76N16.d5 Article169.B76N16.limits from B76N16
open private Article169.A76N16.hit Article169.A76N16.sides Article169.A76N16.d12
  Article169.A76N16.d34 from A76N16
open private Article169.Next75A18.limits from Next75A18

private theorem six (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hb : 0 < Base60.b N p) : u N p ≤ 6 := by
  have hw := Article169.B76N16.sizes hn hp
  have ha : 0 ≤ ∑ q ∈ Anchor57.start N p, size N q :=
    sum_nonneg fun _ _ => div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  have ho : 0.105 * Base60.b N p ≤ ∑ q ∈ Base60.off N p, size N q := by
    rw [BQ01.card hp,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    exact (Article169.B76N16.limits
      (show q ∈ Article169.B76N16.sides N p from mem_union_left _ (mem_union_left _ hq))).1
  have ht (i : ℕ) (hi : i ∈ Ico 3 6) : 0.1345 * BQ16.countAt N p i ≤
      ∑ q ∈ Article169.A76N16.hit N p i, size N q := by
    change (0.1345:ℝ) * ((Article169.A76N16.hit N p i).card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hl := (Article169.Next75A18.limits hn (by omega : i < 16) (mem_filter.mp hq).1).1
    interval_cases i <;> norm_num [Range52.edge,Tables.edges,List.getD] at hl <;> linarith
  rw [Article169.B76N16.Y,Article169.B76N16.sides,sum_union (Article169.B76N16.d5 N p),
    Article169.A76N16.sides,sum_union (Article169.A76N16.d12 N p),sum_union (Article169.A76N16.d34 N p)] at hw
  by_contra hh
  have hu : (7:ℝ) ≤ u N p := by exact_mod_cast (show 7 ≤ u N p by omega)
  have h1 : (1:ℝ) ≤ Base60.b N p := by exact_mod_cast (show 1 ≤ Base60.b N p by omega)
  unfold u at hu
  push_cast at hu
  linarith only [ha,hw,ho,hu,h1,ht 3 (by decide),ht 4 (by decide),ht 5 (by decide)]

theorem missing_lower (hn : threshold ≤ N) (he : Even N) :
    0.152623892814 * H N ≤ 6 * C86N11.missing N := by
  refine (Article169.A86N11.errors hn he).2.trans ?_
  have ht : B86N11.thin N ⊆ stage N := fun _ hp => (C86N11.row hn hp).2.2.1
  have hz : (∑ p ∈ B86N11.thin N, A81N07.hits N p) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have h := (mem_filter.mp hp).2
    rcases (show Base60.b N p = 0 ∨ u N p = 0 by omega) with h|h <;> simp [A81N07.hits,h]
  rw [A81N07.actual,← sum_sdiff ht,hz,add_zero,C86N11.missing,mul_sum]
  refine sum_le_sum fun p hp => ?_
  by_cases hb : Base60.b N p = 0
  · simp [A81N07.hits,hb]
  have hx := six hn (mem_filter.mp (mem_sdiff.mp hp).1).1 (Nat.pos_of_ne_zero hb)
  rw [A81N07.hits,mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (Nat.cast_nonneg _)

theorem net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Panel87.credit N ≤ 0.906472544 * H N := by
  linarith only [panel_price hn he,missing_lower hn he,P13.hpos (above hn)]

theorem left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Panel87.credit N ≤ 0.984980979733 * H N := by
  unfold Close87.left
  linarith only [left_charge hn he,missing_lower hn he,P13.hpos (above hn)]

theorem thinNet (hn : threshold ≤ N) (he : Even N) :
    Balance87.thinNet N + B86N11.refund N + Balance87.credit N + C86N02.saved N ≤
      1.068120979733 * H N := by
  have h : C86N02.rest N + C86N02.bill N = B86N11.due N := sum_sdiff (filter_subset _ _)
  have hl := left hn he
  unfold Close87.left at hl
  unfold Balance87.thinNet
  linarith only [hl,h,C86N02.single_upper hn he]

#print axioms net
#print axioms left
#print axioms thinNet
end Article169.A88N06
