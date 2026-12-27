import Chen89
import C89N08
import A88N10

/-! R90 A15. Bandwise switching for the positive part of C89N08.
The smaller factors can coincide. The first one may lie as low as N^0.043. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A90N15
open Finset Real
open C89N08 (label edges tags units kept value tripleAt triples)
open Shift89 (restrict)
open A88N05 (outputs region abovePrimes)
open V04 (size)
open C86N05 (strip W)
variable {N m p r s t i j k : ℕ}

/-- Integer majorant, retaining the first two labels exactly. -/
def cents (i j : ℕ) : ℕ := (units [i,j,12]).toNat

set_option maxHeartbeats 80000000 in
theorem table : ∀ i ∈ range 13, ∀ j ∈ range 13, ∀ k ∈ range 13,
    i ≤ j → j ≤ k → 0 < units [i,j,k] →
      7 ≤ j ∧ (i ≤ 2 → j = 12) ∧ units [i,j,k] ≤ (cents i j : ℤ) := by
  decide +kernel

theorem large043 (hn : threshold ≤ N) (pr : r.Prime) (hr : 0.043 ≤ size N r) :
    log N ^ 6 ≤ (r:ℝ)-1 := by
  have hl : 10^20 ≤ log N := by linarith only [Grid80.tall hn]
  have hl0 : 0 < log N := by linarith
  have h1 := one_le_pow₀ (show 1 ≤ log N by linarith) (n:=6)
  have he : (0.043*log N)^7 / (Nat.factorial 7:ℝ) ≤ r :=
    (pow_div_factorial_le_exp _ (by positivity) 7).trans
      ((exp_le_exp.mpr ((le_div_iff₀ hl0).mp hr)).trans_eq
        (exp_log (Nat.cast_pos.mpr pr.pos)))
  norm_num [Nat.factorial] at he
  linarith only [he,h1,mul_le_mul_of_nonneg_right hl (pow_nonneg hl0.le 6)]

theorem tagged043 (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (hr : 0.043 ≤ size N r) (hs : 0.18 ≤ size N s) : Switch88.Tagged N (r*s) := by
  refine ⟨r,fun p hp hd => ?_⟩
  have pp := Sift.is_prime N _ p hp
  rcases pp.dvd_mul.mp hd with h|h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    exact ⟨rfl,large043 hn pr hr⟩
  have ht : size N p < 0.166633 := (mem_filter.mp hp).2.1
  rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp h] at ht
  linarith only [ht,hs]

theorem enter043 (hn : threshold ≤ N) {S : Finset ℕ} (hp : p ∈ primes N)
    (pr : r.Prime) (ps : s.Prime) (pt : t.Prime)
    (hr : 0.043 ≤ size N r) (hs : 0.18 ≤ size N s) (ht : 0.333332 < size N t)
    (eq : r*s*t = N-p) (hS : r*s ∈ S) :
    p ∈ outputs (restrict S N) (abovePrimes N 0.333332) N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hpN := mem_range.mp (mem_filter.mp hp).1
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hpN)
  have hle := eq.trans_le (Nat.sub_le N p)
  have ht' : (N:ℝ)^(0.333332:ℝ) < t := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pt.pos),log_rpow hN]
    exact (lt_div_iff₀ hl).mp ht
  have htN := (Nat.le_mul_of_pos_left t (Nat.mul_pos pr.pos ps.pos)).trans hle
  have hB : t ∈ abovePrimes N 0.333332 :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le htN),pt,ht'⟩
  have hw : Product85.w N < r := by
    by_contra! h
    have h1 := log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr h)
    linarith only [h1,hl,(le_div_iff₀ hl).mp hr,Product85.w_upper hn]
  have hm : r*s ∈ restrict S N :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨hS,mem_Ioc.mpr ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),
      (Nat.le_mul_of_pos_right _ pt.pos).trans hle⟩⟩,tagged043 hn pr ps hr hs⟩
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(r*s,t),
    mem_filter.mpr ⟨mem_product.mpr ⟨hm,hB⟩,hle⟩,?_⟩,(mem_filter.mp hp).2⟩
  change N-r*s*t = p
  rw [eq,Nat.sub_sub_self hpN.le]


def lastBand (N : ℕ) := abovePrimes N 0.333332
def imagePrimes (N : ℕ) (S : Finset ℕ) :=
  outputs (restrict S N) (lastBand N) N

def price (N : ℕ) (S : Finset ℕ) :=
  Switch88.rate N * (region S (lastBand N) N).card + H N / 10^99

theorem cap (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) :
    ((imagePrimes N S).card : ℝ) ≤ price N S := by
  have hsub : region (restrict S N) (lastBand N) N ⊆ region S (lastBand N) N :=
    filter_subset_filter _ (product_subset_product
      (Subset.trans (filter_subset _ _) inter_subset_left) (Subset.refl _))
  have hb : A88N05.PrimeBand (lastBand N) N := A88N05.band_above hn (by norm_num)
  exact (Shift89.switch_count _ _ hn hb he (Shift89.admissible S N)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
      (Band88.rate_nn N)) le_rfl)

/-- Any finite collection of weighted boxes. Covers may overlap. -/
theorem weighted {ι : Type*} (hn : threshold ≤ N) (he : Even N)
    (I : Finset ι) (S : ι → Finset ℕ) (w : ι → ℝ) (f : ℕ → ℝ)
    (hw : ∀ a ∈ I, 0 ≤ w a)
    (hc : ∀ p ∈ primes N, 0 < f p →
      ∃ a ∈ I, p ∈ imagePrimes N (S a) ∧ f p ≤ w a) :
    ∑ p ∈ primes N, f p ≤ ∑ a ∈ I, w a * price N (S a) := by
  let v (p : ℕ) (a : ι) := if p ∈ imagePrimes N (S a) then w a else 0
  have hv (p : ℕ) (a : ι) (ha : a ∈ I) : 0 ≤ v p a := by
    unfold v
    split
    · exact hw a ha
    exact le_rfl
  have h (p : ℕ) (hp : p ∈ primes N) : f p ≤ ∑ a ∈ I, v p a := by
    by_cases hf : 0 < f p
    · obtain ⟨a,ha,hm,hf'⟩ := hc p hp hf
      exact (show f p ≤ v p a by simpa [v,hm] using hf').trans (single_le_sum (hv p) ha)
    exact (not_lt.mp hf).trans (sum_nonneg (hv p))
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  unfold v
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card
    (show ((primes N).filter fun p => p ∈ imagePrimes N (S a)) ⊆ imagePrimes N (S a)
      from fun _ hp => (mem_filter.mp hp).2))).trans (cap hn he _)) (hw a ha)

lemma filter_le (f g : ℝ → Bool) (h : ∀ a, f a = true → g a = true) (l : List ℝ) :
    (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : f a = true
    · simpa [List.filter_cons,ha,h a ha] using ih
    by_cases hb : g a = true
    · simp [ha,hb]; omega
    simpa [List.filter_cons,ha,hb] using ih

lemma mono_label (h : size N r ≤ size N s) : label N r ≤ label N s := by
  refine min_le_min le_rfl (filter_le _ _ ?_ (edges : List ℝ))
  intro a ha
  simp only [decide_eq_true_eq] at *
  linarith only [ha,h]

lemma label_mem (N r : ℕ) : label N r ∈ range 13 :=
  mem_range.mpr (lt_of_le_of_lt (min_le_left _ _) (by decide : 12 < 13))

lemma below_edge {b : ℕ} (h : 1000 * size N r < b) :
    label N r ≤ ((edges : List ℝ).filter fun a : ℝ => a < (b:ℝ)).length := by
  refine (min_le_right _ _).trans (filter_le _ _ ?_ (edges : List ℝ))
  intro a ha
  simp only [decide_eq_true_eq] at *
  exact lt_of_le_of_lt ha h

lemma middle (hj : 7 ≤ label N s) : 0.21 ≤ size N s := by
  by_contra! h
  have hl := below_edge (N:=N) (r:=s) (b:=210) (by push_cast; linarith)
  norm_num [edges] at hl
  omega

lemma first (hr : size N r < 0.10) : label N r ≤ 2 := by
  have hl := below_edge (N:=N) (r:=r) (b:=100) (by push_cast; linarith)
  norm_num [edges] at hl
  exact hl

lemma last (hs : label N s = 12) : 0.334 ≤ size N s := by
  by_contra! h
  have hl := below_edge (N:=N) (r:=s) (b:=334) (by push_cast; linarith)
  norm_num [edges] at hl
  omega

lemma tags_eq (hf : m.primeFactorsList = [r,s,t])
    (hrs : label N r ≤ label N s) (hst : label N s ≤ label N t) :
    tags N m = [label N r,label N s,label N t] := by
  simp [tags,hf,List.insertionSort,hrs,hst]

def pay (i j : ℕ) : ℝ := (cents i j : ℝ) / 1000000000

structure Witness (N p r s t : ℕ) : Prop where
  pr : r.Prime
  ps : s.Prime
  pt : t.Prime
  eq : r*s*t = N-p
  low : 0.043 ≤ size N r
  index : 7 ≤ label N s
  mid : 0.21 ≤ size N s
  high : 0.333332 < size N t
  order : size N r ≤ size N s
  top : size N r + 2 * size N s ≤ 1
  small : size N r < 0.10 → label N s = 12
  isTiny : (∃ q ∈ (N-p).primeFactorsList, size N q < 0.10) ↔ size N r < 0.10
  fee : tripleAt N (N-p) ≤ pay (label N r) (label N s)

theorem extract (hp : p ∈ primes N) (hf : 0 < tripleAt N (N-p)) :
    ∃ r s t, Witness N p r s t := by
  have hl : (N-p).primeFactorsList.length = 3 := by
    by_contra h
    simp [tripleAt,h] at hf
  have hv : 0 < value N (N-p) := by simpa [tripleAt,hl] using hf
  have hk : kept N (N-p) := by
    by_contra h
    simp [value,h] at hv
  obtain ⟨r,s,t,heq⟩ : ∃ r s t, (N-p).primeFactorsList = [r,s,t] := by
    match h : (N-p).primeFactorsList with
    | [r,s,t] => exact ⟨r,s,t,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [h] at hl
  have hsort := (Nat.primeFactorsList_sorted (N-p)).pairwise
  have ht' := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt (mem_range.mp (mem_filter.mp hp).1))
  rw [heq] at hsort ht'
  have hrs := (List.pairwise_cons.mp hsort).1 s (by simp)
  have hst := (List.pairwise_cons.mp hsort.tail).1 t (by simp)
  have hprod : r*s*t = N-p := by simpa [mul_assoc] using ht'
  have hfac (v : ℕ) (h : v ∈ [r,s,t]) : v ∈ (N-p).primeFactorsList := by rwa [heq]
  have pr := Nat.prime_of_mem_primeFactorsList (hfac r (by simp))
  have ps := Nat.prime_of_mem_primeFactorsList (hfac s (by simp))
  have pt := Nat.prime_of_mem_primeFactorsList (hfac t (by simp))
  have mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : size N a ≤ size N b :=
    div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab))
      (log_natCast_nonneg N)
  have hxy := mono pr.pos hrs
  have hyz := mono ps.pos hst
  have hh : size N (N-p) = size N r + size N s + size N t := by
    have hr0 := pr.pos
    have hs0 := ps.pos
    have ht0 := pt.pos
    rw [← hprod]
    simp only [size,Nat.cast_mul,log_mul (by positivity : (r:ℝ)*s ≠ 0)
      (by positivity : (t:ℝ) ≠ 0),log_mul (by positivity : (r:ℝ) ≠ 0)
      (by positivity : (s:ℝ) ≠ 0),add_div]
  have hu : 0 < units [label N r,label N s,label N t] := by
    rw [value,ite_eq_left hk,tags_eq heq (mono_label hxy) (mono_label hyz),
      lt_div_iff₀ (by norm_num : (0:ℝ) < 1000000000),zero_mul] at hv
    exact_mod_cast hv
  obtain ⟨hj,hs,hb⟩ := table _ (label_mem N r) _ (label_mem N s) _ (label_mem N t)
    (mono_label hxy) (mono_label hyz) hu
  refine ⟨r,s,t,pr,ps,pt,hprod,hk.2.2.2 _ (hfac r (by simp)),hj,middle hj,
    by linarith only [hk.2.1,hh,hxy,hyz],hxy,by linarith only [hk.2.2.1,hh,hyz],
    fun h => hs (first h),?_,?_⟩
  · rw [heq]
    constructor
    · rintro ⟨q,hq,hq'⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;> linarith only [hxy,hyz,hq']
    exact fun h => ⟨r,by simp,h⟩
  rw [tripleAt,ite_eq_left hl,max_eq_left hv.le,value,ite_eq_left hk,
    tags_eq heq (mono_label hxy) (mono_label hyz),pay]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by norm_num)

abbrev Key := ℕ × ℕ
def keys := ((range 13) ×ˢ (range 13)).filter fun a =>
  a.1 ≤ a.2 ∧ 7 ≤ a.2 ∧ 0 < cents a.1 a.2

def pairs (N : ℕ) (a : Key) :=
  ((primes N) ×ˢ (primes N)).filter fun u =>
    label N u.1 = a.1 ∧ label N u.2 = a.2 ∧ 0.043 ≤ size N u.1 ∧
    size N u.1 ≤ size N u.2 ∧ size N u.1 + 2 * size N u.2 ≤ 1

def support (N : ℕ) (a : Key) := (pairs N a).image (fun u => u.1 * u.2)
def cost (N : ℕ) (a : Key) := pay a.1 a.2 * price N (support N a)
def total (N : ℕ) := ∑ a ∈ keys, cost N a

lemma Witness.membership (hp : p ∈ primes N) (h : Witness N p r s t) :
    (r,s) ∈ pairs N (label N r, label N s) := by
  have hm := h.eq.trans_lt (Nat.sub_lt (show N > 0 from
    (Nat.zero_le p).trans_lt (mem_range.mp (mem_filter.mp hp).1)) (mem_filter.mp hp).2.pos)
  have h1 := (Nat.le_mul_of_pos_right _ h.pt.pos).trans_lt hm
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    ((Nat.le_mul_of_pos_right _ h.ps.pos).trans_lt h1),h.pr⟩,mem_filter.mpr
    ⟨mem_range.mpr ((Nat.le_mul_of_pos_left _ h.pr.pos).trans_lt h1),h.ps⟩⟩,
    rfl,rfl,h.low,h.order,h.top⟩

lemma Witness.output (hn : threshold ≤ N) (hp : p ∈ primes N)
    (h : Witness N p r s t) :
    p ∈ imagePrimes N (support N (label N r,label N s)) := by
  exact enter043 hn hp h.pr h.ps h.pt h.low (by linarith only [h.mid]) h.high h.eq
    (mem_image.mpr ⟨(r,s),h.membership hp,rfl⟩)

theorem switch_triples (hn : threshold ≤ N) (he : Even N) : triples N ≤ total N := by
  refine weighted hn he keys (support N) (fun a => pay a.1 a.2)
    (fun p => tripleAt N (N-p)) (fun a _ => by unfold pay; positivity) ?_
  intro p hp hf
  obtain ⟨r,s,t,h⟩ := extract hp hf
  have hpos := lt_of_lt_of_le hf h.fee
  have hc : 0 < cents (label N r) (label N s) := by
    unfold pay at hpos
    exact_mod_cast (div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 1000000000)).mp hpos
  exact ⟨(label N r,label N s),mem_filter.mpr ⟨mem_product.mpr ⟨label_mem _ _,label_mem _ _⟩,
    mono_label h.order,h.index,hc⟩,h.output hn hp,h.fee⟩

theorem switched_loss (hn : threshold ≤ N) (he : Even N) :
    C89N08.switchLoss N ≤ total N - C89N08.switchRate * H N :=
  sub_le_sub (switch_triples hn he) le_rfl


namespace Low
open A88N05 (partners)
open A88N10 (eps W_nn)
variable {a b x y : ℝ}
/- Low-end extension of the first moment from C89N04 and of the
quartic integration scheme in D89N04. The exact second-band cutoff
is 334/1000, and the outer mesh and integer sums are new. -/
open private Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15

private theorem strip_mass_low (hn : threshold ≤ N) (ha : 0.043 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ strip N a b, W N r ≤ b-a+1/10^14 := by
  have hL := log_pos (Article169.BG06.large hn)
  let c := a - 1/log N
  have hc : c * log N = a*log N-1 := by
    unfold c; rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  have h0 : 0 ≤ c * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right ha hL.le,K15.huge hn]
  have hc' : c * log N ≤ b * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right hab hL.le]
  have hsub : strip N a b ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N c := by
    intro p hp
    obtain ⟨h,hl,hu⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp h).2
    rw [mem_sdiff,Article169.BE13.cut_mem hpr,Article169.BE13.cut_mem hpr]
    exact ⟨(div_le_iff₀ hL).mp hu,not_le.mpr
      (by linarith only [hc,(le_div_iff₀ hL).mp hl])⟩
  have mono : Article169.BE13.cut N c ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hc'))
  have heq (p : ℕ) : W N p = log p / (p:ℝ) / log N := by unfold W size; ring
  simp_rw [heq]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub mono]
  simp only [← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (c*log N)) / log N ≤ _
  rw [div_le_iff₀ hL]
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans hc')).2,hc,K15.huge hn]


def ys (N r : ℕ) := strip N 0.334 ((1 - size N r)/2)
def box (N : ℕ) (a b : ℝ) :=
  ((strip N a b).sigma (ys N)).image C86N05.mulPair
def count (N m : ℕ) : ℝ := (partners (lastBand N) N m).card
def row (N r : ℕ) : ℝ := ∑ s ∈ ys N r, count N (r*s)
lemma row_nonneg (N r : ℕ) : 0 ≤ row N r :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma reduction (N : ℕ) (a b : ℝ) :
    ((region (box N a b) (lastBand N) N).card : ℝ) ≤
      ∑ r ∈ strip N a b, row N r := by
  have heq : (region (box N a b) (lastBand N) N).card =
      ∑ m ∈ box N a b, (partners (lastBand N) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ box N a b, count N m) ≤ _
  unfold box
  refine (sum_image_le_of_nonneg (f := count N) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  exact le_rfl

lemma per_product (hn : threshold ≤ N) {r s : ℕ} (pr : r.Prime) (ps : s.Prime)
    (h0 : 0 < 1-size N r-size N s) :
    count N (r*s) ≤
      1.00002 * (N:ℝ) / (r*s:ℕ) / ((1-size N r-size N s) * log N) := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have hn0 : 0 < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)
  have eq : (1-size N r-size N s) * log N = log ((N:ℝ)/(r*s:ℕ)) := by
    rw [log_div hN.ne' hn0.ne',Nat.cast_mul,log_mul hr0.ne' hs0.ne',size,size,
      sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hL.ne',div_mul_cancel₀ _ hL.ne']
    ring
  unfold count
  rcases (partners (lastBand N) N (r*s)).eq_empty_or_nonempty with hh|⟨t,ht⟩
  · rw [hh,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hb,hb'⟩ := mem_filter.mp ht
  have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hb).2.1.pos
  have hlb := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hb).2.2
  rw [log_rpow hN] at hlb
  have hlog : 0.333332 * log N < log ((N:ℝ)/(r*s:ℕ)) :=
    hlb.trans_le (log_le_log ht0
      ((le_div_iff₀ hn0).mpr (by rw [mul_comm]; exact_mod_cast hb')))
  have hlt := Grid80.tall hn
  rw [le_div_iff₀ (mul_pos h0 hL),eq,mul_div_assoc]
  apply A86N16.prime_count
    (by linarith only [hlt,hlog,log_le_sub_one_of_pos (div_pos hN hn0)])
    (by linarith only [hlt,hlog])
  intro i hi
  obtain ⟨hi,hri⟩ := mem_filter.mp hi
  refine ⟨(mem_filter.mp hi).2.1,(le_div_iff₀ hn0).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast hri

private def T (a : ℝ) := (1-a)/2
private def d (a : ℝ) := (0.666-a)/3
private def den (a : ℝ) := a * (T a)^4 * d a
private def Q (a y : ℝ) := (T a)^2 * d a + d a * (T a-y)^2 + (T a-y)^4
private def area (a : ℝ) :=
  (T a)^2 * d a * (T a-0.334) + d a * (T a-0.334)^3/3 + (T a-0.334)^5/5

private lemma d_lower (hu : a ≤ 0.10) : 1/9 ≤ d a := by
  unfold d; linarith only [hu]

private lemma Q_nn (hu : a ≤ 0.10) (z : ℝ) : 0 ≤ Q a z := by
  have hd : 0 < d a := lt_of_lt_of_le (by norm_num) (d_lower hu)
  unfold Q
  positivity

private lemma den_pos (ha : 0.043 ≤ a) (hu : a ≤ 0.10) : 0 < den a := by
  have hd : 0 < d a := lt_of_lt_of_le (by norm_num) (d_lower hu)
  have ht : 0 < T a := by unfold T; linarith only [hu]
  have h : 0 < a := by linarith only [ha]
  unfold den
  positivity

/- For p = t^2 - z^2 ≥ d, the slack in the quartic bound is
   exactly (p-d)*z^4. -/
private lemma quartic {p t z u : ℝ} (he : p = t^2 - z^2) (hu : u ≤ p) :
    t^4*u ≤ p*(t^2*u + u*z^2 + z^4) := by
  have h := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ z^4 by positivity)
  rw [he] at h ⊢
  linarith only [h]

private lemma kernel_bound (ha : 0.043 ≤ a) (hl : a ≤ x) (hu : x ≤ 0.10)
    (hy : 0.334 ≤ y) (ht : y ≤ (1-x)/2) :
    den a ≤ x*y*(1-x-y)*Q a y := by
  have h0 : 0 ≤ a := by linarith only [ha]
  have hp : d a ≤ y*(1-a-y) := by
    unfold d
    linarith only [hu,hl,mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ 0.666-a-y by linarith only [ht,hu,hl])]
  have hq : (T a)^4*d a ≤ y*(1-a-y)*Q a y :=
    quartic (show y*(1-a-y) = (T a)^2 - (T a-y)^2 by unfold T; ring) hp
  have hx : a*(y*(1-a-y)) ≤ x*y*(1-x-y) := by
    linarith only [mul_nonneg (show 0 ≤ y by linarith only [hy])
      (mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1-x-y-a by linarith only [ht,hu,hl]))]
  rw [den,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hq h0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (Q_nn (hl.trans hu) _)

private lemma pointwise (hn : threshold ≤ N) (ha : 0.043 ≤ a) (hu : b ≤ 0.10)
    (hr : r ∈ strip N a b) (hs : s ∈ ys N r) :
    den a * count N (r*s) ≤
      (1.00002 * (N:ℝ) / log N) * (W N r * (W N s * Q a (size N s))) := by
  obtain ⟨hr,hl,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hy,ht⟩ := mem_filter.mp hs
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hz : 0 < 1-size N r-size N s := by linarith only [hb,hu,ht]
  have hd := kernel_bound ha hl (hb.trans hu) hy ht
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ count N (r*s)
    from Nat.cast_nonneg _)).trans ?_
  have hd0 := (den_pos ha (hl.trans (hb.trans hu))).le.trans hd
  refine (mul_le_mul_of_nonneg_left (per_product hn pr ps hz) hd0).trans_eq ?_
  rw [Nat.cast_mul,W,W]
  field_simp



/- The upper Riemann estimate for a decreasing integrand in A88N10.fall
   only needs a lower bound for its primitive's increments. -/
private def F (a y : ℝ) :=
  (T a)^2*d a*y - d a*(T a-y)^3/3 - (T a-y)^5/5

private lemma fifth (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    5*w*z^4 ≤ (z+w)^5 - z^5 := by
  have h : 0 ≤ w^5 + 5*w^4*z + 10*w^3*z^2 + 10*w^2*z^3 := by positivity
  linarith only [h]

private lemma increment (hu : a ≤ 0.10) {u v : ℝ} (huv : u ≤ v) (hv : v ≤ T a) :
    Q a v ≤ Q a u ∧ (v-u)*Q a v ≤ F a v-F a u := by
  have hd : 0 ≤ d a := le_trans (by norm_num) (d_lower hu)
  have hz := sub_nonneg.mpr hv
  have hle := sub_le_sub_left huv (T a)
  constructor
  · unfold Q
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz hle 2) hd)) (pow_le_pow_left₀ hz hle 4)
  have h3 : 3*(v-u)*(T a-v)^2 ≤ (T a-u)^3 - (T a-v)^3 := by
    linarith only [mul_nonneg (sq_nonneg (v-u)) (show 0 ≤ 3*T a-u-2*v by linarith only [huv,hv])]
  have h5 := fifth (T a-v) (v-u) hz (sub_nonneg.mpr huv)
  rw [show T a-v+(v-u) = T a-u by ring] at h5
  unfold Q F
  linarith only [mul_le_mul_of_nonneg_left h3 hd,h5]

private lemma Q_small (ha : 0.043 ≤ a) (hu : a ≤ 0.10) : Q a (0.334) ≤ 1 := by
  have ht : 0.334 ≤ T a := by unfold T; linarith only [hu]
  have htop : T a ≤ 1/2 := by unfold T; linarith only [ha]
  have h0 : 0 ≤ T a := by linarith only [ht]
  have hd : d a ≤ 1 := by unfold d; linarith only [ha]
  have hd0 : 0 ≤ d a := le_trans (by norm_num) (d_lower hu)
  have hw : T a-0.334 ≤ 1/2 := by linarith only [htop]
  have hw0 := sub_nonneg.mpr ht
  unfold Q
  linarith only [mul_le_mul (pow_le_pow_left₀ h0 htop 2) hd hd0 (by norm_num),
    mul_le_mul hd (pow_le_pow_left₀ hw0 hw 2) (sq_nonneg _) (by norm_num),
    pow_le_pow_left₀ hw0 hw 4]

private lemma inner (hn : threshold ≤ N) (ha : 0.043 ≤ a) (hu : a ≤ 0.10)
    (hl : a ≤ size N r) :
    (∑ s ∈ ys N r, W N s * Q a (size N s)) ≤ area a + eps := by
  have ht : 0.334 ≤ T a := by unfold T; linarith only [hu]
  have sub : ys N r ⊆ strip N (0.334) (T a) := by
    intro s hs
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hp,h1,by unfold T; linarith only [h2,hl]⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ =>
    mul_nonneg (W_nn N s) (Q_nn hu _))).trans ?_
  have h := A88N10.fall hn (by norm_num : (0.10:ℝ) ≤ 0.334) ht (Q a) (F a) (Q_nn hu _)
    (fun _ _ _ huv hv => increment hu huv hv)
  have he : F a (T a)-F a (0.334) = area a := by unfold F area; ring
  rw [he] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num [eps]) (Q_small ha hu)))

private lemma area_lower (hu : a ≤ 0.10) : (T a-0.334)/81 ≤ area a := by
  have ht : 0.334 ≤ T a := by unfold T; linarith only [hu]
  have hw := sub_nonneg.mpr ht
  have hd := d_lower hu
  have hd0 : 0 ≤ d a := le_trans (by norm_num) hd
  have hc := mul_le_mul (pow_le_pow_left₀ (by norm_num) ht 2) hd (by norm_num) (sq_nonneg _)
  unfold area
  linarith only [hw,mul_le_mul_of_nonneg_right hc hw,
    mul_nonneg hd0 (pow_nonneg hw 3),pow_nonneg hw 5]

private lemma strip_bound (hn : threshold ≤ N) (ha : 0.043 ≤ a)
    (hab : a ≤ b) (hu : b ≤ 0.10) :
    den a * (∑ r ∈ strip N a b, row N r) ≤
      (1.00002 * (N:ℝ) / log N) * ((b-a+eps)*(area a+eps)) := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hp : 0 ≤ 1.00002 * (N:ℝ) / log N := by positivity
  have ht : 0.334 ≤ T a := by unfold T; linarith only [hab,hu]
  have hs : 0 ≤ area a + eps := by
    linarith only [area_lower (hab.trans hu),ht,show 0 ≤ eps by norm_num [eps]]
  unfold row
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (strip_mass_low hn ha hab) hs) hp)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine (sum_le_sum (s := ys N r) fun s h => pointwise hn ha hu hr h).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inner hn ha (hab.trans hu) (mem_filter.mp hr).2.1) (W_nn _ _)) hp



private def node (i : ℕ) : ℝ := (i : ℝ) / 500000
private def charge (i : ℕ) :=
  let R := 166000 - i
  let V := 500000 - i
  let E := 333000 - i
  1000021000000 * R * (60*500000*E*V^2 + 20*500000*E*R^2 + 9*R^4)
    / (30 * i * V^4 * E) + 1


private lemma node_bounds (hl : 21500 ≤ i) (hi : i < 50000) :
    0.043 ≤ node i ∧ node i ≤ node (i+1) ∧ node (i+1) ≤ 0.10 := by
  have h : (i:ℝ) ≤ 49999 := by exact_mod_cast (show i ≤ 49999 by omega)
  have g : (21500:ℝ) ≤ i := by exact_mod_cast hl
  unfold node
  push_cast
  constructor
  · linarith only [g]
  constructor <;> linarith only [h]

private lemma corrections (hl : 21500 ≤ i) (hi : i < 50000) :
    1.00002 * ((node (i+1)-node i+eps) * (area (node i)+eps)) ≤
      1.000021 * (1/500000) * area (node i) := by
  obtain ⟨_,hab,hu⟩ := node_bounds hl hi
  have step : node (i+1)-node i = 1/500000 := by unfold node; push_cast; ring
  have h := area_lower (hab.trans hu)
  unfold T at h
  rw [step,eps]
  linarith only [h,step,hu]

private lemma rounded (hl : 21500 ≤ i) (hi : i < 50000) :
    1.000021 * (1/500000) * area (node i) ≤ den (node i) * ((charge i:ℝ) / 10^12) := by
  have hx : i < 166000 := by omega
  have hr : i ≤ 166000 := hx.le
  have hv : i ≤ 500000 := by omega
  have he : i ≤ 333000 := by omega
  have hp : 0 < i := by omega
  have hd : 0 < 30 * i * (500000-i)^4 * (333000-i) := by
    have hv' : 0 < 500000-i := by omega
    have he' : 0 < 333000-i := by omega
    positivity
  have hq : 1000021000000 * (166000-i) *
      (60*500000*(333000-i)*(500000-i)^2 + 20*500000*(333000-i)*(166000-i)^2 +
       9*(166000-i)^4) ≤ 30*i*(500000-i)^4*(333000-i)*charge i :=
    (Nat.lt_mul_div_succ _ hd).le
  have h := (Nat.cast_le (α:=ℝ)).mpr hq
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub hr,Nat.cast_sub hv,
    Nat.cast_sub he,Nat.cast_ofNat] at h
  unfold area den d T node
  linarith only [h]

private lemma cell_bound (hn : threshold ≤ N) (hl : 21500 ≤ i) (hi : i < 50000) :
    ∑ r ∈ strip N (node i) (node (i+1)), row N r ≤
      ((charge i:ℝ) / 10^12) * ((N:ℝ) / log N) := by
  obtain ⟨ha,hab,hu⟩ := node_bounds hl hi
  apply le_of_mul_le_mul_left _ (den_pos ha (hab.trans hu))
  refine (strip_bound hn ha hab hu).trans ?_
  have h := mul_le_mul_of_nonneg_right ((corrections hl hi).trans (rounded hl hi))
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N))
  rw [mul_div_assoc]
  linarith only [h]

#print axioms corrections
#print axioms rounded
#print axioms cell_bound


private lemma grid (hn : threshold ≤ N) (l n : ℕ)
    (hl : 21500 ≤ l) (hu : l+n ≤ 50000) (hn' : 0 < n) :
    ((region (box N (node l) (node (l+n))) (lastBand N) N).card : ℝ) ≤
      ((A88N15.accumulate (fun i => charge (l+i)) n : ℝ) / 10^12) * ((N:ℝ)/log N) := by
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (row_nonneg N)
    (fun i => node (l+i)) (strip N) hsub n hn'
  refine ((reduction N _ _).trans h).trans ?_
  have hh := sum_le_sum (s := range n) fun i hi =>
    cell_bound hn (i:=l+i) (by omega) (by have := mem_range.mp hi; omega)
  rw [← sum_mul,← sum_div,Article169.A88N15.sum_acc] at hh
  exact hh


set_option maxHeartbeats 60000000 in
private theorem acc0 : A88N15.accumulate (fun i => charge (21500+i)) 7500 = 192773215051 := by
  decide +kernel

theorem volume0 (hn : threshold ≤ N) :
    ((region (box N 0.043 0.058) (lastBand N) N).card : ℝ) ≤
      0.192773215051 * ((N:ℝ)/log N) := by
  have h := grid hn 21500 7500 (by decide) (by decide) (by decide)
  rw [acc0,show node 21500 = 0.043 by norm_num [node],
    show node (21500+7500) = 0.058 by norm_num [node]] at h
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 60000000 in
private theorem acc1 : A88N15.accumulate (fun i => charge (29000+i)) 10000 = 185301106366 := by
  decide +kernel

theorem volume1 (hn : threshold ≤ N) :
    ((region (box N 0.058 0.078) (lastBand N) N).card : ℝ) ≤
      0.185301106366 * ((N:ℝ)/log N) := by
  have h := grid hn 29000 10000 (by decide) (by decide) (by decide)
  rw [acc1,show node 29000 = 0.058 by norm_num [node],
    show node (29000+10000) = 0.078 by norm_num [node]] at h
  norm_num at h ⊢
  exact h

set_option maxHeartbeats 60000000 in
private theorem acc2 : A88N15.accumulate (fun i => charge (39000+i)) 11000 = 149223633944 := by
  decide +kernel

theorem volume2 (hn : threshold ≤ N) :
    ((region (box N 0.078 0.100) (lastBand N) N).card : ℝ) ≤
      0.149223633944 * ((N:ℝ)/log N) := by
  have h := grid hn 39000 11000 (by decide) (by decide) (by decide)
  rw [acc2,show node 39000 = 0.078 by norm_num [node],
    show node (39000+11000) = 0.100 by norm_num [node]] at h
  norm_num at h ⊢
  exact h

def panel (N : ℕ) : ℕ → Finset ℕ
  | 0 => box N 0.043 0.058
  | 1 => box N 0.058 0.078
  | _ => box N 0.078 0.10

def debit : ℕ → ℝ
  | 0 => 0.092959993
  | 1 => 0.144458632
  | _ => 0.208898836

lemma debit_nn (i : ℕ) : 0 ≤ debit i := by
  unfold debit
  split <;> norm_num

lemma low_prices :
    pay 0 12 = 0.092959993 ∧ pay 1 12 = 0.144458632 ∧ pay 2 12 = 0.208898836 := by
  have h : cents 0 12 = 92959993 ∧ cents 1 12 = 144458632 ∧ cents 2 12 = 208898836 := by
    decide +kernel
  norm_num [pay,h.1,h.2.1,h.2.2]

lemma in_box (hn : threshold ≤ N) (hp : p ∈ primes N) (h : Witness N p r s t)
    (hx : size N r < 0.10) (ha : a ≤ size N r) (hb : size N r ≤ b) :
    p ∈ imagePrimes N (box N a b) := by
  have hs := last (h.small hx)
  obtain ⟨hr,hs'⟩ := mem_product.mp (mem_filter.mp (h.membership hp)).1
  exact enter043 hn hp h.pr h.ps h.pt h.low (by linarith only [hs]) h.high h.eq
    (mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hr,ha,hb⟩,
      mem_filter.mpr ⟨hs',hs,show size N s ≤ (1-size N r)/2 by linarith only [h.top]⟩⟩,rfl⟩)

def tiny (N p : ℕ) := ∃ q ∈ (N-p).primeFactorsList, size N q < 0.10
def smallSum (N : ℕ) := ∑ p ∈ primes N, if tiny N p then tripleAt N (N-p) else 0

lemma select_panel (hn : threshold ≤ N) (hp : p ∈ primes N)
    (h : Witness N p r s t) (hx : size N r < 0.10) :
    ∃ i ∈ range 3, p ∈ imagePrimes N (panel N i) ∧ tripleAt N (N-p) ≤ debit i := by
  have hf := h.fee
  rw [h.small hx] at hf
  obtain ⟨h0,h1,h2⟩ := low_prices
  rcases lt_or_ge (size N r) 0.058 with ha|ha
  · have hl := below_edge (N:=N) (r:=r) (b:=58) (by push_cast; linarith)
    norm_num [edges] at hl
    rw [show label N r = 0 by omega,h0] at hf
    exact ⟨0,by decide,in_box hn hp h hx h.low ha.le,hf⟩
  rcases lt_or_ge (size N r) 0.078 with hb|hb
  · have hl := below_edge (N:=N) (r:=r) (b:=78) (by push_cast; linarith)
    norm_num [edges] at hl
    refine ⟨1,by decide,in_box hn hp h hx ha hb.le,?_⟩
    change tripleAt N (N-p) ≤ 0.144458632
    rcases show label N r = 0 ∨ label N r = 1 by omega with e|e
    · rw [e,h0] at hf
      linarith only [hf]
    rwa [e,h1] at hf
  refine ⟨2,by decide,in_box hn hp h hx hb hx.le,?_⟩
  have hl := first hx
  change tripleAt N (N-p) ≤ 0.208898836
  rcases show label N r = 0 ∨ label N r = 1 ∨ label N r = 2 by omega with e|e|e
  · rw [e,h0] at hf
    linarith only [hf]
  · rw [e,h1] at hf
    linarith only [hf]
  rwa [e,h2] at hf

lemma price_bound {S : Finset ℕ} {v : ℝ}
    (h : ((region S (lastBand N) N).card : ℝ) ≤ v * ((N:ℝ)/log N)) :
    price N S ≤ (8.001617522 * v + 1/10^99) * H N := by
  have hh := mul_le_mul_of_nonneg_left h (Band88.rate_nn N)
  rw [Band88.to_H] at hh
  unfold price
  linarith only [hh]

theorem tiny_bound (hn : threshold ≤ N) (he : Even N) :
    smallSum N ≤ 0.607012183056 * H N := by
  have hw : smallSum N ≤ ∑ i ∈ range 3, debit i * price N (panel N i) := by
    refine weighted hn he _ _ _ (fun p => if tiny N p then tripleAt N (N-p) else 0)
      (fun i _ => debit_nn i) ?_
    intro p hp hf
    by_cases ht : tiny N p
    · rw [ite_eq_left ht] at hf ⊢
      obtain ⟨r,s,t,h⟩ := extract hp hf
      exact select_panel hn hp h (h.isTiny.mp ht)
    simp [ht] at hf
  simp only [sum_range_succ,sum_range_zero,zero_add,panel,debit] at hw
  linarith only [hw,price_bound (volume0 hn),price_bound (volume1 hn),
    price_bound (volume2 hn),P13.hpos (above hn)]

end Low

open Low (tiny smallSum)
def outerKeys := keys.filter fun a => 3 ≤ a.1 ∧ a.1 ≤ 11
def outerPrice (N : ℕ) := ∑ a ∈ outerKeys, cost N a

lemma index_high (h : 0.10 ≤ size N r) : 3 ≤ label N r := by
  unfold label
  refine le_min (by decide) ?_
  calc
    3 = (((edges : List ℝ).filter fun a => a ≤ (100:ℝ)).length) := by norm_num [edges]
    _ ≤ _ := by
      refine filter_le _ _ ?_ (edges : List ℝ)
      intro a ha
      simp only [decide_eq_true_eq] at *
      linarith only [ha,h]

theorem outer_bound (hn : threshold ≤ N) (he : Even N) :
    triples N - smallSum N ≤ outerPrice N := by
  unfold triples signed smallSum
  rw [← sum_sub_distrib]
  refine weighted hn he outerKeys (support N) (fun a => pay a.1 a.2)
    _ (fun a _ => by unfold pay; positivity) ?_
  intro p hp hf
  by_cases ht : tiny N p
  · simp [ht] at hf
  rw [ite_eq_right ht,sub_zero] at hf ⊢
  obtain ⟨r,s,t,h⟩ := extract hp hf
  have hx := le_of_not_gt (fun hx => ht (h.isTiny.mpr hx))
  have hi : label N r ≤ 11 := by
    have hu := mem_range.mp (label_mem N r)
    by_contra! hh
    have hl := last (N:=N) (s:=r) (by omega)
    linarith only [hl,h.top,h.order]
  have hpos := lt_of_lt_of_le hf h.fee
  have hc : 0 < cents (label N r) (label N s) := by
    unfold pay at hpos
    exact_mod_cast (div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 1000000000)).mp hpos
  exact ⟨(label N r,label N s),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨label_mem _ _,label_mem _ _⟩,mono_label h.order,h.index,hc⟩,
    index_high hx,hi⟩,h.output hn hp,h.fee⟩

theorem remainder (hn : threshold ≤ N) (he : Even N) :
    C89N08.switchLoss N ≤ outerPrice N - 2.684281148436 * H N := by
  unfold C89N08.switchLoss C89N08.switchRate
  linarith only [outer_bound hn he,Low.tiny_bound hn he]


namespace Out
open Low (count per_product)
open A88N10 (eps W_nn)
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15
variable {a b x y l u : ℝ}

def ys (N r : ℕ) (c e : ℝ) :=
  strip N (max (size N r) c) (min ((1-size N r)/2) e)
def row (N : ℕ) (c e : ℝ) (r : ℕ) : ℝ := ∑ s ∈ ys N r c e, count N (r*s)
lemma row_nn (N : ℕ) (c e : ℝ) (r : ℕ) : 0 ≤ row N c e r :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

private def T (a : ℝ) := (1-a)/2
private def d (a l : ℝ) := l*(1-a-l)
private def den (a l : ℝ) := a * (T a)^4 * d a l
private def Q (a l y : ℝ) := (T a)^2 * d a l + d a l * (T a-y)^2 + (T a-y)^4
private def area (a l u : ℝ) :=
  (T a)^2 * d a l * (u-l) + d a l * ((T a-l)^3-(T a-u)^3)/3 +
    ((T a-l)^5-(T a-u)^5)/5

private lemma d_lower (hu : a ≤ 1/3) (hc : 0.21 ≤ l) (hl : l ≤ T a) : 0.07 ≤ d a l := by
  unfold T at hl
  exact (show (0.07:ℝ) ≤ 0.21*(1/3) by norm_num).trans
    (mul_le_mul hc (by linarith only [hu,hl] : 1/3 ≤ 1-a-l) (by norm_num) (by linarith))

private lemma Q_nn (hd : 0.07 ≤ d a l) (z : ℝ) : 0 ≤ Q a l z := by
  have h : 0 < d a l := by linarith
  unfold Q
  positivity

private lemma den_lower (ha : 0.10 ≤ a) (hu : a ≤ 1/3) (hd : 0.07 ≤ d a l) :
    0.00008 ≤ den a l := by
  have ht : 1/3 ≤ T a := by unfold T; linarith
  have h := mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (by norm_num) ht 4)
    (by norm_num) (by linarith)) hd (by norm_num)
    (mul_nonneg (by linarith : 0 ≤ a) (by positivity))
  exact le_trans (by norm_num) h

private lemma quartic {p t z u : ℝ} (he : p = t^2 - z^2) (hu : u ≤ p) :
    t^4*u ≤ p*(t^2*u + u*z^2 + z^4) := by
  have h := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ z^4 by positivity)
  rw [he] at h ⊢
  linarith only [h]


private lemma kernel_bound (ha : 0.10 ≤ a) (hl : a ≤ x) (hu : x ≤ 1/3)
    (hc : 0.21 ≤ l) (hy : l ≤ y) (ht : y ≤ (1-x)/2) :
    den a l ≤ x*y*(1-x-y)*Q a l y := by
  have h0 : 0 ≤ a := by linarith only [ha]
  have hp : d a l ≤ y*(1-a-y) := by
    unfold d
    linarith only [mul_nonneg (sub_nonneg.mpr hy)
      (show 0 ≤ 1-l-a-y by linarith only [ht,hy,hl])]
  have hq : (T a)^4*d a l ≤ y*(1-a-y)*Q a l y :=
    quartic (show y*(1-a-y) = (T a)^2 - (T a-y)^2 by unfold T; ring) hp
  have hx : a*(y*(1-a-y)) ≤ x*y*(1-x-y) := by
    linarith only [mul_nonneg (show 0 ≤ y by linarith only [hy,hc])
      (mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1-x-y-a by linarith only [ht,hu,hl]))]
  rw [den,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hq h0).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (Q_nn (d_lower (hl.trans hu) hc
    (by unfold T; linarith only [hl,hy,ht])) _)

variable {c e : ℝ}

private lemma pointwise (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hu : b ≤ 1/3)
    (hc : 0.21 ≤ l) (hlo : l ≤ max a c)
    (hr : r ∈ strip N a b) (hs : s ∈ ys N r c e) :
    den a l * count N (r*s) ≤
      (1.00002 * (N:ℝ) / log N) * (W N r * (W N s * Q a l (size N s))) := by
  obtain ⟨hr,hl,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hy',ht'⟩ := mem_filter.mp hs
  have hy := hlo.trans ((max_le_max hl le_rfl).trans hy')
  have ht := ht'.trans (min_le_left _ _)
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hz : 0 < 1-size N r-size N s := by linarith only [hb,hu,ht]
  have hd := kernel_bound ha hl (hb.trans hu) hc hy ht
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ count N (r*s)
    from Nat.cast_nonneg _)).trans ?_
  have hd0 : 0 ≤ den a l := le_trans (by norm_num) (den_lower ha (hl.trans (hb.trans hu))
    (d_lower (hl.trans (hb.trans hu)) hc (by unfold T; linarith only [hy,ht,hl])))
  refine (mul_le_mul_of_nonneg_left (per_product hn pr ps hz) (hd0.trans hd)).trans_eq ?_
  rw [Nat.cast_mul,W,W]
  field_simp



/- The upper Riemann estimate for a decreasing integrand in A88N10.fall
   only needs a lower bound for its primitive's increments. -/
private def F (a l y : ℝ) :=
  (T a)^2*d a l*y - d a l*(T a-y)^3/3 - (T a-y)^5/5

private lemma fifth (z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    5*w*z^4 ≤ (z+w)^5 - z^5 := by
  have h : 0 ≤ w^5 + 5*w^4*z + 10*w^3*z^2 + 10*w^2*z^3 := by positivity
  linarith only [h]

private lemma increment (hd0 : 0.07 ≤ d a l) {u v : ℝ} (huv : u ≤ v) (hv : v ≤ T a) :
    Q a l v ≤ Q a l u ∧ (v-u)*Q a l v ≤ F a l v-F a l u := by
  have hd : 0 ≤ d a l := by linarith only [hd0]
  have hz := sub_nonneg.mpr hv
  have hle := sub_le_sub_left huv (T a)
  constructor
  · unfold Q
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz hle 2) hd)) (pow_le_pow_left₀ hz hle 4)
  have h3 : 3*(v-u)*(T a-v)^2 ≤ (T a-u)^3 - (T a-v)^3 := by
    linarith only [mul_nonneg (sq_nonneg (v-u)) (show 0 ≤ 3*T a-u-2*v by linarith only [huv,hv])]
  have h5 := fifth (T a-v) (v-u) hz (sub_nonneg.mpr huv)
  rw [show T a-v+(v-u) = T a-u by ring] at h5
  unfold Q F
  linarith only [mul_le_mul_of_nonneg_left h3 hd,h5]


private lemma Q_small (ha : 0.10 ≤ a) (hc : 0.21 ≤ l) (hl : l ≤ T a)
    (hd0 : 0.07 ≤ d a l) : Q a l l ≤ 1 := by
  have htop : T a ≤ 1/2 := by unfold T; linarith only [ha]
  have h0 : 0 ≤ T a := by linarith only [hl,hc]
  have hd : d a l ≤ 1 := by
    unfold d
    nlinarith only [ha,hc,hl,htop]
  have hd' : 0 ≤ d a l := by linarith only [hd0]
  have hw : T a-l ≤ 1/2 := by linarith only [htop,hc]
  have hw0 := sub_nonneg.mpr hl
  unfold Q
  linarith only [mul_le_mul (pow_le_pow_left₀ h0 htop 2) hd hd' (by norm_num),
    mul_le_mul hd (pow_le_pow_left₀ hw0 hw 2) (sq_nonneg _) (by norm_num),
    pow_le_pow_left₀ hw0 hw 4]

private lemma inner (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hu : a ≤ 1/3)
    (hc : 0.21 ≤ l) (hlo : l ≤ max a c) (hlu : l ≤ u) (hut : u ≤ T a)
    (hm : min (T a) e ≤ u) (hl : a ≤ size N r) :
    (∑ s ∈ ys N r c e, W N s * Q a l (size N s)) ≤ area a l u + eps := by
  have hd := d_lower hu hc (hlu.trans hut)
  have sub : ys N r c e ⊆ strip N l u := by
    intro s hs
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hp,hlo.trans ((max_le_max hl le_rfl).trans h1),
      h2.trans ((min_le_min (show (1-size N r)/2 ≤ T a by unfold T; linarith) le_rfl).trans hm)⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun s _ _ =>
    mul_nonneg (W_nn N s) (Q_nn hd _))).trans ?_
  have h := A88N10.fall hn (by linarith only [hc] : 0.10 ≤ l) hlu (Q a l) (F a l)
    (Q_nn hd _) (fun _ _ _ huv hv => increment hd huv (hv.trans hut))
  have he : F a l u-F a l l = area a l u := by unfold F area; ring
  rw [he] at h
  exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num [eps])
    (Q_small ha hc (hlu.trans hut) hd)))

private lemma area_nn (hd : 0.07 ≤ d a l) (hlu : l ≤ u) (hut : u ≤ T a) :
    0 ≤ area a l u := by
  have h1 := sub_nonneg.mpr hlu
  have h2 := sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hut)
    (sub_le_sub_left hlu (T a)) 3)
  have h3 := sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hut)
    (sub_le_sub_left hlu (T a)) 5)
  have h4 : 0 ≤ d a l := by linarith only [hd]
  unfold area
  positivity

private lemma strip_bound (hn : threshold ≤ N) (ha : 0.10 ≤ a)
    (hab : a ≤ b) (hu : b ≤ 1/3) (hc : 0.21 ≤ l) (hlo : l ≤ max a c)
    (hlu : l ≤ u) (hut : u ≤ T a) (hm : min (T a) e ≤ u) :
    den a l * (∑ r ∈ strip N a b, row N c e r) ≤
      (1.00002 * (N:ℝ) / log N) * ((b-a+eps)*(area a l u+eps)) := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hp : 0 ≤ 1.00002 * (N:ℝ) / log N := by positivity
  have hs : 0 ≤ area a l u + eps := add_nonneg
    (area_nn (d_lower (hab.trans hu) hc (hlu.trans hut)) hlu hut) (by norm_num [eps])
  unfold row
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (C86N05.strip_mass hn ha hab) hs) hp)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine (sum_le_sum (s := ys N r c e) fun s h => pointwise hn ha hu hc hlo hr h).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inner hn ha (hab.trans hu) hc hlo hlu hut hm (mem_filter.mp hr).2.1) (W_nn _ _)) hp

def node (i : ℕ) : ℝ := (i:ℝ)/12000
def V (i : ℕ) := 12000 - i
def L (i c : ℕ) := min (V i) (max (2*i) (2*c))
def U (i c e : ℕ) := min (V i) (max (L i c) (2*e))
def bill (i l u : ℕ) :=
  let v := V i
  let d := l*(2*v-l)
  let z := v-l
  let w := v-u
  1000021000000 * 24000 *
    (15*(u-l)*v^2*d + 5*d*(z^3-w^3) + 3*(z^5-w^5)) /
    (15*i*v^4*d) + 101
def charge (c e i : ℕ) := bill i (L i c) (U i c e)

private lemma rounded {j k : ℕ} (hl : 1200 ≤ i) (hi : i < 4000)
    (hj : 5040 ≤ j) (hjk : j ≤ k) (hk : k ≤ V i) :
    1.000021 * (1/12000) * area (node i) (j/24000) (k/24000) ≤
      den (node i) (j/24000) * (((bill i j k:ℝ)-100) / 10^12) := by
  have hv : i ≤ 12000 := by omega
  have hv' : 0 < V i := by unfold V; omega
  have hjv := hjk.trans hk
  have hj2 : j ≤ 2*V i := by omega
  have hp : 0 < 15*i*(V i)^4*(j*(2*V i-j)) := by
    have : 0 < i := by omega
    have : 0 < j := by omega
    have : 0 < 2*V i-j := by omega
    positivity
  have hq : 1000021000000 * 24000 *
      (15*(k-j)*(V i)^2*(j*(2*V i-j)) +
        5*(j*(2*V i-j))*((V i-j)^3-(V i-k)^3) +
        3*((V i-j)^5-(V i-k)^5)) ≤
      15*i*(V i)^4*(j*(2*V i-j))*(bill i j k-100) := by
    dsimp only [bill]
    rw [Nat.add_sub_assoc (by decide : 100 ≤ 101)]
    exact (Nat.lt_mul_div_succ _ hp).le
  have h := (Nat.cast_le (α:=ℝ)).mpr hq
  have h100 : 100 ≤ bill i j k := by exact le_trans (by decide : 100 ≤ 101) (Nat.le_add_left 101 _)
  have h3 : (V i-k)^3 ≤ (V i-j)^3 := Nat.pow_le_pow_left (by omega) _
  have h5 : (V i-k)^5 ≤ (V i-j)^5 := Nat.pow_le_pow_left (by omega) _
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_sub h3,Nat.cast_sub h5,
    Nat.cast_sub hjv,Nat.cast_sub hk,Nat.cast_sub hjk,Nat.cast_sub hj2,Nat.cast_sub h100,
    Nat.cast_ofNat] at h
  rw [show (V i:ℝ) = 12000-(i:ℝ) by unfold V; rw [Nat.cast_sub hv]; norm_num] at h
  unfold area den d T node
  linarith only [h]

private lemma cell (hn : threshold ≤ N) {C E : ℕ}
    (hC : 2520 ≤ C) (hl : 1200 ≤ i) (hi : i < 4000) :
    ∑ r ∈ strip N (node i) (node (i+1)), row N (node C) (node E) r ≤
      ((charge C E i:ℝ) / 10^12) * ((N:ℝ) / log N) := by
  have h1 : 5040 ≤ L i C := by unfold L V; omega
  have h2 : L i C ≤ U i C E := by unfold U L; omega
  have h3 : U i C E ≤ V i := min_le_left _ _
  have h4 : L i C ≤ max (2*i) (2*C) := min_le_right _ _
  have h5 : min (V i) (2*E) ≤ U i C E := min_le_min le_rfl (le_max_right _ _)
  have hV : (V i:ℝ) = 12000-i := by
    unfold V; rw [Nat.cast_sub (show i ≤ 12000 by omega)]; norm_num
  have hx : (1200:ℝ) ≤ i := by exact_mod_cast hl
  have hy : (i:ℝ) ≤ 3999 := by exact_mod_cast (show i ≤ 3999 by omega)
  have ha : 0.10 ≤ node i := by unfold node; linarith
  have hab : node i ≤ node (i+1) := by unfold node; push_cast; linarith
  have hb : node (i+1) ≤ 1/3 := by unfold node; push_cast; linarith
  have hc : (0.21:ℝ) ≤ (L i C:ℝ)/24000 := by
    linarith only [show (5040:ℝ) ≤ L i C by exact_mod_cast h1]
  have hlu : (L i C:ℝ)/24000 ≤ (U i C E:ℝ)/24000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h2) (by norm_num)
  have hut : (U i C E:ℝ)/24000 ≤ T (node i) := by
    unfold T node
    linarith only [hV,Nat.cast_le (α:=ℝ) |>.mpr h3]
  have hlo : (L i C:ℝ)/24000 ≤ max (node i) (node C) := by
    unfold node
    have h := Nat.cast_le (α:=ℝ) |>.mpr h4
    push_cast at h
    rcases max_choice (2*(i:ℝ)) (2*C) with h'|h'
    · rw [h'] at h
      exact le_max_of_le_left (by linarith only [h])
    rw [h'] at h
    exact le_max_of_le_right (by linarith only [h])
  have hm : min (T (node i)) (node E) ≤ (U i C E:ℝ)/24000 := by
    unfold T node
    have h := Nat.cast_le (α:=ℝ) |>.mpr h5
    push_cast at h
    rcases min_choice (V i:ℝ) (2*E) with h'|h'
    · rw [h'] at h
      exact min_le_of_left_le (by linarith only [h,hV])
    rw [h'] at h
    exact min_le_of_right_le (by linarith only [h])
  have hd := d_lower (hab.trans hb) hc (hlu.trans hut)
  have hd' := den_lower ha (hab.trans hb) hd
  have hA := area_nn hd hlu hut
  have step : node (i+1)-node i = 1/12000 := by unfold node; push_cast; ring
  have hmain := rounded hl hi h1 h2 h3
  have hcorr : 1.00002 * ((node (i+1)-node i+eps) *
      (area (node i) ((L i C:ℝ)/24000) ((U i C E:ℝ)/24000)+eps)) ≤
      den (node i) ((L i C:ℝ)/24000) * ((charge C E i:ℝ) / 10^12) := by
    rw [step,eps,charge]
    linarith only [hmain,hA,hd']
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by norm_num) hd')
  refine (strip_bound hn ha hab hb hc hlo hlu hut hm).trans ?_
  have h := mul_le_mul_of_nonneg_right hcorr
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N))
  rw [mul_div_assoc]
  linarith only [h]

def points (C E l n : ℕ) := A88N15.accumulate (fun i => charge C E (l+i)) n
theorem grid (hn : threshold ≤ N) {C E : ℕ} (hC : 2520 ≤ C) (l n : ℕ)
    (hl : 1200 ≤ l) (hu : l+n ≤ 4000) (hn' : 0 < n) :
    ∑ r ∈ strip N (node l) (node (l+n)), row N (node C) (node E) r ≤
      ((points C E l n : ℝ) / 10^12) * ((N:ℝ)/log N) := by
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  refine (Article169.A88N15.cover (row_nn N (node C) (node E))
    (fun i => node (l+i)) (strip N) hsub n hn').trans ?_
  have hh := sum_le_sum (s := range n) fun i hi =>
    cell hn (E:=E) hC (i:=l+i) (by omega) (by have := mem_range.mp hi; omega)
  rw [← sum_mul,← sum_div,Article169.A88N15.sum_acc] at hh
  exact hh

def edge (i : ℕ) : ℕ :=
  [43,58,78,100,125,150,180,210,240,270,300,320,334,1000].getD i 0
def start (i : ℕ) := 12 * edge i
def stop (i : ℕ) := min 4000 (start (i+1))
def areaUnits (a : Key) :=
  points (start a.2) (start (a.2+1)) (start a.1) (stop a.1 - start a.1)

set_option maxHeartbeats 120000000 in
theorem evaluation :
    (∑ a ∈ outerKeys, cents a.1 a.2 * areaUnits a) = 335655518934758617894 ∧
    (∑ a ∈ outerKeys, cents a.1 a.2) = 12721166237 ∧ outerKeys.card = 38 := by
  decide +kernel

lemma node_start (i : ℕ) : node (start i) = (edge i:ℝ)/1000 := by
  unfold node start
  push_cast
  ring

lemma band_mem (hi : 3 ≤ i) (heq : label N r = i) (hx : size N r ≤ 1) :
    node (start i) ≤ size N r ∧ size N r ≤ node (start (i+1)) := by
  have hu := mem_range.mp (label_mem N r)
  rw [heq] at hu
  rw [node_start,node_start]
  constructor
  · by_contra! h
    have hl := below_edge (b:=edge i) (N:=N) (r:=r) (by linarith only [h])
    rw [heq] at hl
    interval_cases i <;> norm_num [edge,edges,List.getD] at hl
  by_contra! h
  have h1 : (edge (i+1):ℝ) ≤ 1000*size N r := by linarith only [h]
  have h2 : min 12 (((edges : List ℝ).filter fun a : ℝ => a ≤ (edge (i+1):ℝ)).length) ≤ i := by
    rw [← heq] at h1 ⊢
    refine min_le_min le_rfl (filter_le _ _ ?_ (edges : List ℝ))
    intro a ha
    simp only [decide_eq_true_eq] at ha ⊢
    exact ha.trans h1
  interval_cases i <;> norm_num [edge,edges,List.getD] at h2
  norm_num [edge,List.getD] at h
  exact (not_lt_of_ge hx) h

lemma ends : (∀ i ∈ range 12, 3 ≤ i → 1200 ≤ start i ∧ start i < stop i ∧ stop i ≤ 4000) ∧
    (∀ j ∈ range 13, 7 ≤ j → 2520 ≤ start j) := by decide +kernel

theorem volume (hn : threshold ≤ N) {z : Key} (hz : z ∈ outerKeys) :
    ((region (support N z) (lastBand N) N).card : ℝ) ≤
      ((areaUnits z:ℝ) / 10^12) * ((N:ℝ)/log N) := by
  obtain ⟨hk,hi,hu⟩ := mem_filter.mp hz
  obtain ⟨hr,_,hj,_⟩ := mem_filter.mp hk
  obtain ⟨ha,hb,hc⟩ := ends.1 z.1 (mem_range.mpr (by omega)) hi
  have hd := ends.2 z.2 (mem_product.mp hr).2 hj
  have hg := grid hn (E:=start (z.2+1)) hd (start z.1) (stop z.1-start z.1) ha
    (by omega) (by omega)
  rw [Nat.add_sub_of_le hb.le] at hg
  refine le_trans ?_ hg
  let F (r : ℕ) := ys N r (node (start z.2)) (node (start (z.2+1)))
  let D := (strip N (node (start z.1)) (node (stop z.1))).sigma F
  have hs : support N z ⊆ D.image C86N05.mulPair := by
    intro m hm
    obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,h1,h2,hlow,h3,h4⟩ := mem_filter.mp h
    change 0.043 ≤ size N r at hlow
    change size N r ≤ size N s at h3
    change size N r + 2 * size N s ≤ 1 at h4
    have hx := band_mem (N:=N) (r:=r) hi h1 (by linarith only [hlow,h3,h4])
    have hy := band_mem (N:=N) (r:=s) (show 3 ≤ z.2 by omega) h2 (by linarith only [hlow,h3,h4])
    have hh : size N r ≤ node (stop z.1) := by
      unfold stop
      rcases min_choice 4000 (start (z.1+1)) with h5|h5
      · rw [h5]; unfold node; push_cast; linarith only [hlow,h3,h4]
      rw [h5]; exact hx.2
    exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hp).1,hx.1,hh⟩,
      mem_filter.mpr ⟨(mem_product.mp hp).2,max_le h3 hy.1,
        le_min (by linarith only [h4]) hy.2⟩⟩,rfl⟩
  have heq : (region (support N z) (lastBand N) N).card =
      ∑ m ∈ support N z, (A88N05.partners (lastBand N) N m).card := by
    unfold region A88N05.partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ support N z, count N m) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (f := count N) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  unfold D
  rw [sum_sigma]
  exact le_rfl

theorem outer_total (hn : threshold ≤ N) :
    outerPrice N ≤ 2.685787081665 * H N := by
  let g (a : Key) := cents a.1 a.2
  have h (a : Key) (ha : a ∈ outerKeys) : cost N a ≤
      ((↑(g a * areaUnits a) : ℝ) * (8.001617522 / 10^21) + (g a:ℝ) / 10^108) * H N := by
    refine (mul_le_mul_of_nonneg_left (Low.price_bound (volume hn ha))
      (show 0 ≤ pay a.1 a.2 by unfold pay; positivity)).trans_eq ?_
    rw [Nat.cast_mul]
    unfold g pay
    ring
  have hs := sum_le_sum h
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_div,← Nat.cast_sum,← Nat.cast_sum] at hs
  unfold g at hs
  rw [evaluation.1,evaluation.2.1] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

end Out

theorem triples_bound (hn : threshold ≤ N) (he : Even N) :
    triples N ≤ 3.292799264721 * H N := by
  linarith only [outer_bound hn he,Out.outer_total hn,Low.tiny_bound hn he]

theorem loss_bound (hn : threshold ≤ N) (he : Even N) :
    C89N08.switchLoss N ≤ 0.001505933229 * H N := by
  unfold C89N08.switchLoss C89N08.switchRate
  linarith only [triples_bound hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    1.012627331333 * H N ≤ (D12 N:ℝ) + C89N08.linearLoss N + C89N08.spill N := by
  have h := C89N08.chen N
  unfold C89N08.unpaid at h
  linarith only [h,loss_bound hn he]


/-- The remaining budget no longer requires a hypothesis on the switched term. -/
theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : C89N08.linearLoss N + C89N08.spill N < 0.012627331333 * H N) :
    H N < (D12 N:ℝ) ∧ 0.003299 * H N < (D 0.887 N:ℝ) := by
  apply C89N08.sufficient hn he
  unfold C89N08.unpaid
  linarith only [h,loss_bound hn he]

end Article169.A90N15

#print axioms Article169.A90N15.weighted
#print axioms Article169.A90N15.switch_triples
#print axioms Article169.A90N15.Low.tiny_bound
#print axioms Article169.A90N15.Out.evaluation
#print axioms Article169.A90N15.Out.outer_total
#print axioms Article169.A90N15.triples_bound
#print axioms Article169.A90N15.loss_bound
#print axioms Article169.A90N15.chen
#print axioms Article169.A90N15.sufficient
