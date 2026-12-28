import Risk96

/-! Backwards logarithmic moments with the strip error propagated
at the current order. Retain the exact switched sieve mass, both signs
of the row discrepancy and the missing rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A97N04
open Finset Real
open V04 (size)
open A95N05 (a pool)
open A96N05 (M b3 b4 width backwards crude start)
open Square94 (part rest)
open private Article169.A94N20.eps from A94N20
variable {N k m : ℕ}

def Q : ℕ := 10^52
def L : ℕ := 10^18
def step (b k j u v w : ℕ) : ℕ :=
  (L*b*((j+1)*u+v)+(j+1)*w) / (L*(j+1)*((k+1)*A96N05.A+b)) + 1

section Moments
variable (b : ℕ) (hb : 0 < b) (hle : b ≤ 33333333333333333336)
include hb
lemma advance (hn : threshold ≤ N) {j u v w : ℕ}
    (hu : Q*M b N (k+1) (j+1) ≤ (u:ℝ)) (hv : Q*M b N k (j+1) ≤ (v:ℝ))
    (hw : Q*M b N k j ≤ (w:ℝ)) :
    Q*M b N (k+1) j ≤ (step b k j u v w : ℝ) := by
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hd : 0 < ((k:ℝ)+1)*A96N05.A+b := by unfold A96N05.A; positivity
  have ht := backwards b hb hn k j
  have ha := mul_le_mul_of_nonneg_left ht (show 0 ≤ (Q:ℝ)*10^38*((j:ℝ)+1) by positivity)
  have hr : L*b*((j+1)*u+v)+(j+1)*w ≤
      step b k j u v w * (L*(j+1)*((k+1)*A96N05.A+b)) := by
    unfold step
    rw [Nat.add_mul _ 1 (L*(j+1)*((k+1)*A96N05.A+b)),one_mul]
    exact (Nat.lt_div_mul_add (b:=L*(j+1)*((k+1)*A96N05.A+b)) (by unfold L A96N05.A; positivity)).le
  have h3 := Nat.cast_le (α:=ℝ) |>.mpr hr
  push_cast at h3
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos
    (show (0:ℝ)<L by norm_num [L]) hj) hd)
  rw [mul_add ((Q:ℝ)*10^38*((j:ℝ)+1)),mul_add ((Q:ℝ)*10^38*((j:ℝ)+1))] at ha
  have hx : (Q:ℝ)*10^38*((j:ℝ)+1)*(width b/((j:ℝ)+1)*M b N k (j+1)) =
      (Q:ℝ)*10^38*width b*M b N k (j+1) := by field_simp
  rw [hx] at ha
  unfold A96N05.A L at h3 ⊢
  norm_num only [Nat.cast_ofNat,Nat.cast_pow] at h3 ⊢
  unfold width a Article169.A94N20.eps at ha
  have ht' := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hu hj.le) hv)
    (Nat.cast_nonneg (α:=ℝ) b)
  linarith only [ha,h3,ht',mul_le_mul_of_nonneg_left hw hj.le]

def table (b : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _ => (3*Q,3*Q,3*Q,3*Q)
  | d+1, j =>
    let t := table b d (j+1)
    let x := step b 0 j t.1 Q Q
    let y := step b 1 j t.2.1 t.1 x
    let z := step b 2 j t.2.2.1 t.2.1 y
    (x,y,z,step b 3 j t.2.2.2 t.2.2.1 z)

include hle in
theorem certify (hn : threshold ≤ N) (d j : ℕ) :
    (Q:ℝ)*M b N 1 j ≤ (table b d j).1 ∧
    (Q:ℝ)*M b N 2 j ≤ (table b d j).2.1 ∧
    (Q:ℝ)*M b N 3 j ≤ (table b d j).2.2.1 ∧
    (Q:ℝ)*M b N 4 j ≤ (table b d j).2.2.2 := by
  induction d generalizing j with
  | zero =>
    have h (k : ℕ) (hk : k ≤ 4) : (Q:ℝ)*M b N k j ≤ ((3*Q:ℕ):ℝ) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (3:ℝ)]
      exact mul_le_mul_of_nonneg_left (crude b hb hle hn hk j) (by positivity)
    exact ⟨h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩
  | succ d ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (j+1)
    have h0 (i : ℕ) : (Q:ℝ)*M b N 0 i ≤ Q :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (start b hb N _)
    have hx := advance b hb hn (k:=0) h1 (h0 _) (h0 _)
    have hy := advance b hb hn (k:=1) h2 h1 hx
    have hz := advance b hb hn (k:=2) h3 h2 hy
    exact ⟨hx,hy,hz,advance b hb hn (k:=3) h4 h3 hz⟩
end Moments

def V3 : ℝ := 0.0747637796207387417110383050508517040420349088051548
def V4 : ℝ := 0.0008744777495861290577906637755753271136861817373501

theorem numeric3 : (table b3 360 0).2.2.1 =
    747637796207387417110383050508517040420349088051548 := by decide +kernel
theorem numeric4 : (table b4 360 0).2.2.2 =
    8744777495861290577906637755753271136861817373501 := by decide +kernel

theorem three_rows (hn : threshold ≤ N) :
    (∑ m ∈ pool N 3 (Cases95.width 3), (m:ℝ)⁻¹) ≤ V3 := by
  have h := (certify b3 (by decide) (by decide) hn 360 0).2.2.1
  rw [numeric3] at h
  norm_num [Q,M] at h
  rw [show Cases95.width 3 = width b3 by norm_num [Cases95.width,a,width,b3]]
  norm_num [V3]
  linarith only [h]

theorem four_rows (hn : threshold ≤ N) :
    (∑ m ∈ pool N 4 (Cases95.width 4), (m:ℝ)⁻¹) ≤ V4 := by
  have h := (certify b4 (by decide) (by decide) hn 360 0).2.2.2
  rw [numeric4] at h
  norm_num [Q,M] at h
  rw [show Cases95.width 4 = width b4 by norm_num [Cases95.width,a,width,b4]]
  norm_num [V4]
  linarith only [h]
#print axioms three_rows
#print axioms four_rows

open Switch95 (rowset ready)
open Transfer95 (f test sumRow cells Ready row primeBand)
open A88N05 (region)
open A90N09.Joint (weight payment)
open Product86 (exceptionSet)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open B95N20 (rate)
open A94N20 (densitySave)
variable {S : Finset ℕ} {V : ℝ}

/-- Use the actual sieve mass before bounding the row count. -/
theorem transfer (hn : threshold ≤ N) (he : Even N) (hs : Ready N S) :
    (∑ x ∈ region S (Transfer95.P N) N, test N x) ≤ rate N * (region S (Transfer95.P N) N).card + Transfer95.E N := by
  let T := Transfer95.P N
  have hc : A90N09.Joint.Flex.Compatible S T N := by
    intro q hq
    refine ⟨fun m hm ↦ hs.cop m hm q hq,?_⟩
    intro p hp
    obtain ⟨_,pr,hl⟩ := mem_filter.mp hp
    exact (A90N09.Joint.Flex.eligible hn pr hl).2 q hq
  have h : |(∑ x ∈ region S T N, payment N (weight N) x) -
      ∑ q ∈ A90N09.Joint.moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (A90N09.Joint.Flex.distribution S T hn (primeBand hn) hs.range hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP S T N q).card:ℝ) * weight N q - _| ≤ _
    rw [mul_comm _ (weight N q),← mul_sub,abs_mul]
  rw [A90N09.Joint.Flex.collect] at h
  have ht := sum_le_sum (s:=region S T N) fun x hx ↦ A90N09.Joint.Flex.dominates S T hn hx
  change (∑ x ∈ region S T N, test N x) ≤ _ at ht
  change (∑ x ∈ region S T N, test N x) ≤ rate N * (region S T N).card + H N / 10^241
  unfold rate Annulus94.epsilon
  linarith only [ht,(abs_le.mp h).2,(abs_le.mp (A93N19.small_cost S T hn he)).2]

def rho : ℝ := 1.00000000000000000000000000000000001
def delta (N s : ℕ) := sumRow N s - rate N * cells N s
def gap (N k : ℕ) := ∑ s ∈ rowset N k, (max (delta N s) 0 - f N s * delta N s)
def room (N k : ℕ) (V : ℝ) := rho * V * ((N:ℝ)/log N) -
    ∑ s ∈ rowset N k, f N s * cells N s
def saving (N k : ℕ) (V : ℝ) :=
  gap N k + rate N * room N k V + rho * V * densitySave N

theorem gap_nn (hn : threshold ≤ N) (hk : 1 ≤ k) : 0 ≤ gap N k := by
  refine sum_nonneg fun s hs => sub_nonneg.mpr ?_
  obtain ⟨hl,hu,_⟩ := row hn (ready hn hk) hs
  rcases le_total (delta N s) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hl h).trans (le_max_right _ _)
  exact (mul_le_of_le_one_left h hu).trans (le_max_left _ _)

theorem room_nn (hn : threshold ≤ N) (hk : 1 ≤ k)
    (hv : (∑ m ∈ pool N k (Cases95.width k), (m:ℝ)⁻¹) ≤ V) :
    0 ≤ room N k V := by
  have hl := log_natCast_nonneg N
  have hs : (∑ m ∈ rowset N k, 1/(m:ℝ)) ≤ V := by
    simp only [one_div]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (Cases95.sub hn)
      fun _ _ _ => by positivity) hv
  unfold room rho
  rw [sub_nonneg,mul_right_comm]
  refine le_trans (sum_le_sum fun s h => (row hn (ready hn hk) h).2.2) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem saving_lower (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k)
    (hv : (∑ m ∈ pool N k (Cases95.width k), (m:ℝ)⁻¹) ≤ V) :
    rho * V * densitySave N ≤ saving N k V :=
  le_add_of_nonneg_left (add_nonneg (gap_nn hn hk)
    (mul_nonneg (B95N20.rate_nn hn he) (room_nn hn hk hv)))

theorem saving_nn (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k)
    (hv : (∑ m ∈ pool N k (Cases95.width k), (m:ℝ)⁻¹) ≤ V) :
    0 ≤ saving N k V := by
  have hV := le_trans (show 0 ≤ ∑ m ∈ pool N k (Cases95.width k), (m:ℝ)⁻¹ from
    sum_nonneg fun _ _ => by positivity) hv
  exact le_trans (mul_nonneg (mul_nonneg (by norm_num [rho]) hV)
    (A94N20.densitySave_nn hn he)) (saving_lower hn he hk hv)

theorem weighted (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k) (V : ℝ) :
    (∑ s ∈ rowset N k, f N s * sumRow N s) + saving N k V ≤
      A94N20.coeff * (rho * V) * H N + H N / 10^241 := by
  let T := (rowset N k).filter fun s => 0 ≤ delta N s
  have hs : Ready N T := Transfer95.ready_sub (ready hn hk) (filter_subset _ _)
  have h : (∑ s ∈ rowset N k, f N s * delta N s) + gap N k =
      ∑ s ∈ T, delta N s := by
    unfold gap T
    rw [← sum_add_distrib,sum_filter]
    refine sum_congr rfl fun s _ => ?_
    split
    · rename_i hp
      rw [max_eq_left hp]
      ring
    · rename_i hp
      rw [max_eq_right (le_of_not_ge hp)]
      ring
  have ht : ∑ s ∈ T, delta N s ≤ H N / 10^241 := by
    have hc : ∑ s ∈ T, cells N s = ((region T (Transfer95.P N) N).card:ℝ) := by
      simpa [cells] using Clip94.fibers N T (Transfer95.P N) (fun _ ↦ True) (fun _ ↦ 1)
    rw [show (∑ s ∈ T, delta N s) =
        (∑ s ∈ T, sumRow N s) - rate N * ∑ s ∈ T, cells N s by
          simp only [delta,sum_sub_distrib,← mul_sum],Transfer95.total,hc,sub_le_iff_le_add']
    exact transfer hn he hs
  have hw := h.trans_le ht
  simp only [delta,mul_sub,mul_left_comm (f N _) (rate N),sum_sub_distrib,← mul_sum] at hw
  have hid : rho*V*densitySave N + rate N * (rho*V*((N:ℝ)/log N)) =
      A94N20.coeff * (rho*V) * H N := by
    unfold densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold saving room
  linarith only [hw,hid]

#print axioms weighted

def base (N : ℕ) := A96N04.unused N + saving N 3 V3
def credit (N : ℕ) := A96N04.excess N + base N

theorem base_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ base N :=
  add_nonneg (A96N04.unused_nn hn) (saving_nn hn he (by decide : 1 ≤ 3) (three_rows hn))

theorem credit_lower (hn : threshold ≤ N) (he : Even N) :
    3*((part N 4).card:ℝ)^2 / B95N20.scale N + A96N04.unused N +
      rho * V3 * densitySave N ≤ credit N := by
  unfold credit base
  linarith only [A96N04.excess_floor hn he,saving_lower hn he (by decide : 1 ≤ 3) (three_rows hn)]

theorem fourth (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + credit N <
      0.598110236965909933712230849885450038655524894 * H N := by
  have h := weighted hn he (k:=3) (by decide) V3
  rw [← A96N04.invoice hn] at h
  unfold A94N20.coeff A94N20.massCap A94N20.excCap V3 rho at h
  unfold credit base
  unfold V3
  linarith only [h,P13.hpos (above hn)]

#print axioms fourth

open Switch95 (marked co pair data guarded subtotal)
lemma row_cost (hn : threshold ≤ N) (hk : 1 ≤ k) :
    (∑ m ∈ part N (k+1), log m / log N) ≤ ∑ s ∈ rowset N k, f N s * sumRow N s := by
  rw [subtotal hn]
  have hh : (∑ s ∈ rowset N k, f N s * sumRow N s) =
      ∑ x ∈ region (rowset N k) (Transfer95.P N) N, f N x.1 * test N x := by
    rw [← show (∑ s ∈ rowset N k, ∑ x ∈ region {s} (Transfer95.P N) N, f N x.1 * test N x) =
        ∑ x ∈ region (rowset N k) (Transfer95.P N) N, f N x.1 * test N x by
      simpa using Clip94.fibers N (rowset N k) (Transfer95.P N) (fun _ ↦ True) (fun x ↦ f N x.1 * test N x)]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sumRow,mul_sum]
    exact sum_congr rfl fun x hx ↦ by rw [mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  rw [hh]
  apply sum_le_sum_of_injOn pair
  · intro x hx y hy h
    have e₁ : co x = co y := congrArg Prod.fst h
    have e₂ : x.2 = y.2 := congrArg Prod.snd h
    have e : x.1 = y.1 := (Switch95.factor hn hx).1.symm.trans
      ((congrArg₂ (· * ·) e₁ e₂).trans (Switch95.factor hn hy).1)
    exact Sigma.ext e (heq_of_eq e₂)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨e,h,_⟩ := Switch95.factor hn hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem co hx,h⟩,
      e.trans_le (data hn (mem_sigma.mp hx).1).2.1.le⟩
  · intro x hx
    obtain ⟨e,h,_⟩ := Switch95.factor hn hx
    have hm := (mem_sigma.mp hx).1
    have hg : test N (pair x) = 1 := by
      simp only [test,B90N03.test,siftInd,C86N05.rem,pair,e]
      exact ite_eq_left (guarded hn hm)
    rw [hg,mul_one]
    obtain ⟨hu,hv,_⟩ := data hn hm
    have ho : 0 < co x := Nat.pos_of_ne_zero fun hz ↦ by rw [hz,zero_mul] at e; omega
    have hl : (x.2:ℝ) ≤ N / (co x:ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr ho),mul_comm]
      exact_mod_cast e.trans_le hv.le
    exact div_le_div_of_nonneg_right (log_le_log
      (Nat.cast_pos.mpr (mem_filter.mp h).2.1.pos) hl) (log_natCast_nonneg N)
  · intro x hx _
    have hs := (mem_product.mp (mem_filter.mp hx).1).1
    exact mul_nonneg (row hn (ready hn hk) hs).1 (Transfer95.nn _ _)


theorem fifth (hn : threshold ≤ N) (he : Even N) :
    ((part N 5).card:ℝ) + saving N 4 V4 <
      0.006995821996689032462605143084470178312920496 * H N := by
  have h := weighted hn he (k:=4) (by decide) V4
  have hl := row_cost hn (k:=4) (by decide)
  have ht := Cases95.total hn 4
  have hs := saving_nn hn he (k:=4) (by decide) (four_rows hn)
  unfold A94N20.coeff A94N20.massCap A94N20.excCap rho at h
  unfold V4 at h hs ⊢
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 1-1/10^236)
  linarith only [ht,h,hl,hs,P13.hpos (above hn)]

#print axioms fifth

/- The opposite product of every member of rest has the same
two-prime support. Count them together near the endpoint. -/
open A90N09 (edge)
open A96N10 (column column_bound integral)
open C86N05 (strip rem W)
open A86N05 (kernel)
open A95N10 (logpos)
variable {X : ℕ}
theorem represent (hn : threshold ≤ N) (hm : m ∈ rest N) (hx : N-m ≤ X) :
    m ∈ (strip N (1/6) edge).biUnion (fun r ↦ (column N X r).image (fun q ↦ N-r*q)) := by
  obtain ⟨ha,_⟩ := mem_filter.mp (mem_filter.mp hm).1
  obtain ⟨x,hmem,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  obtain ⟨r,q,pr,pq,_,hu,e,hb⟩ := Distinct94.ordered hn hmem
  have hx' : x ∈ region (Annulus94.support N) (Annulus94.support N) N := by
    rcases mem_union.mp hmem with h|h
    · exact Composite94.wide_sub hn (Distinct94.W_sub N h)
    exact Composite94.shell_sub hn (Distinct94.T_sub N h)
  obtain ⟨ha,hc⟩ := mem_product.mp (mem_filter.mp hx').1
  have hr : r ∈ Annulus94.support N := by
    have hv : r ∣ x.1*x.2 := e.symm ▸ dvd_mul_right r q
    rcases pr.dvd_mul.mp hv with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq pr (mem_filter.mp ha).2.1).mp h).symm ▸ ha
    exact ((Nat.prime_dvd_prime_iff_eq pr (mem_filter.mp hc).2.1).mp h).symm ▸ hc
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have hl := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hr).2.2
  have hh := log_le_log (Nat.cast_pos.mpr pr.pos) hb
  rw [log_rpow hN] at hl hh
  have hrN : r < N := (show r < r*q by simpa using Nat.mul_lt_mul_of_pos_left pq.one_lt pr.pos).trans_le hu
  have hqN := (Nat.le_mul_of_pos_left q pr.pos).trans hu
  unfold rem at hx ⊢
  rw [e,Nat.sub_sub_self hu] at hx
  rw [e]
  refine mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hrN,pr⟩,
    (le_div_iff₀ (logpos hn)).mpr ?_,(div_le_iff₀ (logpos hn)).mpr hh⟩,
    mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqN),pq,hx⟩,rfl⟩⟩
  exact hl.le

theorem concentration (hn : threshold ≤ N) (hx : Sector.tiny N ≤ (X:ℝ))
    {T : Finset ℕ} (ht : T ⊆ rest N) (h : ∀ m ∈ T, N-m ≤ X) :
    (T.card:ℝ) * log N ≤ 1.252762 * X := by
  have hs : T ⊆ (strip N (1/6) edge).biUnion (fun r ↦ (column N X r).image (fun q ↦ N-r*q)) :=
    fun m hm ↦ represent hn (ht hm) (h m hm)
  have hk : T.card ≤ ∑ r ∈ strip N (1/6) edge, (column N X r).card :=
    ((card_le_card hs).trans card_biUnion_le).trans (sum_le_sum fun _ _ ↦ card_image_le)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr hk
  rw [Nat.cast_sum] at hu
  refine (mul_le_mul_of_nonneg_right hu (logpos hn).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun _ hr ↦ column_bound hn hx hr).trans ?_
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (integral hn) (Nat.cast_nonneg (α:=ℝ) X),
    Nat.cast_nonneg (α:=ℝ) X]

#print axioms concentration

/-- The same endpoint estimate without a restriction on X. -/
theorem endpoint (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ rest N)
    (hm : m ∈ T) (hmin : ∀ r ∈ T, m ≤ r) :
    (T.card:ℝ) ≤ 1.252762 * (N:ℝ) * (1-size N m) + H N / 10^150 := by
  have hl := A96N12.rest_lt hn (ht hm)
  have h0 := ((Distinct94.shape hn (mem_filter.mp (mem_filter.mp (ht hm)).1).1).2.2.resolve_left (mem_filter.mp (mem_filter.mp (ht hm)).1).2).1
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have hL := logpos hn
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt h0)
  have h := log_le_sub_one_of_pos (div_pos hp hN)
  rw [log_div hp.ne' hN.ne',le_sub_iff_add_le,le_div_iff₀ hN] at h
  have hh : ((N-m:ℕ):ℝ) / log N ≤ (N:ℝ) * (1-size N m) := by
    rw [Nat.cast_sub hl.le,size]
    field_simp
    linarith only [h]
  have hb : ∀ r ∈ T, N-r ≤ N-m := fun r hr ↦ Nat.sub_le_sub_left (hmin r hr) N
  by_cases hx : Sector.tiny N ≤ ((N-m:ℕ):ℝ)
  · have hv := (le_div_iff₀ hL).mpr (concentration hn hx ht hb)
    rw [mul_div_assoc] at hv
    have := P13.hpos (above hn)
    linarith only [hv,hh,this]
  have hs : T ⊆ Ico m N := fun r hr ↦ mem_Ico.mpr ⟨hmin r hr,A96N12.rest_lt hn (ht hr)⟩
  have hc := card_le_card hs
  rw [Nat.card_Ico] at hc
  have hk := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ((le_of_not_ge hx).trans (Sector.tiny_bound hn))
  linarith only [hk,hh,div_nonneg (Nat.cast_nonneg (α:=ℝ) (N-m)) hL.le]

theorem quadratic (hn : threshold ≤ N) {T : Finset ℕ} (ht : T ⊆ rest N) :
    (T.card:ℝ) * ((T.card:ℝ)+1 - 2 * (H N / 10^150)) ≤
      1.252762 * N * B95N20.excess N T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp [B95N20.excess]
    obtain ⟨m,hm,hmin⟩ := T.exists_min_image id hne
    have hc := endpoint hn ht hm hmin
    have hi := ih (T.erase m) (erase_ssubset hm) ((erase_subset m T).trans ht)
    rw [← card_erase_add_one hm,Nat.cast_add,Nat.cast_one] at hc ⊢
    unfold B95N20.excess at hi ⊢
    rw [← add_sum_erase _ _ hm]
    linarith only [hi,hc]

#print axioms quadratic

def count (N k : ℕ) : ℝ := (part N k).card
def energy (N k : ℕ) := B95N20.excess N (part N k)
def q (N : ℕ) := 1.252762 * (N:ℝ)
def C4 : ℝ := 0.598110236965909933712230849885450038655524894
def C34 : ℝ := 6.067565749011582150269553070885450038655524894

lemma qp (hn : threshold ≤ N) : 0 < q N :=
  mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn)))

lemma count_nn (N k : ℕ) : 0 ≤ count N k := Nat.cast_nonneg _

lemma exact4 (N : ℕ) : A96N04.excess N = 1.5 * energy N 4 := by
  unfold A96N04.excess energy B95N20.excess
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

lemma part_sub (N k : ℕ) : part N k ⊆ rest N := filter_subset _ _

/-- Both groups use the same set of possible opposite semiprimes.
The square on the left keeps the cross term between multiplicities. -/
theorem joint (hn : threshold ≤ N) {i j : ℕ} (hij : i ≠ j) :
    (count N i + count N j) * (count N i + count N j + 1 - 2*(H N/10^150)) ≤
      q N * (energy N i + energy N j) := by
  have hd : Disjoint (part N i) (part N j) := disjoint_left.mpr fun _ hi hj =>
    hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have h := quadratic hn (union_subset (part_sub N i) (part_sub N j))
  rw [card_union_of_disjoint hd,Nat.cast_add,B95N20.excess,sum_union hd] at h
  exact h

/-- Constraint on the joint population of two- and four-factor terms,
retaining the actual two-factor logarithmic moment. -/
theorem joint24 (hn : threshold ≤ N) (he : Even N) :
    1.5 * ((count N 2 + count N 4) *
      (count N 2 + count N 4 + 1 - 2*(H N/10^150))) <
    q N * (C4*H N - count N 4 - base N + 1.5 * energy N 2) := by
  have h : count N 4 + (A96N04.excess N + base N) < C4*H N := fourth hn he
  rw [exact4] at h
  linarith only [joint hn (show (2:ℕ) ≠ 4 by decide),mul_lt_mul_of_pos_left h (qp hn)]

/-- Tangent to the quadratic estimate at c H + H / 10^150.
The denominator has size N rather than N log N. -/
def lift (N : ℕ) (c t u : ℝ) :=
  (t*(H N)^2 + q N*u)/(q N + c*H N)

lemma tangent (hn : threshold ≤ N) {x z u c t r : ℝ}
    (hx : 0 ≤ x) (hc : 0 < c) (hr : 0 < r)
    (ht : t ≤ r*(c^2 - 2*c/10^150 - 1/10^300))
    (h1 : x + r*z + u < c*H N)
    (h2 : x * (x+1 - 2*(H N/10^150)) ≤ q N*z) :
    x + lift N (2*r*c) t u < c*H N := by
  have hp := P13.hpos (above hn)
  have hq := qp hn
  rw [lift,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h1 hq,mul_le_mul_of_nonneg_left h2 hr.le,
    mul_nonneg hr.le (sq_nonneg (x - (c*H N + H N/10^150))),
    mul_le_mul_of_nonneg_right ht (sq_nonneg (H N)),mul_nonneg hr.le hx]

def lift4 (N : ℕ) := lift N (3*C4) 0.5366037833451254006215732492003505785 (base N)
def best (N : ℕ) := max (credit N) (lift4 N)

theorem four_best (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + best N < 0.598110236965909933712230849885450038655524894 * H N := by
  rw [best,add_max,max_lt_iff]
  refine ⟨fourth hn he,?_⟩
  have h : count N 4 + (A96N04.excess N + base N) < C4*H N := fourth hn he
  rw [exact4,← add_assoc] at h
  have hi := tangent hn (count_nn N 4) (by norm_num [C4] : 0 < C4)
    (by norm_num : (0:ℝ)<1.5)
    (t:=0.5366037833451254006215732492003505785) (by norm_num [C4]) h
    (quadratic hn (part_sub N 4))
  rw [show (2:ℝ)*1.5 = 3 by norm_num] at hi
  exact hi

theorem best_lower (hn : threshold ≤ N) (he : Even N) :
    0.5366037833451254006215732492003505785*(H N)^2 / (q N + 3*C4*H N) ≤ best N := by
  have hp := P13.hpos (above hn)
  have hq := qp hn
  have hc : 0 < C4 := by norm_num [C4]
  refine le_trans ?_ (le_max_right _ _)
  unfold lift4 lift
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hq.le (base_nn hn he))) (by positivity)

theorem best_pos (hn : threshold ≤ N) (he : Even N) : 0 < best N := by
  have hp := P13.hpos (above hn)
  have hq := qp hn
  have hc : 0 < C4 := by norm_num [C4]
  exact lt_of_lt_of_le (by positivity) (best_lower hn he)

theorem four (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) < 0.598110236965909933712230849885450038655524894 * H N := by
  linarith only [four_best hn he,best_pos hn he]

#print axioms joint24
#print axioms tangent
#print axioms four_best
#print axioms best_lower
#print axioms four

/- Use the same endpoint budget for parts 3 and 4. The full cubic
energy has coefficient one, so half of the quartic energy remains. -/
def base34 (N : ℕ) := A96N10.base N + base N + 0.5 * energy N 4
def lift34 (N : ℕ) :=
  lift N (2*C34) 36.81535411857848191755075680708951802226 (base34 N)

theorem energy_nn (hn : threshold ≤ N) (k : ℕ) : 0 ≤ energy N k := by
  unfold energy B95N20.excess
  refine sum_nonneg fun m hm => ?_
  have h0 := ((Distinct94.shape hn (mem_filter.mp (mem_filter.mp (part_sub N k hm)).1).1).2.2.resolve_left
    (mem_filter.mp (mem_filter.mp (part_sub N k hm)).1).2).1
  have h : size N m ≤ 1 := by
    rw [size,div_le_iff₀ (logpos hn),one_mul]
    exact log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans h0))
      (Nat.cast_le.mpr (A96N12.rest_lt hn (part_sub N k hm)).le)
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr h)

theorem together (hn : threshold ≤ N) (he : Even N) :
    count N 3 + count N 4 + lift34 N < C34 * H N := by
  have h : count N 3 + count N 4 + 1 * (energy N 3 + energy N 4) + base34 N <
      C34 * H N := by
    have h3 := A96N10.three hn he
    have h4 := fourth hn he
    unfold credit at h4
    rw [exact4] at h4
    unfold B95N20.credit at h3
    unfold C34 base34 A96N10.base count
    unfold energy at h4 ⊢
    linarith only [h3,h4]
  have ih := tangent hn (add_nonneg (count_nn N 3) (count_nn N 4))
    (by norm_num [C34] : 0 < C34) (by norm_num : (0:ℝ)<1)
    (t:=36.81535411857848191755075680708951802226) (by norm_num [C34]) h
    (joint hn (show (3:ℕ) ≠ 4 by decide))
  rw [mul_one] at ih
  exact ih

def diff4 : ℝ := 0.000000000000000001247059844074549961344475106

/-- Place the two-group tangent at the four-factor cap plus the
lower threshold for part 2 in a failure of the target. -/
def K2 : ℝ := 0.872212102526370887255062386030079783031554608
def C24 : ℝ := C4 + K2
def slope : ℝ := 3*C24
def intercept : ℝ := 3.242771673015080846251923109428950165015934698
def coupled (N : ℕ) :=
  (intercept*(H N)^2 + q N*(base N - 1.5*energy N 2) +
    slope*H N*(count N 2-K2*H N)) / (q N+slope*H N)

lemma slope_pos : 0 < slope := by norm_num [slope,C24,C4,K2]

theorem four_coupled (hn : threshold ≤ N) (he : Even N) :
    count N 4 + coupled N < C4 * H N := by
  have hp := P13.hpos (above hn)
  have hq := qp hn
  have hs := slope_pos
  have h : count N 4 + (A96N04.excess N + base N) < C4*H N := fourth hn he
  rw [exact4] at h
  have hc : count N 2 + count N 4 + 1.5*(energy N 2 + energy N 4) +
      (base N - 1.5 * energy N 2 + (K2*H N-count N 2)) < C24*H N := by
    unfold C24
    linarith only [h]
  have ht := tangent hn (add_nonneg (count_nn N 2) (count_nn N 4))
    (by norm_num [C24,C4,K2] : 0 < C24) (by norm_num : (0:ℝ)<1.5)
    (t:=intercept) (by norm_num [intercept,C24,C4,K2]) hc
    (joint hn (show (2:ℕ) ≠ 4 by decide))
  have hd : 0 < q N+slope*H N := by positivity
  rw [show 2*1.5*C24 = slope by unfold slope; ring,lift,← lt_sub_iff_add_lt',div_lt_iff₀ hd] at ht
  rw [coupled,← lt_sub_iff_add_lt',div_lt_iff₀ hd]
  rw [show C24 = C4 + K2 from rfl] at ht
  linarith only [ht]

#print axioms four_coupled

/-- The old and current four-factor credits are alternative bounds.
Charge the difference of the caps only to the old credit. -/
def combined4 (N : ℕ) := max (max (best N) (coupled N)) (Risk96.fourReturn N - diff4*H N)
def combined34 (N : ℕ) := max (A96N10.gain N + combined4 N) (lift34 N)

theorem combined_four (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + combined4 N < 0.598110236965909933712230849885450038655524894 * H N := by
  rw [combined4,add_max,max_lt_iff]
  refine ⟨?_,?_⟩
  · rw [add_max,max_lt_iff]
    exact ⟨four_best hn he,four_coupled hn he⟩
  unfold diff4
  linarith only [Risk96.fourth hn he]

theorem joint_floor (hn : threshold ≤ N) (he : Even N) :
    36.81535411857848191755075680708951802226 * (H N)^2 /
      (q N + 2*C34*H N) ≤ combined34 N := by
  have hp := P13.hpos (above hn)
  have hq := qp hn
  have hc : 0 < C34 := by norm_num [C34]
  have hb : 0 ≤ base34 N := add_nonneg (add_nonneg (A96N10.base_nn hn he) (base_nn hn he))
    (mul_nonneg (by norm_num) (energy_nn hn 4))
  refine le_trans ?_ (le_max_right _ _)
  unfold lift34 lift
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hq.le hb)) (by positivity)

theorem three_four (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + (part N 4).card + combined34 N <
      6.067565749011582150269553070885450038655524894 * H N := by
  rw [combined34,add_max,max_lt_iff]
  exact ⟨by linarith only [A96N10.upper hn he,combined_four hn he],together hn he⟩

def premium (N : ℕ) := combined34 N - B95N20.credit N + saving N 4 V4

theorem premium_pos (hn : threshold ≤ N) (he : Even N) : 0 < premium N := by
  have h : A96N10.gain N + combined4 N ≤ combined34 N := le_max_left _ _
  have h' : best N ≤ combined4 N := le_trans (le_max_left _ _) (le_max_left _ _)
  unfold premium
  linarith only [h,h',best_pos hn he,A96N10.gain_credit hn,
    saving_nn hn he (k:=4) (by decide) (four_rows hn)]

theorem high (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) - (part N 2).card + B95N20.credit N + premium N <
      6.074561571008271182732158213969920216968445391 * H N := by
  unfold premium
  linarith only [Pair95.split hn,three_four hn he,fifth hn he,
    High95.six hn he,P13.hpos (above hn)]

theorem gain (hn : threshold ≤ N) (he : Even N) :
    0.000400549748684163825181786030079783031554609 * H N + premium N +
      A96N11.supplement N < Risk96.release N := by
  unfold Risk96.release
  linarith only [high hn he]

/-- Strict improvement even when one retains the entire R96 premium. -/
theorem gain_compat (hn : threshold ≤ N) (he : Even N) :
    0.000400549748684162578121941955529821687079503 * H N + Risk96.premium N +
      A96N11.supplement N + saving N 4 V4 < Risk96.release N := by
  have h : A96N10.gain N + combined4 N ≤ combined34 N := le_max_left _ _
  have hc : Risk96.fourReturn N - diff4*H N ≤ combined4 N := le_max_right _ _
  have hg := gain hn he
  unfold diff4 at hc
  unfold premium at hg
  unfold Risk96.premium
  linarith only [hc,h,hg]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) (b : Bool) :
    0.872212102526370887255062386030079783031554608 * H N + premium N +
      A96N11.supplement N + A96N08.unused N b + A96N08.extra N <
      ((A96N08.hard N b).card:ℝ) := by
  have h := Risk96.filtered hn he b
  unfold Risk96.hardPrice at h
  linarith only [h,hd,gain hn he,P13.hpos (above hn)]

#print axioms joint_floor
#print axioms combined_four
#print axioms three_four
#print axioms premium_pos
#print axioms high
#print axioms gain
#print axioms gain_compat
#print axioms forced

theorem two_forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    K2*H N + premium N + A96N11.supplement N + Pair95.retained N +
      (B95N17.bad N).card < count N 2 := by
  have h := Risk96.margin hn he
  unfold Risk96.limit Pair95.quadLimit Pair95.limit at h
  rw [count,B95N17.exact_count hn,Nat.cast_add]
  unfold K2
  linarith only [h,hd,gain hn he,P13.hpos (above hn)]

/-- With the article target still failing, no count of part 2 appears
on the right. Only its actual logarithmic moment can reduce this floor. -/
theorem forced_credit (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (intercept*(H N)^2 + q N*(base N - 1.5*energy N 2) + slope*H N*premium N) /
      (q N+slope*H N) < combined4 N := by
  have hp := P13.hpos (above hn)
  have hs := slope_pos
  have hq := qp hn
  have h : premium N < count N 2-K2*H N := by
    linarith only [two_forced hn he hd,A96N11.supplement_nn N,Pair95.retained_nn hn he,
      Nat.cast_nonneg (α:=ℝ) (B95N17.bad N).card]
  refine lt_of_lt_of_le ?_ (show coupled N ≤ combined4 N from
    le_trans (le_max_right _ _) (le_max_left _ _))
  unfold coupled
  exact div_lt_div_of_pos_right (add_lt_add_right
    (mul_lt_mul_of_pos_left h (mul_pos hs hp)) _) (by positivity)

#print axioms two_forced
#print axioms forced_credit
end Article169.A97N04
