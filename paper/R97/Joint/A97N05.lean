import Risk96

/-! Backward reciprocal moments on the full two-prime triangle.
The new degree j estimates use the lower-dimensional estimate at degree j
even for the strip error. This permits integer rounding at 46 decimal places.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A97N05
open Finset Real
open Square94 (part)
open A95N05 (a pool)
open A96N05 (M width)
open V04 (size)
open private Article169.A94N20.eps from A94N20
variable {N k j m : ℕ}

def b : ℕ := 50000000000000000002
def L : ℕ := 10^18
def Q : ℕ := 10^46

def step (k j u v w : ℕ) : ℕ :=
  (b*L*((j+1)*u+v)+(j+1)*w) / ((j+1)*((k+1)*A96N05.A+b)*L) + 1

def table : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (4*Q,4*Q)
  | r+1, j =>
    let x := table r (j+1)
    let t := step 0 j x.1 Q Q
    (t,step 1 j x.2 x.1 t)

set_option maxHeartbeats 2000000 in
theorem numeric : (table 420 0).2 = 6836819390057090270316051445811421201225098149 := by
  decide +kernel

lemma advance (hn : threshold ≤ N) {u v w : ℕ}
    (hu : Q*M b N (k+1) (j+1) ≤ (u:ℝ)) (hv : Q*M b N k (j+1) ≤ (v:ℝ))
    (hw : Q*M b N k j ≤ (w:ℝ)) :
    Q*M b N (k+1) j ≤ (step k j u v w : ℝ) := by
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hd : 0 < ((j:ℝ)+1)*(((k:ℝ)+1)*A96N05.A+b)*L := by unfold A96N05.A b L; positivity
  have hr : b*L*((j+1)*u+v)+(j+1)*w ≤ step k j u v w * ((j+1)*((k+1)*A96N05.A+b)*L) := by
    unfold step
    rw [Nat.add_mul _ 1 ((j+1)*((k+1)*A96N05.A+b)*L),one_mul]
    exact (Nat.lt_div_mul_add (b:=(j+1)*((k+1)*A96N05.A+b)*L) (by unfold A96N05.A b L; positivity)).le
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hr
  push_cast at hc
  have ht := A96N05.backwards b (by decide) hn k j
  have ha := mul_le_mul_of_nonneg_left ht (show 0 ≤ (Q:ℝ)*10^38*((j:ℝ)+1) by positivity)
  rw [mul_add ((Q:ℝ)*10^38*((j:ℝ)+1)),mul_add ((Q:ℝ)*10^38*((j:ℝ)+1))] at ha
  have hx : (Q:ℝ)*10^38*((j:ℝ)+1)*(width b/((j:ℝ)+1)*M b N k (j+1)) =
      (Q:ℝ)*10^38*width b*M b N k (j+1) := by field_simp
  rw [hx] at ha
  have h1 := mul_le_mul_of_nonneg_left hu hj.le
  have h2 := mul_le_mul_of_nonneg_left hw hj.le
  apply le_of_mul_le_mul_right _ hd
  unfold width a Article169.A94N20.eps at ha
  unfold A96N05.A L at hc ⊢
  unfold b at ha hc h1 h2 hv ⊢
  unfold Q at ha h1 h2 hv ⊢
  norm_num only [Nat.cast_ofNat,Nat.cast_pow] at ha hc h1 h2 hv ⊢
  linarith only [ha,h1,h2,hv,hc]

lemma init (hn : threshold ≤ N) (hk : k = 1 ∨ k = 2) (j : ℕ) :
    (Q:ℝ)*M b N k j ≤ ((4*Q:ℕ):ℝ) := by
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ ((Geometric95.reciprocal hn
    (A96N05.width_pos b (by decide)).le k 0).trans ?_)
  · refine sum_le_sum fun m hm => ?_
    obtain ⟨hl,hu⟩ := A96N05.unit b (by decide) hm
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hl hu)
  · rcases hk with rfl|rfl <;>
      norm_num [Geometric95.cap,Geometric95.budget,Moment95.scale,b,width,
        a,Article169.A94N20.eps]

theorem certify (hn : threshold ≤ N) (r j : ℕ) :
    (Q:ℝ)*M b N 1 j ≤ (table r j).1 ∧ (Q:ℝ)*M b N 2 j ≤ (table r j).2 := by
  induction r generalizing j with
  | zero => exact ⟨init hn (.inl rfl) j,init hn (.inr rfl) j⟩
  | succ r ih =>
    obtain ⟨h1,h2⟩ := ih (j+1)
    have h0 (i : ℕ) : (Q:ℝ)*M b N 0 i ≤ Q := mul_le_of_le_one_right
      (Nat.cast_nonneg _) (A96N05.start b (by decide) N i)
    have ht := advance hn (k:=0) h1 (h0 (j+1)) (h0 j)
    exact ⟨ht,advance hn (k:=1) h2 h1 ht⟩

def volume : ℝ := 0.6836819390057090270316051445811421201225098149

theorem reciprocal (hn : threshold ≤ N) :
    (∑ m ∈ pool N 2 (Cases95.width 2), (m:ℝ)⁻¹) ≤ volume := by
  have h := (certify hn 420 0).2
  rw [numeric] at h
  norm_num [Q,M] at h
  rw [show Cases95.width 2 = width b by norm_num [Cases95.width,a,width,b]]
  norm_num [volume]
  linarith only [h]

#print axioms numeric
#print axioms advance
#print axioms reciprocal

open A95N10 (d S u count)
open B95N20 (V rate room returned saving credit)
open A94N20 (coeff densitySave)

theorem rows_sub (hn : threshold ≤ N) : S N ⊆ pool N 2 (Cases95.width 2) := by
  intro m hm
  have hu := (A95N10.info hn hm).2.2.1
  have hs : size N m ≤ 1-a := by
    change a ≤ 1-size N m at hu
    linarith only [hu]
  have hmN := (mem_Ioc.mp (A95N10.info hn hm).1).2
  have hlt : m < N := by
    refine lt_of_le_of_ne hmN ?_
    intro he
    rw [he,size,div_self (A95N10.logpos hn).ne'] at hs
    linarith only [hs,Geometric95.positive]
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hpq,hne,_⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  have pp := (A95N10.pinfo hn hp).1
  have pq := (A95N10.pinfo hn hq).1
  change p ≠ q at hne
  change size N (p*q) ≤ 1-a at hs
  have h0 := Nat.mul_pos pp.pos pq.pos
  have hl : [p,q].Perm (p*q).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp) (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · exact pp
      · exact pq)
  have sq : Squarefree (p*q) := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList h0.ne']
    exact hl.nodup_iff.mp (by simp [hne])
  refine mem_filter.mpr ⟨mem_range.mpr hlt,h0,sq,
    (A95N05.factor_card h0 sq).trans hl.length_eq.symm,?_,?_⟩
  · intro r hr
    have h := hl.mem_iff.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hr)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact (mem_filter.mp hp).2.1
    · exact (mem_filter.mp hq).2.1
  · change size N (p*q) ≤ _
    unfold Cases95.width
    linarith only [hs]

theorem triangle (hn : threshold ≤ N) : (∑ m ∈ S N, (1:ℝ)/m) ≤ volume := by
  simp only [one_div]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (rows_sub hn)
    fun _ _ _ => by positivity) (reciprocal hn)

def price : ℝ := volume * 1.00000000000000000000000000000000001
def freed : ℝ := (V-price)*coeff

theorem capacity (hn : threshold ≤ N) :
    (∑ s ∈ S N, u N s * count N s) ≤ price * ((N:ℝ)/log N) := by
  have hl := A95N10.logpos hn
  have h := sum_le_sum (s:=S N) fun _ hs => A95N10.row hn hs
  rw [← mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (triangle hn) (by positivity)).trans_eq ?_)
  unfold price
  ring

lemma identity (N : ℕ) :
    densitySave N + rate N * ((N:ℝ)/log N) = coeff * H N := by
  unfold densitySave rate Annulus94.epsilon coeff A94N20.excCap H
  ring

theorem saving_floor (hn : threshold ≤ N) (he : Even N) :
    freed * H N + price*densitySave N + returned N ≤ saving N := by
  have h := mul_le_mul_of_nonneg_left (capacity hn) (B95N20.rate_nn hn he)
  unfold saving room freed
  linarith only [h,congrArg (fun t : ℝ => (V-price)*t) (identity N)]

#print axioms triangle
#print axioms saving_floor
/-- The previous saving contains this fixed fraction of H for every N. -/
theorem freed_lower : 0.00000000000000000008570284335086298432879447 < freed := by
  norm_num [freed,V,price,volume,coeff,A94N20.massCap,A94N20.excCap]

lemma guaranteed (hn : threshold ≤ N) (he : Even N) :
    freed * H N ≤ saving N := by
  have h : 0 ≤ returned N := sum_nonneg fun _ hs =>
    mul_nonneg (B95N20.dp.le.trans (A95N10.info hn hs).2.2.1) (le_max_left _ _)
  linarith only [saving_floor hn he,h,mul_nonneg
    (show 0 ≤ price by norm_num [price,volume]) (A94N20.densitySave_nn hn he)]

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    0.00000000000000000008570284335086298432879447 * H N +
      B95N20.excess N (part N 3) + A95N10.refund N +
      price*densitySave N + returned N < credit N := by
  unfold credit
  linarith only [saving_floor hn he,mul_lt_mul_of_pos_right freed_lower (P13.hpos (above hn))]

def C3 : ℝ := 5.469455512045672216471619377130963931672572
def base3 (N : ℕ) := A96N10.base N - freed * H N
def gain3 (N : ℕ) := max (credit N + A96N10.extra N - freed * H N)
  (A96N10.lift N (base3 N))

lemma base3_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ base3 N := by
  unfold base3 A96N10.base
  linarith only [A95N10.refund_nn hn,A96N10.extra_nn hn,guaranteed hn he]

theorem gain3_floor (hn : threshold ≤ N) (he : Even N) :
    29.914943 * (H N)^2 / (1.252762 * N + 10.938 * H N) ≤ gain3 N := by
  have h := (A96N10.lift_mono hn (base3_nn hn he)).trans
    (le_max_right (credit N + A96N10.extra N - freed * H N) _)
  simpa only [gain3,A96N10.lift,mul_zero,add_zero] using h

theorem gain3_compatible (hn : threshold ≤ N) :
    A96N10.gain N ≤ freed * H N + gain3 N := by
  have hp := P13.hpos (above hn)
  have hf : 0 < freed := lt_trans (by norm_num) freed_lower
  have h := le_max_right (credit N + A96N10.extra N - freed * H N) (A96N10.lift N (base3 N))
  unfold A96N10.gain
  apply max_le
  · exact sub_le_iff_le_add'.mp (le_max_left _ _)
  refine le_trans ?_ (add_le_add le_rfl h)
  unfold A96N10.lift base3
  have hd : 0 < 1.252762 * (N:ℝ) + 10.938 * H N := by positivity
  rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ hd]
  linarith only [mul_pos hf (sq_pos_of_pos hp)]

theorem sharp3 (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + credit N + A96N10.extra N - freed * H N < C3 * H N := by
  have h : A96N12.positive N + A96N10.extra N ≤ H N / 10^241 := by
    linarith only [A96N10.weighted hn he,A96N12.bills N]
  have hc : coeff * price + 1/10^241 < C3 := by
    norm_num [C3,price,volume,coeff,A94N20.massCap,A94N20.excCap]
  rw [A96N12.triangle_identity hn]
  unfold freed
  linarith only [h,mul_lt_mul_of_pos_right hc (P13.hpos (above hn))]

theorem three (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + gain3 N < 5.469455512045672216471619377130963931672572 * H N := by
  have h := sharp3 hn he
  unfold C3 at h
  rw [gain3,add_max,max_lt_iff]
  refine ⟨by linarith only [h],?_⟩
  have hp := P13.hpos (above hn)
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  unfold credit at h
  have ht := mul_lt_mul_of_pos_left h (by positivity : 0 < 1.252762 * (N:ℝ))
  have hq := A96N10.quadratic hn (Subset.refl (part N 3))
  have hs := sq_nonneg (((part N 3).card:ℝ) - (5.469 * H N + H N / 10^150))
  rw [A96N10.lift,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  unfold base3 A96N10.base
  linarith only [ht,hq,hs,sq_nonneg (H N),Nat.cast_nonneg (α:=ℝ) (part N 3).card]

theorem three_numeric (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + 29.914943 * (H N)^2 / (1.252762 * N + 10.938 * H N) <
      5.469455512045672216471619377130963931672572 * H N :=
  lt_of_le_of_lt (add_le_add le_rfl (gain3_floor hn he)) (three hn he)

theorem three_plain (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) < 5.469455512045672216471619377130963931672572 * H N := by
  have hp := P13.hpos (above hn)
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (three_numeric hn he)

#print axioms three_numeric
#print axioms three_plain
#print axioms credit_floor
#print axioms gain3_floor
#print axioms gain3_compatible
#print axioms three
open Transfer95 (f cells)
open A88N05 (region)
open Switch95 (rowset ready)
open A90N09.Joint (moduli payment weight)
open Product86 (exceptionSet)

/-- Use the actual sieve payment at all cofactor lengths. -/
def invoice (N s : ℕ) := ∑ x ∈ region {s} (Transfer95.P N) N, payment N (weight N) x
def delta (N s : ℕ) := invoice N s - rate N * cells N s
def spent (N k : ℕ) := ∑ s ∈ rowset N k, f N s * invoice N s
def gap (N k : ℕ) := ∑ s ∈ rowset N k, (max 0 (delta N s) - f N s * delta N s)
def billable (N k : ℕ) := ∑ s ∈ rowset N k, f N s * cells N s

lemma transfer (hn : threshold ≤ N) (he : Even N) {T : Finset ℕ}
    (hs : Transfer95.Ready N T) :
    (∑ s ∈ T, delta N s) ≤ H N / 10^241 := by
  have hc : A90N09.Joint.Flex.Compatible T (Transfer95.P N) N := fun q hq =>
    ⟨fun _ h => hs.cop _ h q hq,fun _ h =>
      (A90N09.Joint.Flex.eligible hn (mem_filter.mp h).2.1 (mem_filter.mp h).2.2).2 q hq⟩
  have h₁ : ∑ s ∈ T, invoice N s = ∑ x ∈ region T (Transfer95.P N) N, payment N (weight N) x := by
    simpa [invoice] using Clip94.fibers N T (Transfer95.P N) (fun _ => True) (payment N (weight N))
  have h₂ : ∑ s ∈ T, cells N s = ((region T (Transfer95.P N) N).card:ℝ) := by
    simpa [cells] using Clip94.fibers N T (Transfer95.P N) (fun _ => True) (fun _ => 1)
  unfold delta rate Annulus94.epsilon
  rw [sum_sub_distrib,← mul_sum,h₁,h₂]
  have h : (∑ x ∈ region T (Transfer95.P N) N, payment N (weight N) x) ≤
      (∑ q ∈ moduli N, weight N q * A88N05.corrected T (Transfer95.P N) N (exceptionSet N) q) +
        H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl
      (A90N09.Joint.Flex.distribution T (Transfer95.P N) hn (Transfer95.primeBand hn) hs.range hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((A88N05.onAP T (Transfer95.P N) N q).card:ℝ) * weight N q ≤ _
    rw [← abs_mul]
    linarith only [le_abs_self (weight N q * (((A88N05.onAP T (Transfer95.P N) N q).card:ℝ) -
      A88N05.corrected T (Transfer95.P N) N (exceptionSet N) q))]
  rw [A90N09.Joint.Flex.collect] at h
  linarith only [h,A90N09.Joint.Flex.exceptional_cost T (Transfer95.P N) hn he]

lemma gap_nn (hn : threshold ≤ N) (hk : 1 ≤ k) : 0 ≤ gap N k := by
  refine sum_nonneg fun s hs => sub_nonneg.mpr ?_
  obtain ⟨hl,hu,_⟩ := Transfer95.row hn (ready hn hk) hs
  rcases le_total 0 (delta N s) with h|h
  · exact (mul_le_of_le_one_left h hu).trans (le_max_right _ _)
  exact (mul_nonpos_of_nonneg_of_nonpos hl h).trans (le_max_left _ _)

theorem weighted (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k) :
    spent N k + gap N k ≤ rate N * billable N k + H N / 10^241 := by
  have ht := transfer hn he (Transfer95.ready_sub (ready hn hk)
    (filter_subset (fun s => 0 ≤ delta N s) (rowset N k)))
  have hm : (∑ s ∈ rowset N k, max 0 (delta N s)) ≤ H N / 10^241 := by
    rwa [sum_filter,show (fun s => if 0 ≤ delta N s then delta N s else 0) =
      (fun s => max 0 (delta N s)) by
        funext s
        split
        · exact (max_eq_right (by assumption)).symm
        · exact (max_eq_left (le_of_not_ge (by assumption))).symm] at ht
  have heq : (∑ s ∈ rowset N k, f N s * delta N s) =
      spent N k - rate N * billable N k := by
    simp only [delta,mul_sub,mul_left_comm (f N _) (rate N),sum_sub_distrib,
      ← mul_sum,spent,billable]
  rw [gap,sum_sub_distrib,heq]
  linarith only [hm]

#print axioms weighted
open Switch95 (marked co pair)

def excess (N k : ℕ) := ∑ m ∈ part N (k+1), (k:ℝ)*(1-size N m)
lemma excess_nn (hn : threshold ≤ N) (k : ℕ) : 0 ≤ excess N k := by
  refine sum_nonneg fun m hm => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  obtain ⟨hm,hl,_⟩ := Switch95.data hn hm
  rw [size,div_le_one (A95N10.logpos hn)]
  exact log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans hm)) (Nat.cast_le.mpr hl.le)

theorem marked_le (hn : threshold ≤ N) (hk : 1 ≤ k) :
    ((part N (k+1)).card:ℝ) + excess N k ≤ spent N k := by
  have hx : ((part N (k+1)).card:ℝ) + excess N k =
      ∑ x ∈ marked N k, A96N12.mark N x.1 x.2 := by
    rw [marked,sum_sigma,excess,show ((part N (k+1)).card:ℝ) =
      ∑ _m ∈ part N (k+1), (1:ℝ) by simp,← sum_add_distrib]
    exact sum_congr rfl fun _ hm => (A96N12.marks_exact hn hm).symm
  have hy : spent N k = ∑ x ∈ region (rowset N k) (Transfer95.P N) N,
      f N x.1 * payment N (weight N) x := by
    rw [← show (∑ s ∈ rowset N k, ∑ x ∈ region {s} (Transfer95.P N) N,
        f N x.1 * payment N (weight N) x) = ∑ x ∈ region (rowset N k) (Transfer95.P N) N,
          f N x.1 * payment N (weight N) x by
      simpa using Clip94.fibers N (rowset N k) (Transfer95.P N) (fun _ => True)
        (fun x => f N x.1 * payment N (weight N) x)]
    refine sum_congr rfl fun s _ => ?_
    rw [invoice,mul_sum]
    exact sum_congr rfl fun x hh => by
      rw [mem_singleton.mp (mem_product.mp (mem_filter.mp hh).1).1]
  rw [hx,hy]
  apply sum_le_sum_of_injOn pair
  · intro x hx y hy h
    have h1 : co x = co y := congrArg Prod.fst h
    have h2 : x.2 = y.2 := congrArg Prod.snd h
    have e : x.1 = y.1 := (Switch95.factor hn hx).1.symm.trans
      ((congrArg₂ (· * ·) h1 h2).trans (Switch95.factor hn hy).1)
    exact Sigma.ext e (heq_of_eq h2)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨e,h,_⟩ := Switch95.factor hn hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem co hx,h⟩,
      e.trans_le (Switch95.data hn (mem_sigma.mp hx).1).2.1.le⟩
  · intro x hx
    obtain ⟨e,h,_⟩ := Switch95.factor hn hx
    have hm := (mem_sigma.mp hx).1
    obtain ⟨hu,hv,_⟩ := Switch95.data hn hm
    have hg : payment N (weight N) (pair x) = 1 :=
      A96N12.unit_pay hn (e.trans_le hv.le) (by
        change ∀ p ∈ _, ¬ p ∣ N - co x*x.2
        rw [e]
        exact Switch95.guarded hn hm)
    have ho : 0 < co x := Nat.pos_of_ne_zero fun hz => by rw [hz,zero_mul] at e; omega
    have hc := Nat.cast_pos (α:=ℝ) |>.mpr ho
    have hp := Nat.cast_pos (α:=ℝ) |>.mpr (mem_filter.mp h).2.1.pos
    have hn' := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
    have hl := A95N10.logpos hn
    rw [hg,mul_one]
    change 1-log (x.1:ℝ)/log N+log x.2/log N ≤ log ((N:ℝ)/co x)/log N
    rw [log_div hn'.ne' hc.ne',← e,Nat.cast_mul,log_mul hc.ne' hp.ne']
    exact le_of_eq (by field_simp; ring)
  · intro x hx _
    have hs := (mem_product.mp (mem_filter.mp hx).1).1
    exact mul_nonneg (Transfer95.row hn (ready hn hk) hs).1 ((Transfer95.nn N x).trans
      (A90N09.Joint.Flex.dominates _ _ hn hx))

#print axioms marked_le
def factor : ℝ := 1.00000000000000000000000000000000001
def allowance (N k : ℕ) (v : ℝ) :=
  gap N k + rate N * (v*factor*((N:ℝ)/log N) - billable N k) + v*factor*densitySave N
def rebate (N k : ℕ) (v : ℝ) := spent N k - (part N (k+1)).card + allowance N k v
def v4 : ℝ := 0.07476377962073874171103830505090
def v5 : ℝ := 0.00087447774958612905779066377560

lemma allowance_floor (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k)
    {v : ℝ} (hv : (∑ s ∈ rowset N k, 1/(s:ℝ)) ≤ v) :
    gap N k + v*factor*densitySave N ≤ allowance N k v := by
  have hl := A95N10.logpos hn
  have hu : billable N k ≤ v*factor*((N:ℝ)/log N) := by
    have hs := sum_le_sum (s:=rowset N k) fun _ hs =>
      (Transfer95.row hn (ready hn hk) hs).2.2
    rw [← mul_sum] at hs
    refine hs.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_)
    unfold factor
    ring
  exact add_le_add (le_add_of_nonneg_right
    (mul_nonneg (B95N20.rate_nn hn he) (sub_nonneg.mpr hu))) le_rfl

theorem rebate_floor (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k)
    {v : ℝ} (hv : (∑ s ∈ rowset N k, 1/(s:ℝ)) ≤ v) :
    excess N k ≤ rebate N k v := by
  have hv0 : 0 ≤ v := le_trans (sum_nonneg fun _ _ => by positivity) hv
  have hc := mul_nonneg (mul_nonneg hv0 (by norm_num [factor] : 0 ≤ factor))
    (A94N20.densitySave_nn hn he)
  unfold rebate
  linarith only [marked_le hn hk,allowance_floor hn he hk hv,gap_nn hn hk,hc]

lemma charge (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k) (v : ℝ) :
    ((part N (k+1)).card:ℝ) + rebate N k v ≤
      (v*factor*coeff + 1/10^241) * H N := by
  unfold rebate allowance
  linarith only [weighted hn he hk,congrArg (fun z : ℝ => v*factor*z) (identity N)]

theorem four (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + rebate N 3 v4 <
      0.598110236965909933712230849885836406319246 * H N := by
  refine (charge hn he (by decide : 1 ≤ 3) v4).trans_lt
    (mul_lt_mul_of_pos_right ?_ (P13.hpos (above hn)))
  norm_num [factor,v4,coeff,A94N20.massCap,A94N20.excCap]

theorem five (hn : threshold ≤ N) (he : Even N) :
    ((part N 5).card:ℝ) + rebate N 4 v5 <
      0.006995821996689032462605143084667561403432 * H N := by
  refine (charge hn he (by decide : 1 ≤ 4) v5).trans_lt
    (mul_lt_mul_of_pos_right ?_ (P13.hpos (above hn)))
  norm_num [factor,v5,coeff,A94N20.massCap,A94N20.excCap]

def bonus (N : ℕ) := gain3 N + rebate N 3 v4 + rebate N 4 v5

theorem bonus_floor (hn : threshold ≤ N) (he : Even N) :
    29.914943 * (H N)^2 / (1.252762 * N + 10.938 * H N) + excess N 3 + excess N 4 ≤
      bonus N := by
  exact add_le_add (add_le_add (gain3_floor hn he)
    (rebate_floor hn he (by decide) (A96N05.rows_three hn)))
    (rebate_floor hn he (by decide) (A96N05.rows hn))

def total (N : ℕ) : ℝ := ((part N 3).card:ℝ) + (part N 4).card + (part N 5).card
def combined : ℝ := 6.074561571008271182646455370101467899395250

theorem joint (hn : threshold ≤ N) (he : Even N) :
    total N + bonus N < combined * H N := by
  unfold total bonus combined
  linarith only [three hn he,four hn he,five hn he]

#print axioms four
#print axioms five
#print axioms bonus_floor
#print axioms joint
/-! The complement concentration argument of A96N10 uses only membership
in the squarefree composite set. Apply it once to the disjoint union,
so that the square includes mixed products of the three counts. -/
open Square94 (rest)
open A95N10 (logpos)
open A90N09 (edge)
open C86N05 (strip rem)
open A96N10 (column column_bound integral)
variable {X : ℕ}

lemma valid (hn : threshold ≤ N) (hm : m ∈ rest N) : 1 < m ∧ m < N := by
  obtain ⟨ha,hp⟩ := mem_filter.mp (mem_filter.mp hm).1
  obtain ⟨hl,_,hx⟩ := Distinct94.shape hn ha
  exact ⟨(hx.resolve_left hp).1,hl⟩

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
  obtain ⟨h0,hl⟩ := valid hn (ht hm)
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
  have hs : T ⊆ Ico m N := fun r hr ↦ mem_Ico.mpr ⟨hmin r hr,(valid hn (ht hr)).2⟩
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



def union345 (N : ℕ) := part N 3 ∪ part N 4 ∪ part N 5

theorem apart (N : ℕ) {i j : ℕ} (h : i ≠ j) : Disjoint (part N i) (part N j) :=
  disjoint_left.mpr fun _ hi hj => h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem split345 (N : ℕ) :
    ((union345 N).card:ℝ) = total N ∧
    B95N20.excess N (union345 N) = B95N20.excess N (part N 3) +
      B95N20.excess N (part N 4) + B95N20.excess N (part N 5) := by
  have h1 : Disjoint (part N 3) (part N 4) := apart N (by decide)
  have h2 : Disjoint (part N 3 ∪ part N 4) (part N 5) :=
    disjoint_union_left.mpr ⟨apart N (by decide),apart N (by decide)⟩
  unfold union345 total B95N20.excess
  rw [card_union_of_disjoint h2,card_union_of_disjoint h1,Nat.cast_add,Nat.cast_add,
    sum_union h2,sum_union h1]
  exact ⟨rfl,rfl⟩

theorem joint_square (hn : threshold ≤ N) :
    total N * (total N + 1 - 2*(H N/10^150)) ≤
    1.252762 * N * B95N20.excess N (union345 N) := by
  rw [← (split345 N).1]
  exact quadratic hn (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _))

#print axioms joint_square
lemma double_excess (hn : threshold ≤ N) (hk : 2 ≤ k) :
    B95N20.excess N (part N (k+1)) ≤ excess N k := by
  refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ?_
  obtain ⟨h0,hlt,_⟩ := Switch95.data hn hm
  rw [sub_nonneg,size,div_le_one (logpos hn)]
  exact log_le_log (Nat.cast_pos.mpr (zero_lt_one.trans h0)) (Nat.cast_le.mpr hlt.le)

def net (N : ℕ) := bonus N - B95N20.excess N (union345 N)

theorem net_floor (hn : threshold ≤ N) (he : Even N) : base3 N ≤ net N := by
  have h3 : credit N + A96N10.extra N - freed * H N ≤ gain3 N := le_max_left _ _
  have h4 := (double_excess hn (by decide : 2 ≤ 3)).trans
    (rebate_floor hn he (by decide) (A96N05.rows_three hn))
  have h5 := (double_excess hn (by decide : 2 ≤ 4)).trans
    (rebate_floor hn he (by decide) (A96N05.rows hn))
  rw [net,(split345 N).2]
  unfold bonus base3 A96N10.base
  unfold credit at h3
  change B95N20.excess N (part N 4) ≤ rebate N 3 v4 at h4
  change B95N20.excess N (part N 5) ≤ rebate N 4 v5 at h5
  linarith only [h3,h4,h5]

def lift (N : ℕ) (z : ℝ) :=
  (36.900298279970475657501828153632 * (H N)^2 + 1.252762 * (N:ℝ)*z) /
    (1.252762 * (N:ℝ) + 2*combined*H N)

def gain (N : ℕ) := max (bonus N) (lift N (net N))

theorem gain_floor (hn : threshold ≤ N) (he : Even N) :
    lift N 0 ≤ gain N := by
  have hp := P13.hpos (above hn)
  have hc : 0 < combined := by norm_num [combined]
  refine le_trans ?_ (le_max_right _ _)
  unfold lift
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((base3_nn hn he).trans (net_floor hn he)) (by positivity)))
    (by positivity)

theorem combined_price (hn : threshold ≤ N) (he : Even N) :
    total N + gain N < combined * H N := by
  rw [gain,add_max,max_lt_iff]
  refine ⟨joint hn he,?_⟩
  have hp := P13.hpos (above hn)
  have hc : 0 < combined := by norm_num [combined]
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have ht := mul_lt_mul_of_pos_left (joint hn he) (by positivity : 0 < 1.252762 * (N:ℝ))
  have hq := joint_square hn
  have h0 : 0 ≤ total N := by unfold total; positivity
  have hs := sq_nonneg (total N - (combined * H N + H N/10^150))
  rw [lift,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  unfold net
  unfold combined at ht hs ⊢
  linarith only [ht,hq,h0,hs,sq_nonneg (H N)]

theorem numeric_price (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + (part N 4).card + (part N 5).card +
      36.900298279970475657501828153632 * (H N)^2 /
      (1.252762 * (N:ℝ) + 12.149123142016542365292910740202935798790500 * H N) <
      6.074561571008271182646455370101467899395250 * H N := by
  have h := lt_of_le_of_lt (add_le_add le_rfl (gain_floor hn he)) (combined_price hn he)
  rw [lift,mul_zero,add_zero,show 2*combined =
    12.149123142016542365292910740202935798790500 by norm_num [combined]] at h
  exact h

theorem high (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) - (part N 2).card + gain N <
      6.074561571008271182646455370101467899395251 * H N := by
  have h := combined_price hn he
  unfold total combined at h
  linarith only [h,Pair95.split hn,High95.six hn he,P13.hpos (above hn)]

theorem release (hn : threshold ≤ N) (he : Even N) :
    0.000400549748684163910884629898532100604749 * H N +
      gain N - credit N + A96N11.supplement N < Risk96.release N := by
  unfold Risk96.release
  linarith only [high hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Pair95.quadLimit N - credit N + 0.000400549748684163910884629898532100604749 * H N +
        gain N + A96N11.supplement N - (B95N17.actual N).card) < (D b170 N:ℝ) := by
  have h := Risk96.margin hn he
  unfold Risk96.limit at h
  linarith only [h,release hn he]

/-- All terms after the numerical coefficient are nonnegative.
The triangle saving has already been deducted in the definition of gain3. -/
def limit (N : ℕ) :=
  0.872212102526370887340765229898532100604748 * H N +
    A96N12.spare N + gain N + A96N11.supplement N

theorem margin_explicit (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - (B95N17.actual N).card) < (D b170 N:ℝ) := by
  have h := margin hn he
  unfold Pair95.quadLimit Pair95.limit Pair95.retained at h
  unfold limit A96N12.spare
  linarith only [h,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.872212102526370887340765229898532100604748 * H N +
      A96N12.spare N + lift N 0 + A96N11.supplement N < ((B95N17.actual N).card:ℝ) := by
  have h := margin_explicit hn he
  unfold limit at h
  linarith only [h,hd,gain_floor hn he]

#print axioms margin_explicit
#print axioms forced
#print axioms net_floor
#print axioms gain_floor
#print axioms combined_price
#print axioms numeric_price
#print axioms high
#print axioms margin
end Article169.A97N05
