import Refined95

/-!
Use reciprocal moments of the unused logarithmic width. Marking a prime
gives an exact linear factor in the unused width. Integrating the marked
prime first then raises the degree by one. All four dimensions can thus
be bounded backwards, starting with a coarse upper bound at high degree.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A96N05
open Finset Real
open V04 (size)
open A95N05 (a pool peel)
open C86N05 (strip W)
open Moment95 (slack)
open private Article169.A94N20.eps Article169.A94N20.fall from A94N20
local notation "eps" => Article169.A94N20.eps
open Square94 (part)
variable {N k n m : ℕ}

/-- Width in units of the last decimal place in the cutoff exponent. -/
def width (b : ℕ) : ℝ := (b:ℝ)/10^20

section Recursion
variable (b : ℕ) (hb : 0 < b) (hle : b ≤ 33333333333333333336)
local notation "T" => width b

include hb
lemma width_pos : 0 < T := by unfold width; positivity

def y (N k m : ℕ) := slack N k m T / T
def M (N k j : ℕ) := ∑ m ∈ pool N k T, (m:ℝ)⁻¹ * y b N k m ^ j
def paid (N k j : ℕ) := ∑ m ∈ pool N k T, size N m * (m:ℝ)⁻¹ * y b N k m ^ j

lemma unit (hm : m ∈ pool N k T) : y b N k m ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (Moment95.slack_nn hm) (width_pos b hb).le,(div_le_one (width_pos b hb)).mpr ?_⟩
  obtain ⟨_,h0,hs,hk,ha,_⟩ := mem_filter.mp hm
  have h := A95N05.size_min h0 hs ha
  rw [hk] at h
  unfold slack
  linarith only [h]

lemma decomposition (N k j : ℕ) :
    (k*a+T)*M b N k j = paid b N k j + T*M b N k (j+1) := by
  unfold M paid
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have h : T*y b N k m = k*a + T - size N m := by
    unfold y slack
    rw [mul_div_cancel₀ _ (width_pos b hb).ne']
  rw [pow_succ,show T * ((m:ℝ)⁻¹ * (y b N k m ^ j * y b N k m)) =
      (T*y b N k m)*((m:ℝ)⁻¹*y b N k m ^ j) by ring,h]
  ring

lemma primitive (hn : threshold ≤ N) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    (∑ p ∈ strip N a (a+t), W N p * ((a+t-size N p)/T)^j) ≤
      T/((j:ℝ)+1) * (t/T)^(j+1) + eps * (t/T)^j := by
  have hp := (width_pos b hb)
  have h := Article169.A94N20.fall hn (by norm_num [a] : 0.087 ≤ a)
    (le_add_of_nonneg_right ht)
    (fun x => ((a+t-x)/T)^j)
    (fun x => -(T/((j:ℝ)+1)*((a+t-x)/T)^(j+1)))
    (by rw [sub_self]; positivity) (by
      intro u v _ huv hv
      have hy := div_nonneg (sub_nonneg.mpr hv) hp.le
      have hx := div_le_div_of_nonneg_right (sub_le_sub_left huv (a+t)) hp.le
      refine ⟨pow_le_pow_left₀ hy hx j,?_⟩
      have hh := mul_le_mul_of_nonneg_left (A95N05.diff hy hx j) hp.le
      rw [← mul_assoc,← sub_div,mul_div_cancel₀ _ hp.ne',
        show a+t-u-(a+t-v) = v-u by ring] at hh
      refine hh.trans_eq ?_
      ring)
  simpa only [sub_self,zero_div,zero_pow (Nat.succ_ne_zero j),mul_zero,neg_zero,
    zero_sub,neg_neg,add_sub_cancel_left] using h

def fiber (N k r : ℕ) := strip N a (a + slack N k r T)
def charge (N k j r p : ℕ) := (r:ℝ)⁻¹ *
    (W N p * ((a + slack N k r T - size N p) / T)^j)

lemma mark (N k j : ℕ) :
    paid b N (k+1) j ≤ ∑ r ∈ pool N k T, ∑ p ∈ fiber b N k r, charge b N k j r p := by
  let S := (pool N (k+1) T).sigma Nat.primeFactors
  let code (u : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨u.1/u.2,u.2⟩
  have eq (u : Σ _ : ℕ, ℕ) (hu : u ∈ S) : (code u).1 * (code u).2 = u.1 :=
    Nat.div_mul_cancel (Nat.mem_primeFactors.mp (mem_sigma.mp hu).2).2.1
  have he : paid b N (k+1) j = ∑ u ∈ S, size N u.2 * (u.1:ℝ)⁻¹ * y b N (k+1) u.1 ^ j := by
    unfold S paid
    rw [sum_sigma]
    refine sum_congr rfl fun m hm => ?_
    simp only [← sum_mul]
    obtain ⟨_,_,hsq,_⟩ := mem_filter.mp hm
    unfold size
    rw [← sum_div,← Real.log_prod (s:=m.primeFactors) (f:=fun p : ℕ => (p:ℝ))
      (fun p hp => (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos : (0:ℝ)<p).ne'),
      ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
  have data (u : Σ _ : ℕ, ℕ) (hu : u ∈ S) :
      (code u).1 ∈ pool N k T ∧ u.2 ∈ fiber b N k (code u).1 ∧
      a + slack N k (code u).1 T - size N u.2 = slack N (k+1) u.1 T := by
    obtain ⟨hm,hp⟩ := mem_sigma.mp hu
    obtain ⟨hs,ht⟩ := peel hm hp
    obtain ⟨hp',hl,_⟩ := mem_filter.mp hs
    have hq := (Moment95.factor hm hp).2.2
    have hx : a+slack N k (code u).1 T-size N u.2 = slack N (k+1) u.1 T := by
      unfold slack code at *
      dsimp at *
      linarith only [hq]
    exact ⟨B95N04.monoPool (by linarith only [hl]) ht,
      mem_filter.mpr ⟨hp',hl,by linarith only [hx,Moment95.slack_nn hm]⟩,hx⟩
  rw [he,sum_sigma' (pool N k T) (fiber b N k) (charge b N k j)]
  apply sum_le_sum_of_injOn code
  · intro u hu v hv h
    have em := (eq _ hu).symm.trans
      ((congrArg (fun x : Σ _ : ℕ, ℕ => x.1*x.2) h).trans (eq _ hv))
    have ep := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
    exact Sigma.ext em (heq_of_eq ep)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact mem_sigma.mpr ⟨(data u hu).1,(data u hu).2.1⟩
  · intro u hu
    have hh := congrArg (Nat.cast (R:=ℝ)) (eq u hu)
    rw [Nat.cast_mul] at hh
    change _ ≤ (↑(code u).1 : ℝ)⁻¹ * (size N u.2 / (u.2:ℝ) *
      ((a + slack N k (code u).1 T - size N u.2) / T)^j)
    rw [(data u hu).2.2,← hh,mul_inv]
    unfold y
    change _ * ((↑(code u).1 : ℝ)⁻¹ * (u.2:ℝ)⁻¹) * _ ≤ _
    exact le_of_eq (by ring)
  · intro u hu _
    have h := (mem_filter.mp (mem_sigma.mp hu).2).2.2
    exact mul_nonneg (by positivity) (mul_nonneg (A88N10.W_nn _ _)
      (pow_nonneg (div_nonneg (sub_nonneg.mpr h) (width_pos b hb).le) _))

#print axioms mark
#print axioms primitive

theorem backwards (hn : threshold ≤ N) (k j : ℕ) :
    ((((k:ℝ)+1)*a+T)*M b N (k+1) j) ≤
      T*M b N (k+1) (j+1) + T/((j:ℝ)+1)*M b N k (j+1) + eps*M b N k j := by
  rw [← Nat.cast_succ,decomposition b hb,add_comm (paid b _ _ _),add_assoc]
  apply add_le_add le_rfl
  refine (mark b hb N k j).trans ?_
  unfold M
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  unfold charge fiber y
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (primitive b hb hn (Moment95.slack_nn hm) j)
    (show 0 ≤ (m:ℝ)⁻¹ by positivity)).trans_eq ?_
  ring

include hle in
lemma crude (hn : threshold ≤ N) (hk : k ≤ 4) (j : ℕ) : M b N k j ≤ 3 := by
  have ht : T ≤ Cases95.width 3 := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr hle
    norm_num [width,Cases95.width,a]
    push_cast at h
    linarith only [h]
  refine le_trans ?_ ((B95N04.monoR ht).trans ((Geometric95.reciprocal hn
    (by norm_num [Cases95.width,a] : 0 ≤ Cases95.width 3) k 0).trans ?_))
  · refine sum_le_sum fun m hm => ?_
    obtain ⟨hl,hu⟩ := unit b hb hm
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hl hu)
  · interval_cases k <;>
      norm_num [Geometric95.cap,Geometric95.budget,Moment95.scale,Cases95.width,
        a,Article169.A94N20.eps]

lemma start (N j : ℕ) : M b N 0 j ≤ 1 := by
  have hs : pool N 0 T ⊆ {1} := by
    intro m hm
    obtain ⟨_,h0,_,hc,_⟩ := mem_filter.mp hm
    rw [mem_singleton]
    by_contra h
    have hh := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h,Nat.minFac_dvd m,h0.ne'⟩
    exact (card_pos.mpr ⟨_,hh⟩).ne' hc
  have hr : M b N 0 j ≤ ∑ m ∈ pool N 0 T, (m:ℝ)⁻¹ :=
    sum_le_sum fun m hm => mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (unit b hb hm).1 (unit b hb hm).2)
  refine hr.trans ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_)
  simp

#print axioms backwards
#print axioms crude
/-- Integer units for the two widths and for upward rounding. -/
def A : ℕ := 16666666666666666666
def Q : ℕ := 10^32
def rate (b k j u v : ℕ) : ℕ :=
  b * ((j+1)*u+v) / ((j+1)*((k+1)*A+b)) + 2

include hle
lemma advance (hn : threshold ≤ N) (hk : k ≤ 4) {j u v : ℕ}
    (hu : Q*M b N (k+1) (j+1) ≤ (u:ℝ)) (hv : Q*M b N k (j+1) ≤ (v:ℝ)) :
    Q*M b N (k+1) j ≤ (rate b k j u v : ℝ) := by
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hd : 0 < ((k:ℝ)+1)*A+b := by unfold A; positivity
  have ht := backwards b hb hn k j
  have ha := mul_le_mul_of_nonneg_left ht (show 0 ≤ (Q:ℝ)*10^20*((j:ℝ)+1) by positivity)
  have hf := mul_le_mul_of_nonneg_left (crude b hb hle hn hk j) hj.le
  have h1 := mul_le_mul_of_nonneg_left hu hj.le
  have h2 : 10^15*((j:ℝ)+1) ≤ ((j:ℝ)+1)*(((k:ℝ)+1)*A+b) := by
    rw [mul_comm (10^15:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ hj.le
    unfold A
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) b]
  have hr : b*((j+1)*u+v) + (j+1)*((k+1)*A+b) ≤
      rate b k j u v * ((j+1)*((k+1)*A+b)) := by
    let d := (j+1)*((k+1)*A+b)
    have h := (Nat.lt_div_mul_add (a:=b*((j+1)*u+v)) (b:=d)
      (by unfold d A; positivity)).le
    unfold rate
    rw [Nat.add_mul _ 2 _,Nat.two_mul]
    simpa only [Nat.add_assoc] using (Nat.add_le_add_right h d)
  have h3 := Nat.cast_le (α:=ℝ) |>.mpr hr
  push_cast at h3
  apply le_of_mul_le_mul_right _ (mul_pos hj hd)
  rw [mul_add ((Q:ℝ)*10^20*((j:ℝ)+1)),mul_add ((Q:ℝ)*10^20*((j:ℝ)+1))] at ha
  have hx : (Q:ℝ)*10^20*((j:ℝ)+1)*(T/((j:ℝ)+1)*M b N k (j+1)) =
      (Q:ℝ)*10^20*T*M b N k (j+1) := by field_simp
  rw [hx] at ha
  have h4 : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  unfold A at h2 h3 ⊢
  norm_num only [Nat.cast_ofNat] at h2 h3 ⊢
  unfold width a Article169.A94N20.eps at ha
  unfold Q at ha h1 hv ⊢
  norm_num only [Nat.cast_ofNat,Nat.cast_pow] at ha h1 hv ⊢
  linarith only [ha,hf,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) b),h2,h3,h4,
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) b)]

#print axioms advance

def table (b : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _ => (3*Q,3*Q,3*Q,3*Q)
  | d+1, j =>
    let t := table b d (j+1)
    (rate b 0 j t.1 Q,rate b 1 j t.2.1 t.1,rate b 2 j t.2.2.1 t.2.1,
      rate b 3 j t.2.2.2 t.2.2.1)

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
    have h0 : (Q:ℝ)*M b N 0 (j+1) ≤ Q := mul_le_of_le_one_right
      (Nat.cast_nonneg _) (start b hb N _)
    exact ⟨advance b hb hle hn (k:=0) (by decide) h1 h0,
      advance b hb hle hn (k:=1) (by decide) h2 h1,
      advance b hb hle hn (k:=2) (by decide) h3 h2,
      advance b hb hle hn (k:=3) (by decide) h4 h3⟩

end Recursion
#print axioms certify

/-- Two exact widths, evaluated entirely by the kernel. -/
def b4 : ℕ := 16666666666666666670
def b3 : ℕ := 33333333333333333336

theorem numeric : (table b4 130 0).2.2.2 = 87447774958612905779066377560 := by
  decide +kernel
theorem numeric_three : (table b3 240 0).2.2.1 = 7476377962073874171103830505090 := by
  decide +kernel

theorem reciprocal (hn : threshold ≤ N) :
    (∑ m ∈ pool N 4 (Cases95.width 4), (m:ℝ)⁻¹) ≤ 0.00087447774958612905779066377560 := by
  have h := (certify b4 (by decide) (by decide) hn 130 0).2.2.2
  rw [numeric] at h
  norm_num [Q,M] at h
  rw [show Cases95.width 4 = width b4 by norm_num [Cases95.width,a,width,b4]]
  norm_num
  linarith only [h]

theorem reciprocal_three (hn : threshold ≤ N) :
    (∑ m ∈ pool N 3 (Cases95.width 3), (m:ℝ)⁻¹) ≤ 0.07476377962073874171103830505090 := by
  have h := (certify b3 (by decide) (by decide) hn 240 0).2.2.1
  rw [numeric_three] at h
  norm_num [Q,M] at h
  rw [show Cases95.width 3 = width b3 by norm_num [Cases95.width,a,width,b3]]
  norm_num
  linarith only [h]

theorem rows (hn : threshold ≤ N) :
    (∑ s ∈ Switch95.rowset N 4, 1/(s:ℝ)) ≤ 0.00087447774958612905779066377560 := by
  simp only [one_div]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (Cases95.sub hn)
    fun _ _ _ => by positivity) (reciprocal hn)

theorem rows_three (hn : threshold ≤ N) :
    (∑ s ∈ Switch95.rowset N 3, 1/(s:ℝ)) ≤ 0.07476377962073874171103830505090 := by
  simp only [one_div]
  exact le_trans (sum_le_sum_of_subset_of_nonneg (Cases95.sub hn)
    fun _ _ _ => by positivity) (reciprocal_three hn)

#print axioms numeric
#print axioms numeric_three
#print axioms rows
#print axioms rows_three
theorem five (hn : threshold ≤ N) (he : Even N) :
    ((part N 5).card:ℝ) < 0.006995821996689032477191431948 * H N := by
  have hu := (Cases95.total hn 4).trans (add_le_add ((Switch95.bound hn he (k:=4)
    (by decide)).trans (add_le_add (mul_le_mul_of_nonneg_left (rows hn)
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) le_rfl)) le_rfl)
  unfold Transfer95.E at hu
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 1-1/10^236)
  linarith only [hu,P13.hpos (above hn)]

#print axioms five

theorem four (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) < 0.598110236965909934959290693960 * H N := by
  have hu := (Cases95.total hn 3).trans (add_le_add ((Switch95.bound hn he (k:=3)
    (by decide)).trans (add_le_add (mul_le_mul_of_nonneg_left (rows_three hn)
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) le_rfl)) le_rfl)
  unfold Transfer95.E at hu
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 1-1/10^236)
  linarith only [hu,P13.hpos (above hn)]

#print axioms four

/-! Consequences for the unchanged R95 sets. -/

theorem high (hn : threshold ≤ N) (he : Even N) :
    ((Square94.rest N).card:ℝ) - (part N 2).card + B95N20.credit N <
      6.074561571008271183993812125909 * H N := by
  linarith only [Pair95.split hn,B95N20.three hn he,four hn he,five hn he,
    High95.six hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.872212102526370885993408474091 * H N + Pair95.retained N - (part N 2).card) <
        (D b170 N:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h
  unfold Pair95.retained
  linarith only [h,high hn he,B95N11.count hn he]

open Refined95 (cut short exceptions)
open Angle95 (upper)

lemma excluded (hn : threshold ≤ N) (he : Even N) {X Y : Finset ℕ}
    (h : X ⊆ Y ∪ (upper N cut ∪ short N ∪ B95N17.bad N)) :
    (X.card:ℝ) ≤ Y.card + 0.871483838869682000000000000001 * H N := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card h).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  push_cast at hc
  have hp := P13.hpos (above hn)
  have ht := Angle95.bound (a:=cut) hn he (by norm_num [cut]) (by norm_num [cut,B95N14.top])
  linarith only [hc,ht,Refined95.negligible hn,B95N17.bad_tiny hn,hp,
    mul_le_mul_of_nonneg_right Refined95.price hp.le]

theorem count_good (hn : threshold ≤ N) (he : Even N) :
    0.872215541784370885993408474091 * H N + Composite94.saved N +
      A95N11.gain N + B95N11.bonus N / 2 + B95N20.credit N <
      ((Pair95.good N).card:ℝ) := by
  have hs : (Square94.simple N).card ≤
      (Pair95.good N).card + (Square94.rest N \ part N 2).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro m hm
    by_cases h : Pair95.keep m
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h⟩)
    obtain ⟨ha,hq⟩ := mem_filter.mp hm
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨ha,fun hp => h (.inl hp)⟩,hq⟩,fun hp => h (.inr (mem_filter.mp hp).2)⟩)
  have hc : (Square94.simple N).card + (part N 2).card ≤
      (Pair95.good N).card + (Square94.rest N).card := by
    have ha := card_sdiff_add_card_eq_card (show part N 2 ⊆ Square94.rest N from filter_subset _ _)
    omega
  have h := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_add] at h
  linarith only [h,high hn he,B95N11.count hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.000731702914688885993408474090 * H N + Composite94.saved N +
      A95N11.gain N + B95N11.bonus N / 2 + B95N20.credit N <
      ((Refined95.S N).card:ℝ) := by
  have h : Pair95.good N ⊆ Refined95.S N ∪ (upper N cut ∪ short N ∪ B95N17.bad N) := by
    intro m hm
    by_cases ho : m ∈ upper N cut ∪ short N ∪ B95N17.bad N
    · exact mem_union_right _ ho
    exact mem_union_left _ (mem_sdiff.mpr ⟨hm,ho⟩)
  linarith only [count_good hn he,excluded hn he h]

lemma reduction (hn : threshold ≤ N) (he : Even N) :
    ((part N 2).card:ℝ) ≤ (exceptions N).card +
      0.871483838869682000000000000001 * H N := by
  have h : part N 2 ⊆ exceptions N ∪ (upper N cut ∪ short N ∪ B95N17.bad N) := by
    intro m hm
    by_cases ho : m ∈ upper N cut ∪ short N ∪ B95N17.bad N
    · exact mem_union_right _ ho
    obtain ⟨hr,hk⟩ := mem_filter.mp hm
    obtain ⟨hc,hs⟩ := mem_filter.mp hr
    obtain ⟨ha,hp⟩ := mem_filter.mp hc
    have hg : m ∈ Pair95.good N := mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hs⟩,Or.inr hk⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,ho⟩,hp⟩)
  exact excluded hn he h

theorem prime_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (0.000728263656688885993408474090 * H N + Pair95.retained N - (exceptions N).card) <
        (D b170 N:ℝ) := by
  linarith only [margin hn he,reduction hn he]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.000728263656688885993408474090 * H N + Pair95.retained N <
      ((exceptions N).card:ℝ) := by
  linarith only [prime_margin hn he,hd]

#print axioms count_good
#print axioms count
#print axioms high
#print axioms margin
#print axioms prime_margin
#print axioms forced
end Article169.A96N05
