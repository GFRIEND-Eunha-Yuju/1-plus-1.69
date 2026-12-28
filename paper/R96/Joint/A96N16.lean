import Count95

/-! Refine only the increment in the ten mixed cells. The old price is
taken on the full grid. Each band pays a single transfer charge. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A96N16
open Finset Real Sift Charge55 Duo55 GoldbachBelowTwo.Sieve
open A94N09 (step envelope envelopeQ old actual rho scale scale_ge)
open A92N11 (rad)
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.apart from Route60.Q16
open private Article169.B76N06.cross_eq from B76N06
open private Article169.R66A14.edge Article169.R66A14.ps from R66A14
open private Article169.R66A03.block from R66A03
open private Article169.R66A17.bounds Article169.R66A17.block from R66A17
open private Article169.A94N09.cross_mem from A94N09
open private Article169.A95N16.ideal Article169.A95N16.price Article169.A95N16.total_price from A95N16
open private Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11
local notation "keys" => Article169.BQ16.keys
local notation "ed" => Article169.R66A14.edge
local notation "bl" => Article169.R66A03.block
variable {N i j k l p q : ℕ}

/- Use the lower corners to bound the radius. The mass price uses the
first nonnegative term of the series for log(b/a), less the endpoint
error from BD11.interval_lower. -/
private def n : ℕ := 20
private def pt (i k : ℕ) : ℚ := ed i + (ed (i+1) - ed i)*k/n
private def mu (i k : ℕ) : ℚ :=
  let r := pt i (k+1)/pt i k + 1
  2*((r-2)/r) - 2/10^12
private def u (j k l : ℕ) : ℚ := (0.499899999999 - (pt 0 k + pt j l))*11.49
private def rate (j k l : ℕ) : ℚ :=
  3.5621448359457 * (0.00001148998851 / (u j k l - 1) -
    envelopeQ (u j k l)*0.00001148998851) / u j k l
def bump (j : ℕ) : ℚ :=
  ∑ k ∈ range n, ∑ l ∈ range n, rate j k l * (mu 0 k * mu j l)

private theorem geo : ∀ i ∈ range 11, pt i 0 = ed i ∧ pt i n = ed (i+1) ∧
    ∀ k ∈ range n, 0.01 ≤ pt i k ∧ ed i ≤ pt i k ∧ pt i k ≤ pt i (k+1) ∧
      pt i (k+1) ≤ ed (i+1) ∧ pt i (k+1) ≤ 1 ∧ 0 ≤ mu i k := by decide +kernel

private theorem boxes : ∀ j ∈ Ico 1 11, ∀ k ∈ range n, ∀ l ∈ range n,
    pt 0 (k+1) + pt j (l+1) ≤ 0.325 ∧ u j k l ≤ 3.75 ∧ 0 ≤ rate j k l ∧
    rate j k l * u j k l ≤ 3.5621448359457 * (0.00001148998851 / (u j k l - 1) -
    envelopeQ (u j k l)*0.00001148998851) := by decide +kernel

private def strip (N i k : ℕ) := bl N (pt i k) (pt i (k+1))

private def initial (N : ℕ) (a : ℝ) := (primes (Cut.z N a)).filter fun p => ¬p ∣ N

private theorem diff (hn : threshold ≤ N) (f : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ bl N a b, f p) =
      (∑ p ∈ initial N b, f p) - ∑ p ∈ initial N a, f p := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hab))
  have hs : initial N a ⊆ initial N b := filter_subset_filter _ h
  rw [← eq_sub_of_add_eq (sum_sdiff (f:=f) hs)]
  congr 1
  ext p
  simp only [Article169.R66A03.block,initial,mem_filter,mem_sdiff]
  tauto

private theorem split (hn : threshold ≤ N) (hi : i ∈ range 11) (f : ℕ → ℝ) :
    (∑ p ∈ J12a.band N i, f p) = ∑ k ∈ range n, ∑ p ∈ strip N i k, f p := by
  have hi' : i < 16 := (mem_range.mp hi).trans (by decide)
  obtain ⟨h0,h1,h⟩ := geo i hi
  rw [BD11.band_eq hn hi']
  change (∑ p ∈ bl N (Range52.edge i) (Range52.edge (i+1)), f p) = _
  rw [diff hn f (BL09.endpoints hi').2]
  let F := fun k => ∑ p ∈ initial N (pt i k), f p
  have ht : (∑ k ∈ range n, ∑ p ∈ strip N i k, f p) = ∑ k ∈ range n, (F (k+1)-F k) :=
    sum_congr rfl fun k hk => diff hn f (Rat.cast_le.mpr (h k hk).2.2.1)
  rw [ht,sum_range_sub]
  unfold F
  rw [h0,h1]
  rfl

private theorem inside (hn : threshold ≤ N) (hi : i ∈ range 11) (hk : k ∈ range n) :
    strip N i k ⊆ J12a.band N i := by
  obtain ⟨_,h1,_,h2,_⟩ := (geo i hi).2.2 k hk
  exact A92N06.Strip.inside hn ((mem_range.mp hi).trans (by decide : 11 < 16))
    (s:=⟨pt i k,pt i (k+1),0,0⟩) (Rat.cast_le.mpr h1) (Rat.cast_le.mpr h2)

private theorem mass (hn : threshold ≤ N) (hi : i ∈ range 11) (hk : k ∈ range n) :
    (mu i k:ℝ) ≤ ∑ p ∈ strip N i k, Z13.a p := by
  obtain ⟨ha,_,hab,_,hb,_⟩ := (geo i hi).2.2 k hk
  have ha' : 0.01 ≤ (pt i k:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr ha
  have hab' : (pt i k:ℝ) ≤ pt i (k+1) := Rat.cast_le.mpr hab
  refine le_trans ?_ (BD11.interval_lower hn ha' hab' (by exact_mod_cast hb))
  let r := pt i (k+1)/pt i k + 1
  have hr : 2 ≤ r := by
    have h := (one_le_div (by linarith only [ha] : 0 < pt i k)).mpr hab
    unfold r
    linarith only [h]
  have hq : 2*((r-2)/r) ≤ Article169.BQ11.poly r := by
    unfold Article169.BQ11.poly
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hx : 0 ≤ (r-2)/r := div_nonneg (sub_nonneg.mpr hr) (by linarith)
    simpa using (single_le_sum (f:=fun t : ℕ => ((r-2)/r)^(2*t+1)/(2*(t:ℚ)+1))
      (fun _ _ => by positivity) (by decide : 0 ∈ range 11))
  have hh := (Rat.cast_le (K:=ℝ)).mpr hq |>.trans
    (Article169.BQ11.poly_le (by exact_mod_cast hr))
  unfold r at hh
  unfold mu
  dsimp only
  push_cast at hh ⊢
  rw [add_sub_cancel_right] at hh
  exact sub_le_sub hh le_rfl

private def balance (N : ℕ) (t : Finset ℕ) :=
  actual N t + BG08.loss N (rad N) t - old N t

private theorem pair (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11)
    (hk : k ∈ range n) (hl : l ∈ range n)
    (hp : p ∈ strip N 0 k) (hq : q ∈ strip N j l) :
    (rate j k l:ℝ)*BE11.base N * (Z13.a p * Z13.a q) ≤ balance N {p,q} := by
  have hj' := mem_range.mpr (mem_Ico.mp hj).2
  have hp' := inside hn (by decide : 0 ∈ range 11) hk hp
  have hq' := inside hn hj' hl hq
  have hpq := Article169.BQ16.apart (by have := (mem_Ico.mp hj).1; omega : 0 ≠ j) hp' hq'
  obtain ⟨pr,pl,pu⟩ := Article169.R66A17.bounds hn (a:=(pt 0 k:ℝ)) (b:=(pt 0 (k+1):ℝ))
    (mem_filter.mp hp).1
  obtain ⟨qr,ql,qu⟩ := Article169.R66A17.bounds hn (a:=(pt j l:ℝ)) (b:=(pt j (l+1):ℝ))
    (mem_filter.mp hq).1
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp',Article169.R66A14.ps hn hq',
      modulus,prod_pair hpq,Nat.cast_mul]
  obtain ⟨hv,hu,ha,hc⟩ := boxes j hj k hk l hl
  have hv' := (Rat.cast_le (K:=ℝ)).mpr hv
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hu
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  have eq : (envelopeQ (u j k l):ℝ) = envelope (u j k l) := by
    unfold envelopeQ envelope
    simp only [Rat.cast_min]
    push_cast
    norm_num
  rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_mul,eq] at hc'
  push_cast at hc' hu' hv'
  have hi := A94N09.increment (u:=(u j k l:ℝ)) (k:=(rate j k l:ℝ)) hn hm
    (by linarith only [hv',pu,qu]) (by unfold step u; push_cast; linarith only [pl,ql])
    (by linarith only [hu']) (Rat.cast_nonneg.mpr ha) (by unfold step; linarith only [hc'])
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hbase)
    (show 0 ≤ rho {p,q} by unfold rho; positivity)
  have hw : Z13.a p * Z13.a q = rho {p,q} := by
    have ht : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by simp [pr,qr]
    unfold rho
    rw [← Z13.rho_eq ht,Y05.rho,prod_pair hpq]
  rw [hw,balance,le_sub_iff_add_le']
  have hx : old N {p,q} + (rate j k l:ℝ)*BE11.base N * rho {p,q} ≤
      Ideal53.price false N (modulus {p,q}) ordinary (rad N {p,q}) (T09.X N) := by
    unfold old Ideal53.price BE11.base rho
    unfold BE11.base rho at h
    convert h using 1 <;> ring
  refine hx.trans (le_trans ?_ (add_le_add
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus {p,q}) (rad N {p,q})).1 le_rfl))
  rw [BG08.loss,← sub_le_iff_le_add',abs_sub_comm]
  exact le_abs_self _

private theorem cell (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11)
    (hk : k ∈ range n) (hl : l ∈ range n) :
    ((rate j k l * (mu 0 k * mu j l):ℚ):ℝ) * BE11.base N ≤
      ∑ p ∈ strip N 0 k, ∑ q ∈ strip N j l, balance N {p,q} := by
  have hj' := mem_range.mpr (mem_Ico.mp hj).2
  have h0 := mass hn (by decide : 0 ∈ range 11) hk
  have h1 := mass hn hj' hl
  have pos {i m : ℕ} (hi : i ∈ range 11) (hm : m ∈ range n) : 0 ≤ (mu i m:ℝ) :=
    Rat.cast_nonneg.mpr ((geo i hi).2.2 m hm).2.2.2.2.2
  have hb := mul_le_mul h0 h1 (pos hj' hl) ((pos (by decide) hk).trans h0)
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hr : 0 ≤ (rate j k l:ℝ) := Rat.cast_nonneg.mpr (boxes j hj k hk l hl).2.2.1
  rw [Rat.cast_mul,Rat.cast_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_left hb (mul_nonneg hr hp)).trans ?_
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun p h => ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun q g => pair hn he hj hk hl h g

/-- The correction is summed over the small rectangles before applying
the AP error budget to their full union. -/
theorem cross_gain (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11) :
    (∑ t ∈ keys N 0 j, old N t) + (bump j:ℝ) * BE11.base N ≤
      BQ16.cross N 0 j + 4.902e-12 * H N := by
  obtain ⟨hjl,hju⟩ := mem_Ico.mp hj
  have hh : (bump j:ℝ) * BE11.base N ≤ ∑ t ∈ keys N 0 j, balance N t := by
    rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject (by omega : 0 ≠ j) N),
      sum_product,split hn (by decide : 0 ∈ range 11)]
    unfold bump
    rw [Rat.cast_sum,sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [Rat.cast_sum,sum_mul]
    simp_rw [split hn (mem_range.mpr hju)]
    rw [sum_comm (s:=strip N 0 k)]
    exact sum_le_sum fun l hl => cell hn he hj hk hl
  unfold balance at hh
  rw [sum_sub_distrib,sum_add_distrib] at hh
  have ht := A94N09.transfer hn he (fun _ h => Article169.A94N09.cross_mem hn hj h)
  rw [Article169.B76N06.cross_eq (by decide : 0 < 12) (by omega : j < 12) (by omega)]
  change _ ≤ (∑ t ∈ keys N 0 j, actual N t) + 4.902e-12 * H N
  exact (le_sub_iff_add_le'.mp hh).trans (add_le_add le_rfl ht)

theorem total_bump : 0.000000769662783745651973 ≤
    (∑ i ∈ range 10, bump (i+1)) := by decide +kernel

theorem ten (hn : threshold ≤ N) (he : Even N) :
    0.0995677503878459151917 * BE11.base N + 0.0000099304010795155044 * scale N <
      ∑ i ∈ range 10, BQ16.cross N 0 (i+1) := by
  have h : (∑ i ∈ range 10, ((Article169.A95N16.price (i+1):ℝ) * Article169.Next75A17.base N +
      (bump (i+1):ℝ) * BE11.base N)) ≤
      ∑ i ∈ range 10, (BQ16.cross N 0 (i+1) + 4.902e-12 * H N) := by
    refine sum_le_sum fun i hi ↦ ?_
    have hj : i+1 ∈ Ico 1 11 := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hi; omega⟩
    exact (add_le_add (Article169.A95N16.ideal hn he hj) le_rfl).trans (cross_gain hn he hj)
  rw [sum_add_distrib,← sum_mul,← sum_mul,← Rat.cast_sum,← Rat.cast_sum,Article169.A95N16.total_price,
    show ((1.2846568490578194:ℚ):ℝ) = 1.2846568490578194 by norm_num,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at h
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc := (Rat.cast_le (K:=ℝ)).mpr total_bump
  rw [show ((0.000000769662783745651973:ℚ):ℝ) = 0.000000769662783745651973 by norm_num] at hc
  have hd : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hx : 12.9023388 * Article169.Next75A17.base N = BE11.base N := Article169.Next75A17.base_id N
  linarith only [h,hx,mul_le_mul_of_nonneg_right hc hb,hb,hd,scale_ge hn,P13.hpos (above hn)]

/-- Replaces A95N16.earned_floor in B95N09.signed. All ten mixed cells
are spent here, leaving the diagonal and cell (0,11) untouched. -/
theorem earned_floor (hn : threshold ≤ N) (he : Even N) :
    0.0000016550668465859174 * scale N < A95N16.earned N := by
  unfold A95N16.earned
  linarith only [ten hn he]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + Best93.credit N +
      0.0000016550668465859174 * scale N + B95N09.extra N < (D12 N:ℝ) := by
  linarith only [B95N09.signed hn he,earned_floor hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7665817484832230525840 * H N + 0.0000017520185132525840 * (H N / log N) +
      B95N09.extra N < (D12 N:ℝ) := by
  have hs := signed hn he
  have hd := (A95N09.diagonal_gain hn he).1
  unfold scale at hs hd
  have hp := P13.hpos (above hn)
  linarith only [hs,hd,A94N09.credit_floor hn,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.7665817484832230525840 * H N < (D12 N:ℝ) := by
  linarith only [chen hn he,B95N09.extra_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- Improved bad-row test at the original exponent. Keep both the strip
credit and the logarithmic remainder from the radius change. -/
theorem bad_split (hn : threshold ≤ N) (he : Even N) :
    ((A95N07.bad N).card:ℝ) + B95N09.badCredit N + B95N09.stripBonus N / 2 +
      0.0000017520185132525840 * (H N / log N) <
      2.0868406602021462451260 * H N + (D b170 N:ℝ) := by
  have hc := chen hn he
  rw [P01.split b170,Nat.cast_add] at hc
  unfold B95N09.badCredit A95N07.reserve B95N09.residual
  linarith only [hc,B95N09.exchange hn,A95N07.tiny_loss hn,A95N02.account hn,
    A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,B95N09.mass_split hn he,P13.hpos (above hn)]

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Composite94.credit N / 2 + A95N10.refund N + B95N09.badCredit N +
       B95N09.stripBonus N / 2 + 0.0000017520185132525840 * (H N / log N) -
       1.5682673536995250598762 * H N - (A95N07.good N).card) / 2 < (D b170 N:ℝ) := by
  have h := Square94.margin hn he
  rw [A95N07.split hn,Square94.limit] at h
  linarith only [h,B95N09.high_bound hn he,bad_split hn he]

#print axioms bad_split
#print axioms reduced

/-- Comparison at the exact R95 exponent. -/
theorem count_at_R95 (hn : threshold ≤ N) (he : Even N) :
    0.00000385770404083701385 * H N +
      A90N09.refund N 0.476062753896153252280141 / 2 + B95N09.extra N +
      0.0000017520185132525840 * (H N / log N) < (D 0.908625522305004151 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.908625522305004151,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908625522305004151)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Count95.log_cut
  linarith only [h,hu,P13.hpos (above hn)]

#print axioms count_at_R95

/-- Convert the improved D12 count keeping the refund, with the same
bad-set estimate as Count95. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    (0.000003439258 + 4.82e-18) * H N +
      A90N09.refund N 0.476062740849685258815592 / 2 + B95N09.extra N <
      (D 0.908625474778661343 N:ℝ) := by
  have hlog : log ((1-0.476062740849685258815592)/0.476062740849685258815592) ≤
      0.095822288653152880777737 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.476062740849685258815592) (by norm_num) 12
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h := chen hn he
  rw [P01.split 0.908625474778661343,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908625474778661343)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlog
  have hp := P13.hpos (above hn)
  linarith only [h,hu,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    3.59e-18 * H N < (D 0.908625084154066167 N:ℝ) := by
  have hlog : log ((1-0.476062633619207438744089)/0.476062633619207438744089) ≤
      0.095822718560402880931935 := by
    have h := Real.sum_range_sub_log_div_le (x:=1-2*0.476062633619207438744089) (by norm_num) 12
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).2]
  have h := d12 hn he
  rw [P01.split 0.908625084154066167,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908625084154066167)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlog
  linarith only [h,hu,P13.hpos (above hn),A90N09.refund_nn hn 0.476062633619207438744089]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.908625474778661343 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,B95N09.extra_nn hn he,P13.hpos (above hn),
    A90N09.refund_nn hn 0.476062740849685258815592]

theorem one_plus_1p908625084154066167 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908625084154066167 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms count
#print axioms count_pos
#print axioms explicit_count
#print axioms one_plus_1p908625084154066167

#print axioms cross_gain
#print axioms ten
#print axioms earned_floor
#print axioms signed
#print axioms chen
#print axioms d12
end Article169.A96N16
