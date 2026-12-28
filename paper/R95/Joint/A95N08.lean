import Square94

/-! R95/08. Exact Euler accounting on B90N09.box. A prime remainder
has at most one cut divisor, including below the cutoff. The failed
pairs account for all the upper excess. Keep the signed AP discrepancy
once, and retain the unused parts of the R94 lower estimates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.A95N08
open Finset Real
open A90N09.Joint (payment weight)
open B90N09 (box good mass primeMass)
open B90N03 (test unused failed negative falsePlus)
open A93N08 (factors rebate)
open A94N19 (charged model correction exactRest)
open A93N10 (hits defect)
open C86N05 (rem)
variable {N : ℕ}

def gross (N : ℕ) := ∑ x ∈ box N, payment N (weight N) x
def error (N : ℕ) := gross N - model N

/-- There is no small-prime boundary term in the Euler refund. -/
theorem prime_equal (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ good N) :
    payment N (weight N) x = test N x := by
  have hp : (rem N x).Prime := (mem_filter.mp hx).2
  have eq (p : ℕ) (h : p ∈ factors N x) : p = rem N x := by
    have hd : p ∣ rem N x :=
      dvd_trans (Nat.dvd_of_mem_primeFactors h) (Nat.gcd_dvd_left _ _)
    exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h) hp).mp hd
  have hc : (factors N x).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb ↦ (eq a ha).trans (eq b hb).symm
  exact A94N08.no_two hn (mem_filter.mp hx).1 (hc.trans (by decide))

theorem gross_eq (hn : threshold ≤ N) :
    gross N = mass N + unused N := by
  have hv : ∑ x ∈ good N, payment N (weight N) x = ∑ x ∈ good N, test N x :=
    sum_congr rfl fun _ hx ↦ prime_equal hn hx
  have hs : good N ⊆ box N := filter_subset _ _
  change (∑ x ∈ box N, payment N (weight N) x) = (∑ x ∈ box N, test N x) + _
  rw [← sum_sdiff (f:=payment N (weight N)) hs,← sum_sdiff (f:=test N) hs,
    B90N03.unused,B90N03.split_mass,hv]
  change (∑ x ∈ failed N, payment N (weight N) x) + _ =
    (∑ x ∈ failed N, test N x) + _ + ((∑ x ∈ failed N, payment N (weight N) x) - _)
  ring

theorem free_eq (hn : threshold ≤ N) :
    (∑ x ∈ box N, A94N19.free N x) = A94N08.gain N + A94N08.higher N := by
  have h := gross_eq hn
  unfold gross at h
  rw [A94N19.free_eq]
  linarith only [h,A94N08.unused_eq hn]

theorem packed (hn : threshold ≤ N) (he : Even N) :
    rebate N + exactRest N ≤ unused N + H N / 10^241 := by
  have h := A94N19.exact_packed hn he
  rw [free_eq hn] at h
  linarith only [h,A94N08.unused_eq hn]

def refund (N : ℕ) :=
  negative N + falsePlus N + rebate N + A94N08.gain N + A94N08.higher N

theorem exact_box (hn : threshold ≤ N) : primeMass N + refund N = gross N := by
  have hm : mass N = negative N + falsePlus N + primeMass N := B90N03.rough_eq N
  unfold refund
  linarith only [hm,A94N08.unused_eq hn,gross_eq hn]

/-- The two-sided error term now only relates the actual count to the AP model. -/
theorem exact_angular (hn : threshold ≤ N) :
    (B b170 N:ℝ) = (model N + error N - refund N)/2 + defect N - (hits N).card := by
  unfold error
  linarith only [exact_box hn,A93N10.bad_exact hn]

theorem error_bound (hn : threshold ≤ N) (he : Even N) :
    |error N| ≤ H N / 10^241 := A94N19.signed_box hn he

#print axioms prime_equal
#print axioms gross_eq
#print axioms free_eq
#print axioms packed
#print axioms exact_angular

section Lower
open A90N18 (Y)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
open Best93 (reserve credit)

/-- Retain actual cross, short-quartic and fourth-moment slacks.
Their coefficients are exactly those of the joint row inequality. -/
def surplus (N : ℕ) :=
    (B90N08.cross N - 0.00000279766423 * H N) / 18 +
    (0.00016948121662853 * H N - A92N08.bill N) / 3 +
    7/3 * (0.001790463146385 * H N - Quartic70.fourth N) +
    1.873095815e-12 * (H N / log N)

theorem surplus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N := by
  unfold surplus
  linarith only [A94N15.short_bound hn he,B90N08.cross_lower hn he,
    Quartic93.fourth hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    1.53312628096474543020167583387256717455 * H N + 2 * (reserve N + Best94.gain N) +
    surplus N + 2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve Best94.gain surplus
  have h := Best94.anchor hn he
  unfold scored at h
  linarith only [h,Union92.combined hn,A94N20.switch_total hn he,P13.hpos (above hn)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    1.53312628096474543020167583387256717455 * H N + 2 * (credit N + Best94.gain N) +
    surplus N < 2 * (D12 N:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,hs,A92N11.chen_cut hn Y,Clip90.split N Y]

#print axioms surplus_nn
#print axioms signed
end Lower

def price (N : ℕ) := A90N09.Joint.mass N * (box N).card

/-- No signed AP error needs to be computed to use this threshold. -/
def limit (N : ℕ) :=
  1.53311940244874543020167583387256717455 * H N + 2 * (Best93.credit N + Best94.gain N) +
  surplus N + 2 * (hits N).card + refund N - correction N - 2 * defect N - H N / 10^241

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - price N) / 2 < (D b170 N:ℝ) := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  have hb := exact_angular hn
  unfold A94N19.model at hb
  unfold limit price
  linarith only [h,hb,(abs_le.mp (error_bound hn he)).2]

private theorem ledger (hn : threshold ≤ N) (he : Even N) :
    price N + correction N - H N / 10^241 ≤ primeMass N + refund N := by
  have h := (abs_le.mp (error_bound hn he)).1
  unfold error A94N19.model at h
  rw [exact_box hn]
  unfold price
  linarith only [h]

/-- Compare the two R94 branches on precisely the same box. The two
refund certificates bound the same quantity, so they are not added. -/
theorem improves (hn : threshold ≤ N) (he : Even N) :
    Focus94.balance N + surplus N + 2.16758338725671745e-20 * H N < limit N := by
  have hl := ledger hn he
  have hp := P13.hpos (above hn)
  unfold Focus94.balance limit
  rw [← max_add_add_right,← max_add_add_right,max_lt_iff]
  constructor
  · unfold price at hl
    unfold Best94.limit Best94.increase Overlap93.limit
    linarith only [hl,A94N08.bound hn he,(A93N10.defect_bounds hn).2,hp]
  · have hu := (A94N19.signed_segment hn he).2
    unfold A94N19.model at hu
    unfold price at hl
    unfold A94N19.limit Best94.increase
    linarith only [hl,hu,hp]

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Focus94.balance N - price N)/2 + surplus N/2 +
      1.083791693628358725e-20 * H N < (D b170 N:ℝ) := by
  linarith only [improves hn he,margin hn he]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : price N ≤ limit N) : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,margin hn he]

open A90N09.Coupled (pairWave)
open B90N09 (rank)
open Close86 (gap)

/-- Retain the signed slack in the payment ceiling as well as every
disjoint rebate. The sum of these terms is the slack of the rough mass. -/
def available (N : ℕ) :=
  5.70684481737073859539304071532159 * H N - gross N +
    rebate N + A94N08.gain N + A94N08.higher N

theorem available_eq (hn : threshold ≤ N) :
    available N + mass N = 5.70684481737073859539304071532159 * H N := by
  unfold available
  linarith only [gross_eq hn,A94N08.unused_eq hn]

theorem available_gt (hn : threshold ≤ N) (he : Even N) :
    unused N < available N := by
  linarith only [available_eq hn,A93N08.mass_bound hn he]

def waveLimit (N : ℕ) :=
  0.42563279242424312541366262016867869819 * H N +
  8 * (Best93.credit N + Best94.gain N + (hits N).card) + 4 * surplus N +
  4 * rank N 5 + available N

theorem wave (hn : threshold ≤ N) (he : Even N) :
    waveLimit N < pairWave N 4 + 8 * gap N ∧
    3.49187159732173398581701428791381304729 * H N +
      12 * (Best93.credit N + Best94.gain N + (hits N).card) + 6 * surplus N +
      available N < pairWave N 6 + 12 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold waveLimit gap
  constructor <;> linarith only [hr,Correlation92.sixth_identity hn,available_eq hn,
    signed hn he,A93N10.gap_identity hn,(A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem wave_improves (hn : threshold ≤ N) (he : Even N) :
    Best94.waveLimit N + 4 * surplus N + 9.36626201686786981e-20 * H N < waveLimit N := by
  unfold Best94.waveLimit Close93.fourth Best94.increase waveLimit
  linarith only [A94N08.bonus_le hn he,available_gt hn he,P13.hpos (above hn)]

#print axioms margin
#print axioms improves
#print axioms reduced
#print axioms point
#print axioms wave
#print axioms wave_improves

/-! A second, independent numerical consequence. Apply the same sharp
Euler density to both pieces of the actual shell. Only balanced short
outputs require payment, and they have two orientations. -/
namespace Window
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A93N11 (outer mid strip shell nested)
open Annulus94 (epsilon support small tall pay outer_sub upper_approx)
open A88N05 (region)
open Composite94 (wide)
open A94N19 (tight)
open Ceiling94 (short)
open Distinct94 (composites)

def rate (N : ℕ) := 8.00000000000000000032000000000000005 * (CN N / log N)
def shellPay (N : ℕ) := ∑ x ∈ shell N, pay N true x
def shellRefund (N : ℕ) := shellPay N - ((short N).card:ℝ)
def combinedRefund (N : ℕ) := Ceiling94.refund N + shellRefund N / 2

lemma rate_nn (N : ℕ) : 0 ≤ rate N := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  unfold rate
  exact mul_nonneg (by norm_num) (div_nonneg hp (log_natCast_nonneg N))

lemma rectangle (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : A88N05.PrimeBand T N) :
    (∑ x ∈ region S T N, pay N true x) ≤ rate N * (region S T N).card + H N / 10^241 := by
  have hm := A93N08.density_bound hn he
  have hp : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  have h : A90N09.Joint.mass N + epsilon N ≤ rate N := by
    unfold rate epsilon
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have hu := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  linarith only [hu,(abs_le.mp (upper_approx hn he hs ht hb)).2]

theorem gross_le (hn : threshold ≤ N) (he : Even N) :
    Ceiling94.gross N < 10.021618031075025717584864721244 * H N := by
  have hu := rectangle hn he (S:=small N) (T:=tall N) (filter_subset _ _)
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num))
  change Ceiling94.gross N ≤ rate N * (Extent94.box N).card + H N / 10^241 at hu
  have hv := mul_le_mul_of_nonneg_left (Ceiling94.volume hn) (rate_nn N)
  rw [show rate N * (1.252702253884378214648 * ((N:ℝ)/log N)) =
    8.00000000000000000032000000000000005 * 1.252702253884378214648 * H N by
      unfold rate H; ring] at hv
  linarith only [hu,hv,P13.hpos (above hn)]

theorem shell_le (hn : threshold ≤ N) (he : Even N) :
    shellPay N < 0.000925719423740396606901908777 * H N := by
  have hs : strip N ⊆ support N := sdiff_subset.trans (outer_sub hn)
  have h₁ := rectangle hn he hs (outer_sub hn) (A88N05.band_above hn (by norm_num))
  have h₂ := rectangle hn he ((nested hn).trans (outer_sub hn)) hs (A93N11.band_strip hn)
  have hv := mul_le_mul_of_nonneg_left (Shell93.volume hn).2 (rate_nn N)
  rw [show rate N * (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
    8.00000000000000000032000000000000005 * 0.00011571492796754957585811 * H N by
      unfold rate H; ring] at hv
  obtain ⟨hh,hd⟩ := A93N11.split_shell hn
  rw [hh,card_union_of_disjoint hd,Nat.cast_add] at hv
  rw [shellPay,hh,sum_union hd]
  linarith only [h₁,h₂,hv,P13.hpos (above hn)]

theorem shell_refund_nn (hn : threshold ≤ N) : 0 ≤ shellRefund N := by
  have hs : short N ⊆ shell N := (filter_subset _ _).trans (filter_subset _ _)
  rw [shellRefund,sub_nonneg,shellPay]
  have h : ((short N).card:ℝ) ≤ ∑ x ∈ short N, pay N true x := by
    rw [← mul_one ((short N).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ le_trans ?_ (Annulus94.test_bounds hn (Composite94.shell_sub hn (hs hx))).2
    have ht := (mem_filter.mp (mem_filter.mp hx).1).2.2.2
    exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact ht)
  exact h.trans (sum_le_sum_of_subset_of_nonneg hs fun x hx _ ↦
    (B90N03.test_nn N x).trans (Annulus94.test_bounds hn (Composite94.shell_sub hn hx)).2)

theorem refund_ge (hn : threshold ≤ N) : Ceiling94.refund N ≤ combinedRefund N :=
  le_add_of_nonneg_right (div_nonneg (shell_refund_nn hn) (by norm_num))

/-- Both orientations stay in the very same balanced filter. -/
theorem doubled (N : ℕ) :
    2 * ((short N).image (rem N)).card ≤ (short N).card := by
  let f (x : ℕ × ℕ) := (rem N x,decide (x.1 < x.2))
  have hs : ((short N).image (rem N)) ×ˢ (univ : Finset Bool) ⊆ (short N).image f := by
    rintro ⟨m,b⟩ h
    obtain ⟨x,hx,e⟩ := mem_image.mp (mem_product.mp h).1
    change rem N x = m at e
    subst m
    obtain ⟨ht,hfit⟩ := mem_filter.mp hx
    have hu := (mem_sdiff.mp (mem_filter.mp ht).1).1
    obtain ⟨hr,hq,hprod⟩ := A94N10.data hu
    have hoff : x.1 ≠ x.2 := by
      intro e
      apply P01.disjoint b170 (N - rem N x)
      refine ⟨Or.inr hfit,x.1,x.2,hr,hq,e.le,Nat.sub_sub_self hprod,?_⟩
      rw [e]
      exact rpow_lt_self_of_one_lt (by exact_mod_cast hq.one_lt) (by norm_num [b170])
    by_cases hb : decide (x.1 < x.2) = b
    · exact mem_image.mpr ⟨x,hx,Prod.ext rfl hb⟩
    have hy : x.swap ∈ short N :=
      mem_filter.mpr ⟨Ceiling94.flip ht,by rw [A94N10.rem_flip]; exact hfit⟩
    refine mem_image.mpr ⟨x.swap,hy,Prod.ext (A94N10.rem_flip _ _) ?_⟩
    change decide (x.2 < x.1) = b
    cases b <;> simp at hb ⊢ <;> omega
  have h := (card_le_card hs).trans card_image_le
  rwa [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((composites N).card:ℝ) + combinedRefund N < 10.022080890786895915888315675633 * H N := by
  have h := (card_le_card (Ceiling94.cover N)).trans (card_union_le _ _)
  have hw : ((wide N).image (rem N)).card ≤ (wide N).card := card_image_le
  have hd := doubled N
  have ha : 2 * (composites N).card ≤ 2 * (wide N).card + (short N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hc
  unfold combinedRefund Ceiling94.refund shellRefund
  linarith only [hc,gross_le hn he,shell_le hn he,P13.hpos (above hn)]

theorem side (hn : threshold ≤ N) (he : Even N)
    (h : 3.075307217252257029738415675633 * H N ≤ combinedRefund N + Composite94.credit N / 2) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply Distinct94.point hn he
  unfold Distinct94.limit
  linarith only [upper hn he,h]

theorem window (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Square94.limit N < ∑ k ∈ Icc 2 6, ((Square94.part N k).card:ℝ) ∧
    (∑ k ∈ Icc 2 6, ((Square94.part N k).card:ℝ)) <
      10.022080890786895915888315675633 * H N - combinedRefund N := by
  rw [← Square94.pieces hn]
  exact ⟨by linarith only [Square94.margin hn he,hd],lt_of_le_of_lt
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (lt_sub_iff_add_lt.mpr (upper hn he))⟩

#print axioms gross_le
#print axioms shell_le
#print axioms refund_ge
#print axioms doubled
#print axioms upper
#print axioms side
#print axioms window

/-- Improvement over the upper end of Square94.window, independent of
the size or positivity of any new rebate. -/
theorem ceiling_drop (N : ℕ) :
    10.022080890786895915888315675633 * H N - combinedRefund N +
      1.920578536591684324367e-9 * H N + shellRefund N / 2 =
      10.02208089270747445248 * H N - Ceiling94.refund N := by
  unfold combinedRefund
  ring

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + combinedRefund N + Composite94.credit N / 2 -
      3.075307217252257029738415675633 * H N < (D b170 N:ℝ) := by
  have hm := Distinct94.margin hn he
  unfold Distinct94.limit at hm
  linarith only [hm,upper hn he]

#print axioms ceiling_drop
#print axioms margin
end Window

/-- Every failure of the target count forces both Euler deficits.
No credit from the balanced box is added to the shell certificate. -/
theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Focus94.balance N + surplus N + 2.16758338725671745e-20 * H N < price N ∧
    Best94.waveLimit N + 4 * surplus N + 9.36626201686786981e-20 * H N < pairWave N 4 ∧
    Window.combinedRefund N + Composite94.credit N / 2 <
      3.075307217252257029738415675633 * H N := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  exact ⟨(improves hn he).trans (lt_of_not_ge (fun h ↦ (point hn he h).not_ge hd)),
    by linarith only [wave_improves hn he,(wave hn he).1,hg],
    lt_of_not_ge (fun h ↦ (Window.side hn he h).not_ge hd)⟩

#print axioms forced
end Article169.A95N08
