import Square94

/-! A shared upper sieve on the two shell rectangles and the wide box.
The only division by two is for the shell, after both the balance and
squarefree filters have been imposed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A95N19
open Finset Real Annulus94
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (mass)
open A88N05 (region PrimeBand)
open A93N11 (strip mid outer shell)
open A94N19 (tight screened)
open C86N05 (rem)
open Composite94 (wide credit)
open Distinct94 (balanced composites accepted)
open Square94 (rest part)
variable {N : ℕ}

def shellPay (N : ℕ) := ∑ x ∈ shell N, pay N true x
def shellRefund (N : ℕ) := shellPay N - ((tight N).card:ℝ)

theorem shellRefund_nn (hn : threshold ≤ N) : 0 ≤ shellRefund N := by
  unfold shellRefund shellPay tight
  rw [sub_nonneg,← sum_boole]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (test_bounds hn (mem_sdiff.mp hx).1).2
  by_cases hs : screened N x
  · rw [ite_eq_left hs]
    exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact hs.2.2)
  rw [ite_eq_right hs]
  exact B90N03.test_nn N x

theorem shell_transfer (hn : threshold ≤ N) (he : Even N) :
    |shellPay N - mass N * (shell N).card| ≤
      epsilon N * (shell N).card + 2 * (H N / 10^241) := by
  have ho := outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  have h₁ := upper_approx hn he hs ho (A88N05.band_above hn (by norm_num))
  have h₂ := upper_approx hn he hm hs (A93N11.band_strip hn)
  obtain ⟨hu,hd⟩ := A93N11.split_shell hn
  rw [shellPay,hu,sum_union hd,card_union_of_disjoint hd,Nat.cast_add,abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hc,hd'⟩ := abs_le.mp h₂
  constructor <;> linarith only [ha,hb,hc,hd']

theorem upper_price (hn : threshold ≤ N) (he : Even N) :
    mass N + epsilon N ≤ 8.000000000000000000320000000000000041 * (CN N / log N) := by
  have hm := A93N08.density_bound hn he
  have hp : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  unfold epsilon
  rw [mul_div_assoc] at hm ⊢
  linarith only [hm,hp]

theorem shell_upper (hn : threshold ≤ N) (he : Even N) :
    shellPay N < 0.000925719423740396606901908777 * H N := by
  have hp : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  have h := (mul_le_mul_of_nonneg_right (upper_price hn he)
      (Nat.cast_nonneg (α:=ℝ) (shell N).card)).trans
    (mul_le_mul_of_nonneg_left (Shell93.volume hn).2 (by positivity))
  rw [show 8.000000000000000000320000000000000041 * (CN N / log N) *
      (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      8.000000000000000000320000000000000041 * 0.00011571492796754957585811 * H N by
        unfold H; ring] at h
  linarith only [h,(abs_le.mp (shell_transfer hn he)).2,P13.hpos (above hn)]

theorem tight_upper (hn : threshold ≤ N) (he : Even N) :
    ((tight N).card:ℝ) < 0.000925719423740396606901908777 * H N :=
  (sub_nonneg.mp (shellRefund_nn hn)).trans_lt (shell_upper hn he)

theorem gross_upper (hn : threshold ≤ N) (he : Even N) :
    Ceiling94.gross N < 10.021618031075025717584864721244 * H N := by
  have hp : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  have h := (mul_le_mul_of_nonneg_right (upper_price hn he)
      (Nat.cast_nonneg (α:=ℝ) (Extent94.box N).card)).trans
    (mul_le_mul_of_nonneg_left (Ceiling94.volume hn) (by positivity))
  rw [show 8.000000000000000000320000000000000041 * (CN N / log N) *
      (1.252702253884378214648 * ((N:ℝ)/log N)) =
      8.000000000000000000320000000000000041 * 1.252702253884378214648 * H N by
        unfold H; ring] at h
  have ha := (abs_le.mp (upper_approx (S:=small N) (T:=tall N) hn he (filter_subset _ _)
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num)))).2
  unfold Ceiling94.gross Extent94.box
  unfold Extent94.box at h
  linarith only [h,ha,P13.hpos (above hn)]

#print axioms shellRefund_nn
#print axioms shell_transfer
#print axioms tight_upper
#print axioms gross_upper

/-- Wide pairs meet the angular constraint already. The shell needs both filters. -/
def keptWide (N : ℕ) := (wide N).filter fun x ↦ Squarefree (rem N x)
def keptShell (N : ℕ) := (Ceiling94.short N).filter fun x ↦ Squarefree (rem N x)

theorem keptWide_sub (N : ℕ) : keptWide N ⊆ wide N := filter_subset _ _
theorem keptShell_sub (N : ℕ) : keptShell N ⊆ tight N :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem wide_balanced {x : ℕ × ℕ} (hn : threshold ≤ N) (hx : x ∈ wide N) :
    balanced (N - rem N x) := by
  obtain ⟨ha,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hr,hq⟩ := mem_product.mp ha
  obtain ⟨hl,hb,_⟩ := Cover94.fits hn hr hq
  exact ⟨x.1,x.2,(Wide94.facts hn hr).1,(mem_filter.mp hq).2.1,hl.le,
    Nat.sub_sub_self hu,hb⟩

theorem shell_swap {x : ℕ × ℕ} (hx : x ∈ keptShell N) : x.swap ∈ keptShell N := by
  obtain ⟨hx,hq⟩ := mem_filter.mp hx
  obtain ⟨hs,hfit⟩ := mem_filter.mp hx
  rw [keptShell,mem_filter,Ceiling94.short,mem_filter,A94N10.rem_flip]
  exact ⟨⟨Ceiling94.flip hs,hfit⟩,hq⟩

theorem off_diag {x : ℕ × ℕ} (hx : x ∈ keptShell N) : x.1 ≠ x.2 := by
  obtain ⟨hx,hfit⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hr,hq,ht⟩ := A94N10.data (mem_sdiff.mp (mem_filter.mp hx).1).1
  intro e
  apply P01.disjoint b170 (N - rem N x)
  refine ⟨Or.inr hfit,x.1,x.2,hr,hq,e.le,Nat.sub_sub_self ht,?_⟩
  rw [e]
  exact rpow_lt_self_of_one_lt (by exact_mod_cast hq.one_lt) (by norm_num [b170])

/-- The map consisting of the remainder and one orientation bit is a bijection. -/
theorem orientations (N : ℕ) :
    (keptShell N).card = 2 * ((keptShell N).image (rem N)).card := by
  let f (x : ℕ × ℕ) := (rem N x,decide (x.1 < x.2))
  have full {x : ℕ × ℕ} (hx : x ∈ keptShell N) : x ∈ A94N10.full N :=
    (mem_sdiff.mp (mem_filter.mp (keptShell_sub N hx)).1).1
  have hi : Set.InjOn f (↑(keptShell N)) := by
    intro x hx y hy h
    have hb : decide (x.1 < x.2) = decide (y.1 < y.2) := congrArg Prod.snd h
    have ht : x.1 < x.2 ↔ y.1 < y.2 := by simpa using congrArg (fun b : Bool ↦ b = true) hb
    rcases A94N10.unique (full hx) (full hy) (congrArg Prod.fst h) with e|e
    · exact e
    rw [e] at ht ⊢
    change y.2 < y.1 ↔ y.1 < y.2 at ht
    exact Prod.ext (show y.2 = y.1 by omega) (show y.1 = y.2 by omega)
  have hf : (keptShell N).image f = ((keptShell N).image (rem N)) ×ˢ (univ : Finset Bool) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hy,mem_univ _⟩
    rintro ⟨m,b⟩ h
    obtain ⟨x,hx,e⟩ := mem_image.mp (mem_product.mp h).1
    change rem N x = m at e
    subst m
    have hoff := off_diag hx
    by_cases hb : decide (x.1 < x.2) = b
    · exact mem_image.mpr ⟨x,hx,Prod.ext rfl hb⟩
    refine mem_image.mpr ⟨x.swap,shell_swap hx,Prod.ext (A94N10.rem_flip _ _) ?_⟩
    change decide (x.2 < x.1) = b
    cases b <;> simp at hb ⊢ <;> omega
  rw [← card_image_of_injOn hi,hf,card_product,show (univ : Finset Bool).card = 2 by decide,
    Nat.mul_comm]

theorem exact_cover (hn : threshold ≤ N) :
    rest N = (keptWide N).image (rem N) ∪ (keptShell N).image (rem N) := by
  apply Subset.antisymm
  · intro m hm
    obtain ⟨hc,hq⟩ := mem_filter.mp hm
    rcases mem_union.mp (Ceiling94.cover N hc) with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hq⟩,rfl⟩)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hq⟩,rfl⟩)
  intro m hm
  rcases mem_union.mp hm with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hw,hq⟩ := mem_filter.mp hx
    have ho : rem N x ∈ Distinct94.outputs N :=
      mem_image_of_mem _ (mem_union_left _ (mem_union_left _ hw))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ho,wide_balanced hn hw⟩,
      (mem_filter.mp hw).2.2.1⟩,hq⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hs,hq⟩ := mem_filter.mp hx
  obtain ⟨ht,hfit⟩ := mem_filter.mp hs
  have ho : rem N x ∈ Distinct94.outputs N :=
    mem_image_of_mem _ (mem_union_right _ (mem_union_left _ ht))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ho,hfit⟩,
    (mem_filter.mp ht).2.2.1⟩,hq⟩

theorem count_eq (hn : threshold ≤ N) :
    2 * (rest N).card = 2 * (keptWide N).card + (keptShell N).card := by
  have hw : keptWide N ⊆ Distinct94.W N := (keptWide_sub N).trans subset_union_left
  have ht : keptShell N ⊆ Distinct94.T N := (keptShell_sub N).trans subset_union_left
  have hd := Disjoint.mono (image_mono (f:=rem N) hw) (image_mono (f:=rem N) ht)
    (Distinct94.separate hn)
  have hi := (Composite94.residue_injective hn).mono (hw.trans (Distinct94.W_sub N))
  rw [exact_cover hn,card_union_of_disjoint hd,card_image_of_injOn hi,mul_add,orientations]

#print axioms orientations
#print axioms exact_cover
#print axioms count_eq

/-- Use the common Euler density on the two supports before rounding. -/
def area (N : ℕ) := ((Extent94.box N).card:ℝ) + ((shell N).card:ℝ)/2
def areaMax (N : ℕ) := 1.252760111348361989435929055 * ((N:ℝ)/log N)
def priceMax (N : ℕ) := 8.000000000000000000320000000000000041 * (CN N / log N)
def densitySaving (N : ℕ) := (priceMax N - (mass N + epsilon N)) * area N
def volumeSaving (N : ℕ) := priceMax N * (areaMax N - area N)

theorem density_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ densitySaving N :=
  mul_nonneg (sub_nonneg.mpr (upper_price hn he)) (by unfold area; positivity)

theorem volume_nn (hn : threshold ≤ N) : 0 ≤ volumeSaving N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  refine mul_nonneg (by unfold priceMax; positivity) (sub_nonneg.mpr ?_)
  unfold areaMax area
  linarith only [Ceiling94.volume hn,(Shell93.volume hn).2]

theorem shared_transfer (hn : threshold ≤ N) (he : Even N) :
    |Ceiling94.gross N + shellPay N / 2 - mass N * area N| ≤
      epsilon N * area N + 2 * (H N / 10^241) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (upper_approx (S:=small N) (T:=tall N) hn he (filter_subset _ _)
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num)))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (shell_transfer hn he)
  unfold Ceiling94.gross area Extent94.box
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

open A90N09.Joint (payment weight moduli)
open A90N09.Joint.Flex (retained)
open Product86 (exceptionSet)

/-- Signed exceptional response, on precisely the rectangles being counted. -/
def shellCorrection (N : ℕ) :=
  retained (strip N) (outer N) N + retained (mid N) (strip N) N
def correction (N : ℕ) := retained (small N) (tall N) N + shellCorrection N/2
def conductorSaving (N : ℕ) := epsilon N * area N - correction N

theorem signed_rect (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, pay N true x) - (mass N * (region S T N).card + retained S T N)| ≤
      H N / 10^241 := by
  have hc : A90N09.Joint.Flex.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (eligible hn (hs hm)).1 _ h,
      fun _ hm ↦ (eligible hn (ht hm)).1 _ h⟩
  rw [← A90N09.Joint.Flex.collect]
  simp only [pay,ite_true,payment]
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (A90N09.Joint.Flex.distribution S T hn hb (range_sub hn hs) hc he))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change |((A88N05.onAP S T N q).card:ℝ) * weight N q - _| ≤ _
  rw [mul_comm _ (weight N q),← mul_sub,abs_mul]

theorem shell_signed (hn : threshold ≤ N) (he : Even N) :
    |shellPay N - (mass N * (shell N).card + shellCorrection N)| ≤
      2 * (H N / 10^241) := by
  have ho := outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  obtain ⟨ha,hb⟩ := abs_le.mp (signed_rect hn he hs ho (A88N05.band_above hn (by norm_num)))
  obtain ⟨hc,hd⟩ := abs_le.mp (signed_rect hn he hm hs (A93N11.band_strip hn))
  obtain ⟨hu,hdis⟩ := A93N11.split_shell hn
  rw [shellPay,hu,sum_union hdis,card_union_of_disjoint hdis,Nat.cast_add,abs_le,shellCorrection]
  constructor <;> linarith only [ha,hb,hc,hd]

theorem combined_signed (hn : threshold ≤ N) (he : Even N) :
    |Ceiling94.gross N + shellPay N / 2 - (mass N * area N + correction N)| ≤
      2 * (H N / 10^241) := by
  obtain ⟨ha,hb⟩ := abs_le.mp (signed_rect (S:=small N) (T:=tall N) hn he (filter_subset _ _)
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num)))
  obtain ⟨hc,hd⟩ := abs_le.mp (shell_signed hn he)
  unfold Ceiling94.gross area Extent94.box correction
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd]

theorem shell_correction_le (hn : threshold ≤ N) (he : Even N) :
    shellCorrection N ≤ epsilon N * (shell N).card := by
  obtain ⟨hu,hdis⟩ := A93N11.split_shell hn
  rw [shellCorrection,hu,card_union_of_disjoint hdis,Nat.cast_add,mul_add]
  exact add_le_add (abs_le.mp (A93N19.small_cost _ _ hn he)).2
    (abs_le.mp (A93N19.small_cost _ _ hn he)).2

theorem conductor_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ conductorSaving N := by
  have hw : retained (small N) (tall N) N ≤ epsilon N * (Extent94.box N).card :=
    (abs_le.mp (A93N19.small_cost _ _ hn he)).2
  unfold conductorSaving correction area
  linarith only [hw,shell_correction_le hn he]

#print axioms shell_signed
#print axioms combined_signed
#print axioms conductor_nn

/-- Ordered exclusions are taken before dividing the shell by two. -/
def wideRepeat (N : ℕ) := wide N \ keptWide N
def unbalanced (N : ℕ) := tight N \ Ceiling94.short N
def shellRepeat (N : ℕ) := Ceiling94.short N \ keptShell N

def exclusions (N : ℕ) :=
  ((wideRepeat N).card:ℝ) + (((unbalanced N).card:ℝ) + (shellRepeat N).card)/2

def refund (N : ℕ) := Ceiling94.refund N + shellRefund N/2 + exclusions N
def saved (N : ℕ) := refund N + densitySaving N + volumeSaving N + conductorSaving N

theorem bill_eq (hn : threshold ≤ N) :
    ((rest N).card:ℝ) + exclusions N = ((wide N).card:ℝ) + ((tight N).card:ℝ)/2 := by
  have hw := card_sdiff_add_card_eq_card (keptWide_sub N)
  have ht := card_sdiff_add_card_eq_card (show Ceiling94.short N ⊆ tight N from filter_subset _ _)
  have hs := card_sdiff_add_card_eq_card (show keptShell N ⊆ Ceiling94.short N from filter_subset _ _)
  have h : 2 * (rest N).card + 2 * (wideRepeat N).card + (unbalanced N).card +
      (shellRepeat N).card = 2 * (wide N).card + (tight N).card := by
    unfold wideRepeat unbalanced shellRepeat
    rw [count_eq hn]
    omega
  have hr := congrArg (Nat.cast (R:=ℝ)) h
  push_cast at hr
  unfold exclusions
  linarith only [hr]

theorem balance (hn : threshold ≤ N) :
    ((rest N).card:ℝ) + refund N = Ceiling94.gross N + shellPay N / 2 := by
  unfold refund Ceiling94.refund shellRefund
  linarith only [bill_eq hn]

theorem refund_le (hn : threshold ≤ N) (he : Even N) :
    Ceiling94.refund N + shellRefund N / 2 + exclusions N ≤ saved N :=
  (le_add_of_nonneg_right (density_nn hn he)).trans
    ((le_add_of_nonneg_right (volume_nn hn)).trans (le_add_of_nonneg_right (conductor_nn hn he)))

theorem dominates (hn : threshold ≤ N) (he : Even N) : Ceiling94.refund N ≤ saved N := by
  have hx : 0 ≤ exclusions N := by unfold exclusions; positivity
  linarith only [refund_le hn he,hx,shellRefund_nn hn]

theorem shared_upper (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) + saved N < 10.022080890786895915888315675632 * H N := by
  have ht : priceMax N * areaMax N =
      8.000000000000000000320000000000000041 * 1.252760111348361989435929055 * H N := by
    unfold priceMax areaMax H
    ring
  unfold saved densitySaving volumeSaving conductorSaving
  linarith only [balance hn,(abs_le.mp (combined_signed hn he)).2,ht,P13.hpos (above hn)]

theorem signed_parts (hn : threshold ≤ N) (he : Even N) :
    |(∑ k ∈ Icc 2 6, ((part N k).card:ℝ)) + refund N - (mass N * area N + correction N)| ≤
      2 * (H N / 10^241) := by
  rw [← Square94.pieces hn,balance hn]
  exact combined_signed hn he

#print axioms signed_parts

theorem parts_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ k ∈ Icc 2 6, ((part N k).card:ℝ)) + saved N <
      10.022080890786895915888315675632 * H N := by
  rw [← Square94.pieces hn]
  exact shared_upper hn he

def gapCost (N : ℕ) := 3.075307217252257029738515675632 * H N
def available (N : ℕ) := saved N + credit N/2

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (available N - gapCost N) < (D b170 N:ℝ) := by
  have hm := Square94.margin hn he
  unfold Square94.limit at hm
  unfold available gapCost
  linarith only [hm,shared_upper hn he]

theorem point (hn : threshold ≤ N) (he : Even N) (h : gapCost N ≤ available N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,margin hn he]

theorem window (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Square94.limit N < ∑ k ∈ Icc 2 6, ((part N k).card:ℝ) ∧
    (∑ k ∈ Icc 2 6, ((part N k).card:ℝ)) <
      10.022080890786895915888315675632 * H N - saved N ∧
    available N < gapCost N :=
  ⟨(Square94.window hn he hd).1,lt_sub_iff_add_lt.mpr (parts_upper hn he),
    by linarith only [margin hn he,hd]⟩

#print axioms shared_transfer
#print axioms balance
#print axioms dominates
#print axioms shared_upper
#print axioms parts_upper
#print axioms margin
#print axioms point
#print axioms window

/-- Separation of excess upper weights from the sifted rows excluded by
    the definition of tight. Neither term is added a second time. -/
def waste (N : ℕ) := ∑ x ∈ shell N, (pay N true x - B90N03.test N x)
def excluded (N : ℕ) := ∑ x ∈ shell N \ tight N, B90N03.test N x

theorem shell_split (N : ℕ) : shellRefund N = waste N + excluded N := by
  have h : ∑ x ∈ tight N, B90N03.test N x = ((tight N).card:ℝ) := by
    rw [← mul_one ((tight N).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun x hx ↦ ?_
    unfold B90N03.test siftInd
    exact ite_eq_left (mem_filter.mp hx).2.2.2
  have ht := sum_sdiff (f:=B90N03.test N) (show tight N ⊆ shell N from filter_subset _ _)
  rw [shellRefund,shellPay,waste,excluded,sum_sub_distrib]
  linarith only [h,ht]

theorem separate_nn (hn : threshold ≤ N) : 0 ≤ waste N ∧ 0 ≤ excluded N :=
  ⟨sum_nonneg (fun _ hx ↦ sub_nonneg.mpr (test_bounds hn (mem_sdiff.mp hx).1).2),
    sum_nonneg (fun x _ ↦ B90N03.test_nn N x)⟩

def shellSaving (N : ℕ) :=
  priceMax N * (0.00011571492796754957585811 * ((N:ℝ)/log N)) -
    (mass N * (shell N).card + shellCorrection N)

theorem shellSaving_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ shellSaving N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h : mass N + epsilon N ≤ priceMax N := upper_price hn he
  have ht := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (shell N).card)).trans
    (mul_le_mul_of_nonneg_left (Shell93.volume hn).2 (by unfold priceMax; positivity))
  unfold shellSaving
  linarith only [ht,shell_correction_le hn he]

theorem tight_charged (hn : threshold ≤ N) (he : Even N) :
    ((tight N).card:ℝ) + waste N + excluded N + shellSaving N <
      0.000925719423740396606901908777 * H N := by
  have h : priceMax N * (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      8.000000000000000000320000000000000041 * 0.00011571492796754957585811 * H N := by
    unfold priceMax H
    ring
  have hs := shell_split N
  unfold shellRefund at hs
  unfold shellSaving
  linarith only [hs,h,(abs_le.mp (shell_signed hn he)).2,P13.hpos (above hn)]

def shellCredit (N : ℕ) :=
  waste N + excluded N + shellSaving N + A94N19.gain N + 2 * (A93N10.hits N).card

def shellGap (N : ℕ) := 0.000290938131191529002546588777 * H N

theorem shell_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (shellCredit N - shellGap N)/2 < (D b170 N:ℝ) := by
  unfold shellCredit shellGap
  linarith only [tight_charged hn he,A94N19.shell_lower hn he]

theorem shell_point (hn : threshold ≤ N) (he : Even N)
    (h : shellGap N ≤ shellCredit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,shell_margin hn he]

theorem improves_ceiling (hn : threshold ≤ N) (he : Even N) :
    1.92057853659e-9 * H N + Ceiling94.refund N + credit N / 2 -
      3.0753072191728355663301 * H N < available N - gapCost N := by
  unfold available gapCost
  linarith only [dominates hn he,P13.hpos (above hn)]

theorem joint_failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    shellCredit N < shellGap N ∧ available N < gapCost N ∧
    Square94.limit N < ∑ k ∈ Icc 2 6, ((part N k).card:ℝ) ∧
    (∑ k ∈ Icc 2 6, ((part N k).card:ℝ)) + saved N <
      10.022080890786895915888315675632 * H N := by
  obtain ⟨a,_,b⟩ := window hn he hd
  exact ⟨by linarith only [hd,shell_margin hn he],b,a,parts_upper hn he⟩

#print axioms shell_split
#print axioms separate_nn
#print axioms shellSaving_nn
#print axioms tight_charged
#print axioms shell_margin
#print axioms shell_point
#print axioms improves_ceiling
#print axioms joint_failure
end Article169.A95N19
