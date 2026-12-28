import A98N12

/-! Match both angular rectangles at their actual cardinalities.  On the
older shell alternative only the unit price difference needs an upper
volume estimate.  The wide area cancels without a logarithmic endpoint. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A99N12
open Finset Real
open A97N11 (shellOffer shellBest best joint)
open A95N11 (rate net)
open A94N19 (tight live)
open A93N11 (shell outer mid)
open Composite94 (wide saved)
open Cover94 (primeBox primeShell)
open A88N05 (survivors)
open C86N05 (rem)
open A98N12 (recovered)
variable {N : ℕ}

theorem shell_difference (hn : threshold ≤ N) (he : Even N) :
    (rate * (CN N / log N) - A94N19.lowPrice N) * (shell N).card +
      6e-26 * H N < 0.0000000000000001157149279125 * H N := by
  have hp : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  have hd : rate * (CN N / log N) - A94N19.lowPrice N ≤
      0.000000000000999999999 * (CN N / log N) := by
    have h := A95N11.low_price hn he
    rw [mul_div_assoc] at h
    unfold rate
    linarith only [h]
  have h := (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) (shell N).card)).trans
    (mul_le_mul_of_nonneg_left (Shell93.volume hn).2 (by positivity))
  rw [show 0.000000000000999999999 * (CN N / log N) *
      (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      0.000000000000999999999 * 0.00011571492796754957585811 * H N by unfold H; ring] at h
  linarith only [h,P13.hpos (above hn)]


-- On the shell use the actual exponent of z, gaining a power of N
-- over the quarter-power cutoff used for the uniform rectangle bound.
namespace Fine
open A90N09.Joint (z payment weight)
open A88N05 (PrimeBand region)
open Annulus94 (support price pay cost range_sub test_bounds upper_approx lower_approx small tall)
open Product85 (w)
variable {S T : Finset ℕ}

lemma small_pairs (S B : Finset ℕ) (hn : threshold ≤ N) (hr : S ⊆ Ioc (w N) N) (hb : PrimeBand B N) :
    (((A88N05.survivors S B N).filter fun x => rem N x ≤ z N).card:ℝ) ≤
      4 * (H N / 10^220) := by
  let F := (A88N05.survivors S B N).filter fun x => rem N x ≤ z N
  let code (x : ℕ × ℕ) := (rem N x, min x.1 x.2, decide (x.1 ≤ x.2))
  have fact {x : ℕ × ℕ} (hx : x ∈ F) :
      0 < x.1 ∧ 0 < x.2 ∧ x.1*x.2 ≤ N ∧ rem N x ≤ z N := by
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    obtain ⟨hx,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨ha,hb'⟩ := mem_product.mp hx
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hr ha)).1,
      (hb.point _ hb').1.pos,hu,hz⟩
  have hc : F.card ≤ ((range (z N+1)) ×ˢ (Icc 1 (Nat.sqrt N) ×ˢ (univ : Finset Bool))).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      obtain ⟨ha,hb',hu,hz⟩ := fact hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hz),mem_product.mpr
        ⟨mem_Icc.mpr ⟨le_min ha hb',Nat.le_sqrt.mpr
          ((Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans hu)⟩,mem_univ _⟩⟩
    intro x hx y hy e
    obtain ⟨ha,hb',hu,_⟩ := fact hx
    obtain ⟨_,_,hv,_⟩ := fact hy
    simp only [code,Prod.mk.injEq,rem,decide_eq_decide] at e
    have heq : x.1*x.2 = y.1*y.2 := by omega
    have em := e.2.1
    by_cases h : x.1 ≤ x.2
    · rw [min_eq_left h,min_eq_left (e.2.2.mp h)] at em
      rw [← em] at heq
      exact Prod.ext em (Nat.mul_left_cancel ha heq)
    rw [min_eq_right (by omega : x.2 ≤ x.1),min_eq_right (by omega : y.2 ≤ y.1)] at em
    rw [← em] at heq
    exact Prod.ext (Nat.mul_right_cancel hb' heq) em
  simp only [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel,card_univ,
    Fintype.card_bool] at hc
  have h := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)

  have hq : (10:ℝ)^120 * ((z N:ℝ) + 1) ≤ 2 * (N:ℝ)^(1/4:ℝ) := by
    have hn' : (0:ℝ) < N := zero_lt_one.trans_le hN
    have hz : (z N:ℝ) ≤ (N:ℝ)^(1/6:ℝ) :=
      (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.16666666666666666666:ℝ) by positivity)).trans
        (rpow_le_rpow_of_exponent_le hN (by norm_num))
    have hbig : (10:ℝ)^120 * (N:ℝ)^(1/6:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_rpow hn',log_rpow hn']
      push_cast
      linarith only [Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    have h1 := one_le_rpow hN (show (0:ℝ) ≤ 1/6 by norm_num)
    linarith only [hz,h1,hbig]
  change (F.card:ℝ) ≤ _
  linarith only [h,X06.sqrt_mul_quarter hn,mul_le_mul_of_nonneg_left hq
    (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N))]

theorem prime_cap (hn : threshold ≤ N) (hs : S ⊆ support N) (hb : PrimeBand T N)
    (u : Bool) :
    (∑ x ∈ survivors S T N, pay N u x) ≤
      ((survivors S T N).card:ℝ) + 4 * (H N / 10^220) := by
  refine le_trans ?_ (add_le_add le_rfl (small_pairs S T hn (range_sub hn hs) hb))
  rw [← sum_boole,← mul_one ((survivors S T N).card:ℝ),
    ← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  have h : pay N u x ≤ payment N (weight N) x := by
    cases u
    · have h := test_bounds hn (mem_filter.mp hx).1
      exact h.1.trans h.2
    · exact le_rfl
  refine h.trans ?_
  split
  · simpa only [one_add_one_eq_two] using A93N19.prime_two hn hx
  · rename_i hz
    rw [add_zero,A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)]

theorem local_bound (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ support N)
    (ht : T ⊆ support N) (hb : PrimeBand T N) (u : Bool) :
    price N u * (region S T N).card - cost N u (region S T N) ≤
      ((survivors S T N).card:ℝ) + 5 * (H N / 10^220) := by
  have h : price N u * (region S T N).card ≤
      (∑ x ∈ region S T N, pay N u x) + H N / 10^241 := by
    cases u
    · simp only [price,Bool.false_eq_true,ite_false]
      linarith only [(abs_le.mp (lower_approx hn he hs ht hb)).1]
    · simp only [price,ite_true]
      linarith only [(abs_le.mp (upper_approx hn he hs ht hb)).1]
  linarith only [h,Annulus94.exact N S T u,prime_cap hn hs hb u,P13.hpos (above hn)]


open Clip94 (kept choose fibers score sum_score)
theorem clipped (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ support N)
    (ht : T ⊆ support N) (hb : PrimeBand T N) (u : Bool) :
    (∑ r ∈ S, max 0 (score N T u r)) ≤
      (∑ r ∈ S, ((survivors {r} T N).card:ℝ)) + 5 * (H N / 10^220) := by
  let A := S.filter fun r ↦ 0 ≤ score N T u r
  have ha : A ⊆ S := filter_subset _ _
  have hc : ∑ r ∈ A, ((survivors {r} T N).card:ℝ) = ((survivors A T N).card:ℝ) := by
    simpa [survivors] using fibers N A T (fun x ↦ (rem N x).Prime) (fun _ ↦ 1)
  have h : ∑ r ∈ S, max 0 (score N T u r) = ∑ r ∈ A, score N T u r := by
    unfold A
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rw [h,sum_score]
  refine (local_bound hn he (ha.trans hs) ht hb u).trans (add_le_add ?_ le_rfl)
  rw [← hc]
  exact sum_le_sum_of_subset_of_nonneg ha fun _ _ _ ↦ Nat.cast_nonneg _

theorem rectangle (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ support N)
    (ht : T ⊆ support N) (hb : PrimeBand T N) :
    kept N S T ≤ (survivors S T N).card + (H N / 10^219) := by
  let p := fun r ↦ score N T false r ≤ score N T true r
  have hu := clipped hn he ((filter_subset p S).trans hs) ht hb true
  have hl := clipped hn he ((filter_subset (fun r ↦ ¬ p r) S).trans hs) ht hb false
  have h : kept N S T =
      (∑ r ∈ S.filter p, max 0 (score N T true r)) +
      ∑ r ∈ S.filter (fun r ↦ ¬ p r), max 0 (score N T false r) := by
    unfold kept
    rw [← sum_filter_add_sum_filter_not S p]
    apply congrArg₂ (· + ·)
    · exact sum_congr rfl fun r hr ↦ by rw [Clip94.choose,max_eq_right (show
        score N T false r ≤ score N T true r from (mem_filter.mp hr).2)]
    · exact sum_congr rfl fun r hr ↦ by rw [Clip94.choose,max_eq_left (le_of_not_ge (show
        ¬ score N T false r ≤ score N T true r from (mem_filter.mp hr).2))]
  have hc : ∑ r ∈ S, ((survivors {r} T N).card:ℝ) = ((survivors S T N).card:ℝ) := by
    simpa [survivors] using fibers N S T (fun x ↦ (rem N x).Prime) (fun _ ↦ 1)
  rw [← sum_filter_add_sum_filter_not S p] at hc
  rw [h]
  linarith only [hu,hl,hc]

theorem lifted (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    kept N S T ≤ (∑ x ∈ region S T N, live N x) + H N / 10^219 := by
  refine (rectangle hn he hs ht hb).trans (add_le_add ?_ le_rfl)
  unfold live
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1,Or.inl (mem_filter.mp hx).2⟩))


open A94N19 (row screened back)
open A96N11 (offer adjusted bid)
open A93N11 (strip)
open A97N11 (live_unit)
def fee (N : ℕ) := H N / 10^219 + H N / 10^241

theorem offer_bound (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) + offer N S T ≤
      (∑ x ∈ region S T N, live N x) + fee N := by
  let p := fun r ↦ row N T (adjusted N) r ≤ choose N T r
  have hc := lifted hn he ((filter_subset p S).trans hs) ht hb
  have hu := A96N11.transfer hn he ((filter_subset (fun r ↦ ¬ p r) S).trans hs) ht hb
  have eq : (∑ x ∈ region S T N, net N x) + offer N S T =
      kept N (S.filter p) T + ∑ x ∈ region (S.filter fun r ↦ ¬p r) T N, adjusted N x := by
    unfold offer kept
    rw [← A94N19.rows,← sum_add_distrib,← sum_filter_add_sum_filter_not S p,← A94N19.rows]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun r hr ↦ ?_
      rw [bid,max_eq_right (show row N T (adjusted N) r ≤ choose N T r from (mem_filter.mp hr).2)]
      ring
    refine sum_congr rfl fun r hr ↦ ?_
    rw [bid,max_eq_left (le_of_not_ge (show ¬ row N T (adjusted N) r ≤ choose N T r
      from (mem_filter.mp hr).2))]
    ring
  rw [eq,← A94N19.rows N S T (live N),← sum_filter_add_sum_filter_not S p,A94N19.rows,A94N19.rows]
  unfold fee
  linarith only [hc,hu]

theorem reversed (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (ha : PrimeBand S N) :
    (∑ x ∈ region S T N, net N x) + offer N T S ≤
      (∑ x ∈ region S T N, live N x) + fee N := by
  have h := offer_bound hn he ht hs ha
  have ns (x : ℕ × ℕ) : net N x.swap = net N x := by
    have hb : back N x.swap = back N x := by
      simp only [back,payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    have hs : screened N x.swap ↔ screened N x := by
      simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    unfold net
    rw [hb]
    by_cases hx : screened N x
    · rw [ite_eq_left (hs.mpr hx),ite_eq_left hx]
    rw [ite_eq_right (mt hs.mp hx),ite_eq_right hx]
  have ls (x : ℕ × ℕ) : live N x.swap = live N x := by
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2]
  rw [A94N19.swapped N _ _ _ ns,A94N19.swapped N _ _ _ ls] at h
  exact h

def shellCash (N : ℕ) := max 0 (max
  ((∑ x ∈ shell N, net N x) + A96N11.score N (strip N,outer N) + A96N11.score N (mid N,strip N) -
    2 * fee N) (A94N19.best N - 2 * (H N / 10^241)))

theorem dual_offer (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N)
    (ha : PrimeBand S N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) + A96N11.score N (S,T) ≤
      (∑ x ∈ region S T N, live N x) + fee N := by
  rw [A96N11.score,add_max,max_le_iff]
  exact ⟨offer_bound hn he hs ht hb,reversed hn he hs ht ha⟩

theorem shell_cash_bound (hn : threshold ≤ N) (he : Even N) :
    shellCash N ≤ ∑ x ∈ shell N, live N x := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  have h₁ := dual_offer hn he hs ho (A93N11.band_strip hn)
    (A88N05.band_above hn (by norm_num))
  have h₂ := dual_offer hn he hm hs (A88N05.band_above hn (by norm_num))
    (A93N11.band_strip hn)
  refine max_le (sum_nonneg fun x _ ↦ (live_unit N x).1) (max_le ?_ ?_)
  · rw [A94N19.shell_sum hn,A94N19.shell_sum hn (live N)]
    linarith only [h₁,h₂]
  linarith only [A94N19.shell_live hn he]


end Fine
open Fine (shellCash)
theorem shell_exact (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N / log N) * (shell N).card + shellBest N ≤
      (tight N).card + shellCash N + 2 * Fine.fee N := by
  rw [A97N11.shellBest,add_max,max_le_iff]
  have hc := le_max_right (0:ℝ) (max
    ((∑ x ∈ shell N, net N x) + A96N11.score N (A93N11.strip N,outer N) +
      A96N11.score N (mid N,A93N11.strip N) - 2 * Fine.fee N)
    (A94N19.best N - 2 * (H N / 10^241)))
  change _ ≤ shellCash N at hc
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hc
  constructor
  · unfold net at h₁
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h₁
    unfold shellOffer A94N19.negativeSaved tight
    linarith only [h₁]
  · rw [A94N19.best_eq] at h₂
    unfold Fine.fee
    linarith only [h₂,shell_difference hn he,P13.hpos (above hn)]

theorem wide_identity (N : ℕ) :
    rate * (CN N / log N) * (Extent94.box N).card + saved N + best N =
      (wide N).card + joint N + H N / 10^98 := by
  unfold best net
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  unfold wide saved
  ring

def angular (N : ℕ) :=
  rate * (CN N / log N) * A95N19.area N + saved N + best N + shellBest N / 2

theorem angular_bound (hn : threshold ≤ N) (he : Even N) :
    angular N ≤ (wide N).card + ((tight N).card:ℝ)/2 + joint N + shellCash N / 2 +
      H N / 10^98 + Fine.fee N := by
  unfold angular A95N19.area
  linarith only [wide_identity N,shell_exact hn he]

open Square94 (rest simple repeated)
open Distinct94 (W outputs accepted orientations W_sub separate)

theorem cancel_area (hn : threshold ≤ N) :
    recovered N + (rest N).card =
    angular N + (A93N10.hits N).card + (A95N18.supplement N).card +
      (B95N17.bad N).card := by
  have h := A97N12.joint_eq hn
  unfold A97N12.applied at h
  unfold recovered A97N12.unspent A96N11.supplement A97N11.gain A97N11.rebate angular
  linarith only [h]

theorem image_cost (hn : threshold ≤ N) :
    ((wide N).card:ℝ) + ((tight N).card:ℝ)/2 + (primeBox N).card +
    ((primeShell N).card:ℝ)/2 ≤ ((outputs N).card:ℝ) := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (orientations N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs
  rw [image_union,card_union_of_disjoint (separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h]

theorem shell_small (hn : threshold ≤ N) :
    (∑ x ∈ shell N, live N x) ≤ ((primeShell N).card:ℝ) + 4 := by
  let P := survivors (outer N) (outer N) N \ survivors (mid N) (mid N) N
  have hs : (shell N).filter (fun x ↦ (rem N x).Prime ∨ rem N x ≤ 1) ⊆
      P ∪ Product85.tiny N 1 := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨ho,hi⟩ := mem_sdiff.mp hx
    rcases hx' with hp | ht
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ho,hp⟩,
        fun h ↦ hi (mem_filter.mp h).1⟩)
    rw [A93N11.base_eq hn] at ho
    exact mem_union_right _ (mem_filter.mpr ⟨ho,ht⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (Product85.tiny_le N 1) _)))
  push_cast at hc
  unfold P at hc
  unfold Cover94.primeShell
  unfold live
  rw [sum_boole]
  linarith only [hc]

theorem count_angular (hn : threshold ≤ N) (he : Even N) :
    angular N ≤ ((simple N).card:ℝ) + H N / 10^98 + Fine.fee N +
      4 + 2 * (H N / 10^150) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  have ht : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have hh := congrArg (Nat.cast (R:=ℝ)) ht
  rw [Nat.cast_add] at hh
  linarith only [angular_bound hn he,A97N11.joint_bound hn he,Fine.shell_cash_bound hn he,
    Composite94.wide_live hn,shell_small hn,image_cost hn,h,hh,Distinct94.tail hn,Square94.tiny hn]

theorem returns_bound (hn : threshold ≤ N) (he : Even N) :
    recovered N ≤ (D b170 N:ℝ) + H N / 10^98 + Fine.fee N +
      4 + 2 * (H N / 10^150) + (B95N17.bad N).card := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hs
  linarith only [cancel_area hn,count_angular hn he,hs]


theorem four_tiny (hn : threshold ≤ N) : (4:ℝ) ≤ H N / 10^220 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hq : (4:ℝ) * 10^120 ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_rpow hp]
    push_cast
    linarith only [Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hs : (1:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 1*1 ≤ N by have := above hn; omega))
  have h := (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)
  linarith only [hq,h]

theorem exact_loss (hn : threshold ≤ N) (he : Even N) :
    recovered N < (D b170 N:ℝ) + (1e-98 + 2e-150 + 2e-190) * H N := by
  have hb := (B95N17.bad_log hn).trans (div_le_div_of_nonneg_left
    (div_nonneg (P13.hpos (above hn)).le (by positivity)) (by norm_num) (Grid80.tall hn))
  have h := returns_bound hn he
  unfold Fine.fee at h
  linarith only [h,hb,four_tiny hn,P13.hpos (above hn)]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    recovered N - (1e-98 + 2e-150 + 2e-190) * GoldbachBelowTwo.H N < (D b170 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.h,sub_lt_iff_lt_add]
  exact exact_loss hn he

#print axioms shell_difference
#print axioms Fine.small_pairs
#print axioms count_angular
#print axioms returns_bound
#print axioms explicit
end Article169.A99N12
