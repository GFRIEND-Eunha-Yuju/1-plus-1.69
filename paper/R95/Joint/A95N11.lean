import Square94

/-! R95 task 11. Preserve the ordinary density until the final lower weight.
On the wide rectangle one can use the positive parts of the row sums after
accounting for every negative lower weight and every screened composite. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A95N11
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (cutPrimes radius payment moduli)
open B90N03.Lower (mass lw)
open A88N05 (region PrimeBand)
open A94N19 (back screened live row)
open Extent94 (box)
open Annulus94 (small tall support)
open Product86 (exceptionSet)
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N : ℕ} {S T : Finset ℕ}

open Sift Charge55 in
theorem density (hn : threshold ≤ N) (he : Even N) :
    6.7375138028026220378674 * CN N / log N ≤ Q11.density (cutPrimes N) := by
  have h := D89N01.Density.density hn he
  have hc : Q11.density (Sift.small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (Sift.small N 0.16666666666666666666) *
      0.16666666666666666666) :=
    S17.density_compare hn (a:=ordinary) (c:=0.16666666666666666666)
      (by norm_num [ordinary]) (by norm_num [ordinary])
  have hs := (positive_density he 0.16666666666666666666).le
  have herr : 25000 * Mertens52.eps ≤ 1 / 10^35 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 35 ≤ 9995))
  have hl := mul_le_mul_of_nonneg_right herr hs
  unfold cutPrimes
  rw [mul_div_assoc] at h ⊢
  linarith only [h,hc,hs,hl]

theorem lower_mass (hn : threshold ≤ N) (he : Even N) :
    5.545177444479562475205 * CN N / log N ≤ mass N := by
  have hd := density hn he
  have hf : 0.8230302166019934315127 ≤
      Kernel53.factor false N 0.16666666666666666666 (radius N) := by
    linarith only [A94N11.factor_min hn,A94N11.buchstab_lower]
  have hm := (mul_le_mul_of_nonneg_left hf (Sift.positive_density he _).le).trans
    (BL05.lower_density hn he (by norm_num) (radius N)).1
  rw [B90N03.Lower.mass_eq hn]
  unfold lw
  unfold cutPrimes at hd ⊢
  rw [mul_div_assoc] at hd ⊢
  linarith only [hm,hd,(Sift.positive_density he 0.16666666666666666666).le]

theorem strict_gain (hn : threshold ≤ N) (he : Even N) :
    5.545177444479562474491 * CN N / log N +
      7.14e-19 * (CN N / log N) ≤ mass N := by
  refine le_trans ?_ (lower_mass hn he)
  rw [mul_div_assoc,mul_div_assoc]
  exact le_of_eq (by ring)

def rate : ℝ := 5.545177444479562475204

theorem switched (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (rate * (CN N / log N)) * (region S T N).card ≤
      (∑ x ∈ region S T N, payment N (lw N) x) + H N / 10^241 := by
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (Annulus94.eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (Annulus94.eligible hn (ht hm)).2 _ h⟩
  have h : (∑ q ∈ moduli N, lw N q * A88N05.corrected S T N (exceptionSet N) q) ≤
      (∑ x ∈ region S T N, payment N (lw N) x) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl
      (B90N03.Lower.distribution S T hn hb (Annulus94.range_sub hn hs) hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change _ ≤ ((A88N05.onAP S T N q).card:ℝ) * lw N q + _
    rw [← abs_mul]
    linarith only [neg_le_abs (lw N q * (((A88N05.onAP S T N q).card:ℝ) -
      A88N05.corrected S T N (exceptionSet N) q))]
  rw [B90N03.Lower.collect] at h
  have hc0 : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hd : 0 ≤ CN N / log N := div_nonneg hc0 (log_natCast_nonneg N)
  have h₁ := lower_mass hn he
  have h₂ := (abs_le.mp (A94N11.exceptional_cost S T hn he)).1
  rw [mul_div_assoc] at h₁ h₂
  unfold rate
  linarith only [h,h₂,mul_le_mul_of_nonneg_right h₁
    (Nat.cast_nonneg (α:=ℝ) (region S T N).card),
    mul_nonneg hd (Nat.cast_nonneg (α:=ℝ) (region S T N).card)]

#print axioms density
#print axioms lower_mass
#print axioms strict_gain
#print axioms switched

open Clip94 (choose kept)
open C86N05 (rem)

/-- The lower estimate on a pair, retaining the negative payments. -/
def net (N : ℕ) (x : ℕ × ℕ) :=
  rate * (CN N / log N) + back N x - (if screened N x then 1 else 0)

/-- On each row keep the larger of the composite estimate and the two
signed sieve scores (also allowing zero). Only the improvement is added. -/
def rebate (N : ℕ) (S T : Finset ℕ) :=
  ∑ r ∈ S, max 0 (choose N T r - row N T (net N) r)

theorem rebate_nn (N : ℕ) (S T : Finset ℕ) : 0 ≤ rebate N S T :=
  sum_nonneg fun _ _ ↦ le_max_left _ _

theorem net_bound (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) ≤ (∑ x ∈ region S T N, live N x) + H N / 10^241 := by
  have h := switched hn he hs ht hb
  have h' := sum_le_sum (s:=region S T N) fun x hx ↦ A94N19.pointwise hn hx
  unfold net
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h' ⊢
  linarith only [h,h']

theorem clipped (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    kept N S T ≤ (∑ x ∈ region S T N, live N x) + H N / 10^99 := by
  refine (Clip94.rectangle hn he hs ht hb).trans (add_le_add ?_ le_rfl)
  unfold live
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun _ hx ↦ mem_filter.mpr
    ⟨(mem_filter.mp hx).1,Or.inl (mem_filter.mp hx).2⟩))

theorem grouped (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) + rebate N S T ≤
      (∑ x ∈ region S T N, live N x) + H N / 10^98 := by
  let p := fun r ↦ row N T (net N) r ≤ choose N T r
  have hc := clipped hn he ((filter_subset p S).trans hs) ht hb
  have hn' := net_bound hn he ((filter_subset (fun r ↦ ¬ p r) S).trans hs) ht hb
  have eq : (∑ x ∈ region S T N, net N x) + rebate N S T =
      kept N (S.filter p) T + ∑ x ∈ region (S.filter fun r ↦ ¬p r) T N, net N x := by
    unfold rebate kept
    rw [← A94N19.rows,← sum_add_distrib,← sum_filter_add_sum_filter_not S p,← A94N19.rows]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun r hr ↦ ?_
      rw [max_eq_right (sub_nonneg.mpr (show row N T (net N) r ≤ choose N T r from
        (mem_filter.mp hr).2))]
      ring
    refine sum_congr rfl fun r hr ↦ ?_
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge (show ¬ row N T (net N) r ≤ choose N T r
      from (mem_filter.mp hr).2))),add_zero]
  rw [eq,← A94N19.rows N S T (live N),← sum_filter_add_sum_filter_not S p,A94N19.rows,A94N19.rows]
  linarith only [hc,hn',P13.hpos (above hn)]

theorem small_band (hn : threshold ≤ N) : PrimeBand (small N) N := by
  have h : PrimeBand (support N) N := A88N05.band_above hn (by norm_num)
  refine ⟨fun _ hp ↦ h.point _ (mem_filter.mp hp).1,?_⟩
  intro r hr s hs t ht hrt hts
  obtain ⟨hs,hu⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨h.between r (mem_filter.mp hr).1 s hs t ht hrt hts,le_trans ?_ hu⟩
  exact div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr ht.pos) (Nat.cast_le.mpr hts)) (log_natCast_nonneg N)

/-- Either orientation can index the rows, but the two improvements overlap. -/
def gain (N : ℕ) := max (rebate N (small N) (tall N)) (rebate N (tall N) (small N))

theorem gain_nn (N : ℕ) : 0 ≤ gain N := (rebate_nn N _ _).trans (le_max_left _ _)

theorem wide_live (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, net N x) + gain N ≤ (∑ x ∈ box N, live N x) + H N / 10^98 := by
  have hs : small N ⊆ support N := filter_subset _ _
  have ht := (Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)
  have h := grouped hn he ht hs (small_band hn)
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
  rw [gain,add_max,max_le_iff]
  exact ⟨grouped hn he hs ht (A88N05.band_above hn (by norm_num)),h⟩

open Composite94 (wide saved)
open Cover94 (primeBox primeShell)
open A94N19 (tight)

theorem wide_bound (hn : threshold ≤ N) (he : Even N) :
    6.94645628288836445324223 * H N + saved N + gain N <
      ((wide N).card:ℝ) + (primeBox N).card := by
  have h := wide_live hn he
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold wide saved
  unfold rate at h
  linarith only [h,Composite94.wide_live hn,Deviation94.scale hn,
    A92N20.four_small hn,P13.hpos (above hn)]

#print axioms grouped
#print axioms gain_nn
#print axioms wide_bound

open A93N11 (shell)

/-- Preserve the original narrow price deduction, since the existing
narrow gain already uses it in its row comparison. -/
theorem low_price (hn : threshold ≤ N) (he : Even N) :
    5.545177444478562475205 * CN N / log N ≤ A94N19.lowPrice N := by
  unfold A94N19.lowPrice
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (lower_mass hn he)
  exact le_of_eq (by ring)

theorem low_volume (hn : threshold ≤ N) (he : Even N) :
    0.00064165980855511749434642 * H N + 2 * (H N / 10^99) <
      A94N19.lowPrice N * (shell N).card := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (Shell93.volume hn).1
    (by positivity : 0 ≤ 5.545177444478562475205 * CN N / log N)
  rw [show 5.545177444478562475205 * CN N / log N *
      (0.00011571492796754957585810 * ((N:ℝ)/log N)) =
      5.545177444478562475205 * 0.00011571492796754957585810 * H N by unfold H; ring] at h
  exact lt_of_lt_of_le (by linarith only [P13.hpos (above hn)])
    (h.trans (mul_le_mul_of_nonneg_right (low_price hn he) (Nat.cast_nonneg _)))

theorem narrow_bound (hn : threshold ≤ N) (he : Even N) :
    0.00064165980855511749434641 * H N + A94N19.gain N <
      ((tight N).card:ℝ) + (primeShell N).card := by
  linarith only [A94N19.shell_live hn he,Composite94.live_cap hn,A94N19.best_eq N,
    low_volume hn he,P13.hpos (above hn)]

open Distinct94 (W outputs accepted composites orientations W_sub separate)
open Square94 (simple repeated rest part tiny pieces)

theorem aggregate (hn : threshold ≤ N) (he : Even N) :
    13.89355422558528402397880 * H N + 2 * saved N + 2 * gain N + A94N19.gain N <
      2 * ((outputs N).card:ℝ) := by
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
  linarith only [h,wide_bound hn he,narrow_bound hn he,P13.hpos (above hn)]

theorem many (hn : threshold ≤ N) (he : Even N) :
    6.94677711279264201198939 * H N + saved N + gain N + A94N19.gain N / 2 <
      ((accepted N).card:ℝ) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  linarith only [h,aggregate hn he,Distinct94.tail hn,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    6.94677711279264201198938 * H N + saved N + gain N + A94N19.gain N / 2 <
      ((simple N).card:ℝ) := by
  have h : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have ht := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at ht
  linarith only [ht,many hn he,tiny hn,P13.hpos (above hn)]


def limit (N : ℕ) := 6.94677367353464201198938 * H N + Composite94.credit N / 2 + gain N

theorem improves (hn : threshold ≤ N) : Square94.limit N < limit N := by
  unfold limit Square94.limit
  linarith only [P13.hpos (above hn),gain_nn N]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - (rest N).card) < (D b170 N:ℝ) := by
  have h : (composites N).card ≤ (rest N).card + (repeated N).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    by_cases hs : Squarefree m
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hs⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hm).1,hs⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add] at hc
  unfold limit Composite94.credit
  linarith only [many hn he,Distinct94.split hn,hc,tiny hn,P13.hpos (above hn)]

theorem window (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    limit N < ∑ k ∈ Icc 2 6, ((part N k).card:ℝ) ∧
    (∑ k ∈ Icc 2 6, ((part N k).card:ℝ)) <
      10.02208089270747445248 * H N - Ceiling94.refund N := by
  refine ⟨?_,(Square94.window hn he hd).2⟩
  rw [← pieces hn]
  linarith only [margin hn he,hd]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : (∑ k ∈ Icc 2 6, ((part N k).card:ℝ)) ≤ limit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  rw [← pieces hn] at h
  linarith only [h,margin hn he]

#print axioms narrow_bound
#print axioms count
#print axioms improves
#print axioms margin
#print axioms window
#print axioms point

/-- An obstruction to a counterexample using the existing upper sieve
with all three lower-sieve credits preserved. -/
theorem budget (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    Ceiling94.refund N + Composite94.credit N / 2 + gain N <
      3.07530721917283244049062 * H N := by
  rcases lt_or_ge ((3439258:ℝ)/10^12 * H N) (D b170 N:ℝ) with h|h
  · exact Or.inl h
  right
  have hw := lt_trans (window hn he h).1 (window hn he h).2
  unfold limit at hw
  linarith only [hw]

theorem strict_mass (hn : threshold ≤ N) (he : Even N) :
    5.545177444479562474491 * CN N / log N < mass N := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  linarith only [strict_gain hn he, div_pos hc (log_pos hN)]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ∃ S : Finset ℕ, 6.94677711279264201198938 * GoldbachBelowTwo.H N + gain N < (S.card:ℝ) ∧
      ∀ m ∈ S, m < N ∧ Squarefree m ∧
        (∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N-m = r*q ∧
          (r:ℝ) ≤ (q:ℝ)^GoldbachBelowTwo.b170) ∧
        (m.Prime ∨ (1 < m ∧ m.primeFactorsList.length ∈ Icc 2 6 ∧
          ∀ p ∈ m.primeFactorsList, (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (p:ℝ))) := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  refine ⟨simple N,by linarith only [count hn he,Composite94.saved_nn N,A94N19.gain_nn hn he],?_⟩
  intro m hm
  obtain ⟨hm,hs⟩ := mem_filter.mp hm
  obtain ⟨hl,hb,hp⟩ := Distinct94.shape hn hm
  exact ⟨hl,hs,hb,hp⟩

#print axioms strict_mass
#print axioms budget
#print axioms explicit
end Article169.A95N11
