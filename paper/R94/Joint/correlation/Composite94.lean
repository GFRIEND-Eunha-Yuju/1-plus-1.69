import Close94

/-! A simultaneous obstruction in terms of products with two to six prime
factors counted with multiplicity. The wide and narrow boxes have different
orientation multiplicities. The factor-count argument follows B90N03.cap. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.Composite94
open Real Finset Annulus94
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (payment cutPrimes)
open B90N03 (test)
open B90N03.Lower (lw)
open C86N05 (rem)
open A88N05 (region survivors)
open A94N19 (tight screened back live)
open A93N11 (shell outer mid)
open Cover94 (primeBox primeShell)
open Extent94 (box)
variable {N : ℕ}

def wide (N : ℕ) := (box N).filter (screened N)
def saved (N : ℕ) := ∑ x ∈ box N, back N x

theorem saved_nn (N : ℕ) : 0 ≤ saved N := sum_nonneg fun _ _ ↦ le_max_left _ _

theorem wide_sub (hn : threshold ≤ N) :
    box N ⊆ region (support N) (support N) N :=
  filter_subset_filter _ (product_subset_product (filter_subset _ _)
    ((Cover94.tall_sub hn).trans (outer_sub hn)))

theorem shell_sub (hn : threshold ≤ N) :
    shell N ⊆ region (support N) (support N) N :=
  sdiff_subset.trans (filter_subset_filter _ (product_subset_product (outer_sub hn) (outer_sub hn)))

theorem disjoint (hn : threshold ≤ N) : Disjoint (wide N) (tight N) := by
  refine disjoint_left.mpr fun x hx hy ↦ ?_
  have ha := (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  have hb := (mem_product.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).1).1
  exact disjoint_left.mp (Cover94.separate hn) ha hb

private theorem length_power (y : ℝ) (hy : 0 ≤ y) (l : List ℕ)
    (h : ∀ r ∈ l, y ≤ (r:ℝ)) : y ^ l.length ≤ (l.prod:ℝ) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.length_cons,pow_succ',List.prod_cons,Nat.cast_mul]
    exact mul_le_mul (h r (by simp)) (ih (fun a ha => h a (by simp [ha])))
      (pow_nonneg hy _) (Nat.cast_nonneg _)

theorem cap (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ region (support N) (support N) N)
    (ht : test N x = 1) :
    (∀ p ∈ (rem N x).primeFactorsList, (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (p:ℝ)) ∧
    (rem N x).primeFactorsList.length ≤ 6 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  let c : ℝ := 0.16666666666666666666
  have hq : ∀ r ∈ (rem N x).primeFactorsList, (N:ℝ)^c ≤ (r:ℝ) := by
    intro r hr
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hr)
    by_contra! hsmall
    have hv : r < N := Nat.cast_lt.mp (hsmall.trans_le
      ((rpow_le_rpow_of_exponent_le hN.le (by norm_num [c] : c ≤ 1)).trans_eq (rpow_one _)))
    have hlog := log_lt_log (Nat.cast_pos.mpr pr.pos) hsmall
    rw [log_rpow hp] at hlog
    have hnd : ¬r ∣ N := by
      intro h
      have ha := Nat.dvd_sub h hd
      unfold rem at ha
      rw [Nat.sub_sub_self (mem_filter.mp hx).2] at ha
      have hbig : ∀ t ∈ support N, ¬r ∣ t := by
        intro t ht' hd'
        have heq := (Nat.prime_dvd_prime_iff_eq pr (mem_filter.mp ht').2.1).mp hd'
        have hle := rpow_le_rpow_of_exponent_le hN.le (by norm_num [c] : c ≤ (1/6:ℝ))
        exact (hsmall.trans_le hle).not_ge (heq.symm ▸ (mem_filter.mp ht').2.2.le)
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hx).1
      exact (pr.dvd_mul.mp ha).elim (hbig _ h₁) (hbig _ h₂)
    have hi : r ∈ cutPrimes N := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hv,pr⟩,(div_lt_iff₀ hl).mpr hlog,hnd⟩
    have hfail : ¬ ∀ r ∈ cutPrimes N, ¬ r ∣ rem N x := fun h => h r hi hd
    simp [test,siftInd,hfail] at ht
  refine ⟨hq,?_⟩
  by_cases hz : rem N x = 0
  · simp [hz]
  have hu := length_power _ (rpow_pos_of_pos hp c).le _ hq
  rw [Nat.prod_primeFactorsList hz] at hu
  have hm : (rem N x:ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  by_contra! hh
  have ha : ((N:ℝ)^c)^7 ≤ N := (pow_le_pow_right₀
    (one_le_rpow hN.le (by norm_num [c] : 0 ≤ c)) (show 7 ≤ _ from hh)).trans (hu.trans hm)
  rw [← rpow_mul_natCast hp.le] at ha
  exact (not_le_of_gt ((rpow_one (N:ℝ)).symm.trans_lt
    (rpow_lt_rpow_of_exponent_lt hN (by norm_num [c])))) ha

theorem factors (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ wide N ∪ tight N) :
    (∀ p ∈ (rem N x).primeFactorsList, (N:ℝ)^(0.16666666666666666666:ℝ) ≤ (p:ℝ)) ∧
    (rem N x).primeFactorsList.length ∈ Icc 2 6 := by
  obtain ⟨hr,hs⟩ : x ∈ region (support N) (support N) N ∧ screened N x := by
    rcases mem_union.mp hx with h|h
    · exact ⟨wide_sub hn (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    exact ⟨shell_sub hn (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  obtain ⟨ha,hb,hc⟩ := hs
  obtain ⟨ht,h⟩ := cap hn hr (by simp [test,siftInd]; exact hc)
  refine ⟨ht,mem_Icc.mpr ⟨?_,h⟩⟩
  have heq := Nat.prod_primeFactorsList (show rem N x ≠ 0 by omega)
  have hz : (rem N x).primeFactorsList.length ≠ 0 := by
    intro h0
    rw [List.length_eq_zero_iff.mp h0,List.prod_nil] at heq
    omega
  have ho : (rem N x).primeFactorsList.length ≠ 1 := by
    intro h1
    obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp h1
    have hp := Nat.prime_of_mem_primeFactorsList (show r ∈ (rem N x).primeFactorsList by simp [hr])
    rw [hr,List.prod_singleton] at heq
    exact hb (heq ▸ hp)
  omega

theorem residue_injective (hn : threshold ≤ N) : Set.InjOn (rem N) (box N : Set (ℕ × ℕ)) := by
  have info {r q : ℕ} (h : (r,q) ∈ box N) :
      r.Prime ∧ q.Prime ∧ r*q ≤ N ∧ r < q := by
    obtain ⟨hx,hu⟩ := mem_filter.mp h
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    exact ⟨(Wide94.facts hn hr).1,(mem_filter.mp hq).2.1,hu,(Cover94.fits hn hr hq).1⟩
  rintro ⟨r,q⟩ hx ⟨s,t⟩ hy hf
  obtain ⟨hr,hq,hu,h1⟩ := info hx
  obtain ⟨hs,ht,hv,h2⟩ := info hy
  change N-r*q = N-s*t at hf
  have heq : r*q = s*t := by omega
  have dvd : r ∣ s*t := heq ▸ dvd_mul_right r q
  rcases hr.dvd_mul.mp dvd with h|h
  · have e := (Nat.prime_dvd_prime_iff_eq hr hs).mp h
    subst s
    exact Prod.ext rfl (Nat.mul_left_cancel hr.pos heq)
  have e := (Nat.prime_dvd_prime_iff_eq hr ht).mp h
  subst t
  rw [Nat.mul_comm s r] at heq
  have hqs := Nat.mul_left_cancel hr.pos heq
  omega

theorem wide_live (hn : threshold ≤ N) :
    ∑ x ∈ box N, live N x ≤ ((primeBox N).card:ℝ) + 2 := by
  have hi : ((box N).filter fun x ↦ rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (residue_injective hn).mono (filter_subset _ _)
  have hs : (box N).filter (fun x ↦ (rem N x).Prime ∨ rem N x ≤ 1) =
      primeBox N ∪ ((box N).filter fun x ↦ rem N x ≤ 1) := by
    change _ = ((box N).filter fun x ↦ (rem N x).Prime) ∪ _
    rw [filter_or]
  unfold live
  rw [sum_boole,hs]
  have u := Nat.cast_le (α:=ℝ) |>.mpr ((card_union_le (primeBox N) _).trans (Nat.add_le_add_left hi _))
  simpa using u

theorem wide_bound (hn : threshold ≤ N) (he : Even N) :
    6.94645628288836445234780 * H N + saved N <
      ((wide N).card:ℝ) + (primeBox N).card := by
  have hs : small N ⊆ support N := filter_subset _ _
  have ht := (Cover94.tall_sub hn).trans (outer_sub hn)
  have hc : B90N03.Lower.Compatible (small N) (tall N) N :=
    fun _ h ↦ ⟨fun _ hm ↦ (eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (eligible hn (ht hm)).2 _ h⟩
  have h := A94N11.switched (small N) (tall N) hn he (A88N05.band_above hn (by norm_num)) (range_sub hn hs) hc
  have hu := sum_le_sum (s:=box N) fun x hx ↦ A94N19.pointwise hn hx
  rw [sum_sub_distrib,sum_add_distrib,sum_boole] at hu
  unfold A94N11.rate at h
  rw [mul_div_assoc] at h
  unfold saved wide
  have b := wide_live hn
  have s := Deviation94.scale hn
  unfold Extent94.box at hu b s ⊢
  linarith! only [h,hu,b,s,A92N20.four_small hn,P13.hpos (above hn)]

theorem live_cap (hn : threshold ≤ N) :
    (∑ x ∈ shell N, live N x) ≤
      ((primeShell N).card:ℝ) + H N / 10^99 := by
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
  linarith only [hc,A92N20.four_small hn,P13.hpos (above hn)]

theorem narrow_bound (hn : threshold ≤ N) (he : Even N) :
    0.00064165980854886760435531 * H N + A94N19.gain N <
      ((tight N).card:ℝ) + (primeShell N).card := by
  linarith only [A94N19.shell_live hn he,live_cap hn,A94N19.best_eq N,
    A94N19.low_volume hn he,P13.hpos (above hn)]

def credit (N : ℕ) := 2 * saved N + A94N19.gain N + 2 * (A93N10.hits N).card
def bill (N : ℕ) := 2 * ((wide N).card:ℝ) + (tight N).card

theorem credit_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N := by
  unfold credit
  linarith only [A94N19.gain_nn hn he,saved_nn N,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    13.8935542255852777722999 * H N + credit N <
      bill N + 2 * (D b170 N:ℝ) := by
  unfold credit bill
  linarith only [wide_bound hn he,narrow_bound hn he,Cover94.combined hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    13.8935473470692777722999 * H N + credit N < bill N := by
  linarith only [joint hn he,hd]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : bill N ≤ 13.8935473470692777722999 * H N + credit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  lt_of_not_ge fun hd ↦ (not_le.mpr (forced hn he hd)) h

#print axioms factors
#print axioms wide_bound
#print axioms joint
#print axioms point
end Article169.Composite94
