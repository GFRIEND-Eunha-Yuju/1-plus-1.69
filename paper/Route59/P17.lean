import Route59.Base59
import Route58.N16
import Route58.N17

/-! Endpoint quadrature for three distinct prime divisors. Each axis uses the
nine windows of the pair estimate, with both endpoint masses determined by the
zeroth and first logarithmic moments. The discrepancy is charged once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.BP17
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN05.edge Article169.BN05.spanQ Article169.BN05.tile
  Article169.BN05.tile_band Article169.BN05.tile_early Article169.BN05.covers
  Article169.BN05.gap Article169.BN05.gap_bounds Article169.BN05.width
  Article169.BN05.limit Article169.BN05.zero Article169.BN05.first
  Article169.BN05.moments_bound from Route58.N05
open private Article169.BN17.actual Article169.BN17.first_sub Article169.BN17.ap_nonneg
  from Route58.N17
open private Article169.BN16.length_le Article169.BN16.moment_point from Route58.N16
variable {N p q r n i : ℕ} {S : Finset ℕ}

private def hiWt (i : ℕ) : ℚ := Article169.BN05.limit i / Article169.BN05.spanQ i
private def loWt (i : ℕ) : ℚ := Article169.BN05.width i - hiWt i
private def node (i : ℕ) : ℝ := Article169.BN05.edge i
private def c : ℝ := 3.562588 * ordinary
private def F (x y z : ℝ) := c / (0.499899 - (x+y+z)) + 1/10^6
private def quad (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range n, ((loWt i : ℝ) * f (node i) + (hiWt i : ℝ) * f (node (i+1)))
private def axis (N : ℕ) (S : Finset ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ S, f (V04.size N p) * Z13.a p

private def quadQ (n : ℕ) (f : ℚ → ℚ) : ℚ :=
  ∑ i ∈ range n, (loWt i * f (Article169.BN05.edge i) + hiWt i * f (Article169.BN05.edge (i+1)))
private def valueQ (n : ℕ) : ℚ :=
  quadQ n fun x ↦ quadQ n fun y ↦ quadQ n fun z ↦
    3.562588 * (100/1149) / (0.499899 - (x+y+z)) + 1/10^6

private theorem numeric000 : valueQ 3 ≤ 6 * 0.00160976443311 := by decide +kernel
private theorem numericAll : valueQ 9 ≤ 6 * 0.02518028205982 := by decide +kernel

private theorem weights (hi : i < 9) :
    0 < (Article169.BN05.spanQ i : ℝ) ∧ 0 ≤ (loWt i : ℝ) ∧ 0 ≤ (hiWt i : ℝ) ∧
    node i ≤ 0.1345 ∧ node (i+1) ≤ 0.1345 := by
  have h : ∀ j ∈ range 9, 0 < Article169.BN05.spanQ j ∧ 0 ≤ loWt j ∧ 0 ≤ hiWt j ∧
      Article169.BN05.edge j ≤ 0.1345 ∧ Article169.BN05.edge (j+1) ≤ 0.1345 := by decide +kernel
  unfold node
  rw [show (0.1345:ℝ) = ((0.1345:ℚ):ℝ) by norm_num]
  exact_mod_cast h i (mem_range.mpr hi)

private theorem size_bounds (hn : threshold ≤ N) (hp : p ∈ early N) :
    ordinary ≤ V04.size N p ∧ V04.size N p ≤ 0.1345 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  refine ⟨(I17.late_range hn (mem_filter.mp (mem_filter.mp hp).1).1).1,?_⟩
  rw [V04.size,div_le_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
  exact log_le_log (by exact_mod_cast (BD05.early_prime N p hp).pos) (BD06.label hn hp).le

private theorem f_nonneg {x y z : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345)
    (hz : z ≤ 0.1345) : 0 ≤ F x y z := by
  have h : 0 < 0.499899 - (x+y+z) := by linarith only [hx,hy,hz]
  have hc : 0 < c := by norm_num [c,ordinary]
  unfold F
  positivity

/-- The secant slope is positive, so upper bounds for both moments suffice. -/
private theorem secant {x y a b : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345)
    (hb : b ≤ 0.1345) (hab : a ≤ b) :
    ∃ m : ℝ, 0 ≤ m ∧ F x y b = F x y a + m * (b-a) ∧
      ∀ z, a ≤ z → z ≤ b → F x y z ≤ F x y a + m * (z-a) := by
  let d := 0.499899 - (x+y)
  have db : 0 < d-b := by unfold d; linarith only [hx,hy,hb]
  have da : 0 < d-a := by linarith only [hab,db]
  have hc : 0 < c := by norm_num [c,ordinary]
  let m := c / ((d-a)*(d-b))
  have hm : 0 ≤ m := by unfold m; positivity
  have he (z : ℝ) (hz : z ≤ b) :
      F x y a + m * (z-a) - F x y z = m * (z-a) * (b-z) / (d-z) := by
    have dz : 0 < d-z := by linarith only [hz,db]
    unfold F
    rw [← sub_sub _ _ a,← sub_sub _ _ z]
    change c / (d-a) + _ + _ - (c / (d-z) + _) = _
    unfold m
    field_simp
    ring
  refine ⟨m,hm,?_,fun z ha hz ↦ sub_nonneg.mp ((he z hz).symm ▸ ?_)⟩
  · have h := he b le_rfl
    rw [sub_self,mul_zero,zero_div] at h
    exact (sub_eq_zero.mp h).symm
  · exact div_nonneg (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr ha)) (sub_nonneg.mpr hz))
      (by linarith only [hz,db])

private theorem window (hn : threshold ≤ N) (hi : i < 9) {x y : ℝ}
    (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    axis N (Article169.BN05.tile N i) (F x y) ≤
      (loWt i : ℝ) * F x y (node i) + (hiWt i : ℝ) * F x y (node (i+1)) := by
  obtain ⟨hs,_,_,ha,hb⟩ := weights hi
  have sp : (Article169.BN05.spanQ i : ℝ) = node (i+1) - node i := by simp only [Article169.BN05.spanQ,node,Rat.cast_sub]
  obtain ⟨m,hm,he,h⟩ := secant hx hy hb (show node i ≤ node (i+1) from
    sub_nonneg.mp (sp ▸ hs.le))
  obtain ⟨_,h0,_,h1⟩ := Article169.BN05.moments_bound hn hi
  calc
    _ ≤ F x y (node i) * Article169.BN05.zero N i + m * Article169.BN05.first N i := by
      unfold axis Article169.BN05.zero Article169.BN05.first
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu⟩ := Article169.BN05.gap_bounds hn hi hp
      rw [sp] at hu
      change 0 ≤ V04.size N p - node i at hl
      change V04.size N p - node i ≤ _ at hu
      rw [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right
        (h _ (sub_nonneg.mp hl) (by linarith only [hu]))
        (Article169.BN17.ap_nonneg (Article169.BN05.tile_early hn hi hp))
    _ ≤ F x y (node i) * (Article169.BN05.width i:ℝ) + m * (Article169.BN05.limit i:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (f_nonneg hx hy ha))
        (mul_le_mul_of_nonneg_left h1 hm)
    _ = _ := by
      rw [he,← sp]
      unfold loWt hiWt
      push_cast
      field_simp
      ring

private def Cover (N : ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  n ≤ 9 ∧ S ⊆ early N ∧ ∀ p ∈ S, ∃ i ∈ range n, p ∈ Article169.BN05.tile N i

private theorem axis_le (hn : threshold ≤ N) (hs : Cover N S n)
    {x y : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    axis N S (F x y) ≤ quad n (F x y) := by
  let g (p : ℕ) := F x y (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ early N) : 0 ≤ g p :=
    mul_nonneg (f_nonneg hx hy (size_bounds hn hp).2) (Article169.BN17.ap_nonneg hp)
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ range n, if p ∈ Article169.BN05.tile N i then g p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := range n)
        (f := fun i ↦ if p ∈ Article169.BN05.tile N i then g p else 0)
        (fun i _ ↦ ite_nonneg (hg p (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := (mem_range.mp hi).trans_le hs.1
      rw [← sum_filter]
      refine le_trans ?_ (window hn hi' hx hy)
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p hp _ ↦ hg p (Article169.BN05.tile_early hn hi' hp))

private theorem axis_mono (hs : Cover N S n) (hn : threshold ≤ N) {f g : ℝ → ℝ}
    (h : ∀ x, x ≤ 0.1345 → f x ≤ g x) : axis N S f ≤ axis N S g :=
  sum_le_sum fun _ hp ↦ mul_le_mul_of_nonneg_right
    (h _ (size_bounds hn (hs.2.1 hp)).2) (Article169.BN17.ap_nonneg (hs.2.1 hp))

private theorem quad_mono (hn : n ≤ 9) {f g : ℝ → ℝ}
    (h : ∀ x, x ≤ 0.1345 → f x ≤ g x) : quad n f ≤ quad n g := by
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨_,hl,hu,ha,hb⟩ := weights ((mem_range.mp hi).trans_le hn)
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ ha) hl)
    (mul_le_mul_of_nonneg_left (h _ hb) hu)

private theorem exchange (N : ℕ) (S : Finset ℕ) (n : ℕ) (f : ℝ → ℝ → ℝ) :
    axis N S (fun x ↦ quad n (f x)) = quad n (fun y ↦ axis N S (fun x ↦ f x y)) := by
  unfold axis quad
  simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
  rw [sum_comm]

private theorem integrated (hn : threshold ≤ N) (hs : Cover N S n) :
    axis N S (fun x ↦ axis N S (fun y ↦ axis N S (F x y))) ≤ (valueQ n : ℝ) := by
  have flip (x y z : ℝ) : F x y z = F x z y := by unfold F; rw [add_right_comm x y z]
  have turn (x y z : ℝ) : F x y z = F z x y := by
    unfold F
    rw [add_comm (x+y) z, ← add_assoc]
  calc
    _ ≤ axis N S (fun x ↦ axis N S (fun y ↦ quad n (F x y))) :=
      axis_mono hs hn fun x hx ↦ axis_mono hs hn fun y hy ↦ axis_le hn hs hx hy
    _ ≤ axis N S (fun x ↦ quad n (fun z ↦ quad n (F x z))) := by
      refine axis_mono hs hn fun x hx ↦ ?_
      rw [exchange]
      refine quad_mono hs.1 fun z hz ↦ ?_
      simp_rw [show (fun y ↦ F x y z) = F x z from funext fun y ↦ flip x y z]
      exact axis_le hn hs hx hz
    _ ≤ quad n (fun z ↦ quad n (fun y ↦ quad n (F z y))) := by
      rw [exchange N S n (fun x z ↦ quad n (F x z))]
      refine quad_mono hs.1 fun z hz ↦ ?_
      rw [exchange]
      refine quad_mono hs.1 fun y hy ↦ ?_
      rw [show (fun x ↦ F x z y) = F z y from funext fun x ↦ (turn z y x).symm]
      exact axis_le hn hs hz hy
    _ = _ := by
      unfold valueQ quadQ quad F c ordinary node
      push_cast
      norm_num only [Rat.cast_ofScientific]

/-- Evaluate the sieve at the actual product, before interpolation. -/
private theorem factor (hn : threshold ≤ N) (hp : p ∈ early N)
    (hq : q ∈ early N) (hr : r ∈ early N) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q,r}) ≤
      F (V04.size N p) (V04.size N q) (V04.size N r) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let d := 0.499899 - (V04.size N p + V04.size N q + V04.size N r)
  obtain ⟨pl,pu⟩ := size_bounds hn hp
  obtain ⟨ql,qu⟩ := size_bounds hn hq
  obtain ⟨rl,ru⟩ := size_bounds hn hr
  have hd : 0 < d := by unfold d; linarith only [pu,qu,ru]
  have hD : d ≤ 3 * ordinary := by
    unfold d
    linarith only [pl,ql,rl,show (0.499899:ℝ) ≤ 6 * ordinary by norm_num [ordinary]]
  have exp_eq (t : ℕ) (ht : t ∈ early N) : (N:ℝ)^V04.size N t = t := by
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (BD05.early_prime N _ ht).pos
    rw [V04.size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',exp_log ht']
  have hd' : (N:ℝ)^d ≤ BE07.radius N {p,q,r} := by
    unfold d
    rw [BE07.radius,modulus,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
      prod_pair hqr,Nat.cast_mul,Nat.cast_mul,rpow_sub h0,rpow_add h0,rpow_add h0,
      exp_eq p hp,exp_eq q hq,exp_eq r hr,mul_assoc]
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hs := div_pos hd ho
  refine BL07.ordinary_le hn hd' hs (div_mul_cancel₀ _ ho.ne').le ?_
  rw [buchstabF_on_zero_three _ hs ((div_le_iff₀ ho).mpr hD)]
  exact (div_le_div_of_nonneg_right BD07.constant_upper hs.le).trans_eq
    (div_div_eq_mul_div _ _ _)

private def major (N : ℕ) (z : BG17.Triple) :=
  F (V04.size N z.1) (V04.size N z.2.1) (V04.size N z.2.2) *
    Z13.a z.1 * Z13.a z.2.1 * Z13.a z.2.2

private theorem main_le (hn : threshold ≤ N) (he : Even N) (hs : Cover N S n)
    {K : ℝ} (hk : (valueQ n:ℝ) ≤ 6*K) :
    (∑ t ∈ S.powersetCard 3, BG17.main N t) ≤
      K * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hw : ∀ z ∈ S ×ˢ S ×ˢ S, 0 ≤ X * major N z := by
    rintro ⟨p,q,r⟩ hz
    simp only [mem_product] at hz
    obtain ⟨hp,hq,hr⟩ := hz
    have h (t : ℕ) (ht : t ∈ S) := (size_bounds hn (hs.2.1 ht)).2
    have a (t : ℕ) (ht : t ∈ S) := Article169.BN17.ap_nonneg (hs.2.1 ht)
    exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg
      (f_nonneg (h p hp) (h q hq) (h r hr)) (a p hp)) (a q hq)) (a r hr))
  have h := BG17.ordered S (BG17.main N) (fun z ↦ X * major N z) hw
    (fun _ hp _ hq _ hr hpq hpr hqr ↦ BG17.price_le he (hs.2.1 hp) (hs.2.1 hq)
      (hs.2.1 hr) hpq hpr hqr (factor hn (hs.2.1 hp) (hs.2.1 hq) (hs.2.1 hr) hpq hpr hqr))
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, major N z) ≤ 6*K := by
    refine le_trans (le_of_eq ?_) ((integrated hn hs).trans hk)
    simp only [sum_product,axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [major]
    ring
  rw [← mul_sum] at h
  change _ ≤ K * X
  linarith only [h,mul_le_mul_of_nonneg_left hi hX]

private theorem cover000 (hn : threshold ≤ N) : Cover N (J12a.band N 0) 3 := by
  refine ⟨by decide,Article169.BN17.first_sub N,fun p hp ↦ ?_⟩
  obtain ⟨j,hj,ht⟩ := Article169.BN05.covers hn (Article169.BN17.first_sub N hp)
  have hl := (mem_filter.mp (Article169.BN05.tile_band hn (mem_range.mp hj) ht)).2
  have hu := (mem_filter.mp hp).2
  exact ⟨j,mem_range.mpr (by omega),ht⟩

theorem main000 (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.00160976443311 * (T09.X N * Q11.density (small N ordinary)) := by
  refine main_le hn he (cover000 hn) ?_
  have h := (Rat.cast_le (K := ℝ)).mpr numeric000
  norm_num at h ⊢
  exact h

theorem main_all (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, BG17.main N t) ≤
      0.02518028205982 * (T09.X N * Q11.density (small N ordinary)) := by
  refine main_le hn he (n := 9) ⟨le_rfl,Subset.refl _,fun _ hp ↦ Article169.BN05.covers hn hp⟩ ?_
  have h := (Rat.cast_le (K := ℝ)).mpr numericAll
  norm_num at h ⊢
  exact h

theorem explicit000 (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020769748806 * H N + 3 * totalErr N := by
  rw [Base58.triples,BM17.anchor_eq]
  exact Article169.BN17.actual hn he (Article169.BN17.first_sub N) (by norm_num)
    (main000 hn he) (by norm_num)

theorem explicit_all (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.324884885317 * H N + 3 * totalErr N := by
  rw [BG17.moments_eq hn]
  exact Article169.BN17.actual hn he (Subset.refl _) (by norm_num) (main_all hn he) (by norm_num)

theorem bound000 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Base58.triples N ≤ 0.020769748807 * H N := by
  linarith only [explicit000 hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.324884885318 * H N := by
  linarith only [explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- Keep all three progression errors explicit in the credit for two zeroes. -/
theorem refund_explicit (hn : threshold ≤ N) (he : Even N) :
    0.78212368719 * H N - 70.836792705 * totalErr N < BN16.refund N := by
  have h : 5.8301887 * ((∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) -
      3 * Base58.triples N -
      (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) / 20) ≤
      BN16.refund N := by
    rw [Base58.triples,mul_sum,Finset.sum_div,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [BN01.card hn hp]
    exact Article169.BN16.moment_point (Article169.BN16.length_le hp)
  linarith only [h,BN08.explicit_lower hn he,explicit000 hn he,explicit_all hn he,
    P13.hpos (above hn)]

theorem refund_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.78212368718 * H N < BN16.refund N := by
  linarith only [refund_explicit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

open Tables Book52

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    49.95831222726 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  linarith only [BN16.ledger hn,Integrated56.root hn he hb,BE15.singles hn he hb,
    explicit000 hn he,BN05.pair_bound hn he,refund_lower hn he hb,Band55.small_error hn hb,
    P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 2.466004836 := by
  refine ⟨(small N ordinary).card,?_⟩
  rw [Joint.full_lower]
  have hh : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold R
  linarith only [full hn he hb,hh,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Base58.triples N ≤ 0.020769748807 * H N ∧
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.324884885318 * H N ∧
    0.78212368718 * H N < BN16.refund N ∧
    49.95831222726 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) ∧ Joint.Pooled N 2.466004836 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨bound000 hn he hb,bound hn he hb,refund_lower hn he hb,full hn he hb,pooled hn he hb⟩

end Article169.BP17
