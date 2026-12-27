import A76N13

/-! Actual 004 on the original A76N13 tiles. A quadratic under the lower sieve
factor replaces the single chord. Each of the three integrations uses the
first moment of a tile and pays a uniform bound on the quadratic remainder.
The old family, support and shared distribution charge are unchanged. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.B76N13
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.R66A14.ap Article169.R66A14.X Article169.R66A14.x0 from R66A14
open private Article169.BD11.big from Route55.D11
attribute [local irreducible] Mertens52.eps
variable {N p q r i k : ℕ}

open private Article169.A76N13.codes
  Article169.A76N13.band
  Article169.A76N13.num
  Article169.A76N13.edge
  Article169.A76N13.node
  Article169.A76N13.wt
  Article169.A76N13.tile
  Article169.A76N13.grid
  Article169.A76N13.gridQ
  Article169.A76N13.table
  Article169.A76N13.tile_sub
  Article169.A76N13.dis
  Article169.A76N13.mass
  Article169.A76N13.moment
  Article169.A76N13.axis
  Article169.A76N13.exchange
  Article169.A76N13.side_bounds
  Article169.A76N13.lev
  Article169.A76N13.mass_one
  Article169.A76N13.cost
  Article169.A76N13.family
  Article169.A76N13.loss
  Article169.A76N13.count_le
  Article169.A76N13.joint_error
  Article169.A76N13.loss_nonneg
  Article169.A76N13.fifth from A76N13

private def poly (t : ℝ) := 20.43924*t - 221.312*t*t
private def F (e x y z : ℝ) := max (poly (0.325834595 - (x+y+z)) - e) 0
private def value := Article169.A76N13.gridQ 40 fun z => Article169.A76N13.gridQ 40 fun y => Article169.A76N13.gridQ 4 fun x =>
  let t := 0.325834595 - (z+y+x)
  max (20.43924*t - 221.312*t*t - (0+0.000009301+0.000009301+0.000009301)) 0

set_option maxHeartbeats 120000000 in
private theorem numeric : (0.00000473618194 : ℚ) ≤ value := by decide +kernel

private theorem factor {s d : ℝ} (hs : s = (0.499899-d)*11.49)
    (hu : s ≤ 2.103643) (hd : d ≤ 0.325834595) :
    poly (0.325834595-d) ≤ buchstabf cBuchstab s - 25000 * Mertens52.eps := by
  have hl : 2 ≤ s := by linarith only [hs,hd]
  have hp : 0 < s := by linarith only [hl]
  let x := (s-2)/s
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) hp.le
  have h1 : x < 1 := (div_lt_one hp).mpr (by linarith)
  have h := sum_range_le_log_div hx h1 1
  have eq : (1+x)/(1-x) = s-1 := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  rw [eq] at h
  norm_num [sum_range_succ] at h
  have hlog : 2 * ((s-2)/s) ≤ log (s-1) := by
    change 2*x ≤ _
    linarith only [h]
  have hh := mul_le_mul Article169.BG08.constant_lower hlog
    (by have := sub_nonneg.mpr hl; positivity) cBuchstab_pos.le
  have he : 25000 * Mertens52.eps ≤ 1 / 10^10 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))
  -- The exact remainder in 4/s² after 1-(s-2) is (s-2)²(s+1)/s².
  have hc : 0 ≤ s+1-0.70*s^2 := by
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hcub : 3.562144/2 * ((s-2) - (s-2)^2 + 0.70*(s-2)^3) ≤
      cBuchstab * log (s-1) / s := by
    rw [le_div_iff₀ hp]
    refine le_trans ?_ hh
    field_simp
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (s-2)))
      hc]
  -- Minorize the cubic by subtracting a nonnegative multiple of u(u-0.042)².
  have hq : 3.562144/2 * ((1-0.70*0.042^2)*(s-2) -
      (1-1.4*0.042)*(s-2)^2) ≤ cBuchstab * log (s-1) / s := by
    linarith only [hcub,mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (s-2-0.042))]
  rw [buchstabf_eq_on_2_4 _ hl (by linarith only [hu])]
  rw [show s-2 = 11.49*(0.325834595-d)+0.00000001345 by linarith only [hs]] at hq
  unfold poly
  linarith only [hq,he,hd,sq_nonneg (0.325834595-d)]

private def low (k : ℕ) : ℝ := if k = 40 then 0.087 else 0.142

private theorem nodes (hk : k = 40 ∨ k = 4) (hi : i ∈ range (Article169.A76N13.num k)) :
    low k ≤ (Article169.A76N13.node k i:ℝ) ∧ (Article169.A76N13.node k i:ℝ) - 0.000205001 ≤ Article169.A76N13.edge k i ∧
      (Article169.A76N13.edge k (i+1):ℝ) ≤ Article169.A76N13.node k i + 0.000205001 := by
  have h : ∀ k ∈ ({40,4}:Finset ℕ), ∀ i ∈ range (Article169.A76N13.num k),
      (if k = 40 then 0.087 else 0.142) ≤ Article169.A76N13.node k i ∧
      Article169.A76N13.node k i - 0.000205001 ≤ Article169.A76N13.edge k i ∧ Article169.A76N13.edge k (i+1) ≤ Article169.A76N13.node k i + 0.000205001 :=
    by decide +kernel
  obtain ⟨a,b,c⟩ := h k (by simp [hk]) i hi
  have ha := (Rat.cast_le (K := ℝ)).mpr a
  have hb := (Rat.cast_le (K := ℝ)).mpr b
  have hc := (Rat.cast_le (K := ℝ)).mpr c
  push_cast at ha hb hc
  refine ⟨?_,hb,hc⟩
  rcases hk with rfl|rfl <;> norm_num [low] at ha ⊢ <;> exact ha

private theorem inside (hn : threshold ≤ N) (hp : p ∈ Article169.A76N13.tile N k i) :
    (Article169.A76N13.edge k i:ℝ) ≤ V04.size N p ∧ V04.size N p ≤ (Article169.A76N13.edge k (i+1):ℝ) := by
  obtain ⟨hu,hl⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hpr := (mem_filter.mp hu).2
  have lo : Cut.z N (Article169.A76N13.edge k i) ≤ p := le_of_not_gt (fun h =>
    hl (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩))
  have hi : p < Cut.z N (Article169.A76N13.edge k (i+1)) := mem_range.mp (mem_filter.mp hu).1
  have hN : (1:ℝ)<N := by exact_mod_cast (show 1<N from above hn)
  have h0 := zero_lt_one.trans hN
  have hpp : (0:ℝ)<p := by exact_mod_cast hpr.pos
  rw [V04.size,le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp lo),log_le_log hpp (Nat.lt_ceil.mp hi).le⟩

/-- A centered linear bound loses at most 221.312 times the squared tile radius. -/
private theorem integrate (hn : threshold ≤ N) (hk' : k = 40 ∨ k = 4)
    (e x y : ℝ) (hxy : 0.30 ≤ x+y+low k) :
    Article169.A76N13.grid k (F (e+0.000009301) x y) ≤ Article169.A76N13.axis N (Article169.A76N13.band k) (F e x y) := by
  have hk : k ∈ Article169.A76N13.codes := by rcases hk' with rfl|rfl <;> decide
  have hsub : (range (Article169.A76N13.num k)).biUnion (Article169.A76N13.tile N k) ⊆ J12a.band N (Article169.A76N13.band k) := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact Article169.A76N13.tile_sub hn hk hi hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p =>
    F e x y (V04.size N p) * Z13.a p) hsub (fun _ hp _ =>
      mul_nonneg (le_max_right _ _) (Article169.R66A14.ap hp)))
  rw [sum_biUnion (Article169.A76N13.dis hn k)]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,_,_,hc,hm⟩ := Article169.A76N13.table hk hi
  have ha (p : ℕ) (hp : p ∈ Article169.A76N13.tile N k i) := Article169.R66A14.ap (Article169.A76N13.tile_sub hn hk hi hp)

  obtain ⟨hnod,hlo,hhi⟩ := nodes hk' hi
  let u := (Article169.A76N13.node k i:ℝ)
  let t := 0.325834595 - (x+y+u)
  let a := poly t - (e+0.000009301)
  let m := 20.43924 - 442.624*t
  have hm0 : 0 ≤ m := by unfold m t u; linarith only [hxy,hnod]
  change max a 0 * (Article169.A76N13.wt k i:ℝ) ≤ _
  by_cases h : a ≤ 0
  · rw [max_eq_right h,zero_mul]
    exact sum_nonneg fun p hp => mul_nonneg (le_max_right _ _) (ha p hp)
  rw [max_eq_left (le_of_not_ge h)]
  have hu := mul_le_mul_of_nonneg_left ((Article169.A76N13.moment hn hk hi).trans hm) hm0
  have hd := mul_le_mul_of_nonneg_left (Article169.A76N13.mass hn hk hi)
    (show 0 ≤ a+m*u from add_nonneg (le_of_not_ge h) (mul_nonneg hm0 hc))
  refine le_trans (b := ∑ p ∈ Article169.A76N13.tile N k i, (a+m*u-m*V04.size N p) * Z13.a p) ?_ ?_
  · simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    unfold Z13.a at hd ⊢
    unfold V04.size
    simp only [mul_one_div] at hd ⊢
    unfold u at hd ⊢
    linarith only [hu,hd]
  · refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (ha p hp)
    refine le_trans ?_ (le_max_left _ _)
    have hl : u - 0.000205001 ≤ V04.size N p := hlo.trans (inside hn hp).1
    have hr : V04.size N p ≤ u + 0.000205001 := (inside hn hp).2.trans hhi
    have hs := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
    unfold a m t poly
    linarith only [hs]

private theorem mono {f g : ℝ → ℝ} (h : ∀ x, 0.087 ≤ x → f x ≤ g x) :
    Article169.A76N13.grid 40 f ≤ Article169.A76N13.grid 40 g := sum_le_sum fun _ hi =>
  mul_le_mul_of_nonneg_right (h _ (nodes (Or.inl rfl) hi).1)
    (Article169.A76N13.table (by decide : 40 ∈ Article169.A76N13.codes) hi).2.2.2.2.2.1

private theorem amono (N k : ℕ) {f g : ℝ → ℝ}
    (h : ∀ p ∈ J12a.band N k, f (V04.size N p) ≤ g (V04.size N p)) :
    Article169.A76N13.axis N k f ≤ Article169.A76N13.axis N k g := sum_le_sum fun p hp =>
  mul_le_mul_of_nonneg_right (h p hp) (Article169.R66A14.ap hp)

private theorem integrated (hn : threshold ≤ N) :
    (value:ℝ) ≤ Article169.A76N13.axis N 4 (fun x => Article169.A76N13.axis N 0 (fun y => Article169.A76N13.axis N 0 (F 0 x y))) := by
  have flip (e x y z : ℝ) : F e x y z = F e x z y := by unfold F; rw [add_right_comm]
  have turn (e x y z : ℝ) : F e x y z = F e z y x := by
    unfold F; rw [add_comm (x+y),add_comm x,add_assoc]
  let e : ℝ := 0+0.000009301
  let e' := e+0.000009301
  have hs (p : ℕ) (hp : p ∈ J12a.band N 4) : 0.14275 ≤ V04.size N p :=
    (Article169.A76N13.side_bounds (Or.inl rfl) hp).1
  calc
    (value:ℝ) = Article169.A76N13.grid 40 (fun z => Article169.A76N13.grid 40 (fun y => Article169.A76N13.grid 4 (F (e'+0.000009301) z y))) := by
      unfold value Article169.A76N13.gridQ Article169.A76N13.grid F poly e' e
      push_cast
      norm_num only [Rat.cast_ofScientific]
    _ ≤ Article169.A76N13.grid 40 (fun z => Article169.A76N13.grid 40 (fun y => Article169.A76N13.axis N 4 (F e' z y))) :=
      mono fun z hz => mono fun y hy => integrate hn (Or.inr rfl) e' z y
        (by norm_num [low]; linarith only [hz,hy])
    _ = Article169.A76N13.axis N 4 (fun x => Article169.A76N13.grid 40 (fun z => Article169.A76N13.grid 40 (F e' x z))) := by
      simp_rw [Article169.A76N13.exchange N 40 4 (F e' _)]
      rw [Article169.A76N13.exchange N 40 4 (fun z x => Article169.A76N13.grid 40 (fun y => F e' z y x))]
      have hh (x z : ℝ) : (fun y => F e' z y x) = F e' x z :=
        funext fun y => (turn e' z y x).trans (flip e' x y z)
      simp_rw [hh]
    _ ≤ Article169.A76N13.axis N 4 (fun x => Article169.A76N13.grid 40 (fun z => Article169.A76N13.axis N 0 (F e x z))) :=
      amono N 4 fun p hp => mono fun z hz => integrate hn (Or.inl rfl) e _ z
        (by norm_num [low]; linarith only [hz,hs p hp])
    _ ≤ _ := by
      refine amono N 4 fun p hp => ?_
      rw [Article169.A76N13.exchange]
      refine amono N 0 fun q hq => ?_
      rw [show (fun z => F e (V04.size N p) z (V04.size N q)) = F e (V04.size N p)
        (V04.size N q) from funext fun z => flip _ _ _ _]
      refine integrate hn (Or.inl rfl) 0 _ _ ?_
      have h := (BM19.band_size hq).1
      unfold ordinary at h
      norm_num [low]
      linarith only [h,hs p hp]

private def scale (N : ℕ) := Article169.R66A14.X N
private def cell (N q : ℕ) (z : ℕ × ℕ) :=
  F 0 (V04.size N q) (V04.size N z.1) (V04.size N z.2) * Z13.a z.2 * Z13.a z.1

private theorem scale_pos (he : Even N) : 0 ≤ scale N := Article169.R66A14.x0 he

private theorem cell_le (hn : threshold ≤ N) (he : Even N) (hk : k = 4 ∨ k = 5) (hq : q ∈ J12a.band N k)
    (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0) (hpr : p ≠ r) :
    scale N * Z13.a q * cell N q (p,r) ≤ Article169.A76N13.cost N {q,p,r} := by
  let d := V04.size N q + V04.size N p + V04.size N r
  by_cases hpos : 0 < poly (0.325834595-d)
  · have hd : d ≤ 0.325834595 := by
      unfold poly at hpos
      linarith only [hpos,sq_nonneg (0.325834595-d)]
    have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : k ≠ 0)) hq
    have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
      have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
        simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp hp).1).1,
          (Prime55.facts hn (mem_filter.mp hr).1).1]
      rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
          show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
    have hu : (0.499899-d)*11.49 ≤ 2.103643 := by
      have h1 := (BM19.band_size hp).1
      have h2 := (BM19.band_size hr).1
      unfold d
      unfold ordinary at h1 h2
      linarith only [h1,h2,(Article169.A76N13.side_bounds hk hq).1]
    have hf : poly (0.325834595-d) ≤ Kernel53.factor false N ordinary
        (BE07.radius N {q,p,r}) := by
      simp only [Kernel53.factor,Bool.false_eq_true,ite_false,(Article169.A76N13.lev hn hk hq hp hr hpr).2]
      exact factor rfl hu hd
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
      (mul_nonneg (Article169.R66A14.ap hq)
        (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hr)))
    refine le_trans (b := Ideal53.price false N (modulus {q,p,r}) ordinary
      (BE07.radius N {q,p,r}) (T09.X N)) ?_ ?_
    · refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
      · change scale N * Z13.a q * (max (poly (0.325834595-d) - 0) 0 * Z13.a r * Z13.a p) = _
        rw [sub_zero,max_eq_left hpos.le,scale]
        ring
      · rw [← hv]
        unfold Article169.R66A14.X Ideal53.price
        ring
    · have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
        (modulus {q,p,r}) (BE07.radius N {q,p,r})).1
      rw [Article169.A76N13.cost,← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
      exact (sub_le_sub_left h _).trans (le_abs_self _)
  · change scale N * Z13.a q * (max (poly (0.325834595-d) - 0) 0 * Z13.a r * Z13.a p) ≤ _
    rw [sub_zero,max_eq_right (le_of_not_gt hpos),zero_mul,zero_mul,mul_zero,Article169.A76N13.cost,
      ← Prime55.count_eq,S14.count]
    exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)


private theorem repeats (hn : threshold ≤ N) (hk : k = 4 ∨ k = 5) (hq : q ∈ J12a.band N k) :
    (∑ p ∈ J12a.band N 0, cell N q (p,p)) ≤ 1/10^28 := by
  refine le_trans (b := (∑ p ∈ J12a.band N 0, Z13.a p) * (1/10^28)) ?_
    (by linarith only [Article169.A76N13.mass_one hn (Or.inl rfl : 0 = 0 ∨ (0:ℕ) = 4 ∨ (0:ℕ) = 5)])
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  have hb := Article169.BD11.big hn (BL09.endpoints (by decide : 0 < 16)).1
    (BL09.band_subset hn (by decide : 0 < 16) hp)
  have hv : Z13.a p ≤ 1/10^28 := one_div_le_one_div_of_le (by norm_num) (by linarith [hb.1])
  have hf : F 0 (V04.size N q) (V04.size N p) (V04.size N p) ≤ 1 := by
    have h := (BM19.band_size hp).1
    unfold ordinary at h
    refine max_le ?_ zero_le_one
    unfold poly
    linarith only [h,(Article169.A76N13.side_bounds hk hq).1,
      sq_nonneg (0.325834595-(V04.size N q + V04.size N p + V04.size N p))]
  have ha := Article169.R66A14.ap hp
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hf ha).trans_eq (one_mul _)) hv ha ha

private theorem square (hn : threshold ≤ N) (heven : Even N) (hk : k = 4 ∨ k = 5) (hr : r ∈ J12a.band N k) :
    scale N * Z13.a r * (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0, cell N r z) ≤
      2 * (∑ t ∈ (J12a.band N 0).powersetCard 2, Article169.A76N13.cost N (insert r t)) +
        scale N * Z13.a r * (1/10^28) := by
  let S := J12a.band N 0 ×ˢ J12a.band N 0
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have diag : S.filter (fun z ↦ ¬ z.1 ≠ z.2) = (J12a.band N 0).image (fun p ↦ (p,p)) := by
    ext ⟨a,b⟩
    simp only [S,mem_filter,mem_product,mem_image,Prod.mk.injEq,not_not]
    grind
  have hm : ∀ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), g z ∈ (J12a.band N 0).powersetCard 2 := by
    rintro ⟨p,q⟩ h
    obtain ⟨hz,hne⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_powersetCard.mpr ⟨by
      intro b hb
      rcases mem_insert.mp hb with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  rw [← sum_filter_add_sum_filter_not S (fun z ↦ z.1 ≠ z.2),diag,
    sum_image (show Set.InjOn (fun p : ℕ ↦ (p,p)) ↑(J12a.band N 0) from
      fun a _ b _ h ↦ (Prod.mk.inj h).1),← sum_fiberwise_of_maps_to hm,mul_add, mul_sum]
  conv_rhs => rw [mul_sum]
  refine add_le_add (sum_le_sum ?_) (mul_le_mul_of_nonneg_left (repeats hn hk hr)
    (mul_nonneg (scale_pos heven) (Article169.R66A14.ap hr)))
  intro t ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hp := hs (mem_insert_self _ _)
  have hq := hs (mem_insert_of_mem (mem_singleton_self _))
  have he : (S.filter (fun z ↦ z.1 ≠ z.2)).filter (fun z ↦ g z = {p,q}) = {(p,q),(q,p)} := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq,S,g]
    constructor
    · rintro ⟨⟨_,hne⟩,e⟩
      have ha : a ∈ ({p,q}:Finset ℕ) := e ▸ mem_insert_self _ _
      have hb : b ∈ ({p,q}:Finset ℕ) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at ha hb
      grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨⟨⟨hp,hq⟩,hpq⟩,rfl⟩
      · exact ⟨⟨⟨hq,hp⟩,hpq.symm⟩,pair_comm _ _⟩
  rw [he,sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul,mul_add]
  refine add_le_add (cell_le hn heven hk hr hp hq hpq) ?_
  rw [pair_comm p q]
  exact cell_le hn heven hk hr hq hp hpq.symm

private theorem estimate (hn : threshold ≤ N) (he : Even N) :
    scale N * (value : ℝ) ≤
      2 * (∑ t ∈ Article169.A76N13.family N 4, Article169.A76N13.cost N t) + scale N * (1/10^28) := by
  have hk : (4:ℕ) = 4 ∨ (4:ℕ) = 5 := Or.inl rfl
  have hx := scale_pos he
  refine (mul_le_mul_of_nonneg_left (integrated hn) hx).trans ?_
  rw [Article169.A76N13.family,sum_image (Article169.BQ14.unique (Article169.BQ13.bands_disjoint
    (by decide : (4:ℕ) ≠ 0))),Article169.BQ14.rows,sum_product]
  have h := sum_le_sum (s := J12a.band N 4) fun r hr => square hn he hk hr
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum] at h
  refine le_trans ?_ (h.trans (add_le_add le_rfl ?_))
  · rw [Article169.A76N13.axis,mul_sum]
    refine sum_le_sum fun q _ => ?_
    rw [sum_product,mul_assoc,mul_comm (Z13.a q)]
    simp only [Article169.A76N13.axis,cell,sum_mul,le_refl]
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Article169.A76N13.mass_one hn (Or.inr hk : (4:ℕ) = 0 ∨ 4 = 4 ∨ 4 = 5)) hx).trans_eq
        (mul_one _)) (by norm_num)

private theorem transfer (hn : threshold ≤ N) (he : Even N)
    {c : ℚ} (hc : c ≤ value) :
    ((c:ℝ) - 1/10^28) / 2 *
      (T09.X N * Q11.density (small N ordinary)) ≤ Article169.A76N13.mixed N 4 + Article169.A76N13.loss N 4 := by
  have h := estimate hn he
  have hh := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hc) (scale_pos he)
  unfold scale Article169.R66A14.X at hh h
  simp only [Article169.A76N13.cost,sum_add_distrib] at h
  unfold Article169.A76N13.loss
  linarith only [hh,h,Article169.A76N13.count_le N (Or.inl rfl : (4:ℕ) = 4 ∨ (4:ℕ) = 5)]

private theorem fourth (hn : threshold ≤ N) (he : Even N) :
    0.000030553912 * (H N + 0.99999999999 * (H N / log N)) ≤
      Next75A02.missed004 N + Article169.A76N13.loss N 4 := by
  change _ ≤ Article169.A76N13.mixed N 4 + _
  have h := transfer hn he numeric
  push_cast at h
  linarith only [h,R66A01.base_lower hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


theorem lower004_log (hn : threshold ≤ N) (he : Even N) :
    0.000030553912 * (H N + 0.99999999999 * (H N / log N)) -
      3 * totalErr N ≤ Next75A02.missed004 N := by
  linarith only [fourth hn he,Article169.A76N13.joint_error hn he,Article169.A76N13.loss_nonneg N 5]

theorem lower004 (hn : threshold ≤ N) (he : Even N) :
    0.000030553912 * H N - 3 * totalErr N ≤ Next75A02.missed004 N := by
  linarith only [fourth hn he,Article169.A76N13.joint_error hn he,Article169.A76N13.loss_nonneg N 5,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The two disjoint late keys share their progression charge. -/
theorem joint45 (hn : threshold ≤ N) (he : Even N) :
    (2891/6792 * 0.000030553912 + 2711/6792 * 0.00000000000000069961) *
        (H N + 0.99999999999 * (H N / log N)) - (2891/2264) * totalErr N ≤
      (2891/6792) * Next75A02.missed004 N + (2711/6792) * Article169.A76N13.missed005 N := by
  linarith only [fourth hn he,Article169.A76N13.fifth hn he,Article169.A76N13.joint_error hn he,Article169.A76N13.loss_nonneg N 5]


#print axioms lower004
#print axioms lower004_log
#print axioms joint45

end Article169.B76N13
