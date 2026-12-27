import Pool75

/-! Improve the four reserved 0-i rows without changing their prices in
Tail74. Four nested inner intervals on each axis give a positive correction
to the bilinear minorant. Each row still uses its original lower sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A76N17
open Finset Real Sift Anchor57 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BQ11.orientation Article169.BQ11.product_eq from Route60.Q11
attribute [local irreducible] Mertens52.eps
variable {N p q i j k l : ℕ}
open private Article169.R66A14.ids Article169.R66A14.edge Article169.R66A14.width Article169.R66A14.L
  Article169.R66A14.A Article169.R66A14.B Article169.R66A14.E1 Article169.R66A14.F1 Article169.R66A14.pf
  Article169.R66A14.certified Article169.R66A14.chord Article169.R66A14.vertex
  Article169.R66A14.range_gap Article169.R66A14.gap Article169.R66A14.idx Article169.R66A14.mass
  Article169.R66A14.ap Article169.R66A14.ps Article169.R66A14.level Article169.R66A14.x0
  Article169.R66A14.wt Article169.R66A14.X Article169.R66A14.lo Article169.R66A14.avg
  Article169.R66A14.posw Article169.R66A14.pairsAt Article169.R66A14.lossAt from R66A14

private def pad (j k : ℕ) : ℚ :=
  Article169.R66A14.width j * (([0,72,155,254,370] : List ℕ).getD k 0 : ℚ) / 1000

private def ends (j k : ℕ) : Finset ℚ := {pad j k, Article169.R66A14.width j - pad j k}
private def cx (i : ℕ) : ℚ := (([625446, 738384, 986405, 1401750] : List ℕ).getD (i-4) 0 : ℚ) / 10^9
private def cy (i : ℕ) : ℚ := (([145472, 501288, 874976, 544115] : List ℕ).getD (i-4) 0 : ℚ) / 10^9

private theorem box : ∀ i ∈ Ico 4 8, ∀ k ∈ range 5, ∀ l ∈ range 5,
    ∀ a ∈ ends 0 k, ∀ b ∈ ends i l,
      Article169.R66A14.certified (Article169.R66A14.L i + (a+b)*11.49)
        (Article169.R66A14.A i + Article169.R66A14.B i * a + Article169.R66A14.E1 i * b - Article169.R66A14.F1 i * a * b + cx i * k + cy i * l) := by
  unfold Article169.R66A14.certified
  decide +kernel

set_option maxHeartbeats 2500000
private theorem shape : ∀ i ∈ range 8, ∀ k ∈ range 5,
    0 ≤ pad i k ∧ pad i k < Article169.R66A14.width i - pad i k ∧
    0.01 ≤ Article169.R66A14.edge i ∧ Article169.R66A14.edge (i+1) ≤ 1 := by decide +kernel

private theorem line {f : ℝ → ℝ} {s x : ℝ} (hj : j < 8) (hk : k ∈ range 5)
    (hs : 2 ≤ s) (hx : (pad j k:ℝ) ≤ x ∧ x ≤ ((Article169.R66A14.width j - pad j k:ℚ):ℝ))
    (hf : ∀ a b t : ℝ, (b-t) * f a + t * f (a+b) = b * f (a+t))
    (hv : ∀ z ∈ ends j k, f z ≤ buchstabf cBuchstab (s + (z:ℝ)*11.49) - 1/10^10) :
    f x ≤ buchstabf cBuchstab (s + x*11.49) - 1/10^10 := by
  let a : ℝ := pad j k
  let b : ℝ := (Article169.R66A14.width j - pad j k:ℚ)
  obtain ⟨ha,hb,_⟩ := shape j (mem_range.mpr hj) k hk
  have ha' : 0 ≤ a := Rat.cast_nonneg.mpr ha
  have hb' : a < b := Rat.cast_lt.mpr hb
  have h := Article169.R66A14.chord (s := s + a*11.49) (w := b-a) (x := x-a)
    (by linarith only [hs,ha']) (sub_pos.mpr hb') (sub_nonneg.mpr hx.1)
    (sub_le_sub_right hx.2 a) (fun t ↦ f (a+t)) (by simpa only [add_zero] using hf a (b-a) (x-a))
  rw [show x = a+(x-a) by ring,show s + (a+(x-a))*11.49 = s + a*11.49 + (x-a)*11.49 by ring]
  apply h
  intro z hz
  rw [show s + a*11.49 + z*11.49 = s + (a+z)*11.49 by ring]
  rcases hz with rfl|rfl
  · rw [add_zero]
    exact hv _ (mem_insert_self _ _)
  · rw [add_sub_cancel]
    exact hv _ (mem_insert_of_mem (mem_singleton_self _))

private theorem refined (hi : i ∈ Ico 4 8) (hk : k ∈ range 5) (hl : l ∈ range 5)
    {x y : ℝ} (hx : (pad 0 k:ℝ) ≤ x ∧ x ≤ ((Article169.R66A14.width 0 - pad 0 k:ℚ):ℝ))
    (hy : (pad i l:ℝ) ≤ y ∧ y ≤ ((Article169.R66A14.width i - pad i l:ℚ):ℝ)) :
    Article169.R66A14.pf i x y + (cx i:ℝ)*k + (cy i:ℝ)*l ≤
      buchstabf cBuchstab ((Article169.R66A14.L i:ℝ)+(x+y)*11.49) - 1/10^10 := by
  have hu := (mem_Ico.mp hi).2
  have hL : 2 ≤ (Article169.R66A14.L i:ℝ) := by
    have h : ∀ i ∈ Ico 4 8, 2 ≤ Article169.R66A14.L i := by decide +kernel
    exact_mod_cast h i hi
  have hx0 := (Rat.cast_nonneg (K := ℝ)).mpr (shape 0 (by decide) k hk).1
  rw [show (Article169.R66A14.L i:ℝ)+(x+y)*11.49 = (Article169.R66A14.L i:ℝ)+x*11.49+y*11.49 by ring]
  refine line (f := fun v ↦ Article169.R66A14.pf i x v + (cx i:ℝ)*k + (cy i:ℝ)*l) hu hl
    (by linarith only [hL,hx.1,hx0]) hy (by intros; unfold Article169.R66A14.pf; ring) ?_
  intro b hb
  have hb0 : 0 ≤ (b:ℝ) := by
    apply Rat.cast_nonneg.mpr
    obtain ⟨h,h',_⟩ := shape i (mem_range.mpr hu) l hl
    rcases mem_insert.mp hb with rfl|hh
    · exact h
    · rw [mem_singleton.mp hh]; exact h.trans h'.le
  rw [add_right_comm (Article169.R66A14.L i:ℝ) (x*11.49) ((b:ℝ)*11.49)]
  refine line (f := fun v ↦ Article169.R66A14.pf i v b + (cx i:ℝ)*k + (cy i:ℝ)*l) (by decide : 0 < 8)
    hk (by linarith only [hL,hb0]) hx (by intros; unfold Article169.R66A14.pf; ring) ?_
  intro a ha
  have h := Article169.R66A14.vertex (box i hi k hk l hl a ha b hb)
  push_cast at h
  rw [show (Article169.R66A14.L i:ℝ)+(b:ℝ)*11.49+(a:ℝ)*11.49 = (Article169.R66A14.L i:ℝ)+((a:ℝ)+b)*11.49 by ring]
  exact h

private def left (j k : ℕ) := Article169.R66A14.edge j + pad j k
private def right (j k : ℕ) := Article169.R66A14.edge (j+1) - pad j k
private def amount (j k : ℕ) : ℚ :=
  2 * (right j k - left j k) / (right j k + left j k) - 2/10^12
private def depthMin (j : ℕ) : ℚ :=
  (∑ k ∈ Icc 1 4, amount j k) / BL09.width j

private def inside (N j p k : ℕ) : Prop :=
  (pad j k:ℝ) ≤ Article169.R66A14.gap N j p ∧ Article169.R66A14.gap N j p ≤ ((Article169.R66A14.width j - pad j k:ℚ):ℝ)
private def layers (N j p : ℕ) := (Icc 1 4).filter (inside N j p)
private def depth (N j p : ℕ) :=
  (insert 0 (layers N j p)).max' (insert_nonempty _ _)

private theorem attained (hj : j < 8) (hp : p ∈ J12a.band N j) :
    depth N j p ∈ range 5 ∧ inside N j p (depth N j p) := by
  have hm : depth N j p ∈ insert 0 (layers N j p) := max'_mem _ _
  rcases mem_insert.mp hm with h|h
  · rw [h]
    have hz : pad j 0 = 0 := by simp [pad,List.getD]
    rw [inside,hz,sub_zero,Rat.cast_zero]
    exact ⟨by decide,Article169.R66A14.range_gap hj hp⟩
  · obtain ⟨hk,hh⟩ := mem_filter.mp h
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2),hh⟩

private theorem in_window (hn : threshold ≤ N) (hj : j < 8) (hk : k ∈ Icc 1 4)
    (hp : p ∈ (primes (Cut.z N (right j k)) \ primes (Cut.z N (left j k))).filter
      (fun p ↦ ¬p ∣ N)) :
    p ∈ J12a.band N j ∧ inside N j p k := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hd : 0 ≤ (pad j k:ℝ) := Rat.cast_nonneg.mpr
    (shape j (mem_range.mpr hj) k (mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))).1
  obtain ⟨hm,hnd⟩ := mem_filter.mp hp
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hm
  obtain ⟨hu,hpr⟩ := mem_filter.mp hu
  have loP : Cut.z N (left j k) ≤ p := le_of_not_gt
    (fun h ↦ hl (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩))
  have hiP := mem_range.mp hu
  have mon : Monotone (Cut.z N) := fun a b h ↦ Nat.ceil_mono
    (rpow_le_rpow_of_exponent_le hN.le h)
  have hp' : p ∈ J12a.band N j := by
    rw [BD11.band_eq hn (by omega : j < 16)]
    have h1 : Range52.edge j ≤ (left j k:ℝ) := by
      unfold left Article169.R66A14.edge Range52.edge
      rw [Rat.cast_add]
      exact le_add_of_nonneg_right hd
    have h2 : (right j k:ℝ) ≤ Range52.edge (j+1) := by
      unfold right Article169.R66A14.edge Range52.edge
      rw [Rat.cast_sub]
      exact sub_le_self _ hd
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (hiP.trans_le (mon h2)),hpr⟩,fun h ↦
        ((mon h1).trans loP).not_gt (mem_range.mp (mem_filter.mp h).1)⟩,hnd⟩
  have ha : (left j k:ℝ) ≤ V04.size N p := by
    by_contra! h
    have hh := rpow_lt_rpow_of_exponent_lt hN h
    rw [Article169.R66A14.ps hn hp'] at hh
    exact hh.not_ge (Nat.ceil_le.mp loP)
  have hb : V04.size N p ≤ (right j k:ℝ) := by
    by_contra! h
    have hh := rpow_lt_rpow_of_exponent_lt hN h
    rw [Article169.R66A14.ps hn hp'] at hh
    exact hh.not_ge (Nat.lt_ceil.mp hiP).le
  refine ⟨hp',?_⟩
  unfold left at ha
  unfold right at hb
  unfold inside Article169.R66A14.gap Article169.R66A14.width
  push_cast at ha hb ⊢
  constructor <;> linarith only [ha,hb]

private theorem log_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (b-a) / (b+a) ≤ log (b/a) := by
  let u := (b-a)/(b+a)
  have hb := ha.trans_le hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have ht : u < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have h := Real.sum_range_le_log_div hu ht 1
  rw [show (1+u)/(1-u) = b/a by
    rw [div_eq_iff (sub_pos.mpr ht).ne']
    unfold u
    field_simp
    ring] at h
  norm_num [sum_range_succ] at h
  rw [mul_div_assoc]
  unfold u at h
  linarith only [h]

private theorem layer_mass (hn : threshold ≤ N) (hj : j < 8) (hk : k ∈ Icc 1 4) :
    (amount j k:ℝ) ≤ ∑ p ∈ (J12a.band N j).filter (fun p ↦ inside N j p k), Z13.a p := by
  have ht : ∀ i ∈ range 8, ∀ r ∈ Icc 1 4,
      0.01 ≤ left i r ∧ left i r ≤ right i r ∧ right i r ≤ 1 := by decide +kernel
  have ha : 0.01 ≤ (left j k:ℝ) ∧ (left j k:ℝ) ≤ right j k ∧ (right j k:ℝ) ≤ 1 := by
    obtain ⟨ha,hb,hc⟩ := ht j (mem_range.mpr hj) k hk
    have hd := (Rat.cast_le (K := ℝ)).mpr ha
    norm_num at hd ⊢
    exact ⟨hd, Rat.cast_le.mpr hb, by exact_mod_cast hc⟩
  unfold amount
  push_cast
  refine (sub_le_sub (log_bound ((by norm_num : (0:ℝ) < 0.01).trans_le ha.1) ha.2.1) le_rfl).trans
    ((BD11.interval_lower hn ha.1 ha.2.1 ha.2.2).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_filter.mpr (in_window hn hj hk hp))
    (fun _ hp _ ↦ Article169.R66A14.ap (mem_filter.mp hp).1)

private theorem layer_mean (hn : threshold ≤ N) (hj : j < 8) :
    (depthMin j:ℝ) * Article169.R66A14.wt N j ≤ ∑ p ∈ J12a.band N j, (depth N j p:ℝ) * Z13.a p := by
  have ht : ∀ j ∈ range 8, 0 ≤ depthMin j ∧
      depthMin j * BL09.width j ≤ ∑ k ∈ Icc 1 4, amount j k := by decide +kernel
  obtain ⟨hnn,hc⟩ := ht j (mem_range.mpr hj)
  have h := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at h
  refine (mul_le_mul_of_nonneg_left (Article169.R66A14.mass hn hj).2.2.1 (Rat.cast_nonneg.mpr hnn)).trans
    (h.trans ((sum_le_sum (fun k hk ↦ layer_mass hn hj hk)).trans ?_))
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Article169.R66A14.ap hp)
  have hs : layers N j p ⊆ Icc 1 (depth N j p) := by
    intro k hk
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,
      le_max' _ _ (mem_insert_of_mem hk)⟩
  have hcard := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact Nat.cast_le.mpr hcard
private theorem pair_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 4 8)
    (hq : q ∈ J12a.band N i) (hp : p ∈ J12a.band N 0) :
    Article169.R66A14.X N * Z13.a q * ((Article169.R66A14.pf i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) + (cx i:ℝ) * depth N 0 p + (cy i:ℝ) * depth N i q) * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hids : i ∈ Article169.R66A14.ids := mem_Ico.mpr ⟨by have := (mem_Ico.mp hi).1; omega, (mem_Ico.mp hi).2⟩
  have hne : p ≠ q := by
    have h := Article169.R66A14.idx hids
    exact fun h' ↦ disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : 0 ≠ i))
      hp (h' ▸ hq)
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := Article169.R66A14.range_gap (by decide) hp
  obtain ⟨hq₁,hq₂⟩ := Article169.R66A14.range_gap (Article169.R66A14.idx hids).2 hq
  obtain ⟨hk,hx⟩ := attained (by decide : 0 < 8) hp
  obtain ⟨hl,hy⟩ := attained (mem_Ico.mp hi).2 hq
  have hf := refined (x := Article169.R66A14.gap N 0 p) (y := Article169.R66A14.gap N i q) hi hk hl hx hy
  have ht : ∀ i ∈ Article169.R66A14.ids, 1 ≤ Article169.R66A14.L i := by decide +kernel
  have hl : 1 ≤ (Article169.R66A14.L i : ℝ) := by exact_mod_cast ht i hids
  have hd := (Article169.R66A14.level hn hm (s := (Article169.R66A14.L i : ℝ) + (Article169.R66A14.gap N 0 p + Article169.R66A14.gap N i q) * 11.49)
    (by unfold Article169.R66A14.L Article169.R66A14.gap; push_cast; rw [show (Article169.R66A14.edge (0+1) : ℝ) = 0.105 by
          norm_num [Article169.R66A14.edge,Tables.edges,List.getD]]; ring)
    (by linarith only [hl,hp₁,hq₁])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  refine le_trans (le_of_eq (by ring)) (hh'.trans_eq ?_)
  rw [← hv]
  simp only [Article169.R66A14.X,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
  ring


private theorem signs (hi : i ∈ Ico 4 8) : 0 ≤ (cx i:ℝ) ∧ 0 ≤ (cy i:ℝ) := by
  have h : ∀ i ∈ Ico 4 8, 0 ≤ cx i ∧ 0 ≤ cy i := by decide +kernel
  exact_mod_cast h i hi

private def newRow (N i q : ℕ) :=
  Article169.R66A14.pf i (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) + (cx i:ℝ) * depthMin 0 + (cy i:ℝ) * depth N i q

private theorem pair_integral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 4 8)
    (hq : q ∈ J12a.band N i) :
    Article169.R66A14.X N * Z13.a q * (Article169.R66A14.wt N 0 * newRow N i q) ≤
    Article169.R66A14.pairsAt N q + Article169.R66A14.lossAt N q := by
  have hids : i ∈ Article169.R66A14.ids := mem_Ico.mpr ⟨by have := (mem_Ico.mp hi).1; omega, (mem_Ico.mp hi).2⟩
  have hm := (Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.2
  refine le_trans (b := Article169.R66A14.X N * Z13.a q * ∑ p ∈ J12a.band N 0,
    (Article169.R66A14.pf i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) + (cx i:ℝ)*depth N 0 p + (cy i:ℝ)*depth N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Article169.R66A14.x0 he) (Article169.R66A14.ap hq))
    have tab : ∀ i ∈ Article169.R66A14.ids, 0 ≤ Article169.R66A14.F1 i ∧ Article169.R66A14.F1 i * Article169.R66A14.width i ≤ Article169.R66A14.B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hids
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (Article169.R66A14.range_gap (Article169.R66A14.idx hids).2 hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : Article169.R66A14.pf i y (Article169.R66A14.gap N i q) = Article169.R66A14.pf i 0 (Article169.R66A14.gap N i q) +
        ((Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q) * y := by unfold Article169.R66A14.pf; ring
    simp_rw [show ∀ p, Article169.R66A14.pf i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) = Article169.R66A14.pf i 0 (Article169.R66A14.gap N i q) +
        ((Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q) * Article169.R66A14.gap N 0 p from fun p ↦ eq _]
    unfold newRow
    rw [eq (Article169.R66A14.avg 0)]
    have hdep := mul_le_mul_of_nonneg_left (layer_mean hn (by decide : 0 < 8)) (signs hi).1
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold Article169.R66A14.wt at *
    linarith only [mul_le_mul_of_nonneg_left hm h,hdep]
  rw [mul_sum,Article169.R66A14.pairsAt,Article169.R66A14.lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (pair_bound hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

open private Article169.Pair74.meanQ Article169.Pair74.lower_axis Article169.Pair74.table from Pair74

private def improvedMean (i : ℕ) : ℚ := Article169.Pair74.meanQ i + cx i * depthMin 0 + cy i * depthMin i
private def improvedRate (i : ℕ) : ℚ :=
  Pair74.rate i + (([2616463382, 6489242229, 10036316446, 6593347684] : List ℕ).getD (i-4) 0 : ℚ) / 10^13

private theorem rate_table : ∀ i ∈ Ico 4 8,
    0 ≤ improvedMean i ∧ improvedRate i ≤ 12.9023388 * Article169.R66A14.lo 0 * Article169.R66A14.lo i * improvedMean i := by
  decide +kernel

private theorem lower_axis (hn : threshold ≤ N) (hi : i ∈ Ico 4 8) :
    (improvedMean i:ℝ) * Article169.R66A14.wt N i ≤ ∑ q ∈ J12a.band N i, newRow N i q * Z13.a q := by
  have hids : i ∈ Article169.R66A14.ids := mem_Ico.mpr ⟨by have := (mem_Ico.mp hi).1; omega, (mem_Ico.mp hi).2⟩
  have h := Article169.Pair74.lower_axis hn hids
  have hd := mul_le_mul_of_nonneg_left (layer_mean hn (mem_Ico.mp hi).2) (signs hi).2
  unfold improvedMean newRow
  push_cast
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  unfold Article169.R66A14.wt at *
  linarith only [h,hd]

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.base_pos
  Article169.Next75A17.fee Article169.Next75A17.fee_bound Article169.Next75A17.crossTag
  Article169.Next75A17.digit Article169.Next75A17.pair01 Article169.Next75A17.pair02
  Article169.Next75A17.pair11 Article169.Next75A17.pair12 Article169.Next75A17.pair22
  Article169.Next75A17.price00 Article169.Next75A17.full Article169.Next75A17.price_loss
  Article169.Next75A17.together from Next75A17
open private Article169.BQ16.keys from Route60.Q16
private theorem lower (hn : threshold ≤ N) (he : Even N) (hl : 4 ≤ i) (hu : i < 8) :
    (improvedRate i : ℝ) * Article169.Next75A17.base N - Article169.Next75A17.fee N (10+i) ≤ block N i := by
  have hi : i ∈ Ico 4 8 := mem_Ico.mpr ⟨hl,hu⟩
  obtain ⟨h0,hc⟩ := rate_table i hi
  have h0' : 0 ≤ (improvedMean i : ℝ) := Rat.cast_nonneg.mpr h0
  have ht : (improvedRate i : ℝ) ≤ 12.9023388 * (Article169.R66A14.lo 0 : ℝ) * Article169.R66A14.lo i * improvedMean i := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at h
    norm_num at h ⊢
    exact h
  have hm := Article169.R66A14.mass hn (by decide : 0 < 8)
  have ha := Article169.R66A14.mass hn hu
  have hx := mul_le_mul (Article169.Next75A17.base_id N).le hm.2.1 hm.1 (Article169.R66A14.x0 he)
  have hy := mul_le_mul_of_nonneg_left ha.2.1 h0'
  have hz := mul_le_mul hx (hy.trans (lower_axis hn hi))
    (mul_nonneg h0' ha.1) (mul_nonneg (Article169.R66A14.x0 he) (hm.1.trans hm.2.1))
  have hb : (improvedRate i : ℝ) * Article169.Next75A17.base N ≤ Article169.R66A14.X N * Article169.R66A14.wt N 0 *
      ∑ q ∈ J12a.band N i, newRow N i q * Z13.a q := by
    refine (mul_le_mul_of_nonneg_right ht (Article169.Next75A17.base_pos N he)).trans ?_
    exact (le_of_eq (by ring)).trans hz
  have hsum : (improvedRate i : ℝ) * Article169.Next75A17.base N ≤ ∑ q ∈ J12a.band N i,
      (Article169.R66A14.pairsAt N q + Article169.R66A14.lossAt N q) := by
    rw [mul_sum] at hb
    refine hb.trans (sum_le_sum fun q hq ↦ ?_)
    refine le_trans (le_of_eq ?_) (pair_integral hn he hi hq)
    ring
  rw [sum_add_distrib, ← sub_le_iff_le_add] at hsum
  have herr : (∑ t ∈ bag N i, BG08.loss N (BE07.radius N) t) ≤ Article169.Next75A17.fee N (10+i) := by
    refine Article169.Next75A17.fee_bound (fun t ht ↦ mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_Ico.mpr ⟨hl,hu⟩, ht⟩)) ?_
    rw [bag, Article169.BQ11.product_eq N (by omega : 1 ≤ i)]
    simpa only [Article169.BQ16.keys, Article169.Next75A17.digit, show i ≠ 2 by omega, show ¬ i < 2 by omega,
      ite_false, ite_true, zero_add, show (0:ℕ) ≠ 2 by decide, show (0:ℕ) < 2 by decide]
      using Article169.Next75A17.crossTag N (show 0 ≠ i by omega)
  rw [bag,sum_image (fun _ hx _ hy h ↦
    Article169.BQ11.orientation (by omega : 1 ≤ i) hx hy h),
    Article169.BQ11.product_eq N (by omega : 1 ≤ i),sum_product,sum_comm] at herr
  refine (sub_le_sub le_rfl herr).trans (hsum.trans_eq ?_)
  rw [block, Article169.BQ11.product_eq N (by omega : 1 ≤ i), sum_product, sum_comm]
  rfl

private theorem reserve (hn : threshold ≤ N) (he : Even N) :
    2.12406363840972675916 * Article169.Next75A17.base N - (1.8370622 * Article169.Next75A17.fee N 14 + 4.2307288 * Article169.Next75A17.fee N 15 +
      5.0943396 * Article169.Next75A17.fee N 16 + 4.8490566 * Article169.Next75A17.fee N 17) ≤ Tail74.reserve N := by
  have h4 := lower hn he (by decide : 4 ≤ 4) (by decide)
  have h5 := lower hn he (by decide : 4 ≤ 5) (by decide)
  have h6 := lower hn he (by decide : 4 ≤ 6) (by decide)
  have h7 := lower hn he (by decide : 4 ≤ 7) (by decide)
  norm_num [improvedRate, Pair74.rate, List.getD] at h4 h5 h6 h7
  unfold Tail74.reserve
  linarith only [h4, h5, h6, h7]


open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
open Next75A17 (cap pureErr pairErr tripleErr)
private theorem shared (hn : threshold ≤ N) (he : Even N) :
    10.766339736943557771949077869 * Article169.Next75A17.base N +
      (12.623449354672518458411801056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    Article169.Next75A17.price00 hn he
  unfold cap Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, reserve hn he, h00,
    Article169.Next75A17.pair01 hn he, Article169.Next75A17.pair02 hn he,
    Article169.Next75A17.pair11 hn he, Article169.Next75A17.pair12 hn he, Article169.Next75A17.pair22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    R70A12.root_complement hn he, R70A12.singles_marked hn he, Article169.Next75A17.full hn he,
    Article169.Next75A17.price_loss N, Article169.Next75A17.together N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hn : threshold ≤ N) (he : Even N) :
    65.057013867218609260 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * totalErr N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]


/-- The coefficient on the actual triple deficit changes at zero. A
positive excess forces an error on the 000 slice, which is unavailable
to the 001 price. The pair rebate is the difference of the two tariffs. -/
theorem tradeoff (hn : threshold ≤ N) (he : Even N) :
    65.057013867218609260 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 35.7946184 * (cap N - Base58.triples N) +
      12.4425897 * max 0 (Base58.triples N - cap N) + 5.4916464 * pairErr N -
      18.00000000000018 * totalErr N - 13.982212400001171520237 * R70A12.markedErr N ≤
      Budget64.S N := by
  linarith only [directional hn he, Next75A17.joint_error hn he, (Next75A17.pure_bounds hn he).1]

/-- With all Next75A17 credits retained, charge all pairs and
triples once. No prefix, cut, or distribution hypothesis is needed. -/
theorem finite (hn : threshold ≤ N) (he : Even N) :
    65.057013867218609260 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 3.169811299999 * R70A12.markedErr N +
      35.7946184 * R74PairGrid.unused N - 142.535878900000351520237 * totalErr N ≤
      Budget64.S N := by
  have h := tradeoff hn he
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht := le_max_left (0:ℝ) (Base58.triples N - cap N)
  unfold R74PairGrid.unused
  unfold cap at h ht
  linarith only [h, hp, ht, R70A12.marked_le N]

/-- Even if all of the directional discrepancy lies on the 000 slice,
its triple cost is paid with a single marked budget. -/
theorem baseline (hn : threshold ≤ N) (he : Even N) :
    65.057013867218609260 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 28.8436751 * pairErr N -
      18.00000000000018 * totalErr N - 37.334241100001405040524 * R70A12.markedErr N ≤
      Budget64.S N := by
  obtain ⟨h,h'⟩ := Next75A17.pure_bounds hn he
  linarith only [directional hn he, Next75A17.joint_error hn he, h', (le_max_right _ _).trans h]


theorem floor_bound (hn : threshold ≤ N) (he : Even N) :
    65.057013867218609260 * H N -
      55.334241100001585040524 * totalErr N ≤ Budget64.S N := by
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [baseline hn he, R70A12.marked_le N, hf,hp,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms reserve
#print axioms directional
#print axioms tradeoff
#print axioms finite
#print axioms floor_bound

end Article169.A76N17
