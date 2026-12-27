import Side75A13
import R66A14

/-! Lower quadrature for the mixed 003 moment. Use the full admissible
radius at each modulus, and integrate a clipped affine lower function
against the first logarithmic moments in three coordinates.
The 32 × 32 × 16 boxes carry a single distribution charge. Subtract
the diagonal before converting ordered anchor pairs to unordered pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Next75A13
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve Side75A13
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.R66A14.ap Article169.R66A14.ps Article169.R66A14.valid
  Article169.R66A14.level Article169.R66A14.X Article169.R66A14.x0 from R66A14
open private Article169.BD11.big Article169.BD11.block from Route55.D11
attribute [local irreducible] Mertens52.eps
variable {N p q r i k : ℕ} {t : Finset ℕ}

private def num (k : ℕ) := if k = 0 then 32 else 16
private def edge (k i : ℕ) : ℚ :=
  if k = 0 then 0.087032202 + 0.000525*i else 0.1345 + 0.000515625*i
private def node (k i : ℕ) : ℚ := (edge k i + edge k (i+1))/2 + 1/10^9
private def wt (k i : ℕ) : ℚ :=
  2*((edge k (i+1)-edge k i)/(edge k (i+1)+edge k i)) - 2/10^12
private def tile (N k i : ℕ) :=
  (primes (Cut.z N (edge k (i+1))) \ primes (Cut.z N (edge k i))).filter fun p => ¬ p ∣ N
private def F (x y z : ℝ) := max (0.325834595 - (x+y+z)) 0
private def grid (k : ℕ) (f : ℝ → ℝ) := ∑ i ∈ range (num k), f (node k i) * wt k i
private def gridQ (k : ℕ) (f : ℚ → ℚ) := ∑ i ∈ range (num k), f (node k i) * wt k i
private def value := gridQ 0 fun z => gridQ 0 fun y => gridQ 3 fun x =>
  max (0.325834595 - (z+y+x)) 0
set_option maxHeartbeats 60000000 in
private theorem numeric : (0.00000304286046 : ℚ) ≤ value := by decide +kernel

private theorem table (hk : k = 0 ∨ k = 3) (hi : i ∈ range (num k)) :
    0.01 ≤ (edge k i : ℝ) ∧ (edge k i : ℝ) ≤ edge k (i+1) ∧
    (edge k (i+1) : ℝ) ≤ 1 ∧ Range52.edge k ≤ (edge k i : ℝ) ∧
    (edge k (i+1) : ℝ) ≤ Range52.edge (k+1) ∧ 0 ≤ (wt k i : ℝ) ∧
    0 ≤ (node k i : ℝ) ∧ (edge k (i+1):ℝ) - edge k i + 1/10^12 ≤
      (node k i : ℝ) * wt k i := by
  have h : ∀ k ∈ ({0,3} : Finset ℕ), ∀ i ∈ range (num k),
      0.01 ≤ edge k i ∧ edge k i ≤ edge k (i+1) ∧ edge k (i+1) ≤ 1 ∧
      Tables.edges.getD k 0 ≤ edge k i ∧ edge k (i+1) ≤ Tables.edges.getD (k+1) 0 ∧
      0 ≤ wt k i ∧ 0 ≤ node k i ∧ edge k (i+1) - edge k i + 1/10^12 ≤ node k i * wt k i :=
    by decide +kernel
  obtain ⟨a,b,c,d,e,f,g,h'⟩ := h k (by simpa using hk) i hi
  have ha := Rat.cast_le (K := ℝ) |>.mpr a
  have hh := Rat.cast_le (K := ℝ) |>.mpr h'
  push_cast at ha hh
  exact ⟨ha,Rat.cast_le.mpr b,by exact_mod_cast c,Rat.cast_le.mpr d,Rat.cast_le.mpr e,
    Rat.cast_nonneg.mpr f,Rat.cast_nonneg.mpr g,hh⟩

private theorem tile_sub (hn : threshold ≤ N) (hk : k = 0 ∨ k = 3)
    (hi : i ∈ range (num k)) : tile N k i ⊆ J12a.band N k := by
  obtain ⟨_,_,_,hl,hu,_⟩ := table hk hi
  rw [BD11.band_eq hn (by omega : k < 16)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz hu) h,fun h' => g (hpr (hz hl) h')⟩,hd⟩

private theorem dis (hn : threshold ≤ N) (k : ℕ) :
    Set.PairwiseDisjoint (↑(range (num k))) (tile N k) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have aux {i j : ℕ} (h : i < j) : Disjoint (tile N k i) (tile N k j) := by
    have hu : (edge k (i+1):ℝ) ≤ edge k j := by
      have h' : (i:ℚ) + 1 ≤ j := by exact_mod_cast h
      apply Rat.cast_le.mpr
      unfold edge
      split <;> push_cast <;> linarith
    have hz : Cut.z N (edge k (i+1)) ≤ Cut.z N (edge k j) :=
      Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hu)
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨hu',hpr⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
    exact (mem_sdiff.mp (mem_filter.mp hq).1).2
      (mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hu').trans_le hz),hpr⟩)
  exact fun _ _ _ _ h => (lt_or_gt_of_ne h).elim aux (fun hh => (aux hh).symm)

private theorem mass (hn : threshold ≤ N) (hk : k = 0 ∨ k = 3)
    (hi : i ∈ range (num k)) :
    (wt k i:ℝ) ≤ ∑ p ∈ tile N k i, Z13.a p := by
  obtain ⟨ha,hab,hb,_⟩ := table hk hi
  let a : ℝ := edge k i
  let b : ℝ := edge k (i+1)
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb' : 0 < b := ha'.trans_le hab
  let x := (b-a)/(b+a)
  have h0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have h1 : x < 1 := (div_lt_one (by positivity : 0 < b+a)).mpr (by linarith)
  have h := sum_range_le_log_div h0 h1 1
  have eq : (1+x)/(1-x) = b/a := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  rw [eq] at h
  norm_num [sum_range_succ] at h
  refine le_trans ?_ (BD11.interval_lower hn ha hab hb)
  unfold wt
  push_cast
  have h2 : 2*x ≤ log (b/a) := by linarith only [h]
  exact sub_le_sub h2 le_rfl

private theorem moment (hn : threshold ≤ N) (hk : k = 0 ∨ k = 3) (hi : i ∈ range (num k)) :
    (∑ q ∈ tile N k i, (log q / log N) / ((q:ℝ)-1)) ≤
      (edge k (i+1) : ℝ) - edge k i + 1/10^12 := by
  let a : ℝ := edge k i
  let b : ℝ := edge k (i+1)
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  obtain ⟨ha,hab,_⟩ := table hk hi
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have sub : tile N k i ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ tile N k i, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private def axis (N k : ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ J12a.band N k, f (V04.size N p) * Z13.a p

private theorem integrate (hn : threshold ≤ N) (hk : k = 0 ∨ k = 3) (x y : ℝ) :
    grid k (F x y) ≤ axis N k (F x y) := by
  have hsub : (range (num k)).biUnion (tile N k) ⊆ J12a.band N k := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact tile_sub hn hk hi hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p =>
    F x y (V04.size N p) * Z13.a p) hsub (fun _ hp _ =>
      mul_nonneg (le_max_right _ _) (Article169.R66A14.ap hp)))
  rw [sum_biUnion (dis hn k)]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,_,_,hc,hm⟩ := table hk hi
  have ha (p : ℕ) (hp : p ∈ tile N k i) := Article169.R66A14.ap (tile_sub hn hk hi hp)
  by_cases h : 0.325834595 - (x+y+(node k i:ℝ)) ≤ 0
  · rw [F,max_eq_right h,zero_mul]
    exact sum_nonneg fun p hp => mul_nonneg (le_max_right _ _) (ha p hp)
  rw [F,max_eq_left (le_of_not_ge h)]
  have hu := (moment hn hk hi).trans hm
  have hd := mul_le_mul_of_nonneg_left (mass hn hk hi)
    (show 0 ≤ 0.325834595 - (x+y) by linarith only [hc,h])
  refine le_trans (b := ∑ p ∈ tile N k i, (0.325834595 - (x+y) - V04.size N p) * Z13.a p) ?_ ?_
  · simp only [sub_mul,sum_sub_distrib,← mul_sum]
    unfold Z13.a at hd ⊢
    unfold V04.size
    simp only [mul_one_div] at hd ⊢
    linarith only [hu,hd]
  · refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (ha p hp)
    rw [sub_sub]
    exact le_max_left _ _

private theorem mono (hk : k = 0 ∨ k = 3) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    grid k f ≤ grid k g := sum_le_sum fun _ hi =>
  mul_le_mul_of_nonneg_right (h _) (table hk hi).2.2.2.2.2.1

private theorem exchange (N i j : ℕ) (f : ℝ → ℝ → ℝ) :
    grid i (fun x => axis N j (f x)) =
      axis N j (fun y => grid i (fun x => f x y)) := by
  unfold grid axis
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem amono (N k : ℕ) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    axis N k f ≤ axis N k g := sum_le_sum fun _ hp =>
  mul_le_mul_of_nonneg_right (h _) (Article169.R66A14.ap hp)

private theorem integrated (hn : threshold ≤ N) :
    0.00000304286046 ≤ axis N 3 (fun x => axis N 0 (fun y => axis N 0 (F x y))) := by
  have flip (x y z : ℝ) : F x y z = F x z y := by unfold F; rw [add_right_comm]
  have turn (x y z : ℝ) : F x y z = F z y x := by unfold F; rw [add_comm (x+y),add_comm x,add_assoc]
  have hv := Rat.cast_le (K := ℝ) |>.mpr numeric
  push_cast at hv
  calc
    _ ≤ (value:ℝ) := hv
    _ = grid 0 (fun z => grid 0 (fun y => grid 3 (F z y))) := by
      unfold value gridQ grid F
      push_cast
      norm_num only [Rat.cast_ofScientific]
    _ ≤ grid 0 (fun z => grid 0 (fun y => axis N 3 (F z y))) :=
      mono (Or.inl rfl) fun z => mono (Or.inl rfl) fun y => integrate hn (Or.inr rfl) z y
    _ = axis N 3 (fun x => grid 0 (fun z => grid 0 (F x z))) := by
      simp_rw [exchange N 0 3 (F _)]
      rw [exchange N 0 3 (fun z x => grid 0 (fun y => F z y x))]
      have hh (x z : ℝ) : (fun y => F z y x) = F x z :=
        funext fun y => (turn z y x).trans (flip x y z)
      simp_rw [hh]
    _ ≤ axis N 3 (fun x => grid 0 (fun z => axis N 0 (F x z))) :=
      amono N 3 fun x => mono (Or.inl rfl) fun z => integrate hn (Or.inl rfl) x z
    _ ≤ _ := by
      refine amono N 3 fun x => ?_
      rw [exchange]
      refine amono N 0 fun y => ?_
      rw [show (fun z => F x z y) = F x y from funext fun z => flip _ _ _]
      exact integrate hn (Or.inl rfl) x y

private theorem factor {s d : ℝ} (hs : s = (0.499899-d)*11.49)
    (hu : s ≤ 2.198435) (hd : d ≤ 0.325834595) :
    16.98313 * (0.325834595-d) ≤ buchstabf cBuchstab s - 25000 * Mertens52.eps := by
  have hl : 2 ≤ s := by linarith only [hs,hd]
  have hp : 0 < s := by linarith only [hl]
  have endpoint : 0.18101653 ≤ log (1.198435:ℝ) := by
    let x : ℝ := 0.198435 / 2.198435
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x])
      (show x < 1 by norm_num [x]) 4
    rw [show (1+x)/(1-x) = 1.198435 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    linarith only [h]
  have hlog : 0.91222077 * (s-2) ≤ log (s-1) := by
    let a := (s-2)/0.198435
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
    have hb : 0 ≤ 1-a := sub_nonneg.mpr
      ((div_le_iff₀ (by norm_num : (0:ℝ) < 0.198435)).mpr (by linarith only [hu]))
    have h := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1.198435:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
      ha hb (by ring)
    simp only [smul_eq_mul,log_one,mul_zero,add_zero] at h
    rw [show a * 1.198435 + (1-a) * 1 = s-1 by unfold a; ring] at h
    have h' := (mul_le_mul_of_nonneg_left endpoint ha).trans h
    have heq : s-2 = a * 0.198435 := by unfold a; ring
    linarith only [h',ha,heq]
  have hh := mul_le_mul Article169.BG08.constant_lower hlog
    (by have := sub_nonneg.mpr hl; positivity) cBuchstab_pos.le
  have he : 25000 * Mertens52.eps ≤ 1 / 10^10 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))
  rw [buchstabf_eq_on_2_4 _ hl (by linarith only [hu]),le_sub_iff_add_le,le_div_iff₀ hp]
  refine le_trans (mul_le_mul (add_le_add le_rfl he) hu hp.le
    (by have := sub_nonneg.mpr hd; positivity)) ?_
  linarith only [hh,hs,hd]

private def scale (N : ℕ) := Article169.R66A14.X N * 16.98313
private def cost (N : ℕ) (t : Finset ℕ) :=
  V04.restricted N ordinary (fun _ => 1) (modulus t) + BG08.loss N (BE07.radius N) t
private def cell (N q : ℕ) (z : ℕ × ℕ) :=
  F (V04.size N q) (V04.size N z.1) (V04.size N z.2) * Z13.a z.2 * Z13.a z.1

private theorem scale_pos (he : Even N) : 0 ≤ scale N :=
  mul_nonneg (Article169.R66A14.x0 he) (by norm_num)

private theorem side_bounds (hq : q ∈ J12a.band N 3) :
    0.1345 ≤ V04.size N q ∧ V04.size N q ≤ 0.14275 := by
  have h : Tables.level N q = 3 := (mem_filter.mp hq).2
  have ha := (V18.le_level_iff (N := N) (q := q) (j := 3) (by decide) (by decide)).mp h.ge
  have hb := lt_of_not_ge (fun hh ↦ (show Tables.level N q < 4 by omega).not_ge
    ((V18.le_level_iff (N := N) (q := q) (j := 4) (by decide) (by decide)).mpr hh))
  change (((269/2000:ℚ):ℝ)) ≤ V04.size N q at ha
  change V04.size N q < ((571/4000:ℚ):ℝ) at hb
  norm_num at ha hb
  constructor <;> linarith only [ha,hb]

private theorem lev (hn : threshold ≤ N) (hq : q ∈ J12a.band N 3)
    (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0) (hpr : p ≠ r) :
    (modulus {q,p,r}:ℝ) * Kernel53.level N ordinary (BE07.radius N {q,p,r}) ≤
      (N:ℝ)^(0.499899:ℝ) ∧
    log (Kernel53.level N ordinary (BE07.radius N {q,p,r})) / log (Core53.z N ordinary) =
      (0.499899-(V04.size N q + V04.size N p + V04.size N r))*11.49 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by decide : 3 ≠ 0)) hq
  have hm : (N:ℝ)^(V04.size N q + (V04.size N p + V04.size N r)) = modulus {q,p,r} := by
    rw [rpow_add hN,rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      Article169.R66A14.ps hn hr,modulus,
      prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
        show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),
      prod_pair hpr,Nat.cast_mul,Nat.cast_mul]
  exact Article169.R66A14.level hn hm (by ring)
    (by linarith only [(side_bounds hq).2,(BM19.band_size hp).2,(BM19.band_size hr).2])

private theorem cell_le (hn : threshold ≤ N) (he : Even N) (hq : q ∈ J12a.band N 3)
    (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0) (hpr : p ≠ r) :
    scale N * Z13.a q * cell N q (p,r) ≤ cost N {q,p,r} := by
  let d := V04.size N q + V04.size N p + V04.size N r
  by_cases hd : d ≤ 0.325834595
  · have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by decide : 3 ≠ 0)) hq
    have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
      have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
        simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp hp).1).1,
          (Prime55.facts hn (mem_filter.mp hr).1).1]
      rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
          show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
    have hu : (0.499899-d)*11.49 ≤ 2.198435 := by
      have h1 := (BM19.band_size hp).1
      have h2 := (BM19.band_size hr).1
      unfold d
      unfold ordinary at h1 h2
      linarith only [h1,h2,(side_bounds hq).1]
    have hf : 16.98313 * (0.325834595-d) ≤ Kernel53.factor false N ordinary
        (BE07.radius N {q,p,r}) := by
      simp only [Kernel53.factor,Bool.false_eq_true,ite_false,(lev hn hq hp hr hpr).2]
      exact factor rfl hu hd
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
      (mul_nonneg (Article169.R66A14.ap hq)
        (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hr)))
    refine le_trans (b := Ideal53.price false N (modulus {q,p,r}) ordinary
      (BE07.radius N {q,p,r}) (T09.X N)) ?_ ?_
    · refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
      · change scale N * Z13.a q * (max (0.325834595-d) 0 * Z13.a r * Z13.a p) = _
        rw [max_eq_left (sub_nonneg.mpr hd),scale]
        ring
      · rw [← hv]
        unfold Article169.R66A14.X Ideal53.price
        ring
    · have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
        (modulus {q,p,r}) (BE07.radius N {q,p,r})).1
      rw [cost,← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
      exact (sub_le_sub_left h _).trans (le_abs_self _)
  · change scale N * Z13.a q * (max (0.325834595-d) 0 * Z13.a r * Z13.a p) ≤ _
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hd)),zero_mul,zero_mul,mul_zero,cost,
      ← Prime55.count_eq,S14.count]
    exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

private theorem mass_one (hn : threshold ≤ N) (hk : k = 0 ∨ k = 3) :
    (∑ p ∈ J12a.band N k, Z13.a p) ≤ 1 := by
  refine le_trans (BL09.band_numeric hn (by omega : k < 16)) ?_
  rcases hk with rfl|rfl <;> norm_num [BL09.width,List.getD]

private theorem repeats (hn : threshold ≤ N) (hq : q ∈ J12a.band N 3) :
    (∑ p ∈ J12a.band N 0, cell N q (p,p)) ≤ 1/10^20 := by
  refine le_trans (b := (∑ p ∈ J12a.band N 0, Z13.a p) * (1/10^20)) ?_
    (by linarith only [mass_one hn (Or.inl rfl : 0 = 0 ∨ (0:ℕ) = 3)])
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  have hb := Article169.BD11.big hn (BL09.endpoints (by decide : 0 < 16)).1
    (BL09.band_subset hn (by decide : 0 < 16) hp)
  have hv : Z13.a p ≤ 1/10^20 := one_div_le_one_div_of_le (by norm_num) (by linarith [hb.1])
  have hf : F (V04.size N q) (V04.size N p) (V04.size N p) ≤ 1 := by
    have h := (BM19.band_size hp).1
    unfold ordinary at h
    exact max_le (by linarith only [h,(side_bounds hq).1]) zero_le_one
  have ha := Article169.R66A14.ap hp
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hf ha).trans_eq (one_mul _)) hv ha ha

private theorem square (hn : threshold ≤ N) (heven : Even N) (hr : r ∈ J12a.band N 3) :
    scale N * Z13.a r * (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0, cell N r z) ≤
      2 * (∑ t ∈ (J12a.band N 0).powersetCard 2, cost N (insert r t)) +
        scale N * Z13.a r * (1/10^20) := by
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
  refine add_le_add (sum_le_sum ?_) (mul_le_mul_of_nonneg_left (repeats hn hr)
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
  refine add_le_add (cell_le hn heven hr hp hq hpq) ?_
  rw [pair_comm p q]
  exact cell_le hn heven hr hq hp hpq.symm

private def family (N : ℕ) :=
  (Article169.BQ14.rows (J12a.band N 3) (J12a.band N 0)).image Article169.BQ14.pack

/-- Each triple is counted once. The family contains every unordered anchor pair. -/
private theorem count_le (N : ℕ) :
    (∑ t ∈ family N, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤ missed003 N := by
  rw [family,sum_image (Article169.BQ14.unique (Article169.BQ13.bands_disjoint (by decide : 3 ≠ 0)))]
  simp only [missed003,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := Article169.BQ14.rows _ _)]
  refine sum_le_sum fun p _ => ?_
  simp only [sum_boole]
  have hsub : (Article169.BQ14.rows (J12a.band N 3) (J12a.band N 0)).filter
      (fun x => modulus (Article169.BQ14.pack x) ∣ N-p) ⊆
      side N p ×ˢ (Anchor57.start N p).powersetCard 2 := by
    rintro ⟨r,u⟩ hx
    obtain ⟨hm,hd⟩ := mem_filter.mp hx
    obtain ⟨hr,hu⟩ := mem_product.mp hm
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    change modulus (insert r u) ∣ N-p at hd
    have h (q : ℕ) (hq : q ∈ insert r u) : q ∣ N-p :=
      dvd_trans (Finset.dvd_prod_of_mem (fun i : ℕ => i) hq) hd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hr,h r (mem_insert_self _ _)⟩,
      mem_powersetCard.mpr ⟨fun q hq => mem_filter.mpr
        ⟨hs hq,h q (mem_insert_of_mem hq)⟩,hc⟩⟩
  have hh := card_le_card hsub
  rw [card_product,card_powersetCard,mul_comm] at hh
  unfold Base60.a
  exact_mod_cast hh

private theorem sum_cost (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ family N, cost N t) ≤ missed003 N + 3 * totalErr N := by
  have hs : ∀ t ∈ family N, ∃ k, t ∈ Scheme53.eligible N k := by
    intro t ht
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine Article169.R66A14.valid hn fun a ha ↦ ?_
    change a ∈ insert q u at ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨(mem_filter.mp hq).1,((mem_filter.mp hq).2.trans_lt (by decide : 3 < 16))⟩
    · have h := mem_filter.mp ((mem_powersetCard.mp hu).1 ha)
      exact ⟨h.1,h.2.trans_lt (by decide)⟩
  have hu : ∀ t ∈ family N, (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hu',hc⟩ := mem_powersetCard.mp hu
    change u.card = 2 at hc
    obtain ⟨p,r,hpr,rfl⟩ := card_eq_two.mp hc
    exact (lev hn hq (hu' (mem_insert_self _ _))
      (hu' (mem_insert_of_mem (mem_singleton_self _))) hpr).1
  rw [show (3:ℝ) = 1 + 2 by norm_num]
  simp only [cost,sum_add_distrib]
  exact add_le_add (count_le N) (BM17.mixed_abs_sum (D := BE07.radius N) hn hs hu false
    (by norm_num) (fun _ _ ↦ BL17.beta_le_two hn he _ _))

private theorem estimate (hn : threshold ≤ N) (he : Even N) :
    scale N * 0.00000304286046 ≤
      2 * (∑ t ∈ family N, cost N t) + scale N * (1/10^20) := by
  have hx := scale_pos he
  refine (mul_le_mul_of_nonneg_left (integrated hn) hx).trans ?_
  rw [family,sum_image (Article169.BQ14.unique (Article169.BQ13.bands_disjoint
    (by decide : 3 ≠ 0))),Article169.BQ14.rows,sum_product]
  have h := sum_le_sum (s := J12a.band N 3) fun r hr => square hn he hr
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum] at h
  refine le_trans ?_ (h.trans (add_le_add le_rfl ?_))
  · rw [axis,mul_sum]
    refine sum_le_sum fun q _ => ?_
    rw [sum_product,mul_assoc,mul_comm (Z13.a q)]
    simp only [axis,cell,sum_mul,le_refl]
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mass_one hn (Or.inr rfl : (3:ℕ) = 0 ∨ 3 = 3)) hx).trans_eq
        (mul_one _)) (by norm_num)

/-- The error is paid once across the full key, including all boxes. -/
theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.00033337898 * H N - 3 * totalErr N ≤ Side75A13.missed003 N := by
  have h := estimate hn he
  unfold scale Article169.R66A14.X at h
  linarith only [h,sum_cost hn he,BG08.base_lower hn he,P13.hpos (above hn)]

#print axioms mixed_lower
end Article169.Next75A13
