import Route60.Base60

/-! Lower sieve on the two mixed rectangles with the full product radius.
The lower Buchstab function admits a chord in each log-prime coordinate.
Disjoint windows permit direct integration from below with the R58 moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
open scoped Classical

namespace Article169.BQ11
open Finset Filter Real Sift Anchor57 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN05.edge Article169.BN05.spanQ Article169.BN05.tile
  Article169.BN05.tile_band Article169.BN05.tile_early Article169.BN05.covers
  Article169.BN05.gap Article169.BN05.gap_bounds Article169.BN05.width
  Article169.BN05.limit Article169.BN05.zero Article169.BN05.first
  Article169.BN05.tile_lower Article169.BN05.moments_bound from Route58.N05
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.BG08.log_lower from Route57.G08
open private Article169.BM08.weighted from Route57.M08
attribute [local irreducible] Mertens52.eps

variable {N i j k p q : ℕ}

private def slots (k : ℕ) := (range 9).filter (fun i ↦ i / 3 = k)
private def node (i : ℕ) : ℝ := Article169.BN05.edge i
private def rightW (i : ℕ) := Article169.BN05.limit i / Article169.BN05.spanQ i
private def leftW (i : ℕ) := Article169.BN05.width i - 2/10^9 - rightW i
private def quad (k : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ slots k, ((leftW i:ℝ) * f i + (rightW i:ℝ) * f (i+1))
private def quadQ (k : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ slots k, (leftW i * f i + rightW i * f (i+1))

private def arg (x y : ℝ) := (0.499899 - (x+y))*11.49
private def F (x y : ℝ) := buchstabf cBuchstab (arg x y) - 1/10^10

private theorem weights (hi : i < 9) :
    0 < (Article169.BN05.spanQ i : ℝ) ∧ 0 ≤ (leftW i:ℝ) ∧ 0 ≤ (rightW i:ℝ) ∧
    node i ≤ 0.1345 ∧ node (i+1) ≤ 0.1345 := by
  have h : ∀ i ∈ range 9, 0 < Article169.BN05.spanQ i ∧ 0 ≤ leftW i ∧ 0 ≤ rightW i ∧
      Article169.BN05.edge i ≤ 0.1345 ∧ Article169.BN05.edge (i+1) ≤ 0.1345 := by
    decide +kernel
  unfold node
  rw [show (0.1345:ℝ) = ((0.1345:ℚ):ℝ) by norm_num]
  exact_mod_cast h i (mem_range.mpr hi)

private theorem quad_mono {f g : ℕ → ℝ} (h : ∀ i, 3*k ≤ i → i ≤ 3*k+3 → f i ≤ g i) :
    quad k f ≤ quad k g := by
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨hm,he⟩ := mem_filter.mp hi
  obtain ⟨_,hl,hr,_⟩ := weights (mem_range.mp hm)
  exact add_le_add (mul_le_mul_of_nonneg_left (h i (by omega) (by omega)) hl)
    (mul_le_mul_of_nonneg_left (h (i+1) (by omega) (by omega)) hr)

/-- Rational lower samples in units of 10⁻¹⁰. Only the mixed vertices occur. -/
private def sample (i j : ℕ) : ℚ :=
  ((([
    [9376520299,9296890132,9208999548,9122261614,9016702386,8900668352,8773240541],
    [9280543468,9190975650,9092309137,8995087689,8876922824,8747175580,8604811158],
    [9171994106,9071416774,8960796869,8851931592,8719747045,8574725519,8415697866],
    [9050122965,8937392346,8813559237,8691805392,8544080044,8382099884,8204540147]
  ] : List (List ℕ)).getD i []).getD (j-3) 0 : ℚ) / 10^10

private def param (i j : ℕ) : ℚ :=
  (0.499899 - (Article169.BN05.edge i + Article169.BN05.edge j))*11.49

private def poly (a : ℚ) : ℚ :=
  2 * ∑ n ∈ range 11, ((a-2)/a)^(2*n+1) / (2*(n:ℚ)+1)

private theorem vertices : ∀ i ∈ range 4, ∀ j ∈ Icc 3 9,
    2 ≤ param i j ∧ param i j ≤ 4 ∧
    sample i j + 1/10^10 ≤ 3.5621447 * poly (param i j) / param i j := by
  decide +kernel

private theorem poly_le {a : ℚ} (ha : 2 ≤ (a:ℝ)) : (poly a : ℝ) ≤ log ((a:ℝ)-1) := by
  have h0 : (0:ℝ) < a := by linarith
  let u : ℝ := ((a:ℝ)-2)/a
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha) h0.le
  have ht : u < 1 := (div_lt_one h0).mpr (by linarith)
  have h := Real.sum_range_le_log_div hu ht 11
  rw [show (1+u)/(1-u) = (a:ℝ)-1 by
    rw [div_eq_iff (sub_pos.mpr ht).ne']
    unfold u
    field_simp
    ring] at h
  unfold poly
  push_cast
  unfold u at h
  linarith only [h]

private theorem sample_le (hi : i ≤ 3) (hj : 3 ≤ j) (hj' : j ≤ 9) :
    (sample i j:ℝ) ≤ F (node i) (node j) := by
  obtain ⟨hl,hu,h⟩ := vertices i (mem_range.mpr (by omega)) j (mem_Icc.mpr ⟨hj,hj'⟩)
  have hl' : 2 ≤ (param i j:ℝ) := by exact_mod_cast hl
  have hu' : (param i j:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  rw [F,show arg (node i) (node j) = (param i j:ℝ) by
    unfold node arg param
    push_cast
    rfl,buchstabf_eq_on_2_4 _ hl' hu',le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (poly_le hl') (by norm_num : (0:ℝ) ≤ 3.5621447)).trans
    (mul_le_mul_of_nonneg_right Article169.BP08.c_lower (log_nonneg (by linarith only [hl'])))

private def integralQ (k : ℕ) := quadQ 0 fun i ↦ quadQ k (sample i)

private theorem numerics :
    0.28458225819 ≤ (12.9023388:ℚ) * integralQ 1 ∧
    0.24999442651 ≤ (12.9023388:ℚ) * integralQ 2 := by
  decide +kernel

private theorem nodes (hk : 1 ≤ k) (hk' : k ≤ 2) :
    (integralQ k:ℝ) ≤ quad 0 (fun i ↦ quad k (fun j ↦ F (node i) (node j))) := by
  have eq : (integralQ k:ℝ) = quad 0 (fun i ↦ quad k (fun j ↦ (sample i j:ℝ))) := by
    simp only [integralQ,quadQ,quad,Rat.cast_sum,Rat.cast_add,Rat.cast_mul]
  rw [eq]
  refine quad_mono fun i _ hi ↦ quad_mono fun j hj hj' ↦ ?_
  exact sample_le (by omega) (by omega) (by omega)

private theorem arg_lo {x y : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    2.6529261 ≤ arg x y := by
  unfold arg
  linarith only [hx,hy]

private theorem nonneg {x y : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) : 0 ≤ F x y := by
  have h := mul_le_mul Article169.BP08.c_lower Article169.BG08.log_lower
    (by norm_num) cBuchstab_pos.le
  rw [F,sub_nonneg]
  refine le_trans ?_ (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 2.6529261))
    (Set.mem_Ioi.mpr (by linarith only [arg_lo hx hy])) (arg_lo hx hy))
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num),le_div_iff₀ (by norm_num)]
  linarith only [h]

/-- The two sandwich bounds at the interior point have the same slope.
The denominator correction has a favorable sign by monotonicity of f. -/
private theorem chord {x a b : ℝ} (hx : x ≤ 0.1345) (hab : a < b) (hb : b ≤ 0.1345) :
    ∃ m : ℝ, 0 ≤ m ∧ F x b = F x a - m * (b-a) ∧
      ∀ z, a ≤ z → z ≤ b → F x a - m * (z-a) ≤ F x z := by
  have hB : 2 ≤ arg x b := le_trans (by norm_num) (arg_lo hx hb)
  have hBA : arg x b ≤ arg x a := by unfold arg; linarith only [hab]
  have h0 : 0 < arg x b := by linarith only [hB]
  have hm := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr h0)
    (Set.mem_Ioi.mpr (h0.trans_le hBA)) hBA
  let m := (F x a - F x b) / (b-a)
  have he : m * (b-a) = F x a - F x b := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  refine ⟨m,div_nonneg (sub_nonneg.mpr (sub_le_sub hm le_rfl)) (sub_pos.mpr hab).le,
    by linarith only [he],?_⟩
  intro z ha hz
  have h₁ : arg x b ≤ arg x z := by unfold arg; linarith only [hz]
  have h₂ : arg x z ≤ arg x a := by unfold arg; linarith only [ha]
  have hl := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos hB h₁).1
    (sub_nonneg.mpr ha)
  have hr := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos (hB.trans h₁) h₂).2
    (sub_nonneg.mpr hz)
  have hd := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hz))
    (sub_nonneg.mpr hm)
  have hh : (b-z) * F x a + (z-a) * F x b ≤ (b-a) * F x z := by
    apply le_of_mul_le_mul_left _ (h0.trans_le h₁)
    unfold F
    unfold arg at hl hr hd ⊢
    linarith only [hl,hr,hd]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [hh,congrArg (fun t : ℝ ↦ t * (z-a)) he]

private theorem early (hk : k < 3) (hp : p ∈ J12a.band N k) : p ∈ Duo55.early N :=
  mem_filter.mpr ⟨(mem_filter.mp hp).1,((mem_filter.mp hp).2.trans_lt hk)⟩

private theorem partition (hn : threshold ≤ N) (hk : k < 3) :
    J12a.band N k = (slots k).biUnion (Article169.BN05.tile N) := by
  refine Subset.antisymm ?_ (biUnion_subset.mpr ?_)
  · intro p hp
    obtain ⟨i,hi,ht⟩ := Article169.BN05.covers hn (early hk hp)
    have h := Article169.BN05.tile_band hn (mem_range.mp hi) ht
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,
      (mem_filter.mp h).2.symm.trans (mem_filter.mp hp).2⟩,ht⟩
  · intro i hi
    obtain ⟨hr,he⟩ := mem_filter.mp hi
    rw [← he]
    exact Article169.BN05.tile_band hn (mem_range.mp hr)

private theorem separated (hn : threshold ≤ N) (hij : i < j) (hj : j < 9)
    (hp : p ∈ Article169.BN05.tile N i) (hp' : p ∈ Article169.BN05.tile N j) : False := by
  have h : ∀ i ∈ range 9, ∀ j ∈ range 9, i < j →
      Article169.BN05.edge (i+1) ≤ Article169.BN05.edge j := by decide +kernel
  have he := (Rat.cast_le (K := ℝ)).mpr
    (h i (mem_range.mpr (hij.trans hj)) j (mem_range.mpr hj) hij)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hc := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN he)
  obtain ⟨hr,pr⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
  exact (mem_sdiff.mp (mem_filter.mp hp').1).2
    (mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le hc),pr⟩)

private theorem disjoint (hn : threshold ≤ N) (k : ℕ) :
    (↑(slots k) : Set ℕ).PairwiseDisjoint (Article169.BN05.tile N) := by
  apply Finset.pairwiseDisjoint_iff.mpr
  rintro i hi j hj ⟨p,hp⟩
  obtain ⟨ha,hb⟩ := mem_inter.mp hp
  exact le_antisymm
    (le_of_not_gt fun h ↦ separated hn h (mem_range.mp (mem_filter.mp hi).1) hb ha)
    (le_of_not_gt fun h ↦ separated hn h (mem_range.mp (mem_filter.mp hj).1) ha hb)

private def axis (N k : ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ J12a.band N k, f (V04.size N p) * Z13.a p

private theorem window (hn : threshold ≤ N) (hi : i < 9) {x : ℝ} (hx : x ≤ 0.1345) :
    (leftW i:ℝ) * F x (node i) + (rightW i:ℝ) * F x (node (i+1)) ≤
      ∑ p ∈ Article169.BN05.tile N i, F x (V04.size N p) * Z13.a p := by
  obtain ⟨hs,_,_,ha,hb⟩ := weights hi
  have sp : (Article169.BN05.spanQ i:ℝ) = node (i+1) - node i :=
    Rat.cast_sub _ _
  obtain ⟨m,hm,he,h⟩ := chord hx (sub_pos.mp (sp ▸ hs)) hb
  have h0 : (Article169.BN05.width i:ℝ) - 2/10^9 ≤ Article169.BN05.zero N i :=
    Article169.BN05.tile_lower hn hi
  have h1 := (Article169.BN05.moments_bound hn hi).2.2.2
  calc
    _ = F x (node i) * ((Article169.BN05.width i:ℝ) - 2/10^9) -
        m * (Article169.BN05.limit i:ℝ) := by
      rw [he,← sp]
      unfold leftW rightW
      push_cast
      field_simp
      ring
    _ ≤ F x (node i) * Article169.BN05.zero N i - m * Article169.BN05.first N i :=
      sub_le_sub (mul_le_mul_of_nonneg_left h0 (nonneg hx ha)) (mul_le_mul_of_nonneg_left h1 hm)
    _ ≤ _ := by
      unfold Article169.BN05.zero Article169.BN05.first
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu⟩ := Article169.BN05.gap_bounds hn hi hp
      rw [sp] at hu
      rw [← mul_assoc,← sub_mul]
      exact mul_le_mul_of_nonneg_right
        (h _ (sub_nonneg.mp hl) ((sub_le_sub_iff_right _).mp hu))
        (Article169.BN17.ap_nonneg (Article169.BN05.tile_early hn hi hp))

private theorem quadrature (hn : threshold ≤ N) (hk : k < 3) {x : ℝ} (hx : x ≤ 0.1345) :
    quad k (fun i ↦ F x (node i)) ≤ axis N k (F x) := by
  rw [axis,partition hn hk,sum_biUnion (disjoint hn k)]
  exact sum_le_sum fun _ hi ↦ window hn (mem_range.mp (mem_filter.mp hi).1) hx

private theorem integrated (hn : threshold ≤ N) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    (integralQ k:ℝ) ≤ axis N k (fun y ↦ axis N 0 (F y)) := by
  have hc : k < 3 := by omega
  refine (nodes hk hk').trans ?_
  calc
    _ ≤ quad 0 (fun i ↦ axis N k (F (node i))) := by
      refine quad_mono fun i _ hi ↦ quadrature hn hc ?_
      exact (weights (by omega : i < 9)).2.2.2.1
    _ = axis N k (fun y ↦ quad 0 (fun i ↦ F (node i) y)) := by
      unfold axis quad
      simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_
        (Article169.BN17.ap_nonneg (early hc hq))
      have h := quadrature hn (by decide : 0 < 3) (Article169.BP17.size_bounds hn (early hc hq)).2
      have hsym (x y : ℝ) : F x y = F y x := by rw [F,F,arg,arg,add_comm x y]
      simpa only [hsym (V04.size N q) (node _)] using h

private theorem neq (hk : 1 ≤ k) (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N k) :
    p ≠ q := by
  rintro rfl
  have h : 0 = k := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
  omega

private theorem product_eq (N : ℕ) (hk : 1 ≤ k) :
    pairs N k = J12a.band N 0 ×ˢ J12a.band N k := by
  exact filter_true_of_mem fun x hx ↦ neq hk (mem_product.mp hx).1 (mem_product.mp hx).2

/-- The lower sieve uses the actual product rather than the endpoint product. -/
private theorem factor (hn : threshold ≤ N) (hp : p ∈ Duo55.early N) (hq : q ∈ Duo55.early N)
    (hne : p ≠ q) :
    F (V04.size N q) (V04.size N p) ≤
      Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp' : (0:ℝ) < p := by exact_mod_cast (BD05.early_prime N _ hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (BD05.early_prime N _ hq).pos
  have hL := log_pos hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  let a := arg (V04.size N q) (V04.size N p)
  have h0 : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2.6529261)
    (arg_lo (Article169.BP17.size_bounds hn hq).2 (Article169.BP17.size_bounds hn hp).2)
  have h : a ≤ log (Kernel53.level N ordinary (BE07.radius N {p,q})) /
      log (Core53.z N ordinary) := by
    apply (le_div_iff₀ (log_pos hz)).mpr
    have hpos : 0 < BE07.radius N {p,q} := by
      rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
      positivity
    refine le_trans (le_of_eq ?_) (log_le_log hpos (le_max_right _ _))
    rw [Core53.z,BE07.radius,modulus,prod_pair hne,Nat.cast_mul,
      log_div (by positivity) (by positivity),log_mul hp'.ne' hq'.ne',
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    unfold a arg V04.size ordinary
    field_simp
    ring
  exact sub_le_sub (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr h0)
    (Set.mem_Ioi.mpr (h0.trans_le h)) h) Article169.BP08.eps_le

private def main (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N)

private def ideal (N k : ℕ) := ∑ x ∈ pairs N k, main N {x.1,x.2}

private theorem main_lower (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k) (hk' : k ≤ 2)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 12.9023388 * (integralQ k:ℝ)) :
    c * H N ≤ ideal N k := by
  have hi : k < 3 := by omega
  have hb := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine (mul_le_mul_of_nonneg_right hc' (P13.hpos (above hn)).le).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul (BG08.base_lower hn he) (integrated hn hk hk')
    (by linarith only [hc,hc']) hb).trans ?_
  rw [ideal,product_eq N hk,sum_product,sum_comm,axis,mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  rw [axis,sum_mul,mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have ep := early (by decide : 0 < 3) hp
  have eq := early hi hq
  have hpq := neq hk hp hq
  have hf := mul_le_mul_of_nonneg_left (factor hn ep eq hpq) hb
  have hd : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [BD05.early_prime N _ ep,BD05.early_prime N _ eq]
    rw [← Z13.rho_eq pr,Y05.rho,prod_pair hpq]
  change _ ≤ main N {p,q}
  rw [mul_assoc (F _ _),← hd,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_
  unfold main Ideal53.price
  ring

/-- A key containing two different labels has only one permitted orientation. -/
private theorem orientation {x y : ℕ × ℕ} (hj : 1 ≤ j) (hx : x ∈ pairs N i)
    (hy : y ∈ pairs N j) (h : ({x.1,x.2}:Finset ℕ) = {y.1,y.2}) : x = y := by
  have ha : x.1 ∈ ({y.1,y.2}:Finset ℕ) := h ▸ mem_insert_self _ _
  have hb : x.2 ∈ ({y.1,y.2}:Finset ℕ) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  have hn := neq hj (mem_product.mp (mem_filter.mp hx).1).1
    (mem_product.mp (mem_filter.mp hy).1).2
  have e := (mem_insert.mp ha).resolve_right (fun ht ↦ hn (mem_singleton.mp ht))
  exact Prod.ext e (mem_singleton.mp ((mem_insert.mp hb).resolve_left
    (fun ht ↦ (mem_filter.mp hx).2 (e.trans ht.symm))))

private def error (N i : ℕ) := ∑ t ∈ bag N i, BG08.loss N (BE07.radius N) t

/-- The two-label block uses each key once. For a repeated label retain
the two-orientation allowance of the ordered-pair estimate. -/
theorem transfer (hn : threshold ≤ N) (he : Even N) (i : ℕ) :
    (∑ x ∈ pairs N i, Ideal53.price false N (modulus {x.1,x.2}) ordinary
      (BE07.radius N {x.1,x.2}) (T09.X N)) -
      (if i = 0 then 2 else 1) * (∑ t ∈ bag N i, BG08.loss N (BE07.radius N) t) ≤
      block N i := by
  let w := BG08.loss N (BE07.radius N)
  have hw : (∑ x ∈ pairs N i, w {x.1,x.2}) ≤
      (if i = 0 then 2 else 1) * ∑ t ∈ bag N i, w t := by
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      exact Article169.BM08.weighted N i w (fun _ ↦ abs_nonneg _)
    · rw [ite_eq_right hi,one_mul,bag,sum_image]
      exact fun _ hx _ hy h ↦ orientation (by omega : 1 ≤ i) hx hy h
  refine le_trans (sub_le_sub le_rfl hw) ?_
  rw [← sum_sub_distrib,block]
  refine sum_le_sum fun x _ ↦ ?_
  have ht := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {x.1,x.2}) (BE07.radius N {x.1,x.2})).1
  refine le_trans ?_ ht
  unfold w
  rw [sub_le_comm,BG08.loss,abs_sub_comm]
  exact le_abs_self _

private theorem separate (N : ℕ) : Disjoint (bag N 1) (bag N 2) := by
  refine disjoint_left.mpr fun t h₁ h₂ ↦ ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
  obtain ⟨y,hy,h⟩ := mem_image.mp h₂
  have eq := orientation (by decide : 1 ≤ 2) hx hy h.symm
  subst y
  have a := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).2
  have b := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2
  exact absurd (a.symm.trans b) (by decide : (1:ℕ) ≠ 2)

/-- Both mixed labels share the same distribution interval and a single absolute error. -/
private theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    error N 1 + error N 2 ≤ 3 * totalErr N := by
  let S := bag N 1 ∪ bag N 2
  have key (t : Finset ℕ) (ht : t ∈ S) : ∃ i < 16, t ∈ bag N i := by
    rcases mem_union.mp ht with h | h
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  have hfit : ∀ t ∈ S, ∃ l, t ∈ Scheme53.eligible N l := by
    intro t ht
    obtain ⟨i,hi,hm⟩ := key t ht
    exact ⟨[0,i],BM06.eligible hn hi hm⟩
  rw [error,error,← sum_union (separate N),show (3:ℝ) = 1 + 2 by norm_num]
  refine BM17.mixed_abs_sum (D := BE07.radius N) hn hfit ?_ false (by norm_num)
    (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  intro t ht
  obtain ⟨i,hi,hm⟩ := key t ht
  exact BM15.support hn hi hm

private theorem first (hn : threshold ≤ N) (he : Even N) :
    0.28458225819 * H N - error N 1 ≤ block N 1 := by
  have hu := (Rat.cast_le (K := ℝ)).mpr numerics.1
  push_cast at hu
  have hm := main_lower hn he (by decide : 1 ≤ 1) (by decide)
    (by norm_num : (0:ℝ) ≤ 0.28458225819) hu
  have ht := transfer hn he 1
  rw [ite_eq_right (by decide : (1:ℕ) ≠ 0),one_mul] at ht
  exact (sub_le_sub hm le_rfl).trans ht

private theorem second (hn : threshold ≤ N) (he : Even N) :
    0.24999442651 * H N - error N 2 ≤ block N 2 := by
  have hu := (Rat.cast_le (K := ℝ)).mpr numerics.2
  push_cast at hu
  have hm := main_lower hn he (by decide : 1 ≤ 2) (by decide)
    (by norm_num : (0:ℝ) ≤ 0.24999442651) hu
  have ht := transfer hn he 2
  rw [ite_eq_right (by decide : (2:ℕ) ≠ 0),one_mul] at ht
  exact (sub_le_sub hm le_rfl).trans ht

theorem explicit_one (hn : threshold ≤ N) (he : Even N) :
    0.28458225819 * H N - 3 * totalErr N ≤ block N 1 := by
  have h : 0 ≤ error N 2 := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [first hn he,joint_error hn he,h]

theorem explicit_two (hn : threshold ≤ N) (he : Even N) :
    0.24999442651 * H N - 3 * totalErr N ≤ block N 2 := by
  have h : 0 ≤ error N 1 := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [second hn he,joint_error hn he,h]

/-- Direct mixed-block estimate, charging the common distribution error only once. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.53457668470 * H N - 3 * totalErr N ≤ block N 1 + block N 2 := by
  linarith only [first hn he,second hn he,joint_error hn he]

theorem one (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.28458225818 * H N < block N 1 := by
  linarith only [explicit_one hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem two (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.24999442650 * H N < block N 2 := by
  linarith only [explicit_two hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.53457668469 * H N < block N 1 + block N 2 := by
  linarith only [explicit_lower hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- Interface to the independent combinatorial identification of the two blocks. -/
theorem mixed_of_eq (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Base60.mixed N = block N 1 + block N 2) :
    0.53457668469 * H N < Base60.mixed N := by
  rw [h]
  exact lower hn he hb

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.53457668469 * H N < block N 1 + block N 2 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact lower hn he hb

end Article169.BQ11
