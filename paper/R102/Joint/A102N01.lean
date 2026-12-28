import A101N01
import A101N17

/-! A second-factor split and two restricted Abel integrals for the original R101 layer. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A102N01
open Finset Real Tables Angle Pricing
open V04 (size)
open C86N05 (strip)
open A88N05 (region)
open A95N10 (d prod logpos term count u bill info)
open B95N20 (rate discrepancy)
open A99N02 (rank3 triples shift label weight Triple prod3)
open A101N01 (layer cost good pair box modSet sector scaled disc disc_nn factor factor_nn disc_eq)
open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
variable {N : ℕ} {t : Triple}

lemma two_levels (hn : threshold ≤ N) (ht : t ∈ layer N) (hb : size N t.2.1 < 0.2945) :
    (A101N17.word (label N t)).length = 2 := by
  have hp := A101N17.rank_mem (mem_filter.mp ht).1
  have hle := A100N14.support hn hp
  rw [A101N17.low_eq (mem_filter.mp ht).1] at hle
  apply le_antisymm hle
  have ha := A101N17.below (mem_filter.mp ht).2.2
  have hb' := A101N17.below hb
  unfold A101N17.word
  rw [(List.perm_insertionSort (· ≤ ·) _).filter _ |>.length_eq]
  simp [label,A99N02.digit,ha,hb']

lemma ln_base : log ((0.411:ℝ)/0.2945) < 0.333314211405 := by
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le
    (by norm_num : |(233/1411:ℝ)| < 1) 9)).2
  rw [show (1+(233/1411:ℝ))/(1-233/1411) = 0.411/0.2945 by norm_num] at h
  norm_num [sum_range_succ] at h
  linarith only [h]

lemma ln_step {x : ℝ} (hge : 1 ≤ x) :
    log x ≤ (x^2-1)/(2*x) := by
  have h := zero_lt_one.trans_le hge
  have h' : |(x-1)/(x+1)| < 1 := by
    rw [abs_div,abs_of_pos (show 0 < x+1 by positivity),div_lt_iff₀ (by positivity),abs_lt]
    constructor <;> linarith
  have hs := (abs_le.mp (Real.sum_range_sub_log_div_le h' 0)).2
  have ha : 0 < 1 - ((x-1)/(x+1))^2 := by
    nlinarith only [pow_lt_pow_left₀ h' (abs_nonneg _) (by decide : 2 ≠ 0),sq_abs ((x-1)/(x+1))]
  rw [show (1+(x-1)/(x+1))/(1-(x-1)/(x+1)) = x by
    have hne : 1-(x-1)/(x+1) ≠ 0 := by linarith [(abs_lt.mp h').2]
    rw [div_eq_iff hne]
    field_simp
    ring] at hs
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hge) (by positivity))] at hs
  simp only [sum_range_zero,sub_zero,mul_zero,zero_add,pow_one] at hs
  have eq : ((x-1)/(x+1)) / (1-((x-1)/(x+1))^2) = (x^2-1)/(4*x) := by
    rw [div_eq_div_iff ha.ne' (by positivity)]
    field_simp
    ring
  rw [eq] at hs
  exact (show log x ≤ 2*((x^2-1)/(4*x)) by linarith only [hs]).trans_eq (by ring)

lemma ln_up {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 29/411) :
    log (1+y) ≤ y - 0.467*y^2 := by
  refine (ln_step (by linarith : 1 ≤ 1+y)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg y),sq_nonneg y]

lemma ln_down {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 29/589) :
    -log (1-y) ≤ y + 0.526*y^2 := by
  have hp : 0 < 1-y := by linarith
  rw [← log_inv]
  refine (ln_step ((one_le_inv₀ hp).mpr (by linarith))).trans ?_
  rw [div_le_iff₀ (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg y),sq_nonneg y]

def gate (j : Bool) (x : ℝ) := if j then 0.2945 else x
def linear (j : Bool) : ℝ := if j then 10.53294 else 30.32471
def quad (j : Bool) : ℝ := if j then 15.89 else 50
def g (j : Bool) (x : ℝ) :=
  1.131797 + linear j * (0.2945-x) + quad j * (0.2945-x)^2
def G (j : Bool) (x : ℝ) :=
  1.131797*x - (linear j/2)*(0.2945-x)^2 - (quad j/3)*(0.2945-x)^3

theorem major (j : Bool) {x : ℝ} (ha : 0.28 ≤ x) (hb : x ≤ 0.2945) :
    A101N01.factor x * (log ((1-x-gate j x)/gate j x) + 1/10^36) ≤ x * g j x := by
  let z := 0.2945-x
  have hz : 0 ≤ z := sub_nonneg.mpr hb
  have hz' : z ≤ 0.0145 := by unfold z; linarith
  have h3 := mul_le_mul_of_nonneg_right hz' (sq_nonneg z)
  have h2 := sq_nonneg z
  have hp : 0 < x := by linarith
  have hh : 0 < 1-z*2000/589 := by linarith
  cases j
  · have eq : (1-x-gate false x)/gate false x =
        (0.411/0.2945)*(1+z*2000/411)/(1-z*2000/589) := by
      simp only [gate,Bool.false_eq_true,ite_false]
      rw [div_eq_div_iff hp.ne' hh.ne']
      unfold z
      ring
    rw [eq,log_div (by positivity) hh.ne',log_mul (by positivity) (by positivity)]
    have up := ln_up (by positivity : 0 ≤ z*2000/411) (by linarith)
    have dn := ln_down (by positivity : 0 ≤ z*2000/589) (by linarith)
    have h := add_le_add (add_le_add ln_base.le up) dn
    rw [sub_eq_add_neg (log _ + log _)]
    refine (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (factor_nn ha)).trans ?_
    simp only [g,linear,quad,Bool.false_eq_true,ite_false,A101N01.factor]
    unfold z at *
    linarith only [h3,h2,hz]
  · have eq : (1-x-gate true x)/gate true x =
        (0.411/0.2945)*(1+z*1000/411) := by
      simp only [gate,ite_true]
      unfold z
      ring
    rw [eq,log_mul (by positivity) (by positivity)]
    have up := ln_up (by positivity : 0 ≤ z*1000/411) (by linarith)
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ln_base.le up) le_rfl)
      (factor_nn ha)).trans ?_
    simp only [g,linear,quad,ite_true,A101N01.factor]
    unfold z at *
    linarith only [h3,h2,hz]

variable {l : ℝ} {j : Bool}

def band (N : ℕ) (l : ℝ) (j : Bool) := (layer N).filter fun t =>
  l ≤ size N t.1 ∧ gate j (size N t.1) ≤ size N t.2.1

def window (N : ℕ) (l : ℝ) (j : Bool) :=
  ((strip N l 0.2945) ×ˢ (strip N 0.28 0.44)).filter fun z =>
    gate j (size N z.1) ≤ size N z.2 ∧ size N z.1 + size N z.2 + gate j (size N z.1) ≤ 1

def mods (N : ℕ) (l : ℝ) (j : Bool) := modSet N ∩ (window N l j).image prod
def cells (N : ℕ) (l : ℝ) (j : Bool) := region (mods N l j) (A95N10.P N) N

lemma gate_bounds (j : Bool) {x : ℝ} (hb : x ≤ 0.2945) :
    x ≤ gate j x ∧ gate j x ≤ 0.2945 := by cases j <;> simp [gate,hb]

lemma restrict_pair (hn : threshold ≤ N) (ht : t ∈ good N) (hb : t ∈ band N l j) :
    pair t ⊆ cells N l j := by
  obtain ⟨a,b,c⟩ := t
  have hs := (A101N01.project hn ht).1
  obtain ⟨ht,hl,hy⟩ := mem_filter.mp hb
  obtain ⟨ht,ha,hu⟩ := mem_filter.mp ht
  change l ≤ size N a at hl
  change gate j (size N a) ≤ size N b at hy
  change 0.28 ≤ size N a at ha
  change size N a < 0.2945 at hu
  obtain ⟨hab,hbc,hmax⟩ := A101N01.sizes hn ht
  obtain ⟨pa,hp⟩ := mem_product.mp (mem_filter.mp ht).1
  obtain ⟨pb,pc⟩ := mem_product.mp hp
  have aux {q r : ℕ} (pq : q ∈ primes N) (hg : gate j (size N a) ≤ size N q)
      (hh : size N a + size N q + gate j (size N a) ≤ 1)
      (hx : (a*q,r) ∈ pair (a,b,c)) : (a*q,r) ∈ cells N l j := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hs hx)
    obtain ⟨h₃,h₄⟩ := mem_product.mp h₁
    have hx' := (gate_bounds j hu.le).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨h₃,mem_image.mpr
      ⟨(a,q),mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨pa,hl,hu.le⟩,
        mem_filter.mpr ⟨pq,(ha.trans hx').trans hg,by linarith⟩⟩,hg,hh⟩,rfl⟩⟩,h₄⟩,h₂⟩
  exact insert_subset (aux pb hy (by linarith) (mem_insert_self _ _))
    (singleton_subset_iff.mpr (aux pc (hy.trans hbc) (by linarith)
      (mem_insert_of_mem (mem_singleton_self _))))

def integral (l : ℝ) (j : Bool) :=
  G j 0.2945 - G j l + Article169.A94N20.eps * g j l

theorem volume (hn : threshold ≤ N) (ha : 0.28 ≤ l) (hb : l ≤ 0.2945) (j : Bool) :
    (∑ s ∈ mods N l j, disc N s * ((1:ℝ)/s)) ≤ integral l j := by
  have h := Article169.A94N20.fall hn ((by norm_num : (0.087:ℝ) ≤ 0.28).trans ha)
    hb (g j) (G j) (by norm_num [g]) (by
      intro x y _ hxy hy
      have hv : 0 ≤ 0.2945-y := by linarith
      have hd := sub_nonneg.mpr hxy
      cases j <;> simp only [g,G,linear,quad,Bool.false_eq_true,ite_false,ite_true] <;>
        constructor
      · linarith only [hd,mul_nonneg hv hd,sq_nonneg (y-x)]
      · linarith only [sq_nonneg (y-x),mul_nonneg hv (sq_nonneg (y-x)),pow_nonneg hd 3]
      · linarith only [hd,mul_nonneg hv hd,sq_nonneg (y-x)]
      · linarith only [sq_nonneg (y-x),mul_nonneg hv (sq_nonneg (y-x)),pow_nonneg hd 3])
  have sub : mods N l j ⊆ (window N l j).image prod := inter_subset_right
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => mul_nonneg (disc_nn _ _) (by positivity))) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => mul_nonneg (disc_nn _ _) (by positivity))) ?_
  refine le_trans ?_ h
  unfold window
  rw [sum_filter,sum_product]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hp₁,hp₂⟩ := mem_filter.mp hp
  have hp' := ha.trans hp₁
  let x := size N p
  let t := gate j x
  let T := (strip N 0.28 0.44).filter fun q => t ≤ size N q ∧ x + size N q + t ≤ 1
  have ht : T ⊆ strip N t (1-x-t) := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,h1,by linarith⟩
  have hx : x ≤ t ∧ t ≤ 0.2945 := gate_bounds j hp₂
  have hy : t ≤ 1-x-t := by change x ≤ 0.2945 at hp₂; linarith
  have hrec := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) ht
    (fun _ _ _ => by positivity)).trans (B95N20.reciprocal hn
    (((by norm_num [d] : d ≤ 0.28).trans hp').trans hx.1) hy)
  have hf := factor_nn hp'
  have hh := (mul_le_mul_of_nonneg_left hrec hf).trans (major j hp' hp₂)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
  · rw [mul_sum,mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q hq => ?_
    simp only [prod]
    split
    next hq' =>
      rw [disc_eq hn (mem_filter.mp hp).2 (mem_filter.mp (mem_filter.mp hq).1).2 hp' hp₂
        (hx.1.trans hq'.1)]
      simp only [Nat.cast_mul,one_div,mul_inv]
      exact le_of_eq (by ring)
    · exact le_rfl
  · unfold C86N05.W
    ring

def slopeCap : ℝ := (1.00000000000000000000000000000000001:ℝ)

lemma estimate (hn : threshold ≤ N) (he : Even N) (ha : 0.28 ≤ l) (hb : l ≤ 0.2945)
    (j : Bool) :
    (∑ x ∈ cells N l j, scaled N x) ≤
    (A94N20.coeff * slopeCap * integral l j + 1/10^241) * H N := by
  have sub : mods N l j ⊆ A95N10.S N := inter_subset_left.trans inter_subset_left
  let T := (mods N l j).filter fun s => 0 ≤ discrepancy N s
  have h : (∑ s ∈ mods N l j, disc N s * u N s * discrepancy N s) ≤
      ∑ s ∈ T, discrepancy N s := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun s hs => ?_
    have hi := info hn (sub hs)
    split
    · exact mul_le_of_le_one_left (by assumption)
        ((mul_le_of_le_one_left (B95N20.dp.le.trans hi.2.2.1) (min_le_left _ _)).trans hi.2.2.2)
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (disc_nn _ _) (B95N20.dp.le.trans hi.2.2.1)) (le_of_not_ge (by assumption))
  have ht := h.trans (B95N20.transfer hn he ((filter_subset _ _).trans sub))
  unfold discrepancy at ht
  simp only [mul_sub,mul_left_comm (disc N _ * u N _) (rate N),sum_sub_distrib,← mul_sum] at ht
  have eq : (∑ x ∈ cells N l j, scaled N x) = ∑ s ∈ mods N l j, disc N s * u N s * bill N s := by
    have hf : ∑ s ∈ mods N l j, ∑ x ∈ region {s} (A95N10.P N) N, scaled N x =
        ∑ x ∈ cells N l j, scaled N x := by
      simpa [cells] using Clip94.fibers N (mods N l j) (A95N10.P N) (fun _ => True) (scaled N)
    rw [← hf]
    refine sum_congr rfl fun s _ => ?_
    rw [bill,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [scaled,A95N10.term,← mul_assoc,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  have hl := logpos hn
  have hv := volume hn ha hb j
  have hi : 0 ≤ integral l j := (sum_nonneg fun _ _ => mul_nonneg
    (disc_nn _ _) (by positivity)).trans hv
  have hu : 0 < slopeCap := by norm_num [slopeCap]
  have hc : (∑ s ∈ mods N l j, disc N s * u N s * count N s) ≤
      (slopeCap * (N:ℝ) / log N) * integral l j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [mul_assoc,mul_left_comm (slopeCap * (N:ℝ) / log N)]
    exact mul_le_mul_of_nonneg_left (A95N10.row hn (sub hs)) (disc_nn _ _)
  have hm : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  have hm' := mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (A94N20.densitySave_nn hn he)).trans_eq hm)
    (mul_nonneg hu.le hi)
  rw [eq]
  rw [mul_div_assoc] at hc
  linarith only [ht,hm',mul_le_mul_of_nonneg_left hc (B95N20.rate_nn hn he)]

def bound (l : ℝ) (j : Bool) :=
  (A94N20.coeff * slopeCap * integral l j + 1/10^241) / 0.7055 + 1/10^150

theorem band_count (hn : threshold ≤ N) (he : Even N) (ha : 0.28 ≤ l) (hb : l ≤ 0.2945)
    (j : Bool) : ((band N l j).card:ℝ) ≤ bound l j * H N := by
  let T := band N l j ∩ good N
  have hd : (↑T : Set Triple).PairwiseDisjoint pair :=
    (A101N01.pair_disjoint N).subset (fun _ ht => (mem_inter.mp ht).2)
  have hs : T.biUnion pair ⊆ cells N l j := by
    intro x hx
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp hx
    exact restrict_pair hn (mem_inter.mp ht).2 (mem_inter.mp ht).1 h
  have h := sum_le_sum (s:=T) fun t ht => (A101N01.project hn (mem_inter.mp ht).2).2
  rw [← sum_biUnion hd,sum_const,nsmul_eq_mul] at h
  have hu : (∑ x ∈ T.biUnion pair, scaled N x) ≤ ∑ x ∈ cells N l j, scaled N x := by
    refine sum_le_sum_of_subset_of_nonneg hs ?_
    intro x hx _
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    obtain ⟨hs,hc⟩ := mem_product.mp h
    have ht : x.1 ∈ A95N10.S N := (mem_inter.mp (mem_inter.mp hs).1).1
    exact mul_nonneg (disc_nn _ _)
      (A95N10.nn hn (mem_filter.mpr ⟨mem_product.mpr ⟨ht,hc⟩,hx⟩))
  have hc : (band N l j).card ≤ (layer N \ good N).card + T.card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro t ht
    by_cases h : t ∈ good N
    · exact mem_union_right _ (mem_inter.mpr ⟨ht,h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp ht).1,h⟩)
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add] at hc'
  unfold bound
  rw [show (0.7055:ℝ) = 1411/2000 by norm_num,div_div_eq_mul_div]
  linarith only [h,hu,hc',estimate hn he ha hb j,A101N01.discarded hn]

/-- Exact transition into the final, zero-price slot of the tariff. -/
def boundary : ℝ := 514960256 / 1838400000

lemma charged (ht : t ∈ layer N) (hx : size N t.1 < boundary) :
    0.7924528 ≤ A101N17.tariff (label N t) := by
  have h : A101N17.tagged (label N t) 19 := by
    refine ⟨18,by decide,Or.inl (mem_filter.mpr ⟨by decide,?_⟩)⟩
    have ha := (mem_filter.mp ht).2.1
    change A99N02.inside N 18 t.1
    unfold A99N02.inside
    rw [show Pricing.cuts.getD 18 0 = 514048237 by decide +kernel,
      show Pricing.cuts.getD (18+1) 0 = 514960256 by decide +kernel]
    norm_num only [Nat.cast_ofNat]
    exact ⟨(by norm_num : (514048237:ℝ)/1838400000 ≤ 0.28).trans ha,hx.trans_le (by norm_num [boundary])⟩
  exact (by norm_num : (0.7924528:ℝ) ≤ (↑(7924528:ℕ):ℝ) / 10^7).trans
    (A101N17.tariff_min (u:=7924528) h (by decide) (by decide +kernel))

lemma price (hn : threshold ≤ N) (ht : t ∈ layer N) :
    weight (label N t) ≤ 10.8679246 +
      (if t ∈ band N boundary false then (0.7924528:ℝ) else 0) +
      (if t ∈ band N 0.28 true then (3.1698113:ℝ) else 0) := by
  have hu : t ∈ A101N17.rest N := mem_sdiff.mpr
    ⟨(mem_filter.mp ht).1,disjoint_left.mp (A101N01.disjoint N) ht⟩
  obtain ⟨ht',ha,_⟩ := mem_filter.mp ht
  have hab : size N t.1 ≤ size N t.2.1 := by
    obtain ⟨a,b,c⟩ := t
    exact (A101N01.sizes hn ht').1
  have hq : t ∈ band N boundary false ↔ boundary ≤ size N t.1 := by
    simp [band,gate,ht,hab]
  have hr : t ∈ band N 0.28 true ↔ 0.2945 ≤ size N t.2.1 := by
    simp [band,gate,ht,ha]
  rw [if_congr hq rfl rfl,if_congr hr rfl rfl]
  obtain ⟨h₁,h₂,_⟩ := A101N17.cap hn hu
  by_cases hx : boundary ≤ size N t.1
  · rw [ite_eq_left hx]
    split
    · linarith only [h₁]
    next hy => linarith only [h₂ (two_levels hn ht (lt_of_not_ge hy))]
  have hc := charged ht (lt_of_not_ge hx)
  obtain ⟨_,_,_,_,hm,hd,_⟩ := A101N17.classify hn hu
  rw [ite_eq_right hx,A101N17.price ht',A101N17.amount]
  split
  · have h := Nat.cast_le (α:=ℝ) |>.mpr hm
    norm_num only [Nat.cast_ofNat] at h
    exact max_le (by linarith only [h,hc]) (by norm_num)
  next hy =>
    have h := Nat.cast_le (α:=ℝ) |>.mpr (hd (two_levels hn ht (lt_of_not_ge hy)))
    norm_num only [Nat.cast_ofNat] at h
    exact max_le (by linarith only [h,hc]) (by norm_num)

lemma ledger (hn : threshold ≤ N) :
    cost N ≤ (band N 0.28 false).card * (10.8679246:ℝ) +
      (band N boundary false).card * (0.7924528:ℝ) +
      (band N 0.28 true).card * (3.1698113:ℝ) := by
  have eq : band N 0.28 false = layer N := by
    apply filter_true_of_mem
    rintro ⟨a,b,c⟩ ht
    obtain ⟨ht,ha,_⟩ := mem_filter.mp ht
    exact ⟨ha,(A101N01.sizes hn ht).1⟩
  have h := sum_le_sum (s:=layer N) fun t ht => price hn ht
  have sub (l : ℝ) (j : Bool) : layer N ∩ band N l j = band N l j :=
    inter_eq_right.mpr (filter_subset _ _)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,sub,sub,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  rw [eq]
  exact h

theorem layer_count (hn : threshold ≤ N) (he : Even N) :
    ((layer N).card:ℝ) ≤ 0.222817883 * H N := by
  have eq : band N 0.28 false = layer N := by
    apply filter_true_of_mem
    rintro ⟨a,b,c⟩ ht
    obtain ⟨ht,ha,_⟩ := mem_filter.mp ht
    exact ⟨ha,(A101N01.sizes hn ht).1⟩
  rw [← eq]
  exact (band_count hn he le_rfl (by norm_num) false).trans
    (mul_le_mul_of_nonneg_right (by
      norm_num [bound,integral,G,g,linear,quad,slopeCap,A94N20.coeff,
        A94N20.massCap,A94N20.excCap,Article169.A94N20.eps]) (P13.hpos (above hn)).le)

theorem numeric :
    bound 0.28 false * 10.8679246 + bound boundary false * 0.7924528 +
      bound 0.28 true * 3.1698113 < 3.226791321 := by
  norm_num [bound,boundary,integral,G,g,linear,quad,slopeCap,A94N20.coeff,
    A94N20.massCap,A94N20.excCap,Article169.A94N20.eps]

theorem cost_bound (hn : threshold ≤ N) (he : Even N) :
    cost N < 3.226791321 * H N := by
  have h1 := band_count hn he le_rfl (by norm_num) false
  have h2 := band_count hn he (by norm_num [boundary] : 0.28 ≤ boundary)
    (by norm_num [boundary]) false
  have h3 := band_count hn he le_rfl (by norm_num) true
  linarith only [ledger hn,h1,h2,h3,mul_lt_mul_of_pos_right numeric (P13.hpos (above hn))]

theorem actual_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ layer N, weight (label N t)) ≤ 3.226791321 * H N := (cost_bound hn he).le

theorem remainder_bound (hn : threshold ≤ N) (he : Even N) :
    A100N02.remainder N ≤ A101N01.rest N + 3.226791321 * H N := by
  rw [A101N01.split]
  exact add_le_add le_rfl (cost_bound hn he).le

theorem rank_bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 ≤ A101N01.rest N + 7.769901501 * H N := by
  linarith only [High100.reduced_bound hn he,remainder_bound hn he]

#print axioms two_levels
#print axioms major
#print axioms volume
#print axioms estimate
#print axioms band_count
#print axioms price
#print axioms ledger
#print axioms layer_count
#print axioms numeric
#print axioms cost_bound
#print axioms actual_bound
#print axioms remainder_bound
#print axioms rank_bound

/-! Improved integral with the exact ratio 0.7055 / (1 - x).
The band, projection sets, tariff bounds and ledger above are unchanged. -/
lemma ln_odd {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    log ((1+t)/(1-t)) ≤ 2*t + 2*t^3/3 + 2*t^5/(1-t^2) := by
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le
    (by rwa [abs_of_nonneg ht] : |t| < 1) 2)).2
  rw [abs_of_nonneg ht] at h
  norm_num [sum_range_succ] at h
  rw [mul_div_assoc (2:ℝ) (t^5)]
  linarith only [h]

lemma ln_up_sharp {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 29/411) :
    log (1+y) ≤ y - y^2/2 + y^3/3 - 0.23*y^4 := by
  have ht : y/(2+y) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have h := ln_odd (by positivity) ht
  rw [show (1+y/(2+y))/(1-y/(2+y)) = 1+y by
    rw [div_eq_iff (by linarith : 1-y/(2+y) ≠ 0)]
    field_simp
    ring] at h
  refine h.trans ?_
  rw [show 1-(y/(2+y))^2 = 4*(1+y)/(2+y)^2 by field_simp; ring]
  field_simp
  have k (i : ℕ) := mul_le_mul_of_nonneg_right hu (pow_nonneg hy i)
  linarith only [k 4,k 5,k 6,k 7,pow_nonneg hy 4]

lemma ln_down_sharp {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 29/589) :
    -log (1-y) ≤ y + y^2/2 + y^3/3 + 0.265*y^4 := by
  have hp : 0 < 1-y := by linarith
  have hp' : 0 < 2-y := by linarith
  have ht : y/(2-y) < 1 := (div_lt_iff₀ hp').mpr (by linarith)
  have h := ln_odd (div_nonneg hy hp'.le) ht
  rw [show (1+y/(2-y))/(1-y/(2-y)) = (1-y)⁻¹ by
    rw [div_eq_iff (by linarith : 1-y/(2-y) ≠ 0)]
    field_simp
    ring, log_inv] at h
  refine h.trans ?_
  rw [show 1-(y/(2-y))^2 = 4*(1-y)/(2-y)^2 by field_simp; ring]
  field_simp
  have k (i : ℕ) := mul_le_mul_of_nonneg_right hu (pow_nonneg hy i)
  linarith only [k 4,k 6,pow_nonneg hy 4,pow_nonneg hy 6,pow_nonneg hy 8]

def linear_sharp (j : Bool) : ℝ := if j then 10.500632 else 30.2924
def quad_sharp (j : Bool) : ℝ := if j then 16.1684 else 44.74263
def cubic (j : Bool) : ℝ := if j then 98.827 else 409.044
def fourth (j : Bool) : ℝ := if j then 261 else 758
def g_sharp (j : Bool) (x : ℝ) :=
  1.131796983 + linear_sharp j * (0.2945-x) + quad_sharp j * (0.2945-x)^2 +
    cubic j * (0.2945-x)^3 + fourth j * (0.2945-x)^4
def G_sharp (j : Bool) (x : ℝ) :=
  1.131796983*x - (linear_sharp j/2)*(0.2945-x)^2 - (quad_sharp j/3)*(0.2945-x)^3 -
    (cubic j/4)*(0.2945-x)^4 - (fourth j/5)*(0.2945-x)^5

def ratio (x : ℝ) := 0.7055/(1-x)
def disc_sharp (N s : ℕ) := min 1 (max 0 (ratio (size N s.minFac)))
def scaled_sharp (N : ℕ) (x : ℕ × ℕ) := disc_sharp N x.1 * term N x
lemma disc_nn_sharp (N s : ℕ) : 0 ≤ disc_sharp N s := le_min zero_le_one (le_max_left _ _)
lemma ratio_nn {x : ℝ} (hb : x ≤ 0.2945) : 0 ≤ ratio x :=
  div_nonneg (by norm_num) (by linarith)

lemma disc_eq_sharp (hn : threshold ≤ N) {a b : ℕ} (pa : a.Prime) (pb : b.Prime)
    (hu : size N a ≤ 0.2945) (hab : size N a ≤ size N b) :
    disc_sharp N (a*b) = ratio (size N a) := by
  have le : a ≤ b := Nat.cast_le (α:=ℝ) |>.mp ((log_le_log_iff (Nat.cast_pos.mpr pa.pos)
    (Nat.cast_pos.mpr pb.pos)).mp ((div_le_div_iff_of_pos_right (logpos hn)).mp hab))
  have h1 : 1 < a*b := pa.one_lt.trans_le (Nat.le_mul_of_pos_right a pb.pos)
  have pm := Nat.minFac_prime h1.ne'
  have hm : (a*b).minFac = a := by
    have up := Nat.minFac_le_of_dvd pa.two_le (dvd_mul_right a b)
    rcases pm.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · exact (Nat.prime_dvd_prime_iff_eq pm pa).mp h
    have e := (Nat.prime_dvd_prime_iff_eq pm pb).mp h
    omega
  rw [disc_sharp,hm,max_eq_right (ratio_nn hu),min_eq_right]
  exact (div_le_iff₀ (by linarith : 0 < 1-size N a)).mpr (by linarith)

theorem major_sharp (j : Bool) {x : ℝ} (ha : 0.28 ≤ x) (hb : x ≤ 0.2945) :
    ratio x * (log ((1-x-gate j x)/gate j x) + 1/10^36) ≤ x * g_sharp j x := by
  let z := 0.2945-x
  have hz : 0 ≤ z := sub_nonneg.mpr hb
  have hz' : z ≤ 0.0145 := by unfold z; linarith
  have h3 := mul_le_mul_of_nonneg_right hz' (sq_nonneg z)
  have h2 := sq_nonneg z
  have hp : 0 < x := by linarith
  have hh : 0 < 1-z*2000/589 := by linarith
  cases j
  · have eq : (1-x-gate false x)/gate false x =
        (0.411/0.2945)*(1+z*2000/411)/(1-z*2000/589) := by
      simp only [gate,Bool.false_eq_true,ite_false]
      rw [div_eq_div_iff hp.ne' hh.ne']
      unfold z
      ring
    rw [eq,log_div (by positivity) hh.ne',log_mul (by positivity) (by positivity)]
    have up := ln_up_sharp (by positivity : 0 ≤ z*2000/411) (by linarith)
    have dn := ln_down_sharp (by positivity : 0 ≤ z*2000/589) (by linarith)
    have h := add_le_add (add_le_add ln_base.le up) dn
    rw [sub_eq_add_neg (log _ + log _)]
    refine (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (ratio_nn hb)).trans ?_
    rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 1-x)]
    simp only [g_sharp,linear_sharp,quad_sharp,cubic,fourth,Bool.false_eq_true,ite_false]
    have h4 := pow_nonneg hz 4
    have h5 := mul_le_mul_of_nonneg_right hz' h4
    have h6 := mul_le_mul_of_nonneg_right hz' (pow_nonneg hz 5)
    have h3' := pow_nonneg hz 3
    unfold z at *
    linarith only [h6,h5,h4,h3',h2,hz]
  · have eq : (1-x-gate true x)/gate true x =
        (0.411/0.2945)*(1+z*1000/411) := by
      simp only [gate,ite_true]
      unfold z
      ring
    rw [eq,log_mul (by positivity) (by positivity)]
    have up := ln_up_sharp (by positivity : 0 ≤ z*1000/411) (by linarith)
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ln_base.le up) le_rfl)
      (ratio_nn hb)).trans ?_
    rw [ratio,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < 1-x)]
    simp only [g_sharp,linear_sharp,quad_sharp,cubic,fourth,ite_true]
    have h4 := pow_nonneg hz 4
    have h5 := mul_le_mul_of_nonneg_right hz' h4
    have h6 := mul_le_mul_of_nonneg_right hz' (pow_nonneg hz 5)
    have h3' := pow_nonneg hz 3
    unfold z at *
    linarith only [h6,h5,h4,h3',h2,hz]

def integral_sharp (l : ℝ) (j : Bool) :=
  G_sharp j 0.2945 - G_sharp j l + Article169.A94N20.eps * g_sharp j l

theorem volume_sharp (hn : threshold ≤ N) (ha : 0.28 ≤ l) (hb : l ≤ 0.2945) (j : Bool) :
    (∑ s ∈ mods N l j, disc_sharp N s * ((1:ℝ)/s)) ≤ integral_sharp l j := by
  have h := Article169.A94N20.fall hn ((by norm_num : (0.087:ℝ) ≤ 0.28).trans ha)
    hb (g_sharp j) (G_sharp j) (by norm_num [g_sharp]) (by
      intro x y _ hxy hy
      have hv : 0 ≤ 0.2945-y := by linarith
      have hd := sub_nonneg.mpr hxy
      have m (i k : ℕ) := mul_nonneg (pow_nonneg hv i) (pow_nonneg hd k)
      cases j <;> simp only [g_sharp,G_sharp,linear_sharp,quad_sharp,cubic,fourth,Bool.false_eq_true,ite_false,ite_true] <;>
        constructor <;>
        linarith only [m 0 1,m 1 1,m 2 1,m 3 1,m 0 2,m 1 2,m 2 2,m 3 2,
          m 0 3,m 1 3,m 2 3,m 0 4,m 1 4,m 0 5])
  have sub : mods N l j ⊆ (window N l j).image prod := inter_subset_right
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => mul_nonneg (disc_nn_sharp _ _) (by positivity))) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => mul_nonneg (disc_nn_sharp _ _) (by positivity))) ?_
  refine le_trans ?_ h
  unfold window
  rw [sum_filter,sum_product]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hp₁,hp₂⟩ := mem_filter.mp hp
  have hp' := ha.trans hp₁
  let x := size N p
  let t := gate j x
  let T := (strip N 0.28 0.44).filter fun q => t ≤ size N q ∧ x + size N q + t ≤ 1
  have ht : T ⊆ strip N t (1-x-t) := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,h1,by linarith⟩
  have hx : x ≤ t ∧ t ≤ 0.2945 := gate_bounds j hp₂
  have hy : t ≤ 1-x-t := by change x ≤ 0.2945 at hp₂; linarith
  have hrec := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) ht
    (fun _ _ _ => by positivity)).trans (B95N20.reciprocal hn
    (((by norm_num [d] : d ≤ 0.28).trans hp').trans hx.1) hy)
  have hf := ratio_nn hp₂
  have hh := (mul_le_mul_of_nonneg_left hrec hf).trans (major_sharp j hp' hp₂)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
  · rw [mul_sum,mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q hq => ?_
    simp only [prod]
    split
    next hq' =>
      rw [disc_eq_sharp hn (mem_filter.mp hp).2 (mem_filter.mp (mem_filter.mp hq).1).2 hp₂
        (hx.1.trans hq'.1)]
      simp only [Nat.cast_mul,one_div,mul_inv]
      exact le_of_eq (by ring)
    · exact le_rfl
  · unfold C86N05.W
    ring

lemma exact_pair (hn : threshold ≤ N) (ht : t ∈ good N) :
    0.7055 ≤ ∑ x ∈ pair t, scaled_sharp N x := by
  obtain ⟨a,b,c⟩ := t
  have hs := (A101N01.project hn ht).1
  have hm := A101N01.switched hn ht
  change a*b*c ∈ B95N20.triples N at hm
  obtain ⟨h,ha,hu⟩ := mem_filter.mp (mem_filter.mp ht).1
  change 0.28 ≤ size N a at ha
  change size N a < 0.2945 at hu
  obtain ⟨hab,hbc,hmax⟩ := A101N01.sizes hn h
  obtain ⟨hp,h₁,h₂,_⟩ := mem_filter.mp h
  change a < b at h₁
  change b < c at h₂
  obtain ⟨pa,hp⟩ := mem_product.mp hp
  obtain ⟨pb,pc⟩ := mem_product.mp hp
  have xa : a ∈ A95N10.P N := mem_filter.mpr ⟨pa,by unfold d; linarith,
    by unfold A95N10.top d; linarith⟩
  have xb : b ∈ A95N10.P N := (mem_product.mp (mem_filter.mp
    (hs (show (a*c,b) ∈ pair (a,b,c) from mem_insert_of_mem (mem_singleton_self _)))).1).2
  have xc : c ∈ A95N10.P N := (mem_product.mp (mem_filter.mp
    (hs (show (a*b,c) ∈ pair (a,b,c) from mem_insert_self _ _))).1).2
  have k₁ := (B95N20.split_one hn hm xa xb xc h₁.ne rfl hmax).2
  have k₂ := (B95N20.split_one hn hm xa xc xb (h₁.trans h₂).ne
    (by ring) (by linarith only [hmax])).2
  change 0.7055 ≤ ∑ x ∈ ({(a*b,c),(a*c,b)} : Finset (ℕ × ℕ)), scaled_sharp N x
  rw [sum_insert (by simp [Ne.symm h₂.ne]),sum_singleton]
  change 0.7055 ≤ disc_sharp N (a*b) * term N (a*b,c) + disc_sharp N (a*c) * term N (a*c,b)
  rw [disc_eq_sharp hn (mem_filter.mp pa).2 (mem_filter.mp pb).2 hu.le hab,
    disc_eq_sharp hn (mem_filter.mp pa).2 (mem_filter.mp pc).2 hu.le (hab.trans hbc),← mul_add]
  have heq : ratio (size N a) * (1-size N a) = 0.7055 :=
    div_mul_cancel₀ _ (by linarith : 1-size N a ≠ 0)
  exact heq.symm.trans_le (mul_le_mul_of_nonneg_left
    (by linarith only [k₁,k₂,hmax]) (ratio_nn hu.le))

lemma estimate_sharp (hn : threshold ≤ N) (he : Even N) (ha : 0.28 ≤ l) (hb : l ≤ 0.2945)
    (j : Bool) :
    (∑ x ∈ cells N l j, scaled_sharp N x) ≤
    (A94N20.coeff * slopeCap * integral_sharp l j + 1/10^241) * H N := by
  have sub : mods N l j ⊆ A95N10.S N := inter_subset_left.trans inter_subset_left
  let T := (mods N l j).filter fun s => 0 ≤ discrepancy N s
  have h : (∑ s ∈ mods N l j, disc_sharp N s * u N s * discrepancy N s) ≤
      ∑ s ∈ T, discrepancy N s := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun s hs => ?_
    have hi := info hn (sub hs)
    split
    · exact mul_le_of_le_one_left (by assumption)
        ((mul_le_of_le_one_left (B95N20.dp.le.trans hi.2.2.1) (min_le_left _ _)).trans hi.2.2.2)
    · exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (disc_nn_sharp _ _) (B95N20.dp.le.trans hi.2.2.1)) (le_of_not_ge (by assumption))
  have ht := h.trans (B95N20.transfer hn he ((filter_subset _ _).trans sub))
  unfold discrepancy at ht
  simp only [mul_sub,mul_left_comm (disc_sharp N _ * u N _) (rate N),sum_sub_distrib,← mul_sum] at ht
  have eq : (∑ x ∈ cells N l j, scaled_sharp N x) = ∑ s ∈ mods N l j, disc_sharp N s * u N s * bill N s := by
    have hf : ∑ s ∈ mods N l j, ∑ x ∈ region {s} (A95N10.P N) N, scaled_sharp N x =
        ∑ x ∈ cells N l j, scaled_sharp N x := by
      simpa [cells] using Clip94.fibers N (mods N l j) (A95N10.P N) (fun _ => True) (scaled_sharp N)
    rw [← hf]
    refine sum_congr rfl fun s _ => ?_
    rw [bill,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [scaled_sharp,A95N10.term,← mul_assoc,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  have hl := logpos hn
  have hv := volume_sharp hn ha hb j
  have hi : 0 ≤ integral_sharp l j := (sum_nonneg fun _ _ => mul_nonneg
    (disc_nn_sharp _ _) (by positivity)).trans hv
  have hu : 0 < slopeCap := by norm_num [slopeCap]
  have hc : (∑ s ∈ mods N l j, disc_sharp N s * u N s * count N s) ≤
      (slopeCap * (N:ℝ) / log N) * integral_sharp l j := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [mul_assoc,mul_left_comm (slopeCap * (N:ℝ) / log N)]
    exact mul_le_mul_of_nonneg_left (A95N10.row hn (sub hs)) (disc_nn_sharp _ _)
  have hm : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  have hm' := mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (A94N20.densitySave_nn hn he)).trans_eq hm)
    (mul_nonneg hu.le hi)
  rw [eq]
  rw [mul_div_assoc] at hc
  linarith only [ht,hm',mul_le_mul_of_nonneg_left hc (B95N20.rate_nn hn he)]

def bound_sharp (l : ℝ) (j : Bool) :=
  (A94N20.coeff * slopeCap * integral_sharp l j + 1/10^241) / 0.7055 + 1/10^150

theorem band_count_sharp (hn : threshold ≤ N) (he : Even N) (ha : 0.28 ≤ l) (hb : l ≤ 0.2945)
    (j : Bool) : ((band N l j).card:ℝ) ≤ bound_sharp l j * H N := by
  let T := band N l j ∩ good N
  have hd : (↑T : Set Triple).PairwiseDisjoint pair :=
    (A101N01.pair_disjoint N).subset (fun _ ht => (mem_inter.mp ht).2)
  have hs : T.biUnion pair ⊆ cells N l j := by
    intro x hx
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp hx
    exact restrict_pair hn (mem_inter.mp ht).2 (mem_inter.mp ht).1 h
  have h := sum_le_sum (s:=T) fun t ht => exact_pair hn (mem_inter.mp ht).2
  rw [← sum_biUnion hd,sum_const,nsmul_eq_mul] at h
  have hu : (∑ x ∈ T.biUnion pair, scaled_sharp N x) ≤ ∑ x ∈ cells N l j, scaled_sharp N x := by
    refine sum_le_sum_of_subset_of_nonneg hs ?_
    intro x hx _
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    obtain ⟨hs,hc⟩ := mem_product.mp h
    have ht : x.1 ∈ A95N10.S N := (mem_inter.mp (mem_inter.mp hs).1).1
    exact mul_nonneg (disc_nn_sharp _ _)
      (A95N10.nn hn (mem_filter.mpr ⟨mem_product.mpr ⟨ht,hc⟩,hx⟩))
  have hc : (band N l j).card ≤ (layer N \ good N).card + T.card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro t ht
    by_cases h : t ∈ good N
    · exact mem_union_right _ (mem_inter.mpr ⟨ht,h⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp ht).1,h⟩)
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add] at hc'
  unfold bound_sharp
  rw [show (0.7055:ℝ) = 1411/2000 by norm_num,div_div_eq_mul_div]
  linarith only [h,hu,hc',estimate_sharp hn he ha hb j,A101N01.discarded hn]

theorem layer_count_sharp (hn : threshold ≤ N) (he : Even N) :
    ((layer N).card:ℝ) ≤ 0.222771145 * H N := by
  have eq : band N 0.28 false = layer N := by
    apply filter_true_of_mem
    rintro ⟨a,b,c⟩ ht
    obtain ⟨ht,ha,_⟩ := mem_filter.mp ht
    exact ⟨ha,(A101N01.sizes hn ht).1⟩
  rw [← eq]
  exact (band_count_sharp hn he le_rfl (by norm_num) false).trans
    (mul_le_mul_of_nonneg_right (by
      norm_num [bound_sharp,integral_sharp,G_sharp,g_sharp,linear_sharp,quad_sharp,cubic,fourth,slopeCap,A94N20.coeff,
        A94N20.massCap,A94N20.excCap,Article169.A94N20.eps]) (P13.hpos (above hn)).le)

theorem numeric_sharp :
    bound_sharp 0.28 false * 10.8679246 + bound_sharp boundary false * 0.7924528 +
      bound_sharp 0.28 true * 3.1698113 < 3.22617517 := by
  norm_num [bound_sharp,boundary,integral_sharp,G_sharp,g_sharp,linear_sharp,quad_sharp,cubic,fourth,slopeCap,A94N20.coeff,
    A94N20.massCap,A94N20.excCap,Article169.A94N20.eps]

theorem cost_bound_sharp (hn : threshold ≤ N) (he : Even N) :
    cost N < 3.22617517 * H N := by
  have h1 := band_count_sharp hn he le_rfl (by norm_num) false
  have h2 := band_count_sharp hn he (by norm_num [boundary] : 0.28 ≤ boundary)
    (by norm_num [boundary]) false
  have h3 := band_count_sharp hn he le_rfl (by norm_num) true
  linarith only [ledger hn,h1,h2,h3,mul_lt_mul_of_pos_right numeric_sharp (P13.hpos (above hn))]

theorem actual_bound_sharp (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ layer N, weight (label N t)) ≤ 3.22617517 * H N := (cost_bound_sharp hn he).le

theorem remainder_bound_sharp (hn : threshold ≤ N) (he : Even N) :
    A100N02.remainder N ≤ A101N01.rest N + 3.22617517 * H N := by
  rw [A101N01.split]
  exact add_le_add le_rfl (cost_bound_sharp hn he).le

theorem rank_bound_sharp (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 ≤ A101N01.rest N + 7.76928535 * H N := by
  linarith only [High100.reduced_bound hn he,remainder_bound_sharp hn he]


#print axioms major_sharp
#print axioms volume_sharp
#print axioms exact_pair
#print axioms estimate_sharp
#print axioms band_count_sharp
#print axioms layer_count_sharp
#print axioms numeric_sharp
#print axioms cost_bound_sharp
#print axioms actual_bound_sharp
#print axioms remainder_bound_sharp
#print axioms rank_bound_sharp
end Article169.A102N01
