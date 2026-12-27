import Tight89
import B89N04
import B89N03
import B89N08
import B89N20
import B89N17

/-! R90/04. Exact support accounting for both ranks of the marked branch. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A90N04
open Finset Real Charge55 Sift
open Cut87 (bill)
open A88N04 (three)
open C86N04 (four)
open A88N10 (target)
open C86N03 (single triple)
open B89N15 (retained other)
open Base60 (b)
open A81N07 (u stage hits)
open Unified77 (free)
open A85N11 (adjusted)
variable {N p : ℕ}

def unused (N : ℕ) : ℝ :=
  B89N04.changeBack N + 0.089 * ((other N \ four N).card:ℝ)

theorem unused_nn (N : ℕ) : 0 ≤ unused N :=
  add_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (by positivity)

theorem rank_four (hn : threshold ≤ N) (he : Even N) :
    bill N (four N) + unused N ≤ 0.089 * (other N).card + 0.010173497 * H N := by
  have h := Nat.cast_add (R:=ℝ) (other N \ four N).card (four N).card
  rw [card_sdiff_add_card_eq_card (B89N15.quartic_sub hn)] at h
  unfold unused
  linarith only [h,B89N04.four_identity N,B89N04.half_cost hn he]

theorem joint_half (hn : threshold ≤ N) (he : Even N) :
    bill N (three N) - Panel87.credit N + bill N (four N) + retained N + unused N ≤
      bill N (target N) + 0.378681841759086861 * H N := by
  linarith only [B89N15.all_three hn he,rank_four hn he]

theorem support_three (hn : threshold ≤ N) : three N \ target N = triple N := by
  ext p
  constructor
  · intro hp
    obtain ⟨ht,hz⟩ := mem_sdiff.mp hp
    obtain ⟨hr,h3⟩ := mem_filter.mp ht
    obtain ⟨hl,hu,h⟩ := Panel87.shape hn hr
    have hb := (h.resolve_left fun hh => hz (mem_filter.mpr ⟨hr,hh.1⟩)).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb⟩,h3⟩
  intro hp
  obtain ⟨hs,h3⟩ := mem_filter.mp hp
  obtain ⟨ht,hb⟩ := mem_filter.mp hs
  have hr : p ∈ Panel87.remaining N := by
    by_contra hh
    have hm : p ∈ A88N11.removed N := by
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht,?_⟩,?_⟩,hh⟩ <;>
        intro h <;> have := (mem_filter.mp h).2.1 <;> omega
    rw [B89N14.removed_eq hn] at hm
    have := (mem_filter.mp (mem_filter.mp hm).1).2.2
    omega
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hr,h3⟩,fun h => ?_⟩
  have := (mem_filter.mp h).2
  omega

theorem account (hn : threshold ≤ N) :
    bill N (three N) + bill N (four N) = bill N (target N) + bill N (single N) := by
  have hs : target N ⊆ three N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_filter.mp hp
    have h := (Panel87.shape hn hr).2.2
    exact mem_filter.mpr ⟨hr,(h.resolve_right fun hh => by have := hh.1; omega).2.1⟩
  have ht : bill N (three N \ target N) + bill N (target N) = bill N (three N) :=
    sum_sdiff hs
  have hf : bill N (single N \ four N) + bill N (four N) = bill N (single N) :=
    sum_sdiff (B89N04.four_single N)
  rw [support_three hn] at ht
  rw [B89N04.side_partition hn] at hf
  linarith only [ht,hf]

theorem marked_half (hn : threshold ≤ N) (he : Even N) :
    bill N (single N) - Panel87.credit N + retained N + unused N ≤
      0.378681841759086861 * H N := by
  linarith only [joint_half hn he,account hn]

#print axioms joint_half
#print axioms account
#print axioms marked_half


/- Ordered three-factor sum. Refined from B89N03 with a new common charge,
   and a finer mesh retaining the constraint x + 2y ≤ 1. -/
namespace Ordered
open Finset Real Sift Charge55
open V04 (size)
open C86N05 (partners region)
open A88N15 (products mem_products product_mass area partner_count support accumulate unit
  unit_eq second triples factors key key_facts portion exceptional exceptional_card)
open A85N11 (adjusted)
open private Article169.A88N15.cover Article169.A88N15.sum_acc Article169.A88N15.identify from A88N15
variable {m : ℕ} {S : Finset ℕ}

/-- For m = rs with r < s, the constraint tests rs² ≤ N. -/
def top (N m : ℕ) : ℝ :=
  if size N m + size N (m/m.minFac) ≤ 1 then max (unit N m - 0.109) 0 else 0

theorem top_nn (N m : ℕ) : 0 ≤ top N m := by
  unfold top
  split
  · exact le_max_right _ _
  exact le_rfl

namespace Grid
def X (i : ℕ) := 105000 + 125*i
def Z (j : ℕ) := 271000 + 125*j
def x (i : ℕ) : ℝ := (X i:ℝ) / 1000000
def z (j : ℕ) : ℝ := (Z j:ℝ) / 1000000
def cell (N i j : ℕ) := products N (x i) (x (i+1)) (z j) (z (j+1))

def price (w : ℕ → ℕ → ℕ) (i j : ℕ) :=
  if Z (j+1) < X i + 166750 then 0 else
    (125000001 * 125000001 * w i j) /
      (X i * (Z j - X i) * (1000000 - Z (j+1))) + 1
def grid (w : ℕ → ℕ → ℕ) :=
  accumulate (fun i => accumulate (price w i) 2372) 236

def width (i j : ℕ) := min (Z (j+1) - X i - 116500) 178000 - 109000
def quote (i j : ℕ) := if 2*Z j ≤ 1000000 + X (i+1)
  then width i j * 1000020 / 1000000 + 1 else 0

set_option maxHeartbeats 780000000 in
theorem numeric : grid quote ≤ 16962783607 := by decide +kernel
#print axioms numeric

def full (N : ℕ) := products N 0.105 0.1345 0.27 0.5675

theorem grid_cover (hs : S ⊆ full N) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ∑ m ∈ S, f m ≤ ∑ i ∈ range 236, ∑ j ∈ range 2372, ∑ m ∈ cell N i j, f m := by
  have sub : S ⊆ products N (x 0) (x 236) (z 0) (z 2372) := by
    intro m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,_,hb,hn,he⟩ := mem_products.mp (hs hm)
    refine mem_products.mpr ⟨r,s,hr,hs,?_,?_,h3,?_,?_,hn,he⟩ <;>
      norm_num [x,X,z,Z] <;> linarith only [h1,h2,h3,hb]
  refine (sum_le_sum_of_subset_of_nonneg sub fun m _ _ => hf m).trans ?_
  refine (Article169.A88N15.cover hf x (fun l u => products N l u (z 0) (z 2372)) ?_ 236 (by decide)).trans ?_
  · intro l u v m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h,h3,ha,hb,hn,he⟩)
    exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h,h2,h3,ha,hb,hn,he⟩)
  refine sum_le_sum fun i _ => Article169.A88N15.cover hf z (products N (x i) (x (i+1))) ?_ 2372 (by decide)
  intro l u v m hm
  obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
  rcases le_total (size N r + size N s) u with h|h
  · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,ha,h,hn,he⟩)
  exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,h,hb,hn,he⟩)

variable {i j : ℕ} {w : ℕ → ℕ → ℕ} {D : ℝ} {f : ℕ → ℝ}

private theorem x_bounds (hi : i < 236) :
    0.105 ≤ x i ∧ x i ≤ x (i+1) ∧ x (i+1) ≤ 0.1345 := by
  have h : (i:ℝ) ≤ 235 := by exact_mod_cast (show i ≤ 235 by omega)
  unfold x X
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) i]
  constructor <;> linarith only [h]

private theorem z_bounds (hj : j < 2372) :
    0.27 ≤ z j ∧ z j ≤ z (j+1) ∧ z (j+1) ≤ 0.5675 := by
  have h : (j:ℝ) ≤ 2371 := by exact_mod_cast (show j ≤ 2371 by omega)
  unfold z Z
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) j]
  constructor <;> linarith only [h]

private theorem rounded (hi : i < 236) (hj : j < 2372)
    (h : X i + 166750 ≤ Z (j+1)) :
    (w i j:ℝ) / 1000000 * area (x i) (x (i+1)) (z j) (z (j+1)) ≤
      ((price w i j:ℝ)/10^12) * (x i * (z j-x i) * (1-z (j+1))) := by
  have hd : X i < Z j := by unfold X Z; omega
  have he : Z (j+1) < 1000000 := by unfold Z; omega
  have hp : 0 < X i * (Z j - X i) * (1000000 - Z (j+1)) :=
    Nat.mul_pos (Nat.mul_pos (by unfold X; omega) (by omega)) (by omega)
  have hq : 125000001 * 125000001 * w i j ≤
      X i * (Z j-X i) * (1000000-Z (j+1)) * price w i j := by
    rw [price,ite_eq_right (not_lt.mpr h)]
    exact (Nat.lt_mul_div_succ _ hp).le
  have hu := (Nat.cast_le (α:=ℝ)).mpr hq
  rw [Nat.cast_mul (X i * _ * _),Nat.cast_mul (X i * _),Nat.cast_mul (X i),
    Nat.cast_sub hd.le,Nat.cast_sub he.le] at hu
  push_cast at hu
  have ha : area (x i) (x (i+1)) (z j) (z (j+1)) ≤
      (125000001:ℝ)*125000001 / 10^24 := by
    have hx : x (i+1) - x i = 0.000125 := by unfold x X;push_cast;ring
    have hz : z (j+1) - z j = 0.000125 := by unfold z Z;push_cast;ring
    rw [area,hx,hz]
    norm_num
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (w i j:ℝ)/1000000)).trans ?_
  unfold x z
  linarith only [hu]

theorem cell_price (hn : threshold ≤ N) (hi : i < 236) (hj : j < 2372) (hd : 0 ≤ D)
    (hf : ∀ m ∈ cell N i j, (1-z (j+1)) * f m ≤
      (w i j:ℝ)/1000000 * D * (m:ℝ)⁻¹) :
    ∑ m ∈ cell N i j, f m ≤ (price w i j:ℝ) / 10^12 * D := by
  by_cases h : X i + 166750 ≤ Z (j+1)
  · obtain ⟨hl,hlu,hu⟩ := x_bounds hi
    obtain ⟨ha,hab,hb⟩ := z_bounds hj
    have hM := product_mass hn hl hlu hu ha hab (Subset.refl (cell N i j))
    have hq := sum_le_sum hf
    rw [← mul_sum,← mul_sum] at hq
    have hr := rounded (w:=w) hi hj h
    have hx : 0 < x i * (z j - x i) := mul_pos (by linarith only [hl]) (by linarith only [ha,hlu,hu])
    have hz : 0 < 1-z (j+1) := by linarith only [hb]
    apply le_of_mul_le_mul_left _ (mul_pos hx hz)
    linarith only [mul_le_mul_of_nonneg_left hq hx.le,mul_le_mul_of_nonneg_right hr hd,
      mul_le_mul_of_nonneg_left hM (show 0 ≤ (w i j:ℝ)/1000000 * D by positivity)]
  have he : cell N i j = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
    obtain ⟨r,s,_,_,hr,_,hs,_,hb,_⟩ := mem_products.mp hm
    have hc : ((Z (j+1)):ℝ) < (X i:ℝ) + 166750 := by exact_mod_cast (lt_of_not_ge h)
    unfold x at hr
    unfold z at hb
    linarith only [hc,hr,hs,hb]
  rw [he,sum_empty]
  positivity

theorem grid_bound (hn : threshold ≤ N) (hs : S ⊆ full N)
    (hf : ∀ m, 0 ≤ f m) (hd : 0 ≤ D)
    (hw : ∀ i < 236, ∀ j < 2372, ∀ m ∈ cell N i j, (1-z (j+1)) * f m ≤
      (w i j:ℝ)/1000000 * D * (m:ℝ)⁻¹) :
    ∑ m ∈ S, f m ≤ (grid w:ℝ) / 10^12 * D := by
  refine (grid_cover hs hf).trans ?_
  have h := sum_le_sum (s:=range 236) fun i hi => sum_le_sum (s:=range 2372) fun j hj =>
    cell_price (f:=f) (w:=w) hn (mem_range.mp hi) (mem_range.mp hj) hd
      (hw i (mem_range.mp hi) j (mem_range.mp hj))
  simp only [← sum_mul,← sum_div,Article169.A88N15.sum_acc] at h
  exact h

private theorem partner_scaled (hn : threshold ≤ N) (hj : j < 2372)
    (hm : m ∈ cell N i j) :
    (1-z (j+1)) * ((partners N m).card:ℝ) ≤
      1.00002 * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
  have hb := (z_bounds hj).2.2
  have h := partner_count hn (show z (j+1) ≤ 0.5882 by linarith only [hb]) hm
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by linarith only [hb] : 0 < 1-z (j+1))] at h
  rwa [mul_comm] 

private theorem scaled (hi : i < 236) (hm : m ∈ cell N i j) :
    top N m * 1.00002 ≤ (quote i j:ℝ)/1000000 := by
  have hlo := (support hm).2.2.1
  unfold top
  split
  next hg =>
    obtain ⟨r,s,hr,hs,h1,h2,h3,h4,h5,_,rfl⟩ := mem_products.mp hm
    have pr := (mem_filter.mp hr).2
    have ps := (mem_filter.mp hs).2
    have hrs : r < s := by
      by_contra! hh
      have hx := div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ps.pos)
        (Nat.cast_le.mpr hh)) (log_natCast_nonneg N)
      change size N s ≤ size N r at hx
      linarith only [hx,h2,h3,(x_bounds hi).2.2]
    rw [second pr ps hrs] at hg
    have gate : 2*Z j ≤ 1000000 + X (i+1) := by
      have h : 2*(Z j:ℝ) ≤ 1000000 + (X (i+1):ℝ) := by
        unfold x at h2
        unfold z at hlo h4
        linarith only [hlo,hg,h2,h4]
      exact_mod_cast h
    have hcost : unit N (r*s) ≤
        ((min (Z (j+1)-X i-116500) 178000:ℕ):ℝ)/1000000 := by
      rw [unit_eq pr ps hrs,Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000)]
      apply le_min
      · refine min_le_of_right_le (max_le (by positivity) ?_)
        have hz : X i + 116500 ≤ Z (j+1) := by unfold X Z; omega
        rw [Nat.cast_sub (by omega : 116500 ≤ Z (j+1)-X i),Nat.cast_sub (by omega : X i ≤ Z (j+1))]
        unfold x at h1
        unfold z at h5
        push_cast
        linarith only [h1,h5]
      exact min_le_of_left_le (by norm_num)
    have hw : min (Z (j+1)-X i-116500) 178000 ≤ width i j + 109000 := by
      unfold width
      omega
    have hw' := (Nat.cast_le (α:=ℝ)).mpr hw
    have hc : width i j * 1000020 ≤ 1000000 * quote i j := by
      rw [quote,ite_eq_left gate]
      exact (Nat.lt_mul_div_succ _ (by decide : 0 < 1000000)).le
    have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hc' hw'
    rcases le_total (unit N (r*s) - 0.109) 0 with h|h
    · rw [max_eq_right h,zero_mul]
      positivity
    rw [max_eq_left h]
    linarith only [hcost,hw',hc']
  rw [zero_mul]
  positivity

theorem volume (hn : threshold ≤ N) :
    ∑ v ∈ region (full N) N, top N v.1 ≤ 0.016962783607 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [Switch88.fibers]
  simp only [sum_const,nsmul_eq_mul]
  refine (grid_bound (w:=quote) hn (Subset.refl (full N))
    (fun m => mul_nonneg (Nat.cast_nonneg _) (top_nn N m)) hd ?_).trans ?_
  · intro i hi j hj m hm
    have h := mul_le_mul_of_nonneg_left (partner_scaled hn hj hm) (top_nn N m)
    have h' := mul_le_mul_of_nonneg_right (scaled hi hm)
      (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
    linarith only [h,h']
  apply mul_le_mul_of_nonneg_right _ hd
  have h : (grid quote:ℝ) ≤ 16962783607 := by exact_mod_cast numeric
  linarith only [h]

#print axioms volume
end Grid

def excess (N p : ℕ) : ℝ := max (adjusted N p - 0.109) 0

private theorem ordered (hn : threshold ≤ N) (hp : p ∈ triples N) :
    p ∈ portion N (Grid.full N) ∧
    size N (key N p).1 + size N ((key N p).1 / (key N p).1.minFac) ≤ 1 := by
  obtain ⟨_,_,r,s,t,hr,hs,ht,hrs,hst,he,h1,h2,h3,h4,_⟩ := factors hn hp
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hk := Article169.A88N15.identify pr ps pt hrs hst he
  have hn' : r*s*t ≤ N := he.trans_le (Nat.sub_le N p)
  constructor
  · refine mem_filter.mpr ⟨hp,?_⟩
    rw [show A88N15.firstTwo (N-p) = r*s from congrArg Prod.fst hk]
    exact mem_products.mpr ⟨r,s,hr,hs,h1,h2.le,h3,by linarith only [h1,h3],
      by linarith only [h4],(Nat.le_mul_of_pos_right _ pt.pos).trans hn',rfl⟩
  rw [hk,second pr ps hrs]
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast above hn)
  have hm : 0 < (r:ℝ) * s := by exact_mod_cast Nat.mul_pos pr.pos ps.pos
  have ha := log_le_log (mul_pos hm (Nat.cast_pos.mpr ps.pos))
    (show (r:ℝ)*s*s ≤ N by exact_mod_cast (Nat.mul_le_mul_left _ hst.le).trans hn')
  rw [log_mul hm.ne' (Nat.cast_pos.mpr ps.pos).ne'] at ha
  rw [size,size,Nat.cast_mul,← add_div,div_le_one hl]
  exact ha

open C86N05 (rem)
open Switch88 (loadAt)



theorem triple_excess (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ triples N, excess N p) ≤ 0.135729706531665563 * H N := by
  let S := Grid.full N
  let T := triples N \ exceptional N
  have ht (p : ℕ) (hp : p ∈ T) : key N p ∈ region S N ∧ rem N (key N p) = p ∧
      p.Prime ∧ A86N09.z N < p ∧ excess N p = top N (key N p).1 := by
    obtain ⟨hp,hx⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hg⟩ := ordered hn hp
    obtain ⟨h1,h2,h3,h4,h5⟩ := key_facts hn ha hx
    exact ⟨h1,h2,h3,h4,by rw [top,ite_eq_left hg,excess,h5]⟩
  have hsub : T.image (key N) ⊆ region S N := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  have hinj : Set.InjOn (key N) (↑T) := by
    intro p hp q hq eq
    exact (ht p hp).2.1.symm.trans ((congrArg (rem N) eq).trans (ht q hq).2.1)
  have hgood : ∑ p ∈ T, excess N p ≤ ∑ v ∈ region S N, top N v.1 * loadAt N v := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
      mul_nonneg (top_nn N _) (Product86.nonnegative hn _)))
    rw [sum_image hinj]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,heq,hp',hz,hu⟩ := ht p hp
    rw [Switch88.loadAt,heq,C86N05.pay_prime hn hp' hz,mul_one,hu]
  have hbad : ∑ p ∈ triples N ∩ exceptional N, excess N p ≤
      ((exceptional N).card:ℝ) := by
    apply le_trans (b:=∑ _p ∈ triples N ∩ exceptional N, (1:ℝ))
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨_,_,r,s,t,_,_,_,_,_,_,_,_,_,_,hc⟩ := factors hn (mem_inter.mp hp).1
      exact max_le (by linarith only [hc,BG01.pay_nonneg N s,BG01.pay_nonneg N t]) zero_le_one
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_card
      (show triples N ∩ exceptional N ⊆ exceptional N from inter_subset_right))
  have hpay : ∀ m ∈ S, 0 ≤ top N m ∧ top N m ≤ 1 := by
    intro m hm
    refine ⟨top_nn N m,?_⟩
    unfold top
    split
    · exact max_le (by linarith only [show unit N m ≤ 0.178 from min_le_left _ _]) zero_le_one
    exact zero_le_one
  have h := Switch88.weighted hn he (Band88.admissible hn (Subset.refl S)) _ hpay
  have hv := mul_le_mul_of_nonneg_left (Grid.volume hn) (Band88.rate_nn N)
  rw [Band88.to_H] at hv
  have hs : (∑ p ∈ T, excess N p) + ∑ p ∈ triples N ∩ exceptional N, excess N p =
      ∑ p ∈ triples N, excess N p := by
    rw [show T = triples N \ (triples N ∩ exceptional N) by ext a; simp [T]]
    exact sum_sdiff (show triples N ∩ exceptional N ⊆ triples N from inter_subset_left)
  change Switch88.rate N * (∑ v ∈ region S N, top N v.1) ≤ _ at hv
  linarith only [hs,hgood,hbad,h,hv,exceptional_card hn,P13.hpos (above hn)]


#print axioms triple_excess
end Ordered

open BQ16
open B89N08 (lateMarks smallMarks)
open A81N07 (selected missed)
open private Article169.A81N07.rank_price Article169.A81N07.free_sub
  Article169.A81N07.mid_cnt from A81N07
open private Article169.B89N15.debit_floor from B89N15
open private Article169.B89N08.first_le from B89N08
open private Article169.BQ16.side_eq from Route60.Q16

def tariff (k : ℕ) : ℝ :=
  0.109 * k - 0.040 * k.choose 2 + 0.02934 * k.choose 3

/-- Simultaneous medium and late charges. The second bound in the
disjunction uses the total log size, including the medium debit. -/
private theorem certificate :
    ∀ k ∈ range 10, ∀ v ∈ range 8, ∀ l ∈ range 6,
    1050*k + 1345*v + 1667*l ≤ 10000 → 0 < k → 2 ≤ k+v+l →
    let debit := 40000*k.choose 2 + 52960*(k*v) + 37397*(k*l)
    let rhs := 109000*k + 29340*k.choose 3
    178000 + debit ≤ rhs + 178000*v + 115750*l ∨
    1178000 + debit ≤ rhs + 105000*k + 312500*v := by decide +kernel

private theorem slope (hn : threshold ≤ N) (hf : p ∈ free N)
    (hb : 0 < b N p) (hc : 2 ≤ b N p + u N p + (lateMarks N p).card) :
    A88N08.value N p + 0.05296 * hits N p + 0.037397 * B89N08.cross N p ≤
      tariff (b N p) := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have he := Article169.BQ16.side_eq hs
  have hr := B89N08.feasible hn hf
  have hx := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Article169.B89N08.first_le hn hs))
    (Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card)
  have h := certificate (b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
    (lateMarks N p).card (mem_range.mpr (by omega)) hr hb hc
  unfold A88N08.value tariff hits B89N08.cross
  rcases h with h|h
  · have ht := (Nat.cast_le (α:=ℝ)).mpr h
    push_cast at ht
    linarith only [ht,hx,B89N08.late_floor hn hf]
  have ht := (Nat.cast_le (α:=ℝ)).mpr h
  have he' := congrArg (Nat.cast (R:=ℝ)) he
  push_cast at ht he'
  linarith only [ht,hx,he',C86N02.raw_split hn hf,Article169.A81N07.rank_price hn hf,
    Article169.B89N15.debit_floor hn p,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

private theorem one_value (hn : threshold ≤ N) (hp : p ∈ single N) :
    adjusted N p = C86N02.row N p := by
  have hf := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  obtain ⟨hb,hu⟩ := C86N03.single_shape hp
  have ht : countAt N p 2 < 3 := by
    have := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
    omega
  have hm : C86N02.marks N p = ∅ :=
    card_eq_zero.mp ((show (C86N02.marks N p).card = u N p from
      Article169.A81N07.mid_cnt hn p).trans hu)
  rw [A85N11.adjusted_eq hf hn,C86N02.raw_split hn hf]
  simp [C86N02.row,hb,hu,hits,C86N02.debit,hm,Nat.choose_eq_zero_of_lt ht]

def cheap (N p : ℕ) : ℝ :=
  if p ∈ single N ∧ (lateMarks N p).card = 0 then max (0.109 - adjusted N p) 0 else 0

private theorem entry (hn : threshold ≤ N) (hf : p ∈ free N) :
    (if p ∈ single N then adjusted N p else 0) + cheap N p +
      0.178 * (b N p).choose 2 + 0.05296 * hits N p + 0.037397 * B89N08.cross N p +
      (if b N p = 0 then max (-C86N02.row N p) 0 else 0) ≤
    tariff (b N p) + (if p ∈ single N then Ordered.excess N p else 0) +
      max (-C86N02.row N p) 0 := by
  by_cases hb : b N p = 0
  · have h : p ∉ single N := fun hp => by have := (C86N03.single_shape hp).1; omega
    have hz := Article169.B89N08.first_le hn (mem_inter.mp (Support77.clean hn hf)).1
    simp [cheap,h,hb,hits,B89N08.cross,show (smallMarks N p).card = 0 by omega,tariff]
  rw [ite_eq_right hb]
  by_cases hc : 2 ≤ b N p + u N p + (lateMarks N p).card
  · have hpay : (if p ∈ single N then adjusted N p else 0) ≤
        C86N02.row N p + max (-C86N02.row N p) 0 := by
      split
      · next hp => rw [one_value hn hp]; exact le_add_of_nonneg_right (le_max_right _ _)
      linarith only [le_max_left (-C86N02.row N p) 0]
    have hh : cheap N p = 0 := by
      refine ite_eq_right fun h => ?_
      obtain ⟨h1,h2⟩ := C86N03.single_shape h.1
      omega
    have he : 0 ≤ if p ∈ single N then Ordered.excess N p else 0 := by
      split
      · exact le_max_right _ _
      exact le_rfl
    have hs := slope hn hf (by omega) hc
    unfold A88N08.value at hs
    rw [hh]
    unfold C86N02.row at hpay ⊢
    linarith only [hpay,hs,he,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
  have h1 : b N p = 1 := by omega
  have h2 : u N p = 0 := by omega
  have h3 : (lateMarks N p).card = 0 := by omega
  have h0 := le_max_right (-C86N02.row N p) 0
  by_cases hp : p ∈ single N
  · norm_num [cheap,hp,h1,h2,h3,hits,B89N08.cross,tariff,Nat.choose,Ordered.excess]
    rcases le_total (adjusted N p) (109/1000) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      linarith only [h0]
    rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    linarith only [h0]
  norm_num [cheap,hp,h1,h2,h3,hits,B89N08.cross,tariff,Nat.choose]
  linarith only [h0]

/-- Outside the free support, a clean row has at most two marks.
Hence the new quadratic subtraction there consumes none of the old
0.089 per mark. Only the non-clean exceptions need an allowance. -/
private theorem off_stage (hn : threshold ≤ N) :
    0.089 * (∑ p ∈ stage N \ free N, (b N p:ℝ)) ≤
      (∑ p ∈ stage N \ free N, tariff (b N p)) + 0.000000000001 * H N := by
  let S := stage N \ free N
  let T := V20.survivors N \ Base57.clean N
  have h : (∑ p ∈ S, 0.089 * (b N p:ℝ)) ≤
      ∑ p ∈ S, (tariff (b N p) + if p ∈ T then (3:ℝ) else 0) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hs,hf⟩ := mem_sdiff.mp hp
    have hv := (mem_filter.mp hs).1
    split
    · have hb : b N p ≤ 11 := by
        have := Clip76.cap hv
        have := Article169.BQ16.side_eq hv
        omega
      interval_cases b N p <;> norm_num [tariff,Nat.choose]
    next h =>
      have hc : p ∈ Base57.clean N := of_not_not fun g => h (mem_sdiff.mpr ⟨hv,g⟩)
      have hm : p ∈ missed N := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hs,hc⟩,hf⟩
      have hb : b N p ≤ 2 := by have := (A81N07.two_only hm).2; omega
      interval_cases b N p <;> norm_num [tariff,Nat.choose]
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  have ht : ((S.filter (· ∈ T)).card:ℝ) ≤ T.card := Nat.cast_le.mpr
    (card_le_card (fun _ hp => (mem_filter.mp hp).2))
  unfold S T at *
  linarith only [h,ht,BN09.exceptional_card hn,P13.hpos (above hn)]

def giveBack (N : ℕ) := ∑ p ∈ free N, cheap N p

theorem giveBack_nn (N : ℕ) : 0 ≤ giveBack N := by
  refine sum_nonneg fun p _ => ?_
  unfold cheap
  split
  · exact le_max_right _ _
  exact le_rfl

theorem projection (hn : threshold ≤ N) :
    bill N (single N) - Panel87.credit N + retained N + giveBack N +
      0.178 * A86N11.countPairs N + 0.05296 * (∑ p ∈ free N, hits N p) +
      0.037397 * (∑ p ∈ free N, B89N08.cross N p) ≤
    (∑ p ∈ single N, Ordered.excess N p) + 0.109 * C86N08.singles N -
      0.040 * C86N08.stagePairs N + 0.02934 * B76N18.cube N + 0.000000000001 * H N := by
  have hs : free N ⊆ stage N := fun _ hp => (mem_inter.mp (Article169.A81N07.free_sub hn hp)).1
  have hf : free N ⊆ V20.survivors N := hs.trans (filter_subset _ _)
  have hx : 0.178 * (∑ p ∈ V20.survivors N \ free N, ((b N p).choose 2:ℝ)) +
      A88N19.exterior N ≤ C86N02.outside N := by
    have h : 0.178 * (∑ p ∈ V20.survivors N \ free N, ((b N p).choose 2:ℝ)) ≤
        ∑ p ∈ V20.survivors N \ free N, (Balance78.fee N p + A85N11.pair N p +
          0.0221 * (b N p).choose 2) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      linarith only [A85N11.paid_pair (mem_sdiff.mp hp).1,
        Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
    unfold A88N19.exterior C86N02.outside
    linarith only [h]
  have hc : (∑ p ∈ stage N, ((b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hi : (free N).filter (· ∈ single N) = single N := by
    refine filter_mem_eq_inter.trans (inter_eq_right.mpr ?_)
    exact fun _ hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h := sum_le_sum (s:=free N) fun _ hp => entry hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hi] at h
  have ht := off_stage hn
  rw [sum_sdiff_eq_sub hs (f:=fun p => tariff (b N p))] at ht
  have hp : (∑ p ∈ stage N, tariff (b N p)) = 0.109 * C86N08.singles N -
      0.040 * C86N08.stagePairs N + 0.02934 * (∑ p ∈ stage N, ((b N p).choose 3:ℝ)) := by
    simp only [tariff,sum_add_distrib,sum_sub_distrib,← mul_sum,C86N08.singles,C86N08.stagePairs]
  rw [sum_sdiff_eq_sub hf] at hx
  rw [Panel87.credit,A88N19.panel_credit hn,A86N11.pair_count]
  unfold bill retained giveBack B89N15.unmarked A88N19.dropped
  linarith only [h,ht,hp,hx,hc]

#print axioms projection
open private Article169.A81N07.facts from A81N07
open A79N07 (others)
open V04 (size)
open C86N04 (peak)

/-- Size constraints on every subset of the three other factors.
For positive excess, the strict lower thresholds for one, two and
three terms are 0.2255, 0.5200 and 0.8145. -/
theorem four_window (hn : threshold ≤ N) (hp : p ∈ four N)
    (h : 0 < Ordered.excess N p) :
    (∀ S ⊆ others N p, 0.2945 * S.card - 0.069 + Ordered.excess N p ≤
      ∑ q ∈ S, size N q) ∧
    0.8145 + Ordered.excess N p ≤ (∑ q ∈ others N p, size N q) ∧
    size N (N-p).minFac + (∑ q ∈ others N p, size N q) < 1 := by
  obtain ⟨_,_,hc,hw,r,hr,hd,_,hu,_⟩ := C86N04.geometry hn hp
  have ha : Ordered.excess N p = adjusted N p - 0.109 :=
    max_eq_left (le_of_lt ((lt_max_iff.mp h).resolve_right (lt_irrefl _)))
  have hs (S : Finset ℕ) (ht : S ⊆ others N p) :
      0.2945 * S.card - 0.069 + Ordered.excess N p ≤ ∑ q ∈ S, size N q := by
    have hq : (∑ q ∈ S, (0.2945 - size N q)) ≤ ∑ q ∈ others N p, Base57.pay N q :=
      (sum_le_sum (g:=Base57.pay N) fun _ _ => le_max_right _ _).trans
        (sum_le_sum_of_subset_of_nonneg ht (fun q _ _ => BG01.pay_nonneg N q))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hq
    linarith only [hq,hw,ha]
  refine ⟨hs,?_,?_⟩
  · have ht := hs _ (Subset.refl _)
    rw [hc] at ht
    push_cast at ht
    linarith only [ht]
  have pr := (Article169.A81N07.facts hn hr).1
  have hle := Nat.minFac_le_of_dvd pr.two_le hd
  have hm : size N (N-p).minFac ≤ size N r :=
    div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _))
      (Nat.cast_le.mpr hle)) (log_natCast_nonneg N)
  exact lt_of_le_of_lt (add_le_add hm le_rfl) hu

def anchorAt (N p : ℕ) : ℝ :=
  if 0 < Ordered.excess N p then max (size N (N-p).minFac - 0.11835) 0 else 0

def anchor (N : ℕ) := ∑ p ∈ four N, anchorAt N p

theorem anchor_nn (N : ℕ) : 0 ≤ anchor N := by
  refine sum_nonneg fun _ _ => ?_
  unfold anchorAt
  split
  · exact le_max_right _ _
  exact le_rfl

private theorem four_row (hn : threshold ≤ N) (hp : p ∈ four N) :
    1743 * Ordered.excess N p + 400 * anchorAt N p ≤
      1343 * max 0 (adjusted N p - 0.089) +
      (if p ∈ peak N then (370/89:ℝ) * adjusted N p else 0) := by
  have ha : adjusted N p ≤ 0.178 := by
    have hn' : 0 ≤ C86N02.latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    linarith only [(B89N04.price_identity hn hp).1,hn']
  have h0 := le_max_left (0:ℝ) (adjusted N p - 0.089)
  have h1 := le_max_right (0:ℝ) (adjusted N p - 0.089)
  rw [anchorAt]
  split
  next h =>
    obtain ⟨_,hs,hu⟩ := four_window hn hp h
    have he : Ordered.excess N p = adjusted N p - 0.109 :=
      max_eq_left (le_of_lt ((lt_max_iff.mp h).resolve_right (lt_irrefl _)))
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 400),add_max,max_le_iff]
    by_cases ht : p ∈ peak N
    · rw [ite_eq_left ht]
      constructor <;> linarith only [hs,hu,he,h1,ha,(mem_filter.mp ht).2]
    have ht' : adjusted N p < 0.17615 := lt_of_not_ge fun hx => ht (mem_filter.mpr ⟨hp,hx⟩)
    rw [ite_eq_right ht]
    constructor <;> linarith only [hs,hu,he,h1,ht']
  next h =>
    split
    · next ht => linarith only [h0,le_of_not_gt h,(mem_filter.mp ht).2]
    linarith only [h0,le_of_not_gt h]

theorem four_excess (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ four N, Ordered.excess N p) + 400 / 1743 * anchor N ≤
      0.007839021162782753 * H N := by
  have h := sum_le_sum (s:=four N) fun _ hp => four_row hn hp
  have ht : (four N).filter (· ∈ peak N) = peak N :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  simp only [sum_add_distrib,← sum_filter,ht,← mul_sum] at h
  have hp := B89N17.Peak.peak_bill hn he
  have hb := B89N04.half_cost hn he
  unfold B89N04.tailCost at hb
  unfold bill at hp
  unfold anchor
  linarith only [h,hp,hb,P13.hpos (above hn)]

#print axioms four_window
#print axioms four_excess
def gain (N : ℕ) : ℝ := giveBack N + 400 / 1743 * anchor N

theorem gain_nn (N : ℕ) : 0 ≤ gain N :=
  add_nonneg (giveBack_nn N) (mul_nonneg (by norm_num) (anchor_nn N))

/-- The same moment is kept on both sides of the final argument. -/
theorem marked_pairs (hn : threshold ≤ N) (he : Even N) :
    bill N (single N) - Panel87.credit N + retained N + gain N +
      0.178 * A86N11.countPairs N ≤ 0.433277145475242831 * H N := by
  have ht : triple N = A88N15.triples N := by
    ext p
    simp only [triple,single,A88N15.triples,mem_filter,and_assoc]
  have h := sum_sdiff (f:=Ordered.excess N) (B89N04.four_single N)
  rw [B89N04.side_partition hn,ht] at h
  unfold gain
  linarith only [projection hn,h,Ordered.triple_excess hn he,four_excess hn he,
    B89N20.singles hn he,C86N08.stage_lower hn he,C86N03.cube_upper hn he,
    A86N11.incidence hn he,B89N08.collected_lower hn he]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    bill N (single N) - Panel87.credit N + retained N + gain N ≤
      0.375581487851242831 * H N := by
  linarith only [marked_pairs hn he,C86N08.pairs_lower hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    bill N (three N) - Panel87.credit N + bill N (four N) + retained N + gain N ≤
      bill N (target N) + 0.375581487851242831 * H N := by
  linarith only [marked hn he,account hn]

theorem net_pairs (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + bill N (peak N) + Tight89.credit N + gain N +
      0.178 * A86N11.countPairs N ≤ 0.830699607475242831 * H N := by
  unfold Close87.net Tight89.credit
  linarith only [B89N17.separate hn,account hn,marked_pairs hn he,Tight89.zero hn he]

theorem net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + bill N (peak N) + Tight89.credit N + gain N ≤
      0.773003949851242831 * H N := by
  linarith only [net_pairs hn he,C86N08.pairs_lower hn he]

#print axioms marked_pairs
#print axioms marked
#print axioms joint
#print axioms net

open B89N17 (fringe fringe_bill)
theorem split_peak (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ Close87.net N + bill N (peak N) + 0.0620016039864 * H N := by
  have hs : fringe N ⊆ B86N11.thin N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_inter.mp hp).2).1).1
  have hx : bill N (Cut87.tailRows N 39000) ≤ bill N (Panel87.middle N) + bill N (fringe N) := by
    have h := Cut87.cut N (Cut87.tailRows N 39000) _ hs
    rw [show Cut87.tailRows N 39000 \ fringe N = Panel87.middle N by
      ext p; simp [fringe,Panel87.middle]] at h
    exact h
  have hi : bill N (Panel87.middle N) ≤ bill N (Panel87.remaining N) +
      bill N (C86N10.core N 0.2945) := Cut87.cut N _ _ (filter_subset _ _)
  have hr : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  have hp' : bill N (Cut87.strip N 39000) ≤ bill N (Cut87.tailRows N 39000) +
      bill N (C86N04.peak N) := Cut87.cut N _ _
        (Subset.trans (filter_subset _ _) (filter_subset _ _))
  unfold Close87.left Close87.net
  linarith only [fringe_bill hn he,h2,hx,hi,hr,hp',B89N05.Triangle.central hn he]

open Close86 (gap)

theorem left_pairs (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Tight89.credit N + gain N + 0.178 * A86N11.countPairs N ≤
      0.892701211461642831 * H N := by
  linarith only [net_pairs hn he,split_peak hn he]

theorem left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Tight89.credit N + gain N ≤ 0.835005553837642831 * H N := by
  linarith only [left_pairs hn he,C86N08.pairs_lower hn he]

def receipts (N : ℕ) := Tight89.credit N + gain N + A88N14.unusedError N +
  B89N14.balanceReturn N + B89N20.stageReturn N

theorem refund (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.505306632372584683 * H N + 0.178 * gap N := by
  have h := B89N14.direct hn he
  unfold B89N14.rebate at h
  unfold receipts B89N20.stageReturn
  linarith only [h,left_pairs hn he]

theorem tight_refund (hn : threshold ≤ N) (he : Even N) :
    Tight89.receipts N + gain N < 0.525415020577642831 * H N + 0.178 * gap N := by
  unfold Tight89.receipts
  linarith only [left hn he,Tight89.lower hn he]

theorem retained_floor (hn : threshold ≤ N) (he : Even N) :
    0.000239587121303718 * H N + 0.089 * (B89N05.composites N).card +
      0.356 * A78N17.plus00 N ≤ retained N := by
  have hu : 0 ≤ B89N15.unmarked N := sum_nonneg fun _ _ => le_max_right _ _
  have hx : 0 ≤ ∑ p ∈ stage N \ free N, (b N p:ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ho := A88N08.outside_nn hn
  unfold A88N08.outside at ho
  unfold retained A88N19.exterior
  linarith only [hu,hx,ho,B89N05.credit_floor hn he,B89N05.paid_composites hn]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    bill N (single N) - Panel87.credit N ≤ 0.375341900729939113 * H N ∧
    Close87.net N + bill N (peak N) ≤ 0.772764362729939113 * H N ∧
    Close87.left N ≤ 0.834765966716339113 * H N := by
  have hr : 0.000239587121303718 * H N ≤ retained N := by
    linarith only [retained_floor hn he,A78N17.plus_nonneg N,
      Nat.cast_nonneg (α:=ℝ) (B89N05.composites N).card]
  have hn' := net hn he
  have hl := left hn he
  unfold Tight89.credit at hn' hl
  exact ⟨by linarith only [marked hn he,hr,gain_nn N],
    by linarith only [hn',hr,gain_nn N,Tight89.margin_nn N],
    by linarith only [hl,hr,gain_nn N,Tight89.margin_nn N]⟩

#print axioms left_pairs
#print axioms left
#print axioms refund
#print axioms tight_refund
#print axioms absolute

/-- Remaining observable terms after extracting the guaranteed credit.
This strict bound is unconditional for every even input above threshold. -/
def remaining (N : ℕ) : ℝ :=
  Tight89.margin N + gain N + A88N14.unusedError N + B89N14.balanceReturn N +
  B89N20.stageReturn N + 0.089 * (B89N05.composites N).card + 0.356 * A78N17.plus00 N

theorem remaining_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ remaining N := by
  have hb : 0 ≤ B89N14.balanceReturn N := sub_nonneg.mpr (B89N14.clipped_price hn he)
  unfold remaining
  linarith only [Tight89.margin_nn N,gain_nn N,A88N14.unused_nn N,hb,
    B89N20.stage_nn hn he,Nat.cast_nonneg (α:=ℝ) (B89N05.composites N).card,
    A78N17.plus_nonneg N]

theorem residual (hn : threshold ≤ N) (he : Even N) :
    remaining N < 0.505067045251280965 * H N + 0.178 * gap N := by
  have h := refund hn he
  unfold receipts Tight89.credit at h
  unfold remaining
  linarith only [h,retained_floor hn he]

#print axioms residual
#print axioms remaining_nn
#print axioms gain_nn
#print axioms net_pairs
#print axioms retained_floor
end Article169.A90N04
