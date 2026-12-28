import Pooled92

/-! Integrate the increasing part of the reciprocal branch by finite summation.
A single uniform first moment error suffices for all suffixes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.A93N17
open Finset Real Sift V04 Charge55 GoldbachBelowTwo.Sieve
open A90N18 (Y Y_lt M marked joint_product)
open C89N02 (term splitBand)
open A92N18 (scored)
open Best92 (reserve)
open R70A12 (wide)
open Reverse92 (score)
open A92N16 (recovery)
open private Article169.B90N18.fine_moment from B90N18
open private Article169.R66A17.block Article169.R66A17.bounds
  Article169.R66A17.subset_block from R66A17
variable {N q : ℕ} {a b d t e : ℝ}

private lemma tangent (hab : a ≤ b) (hb : b < d) (ht : t ≤ 1/(d-a)) :
    t * (b-a) ≤ log (d-a) - log (d-b) := by
  have hp := sub_pos.mpr hb
  have hq := sub_pos.mpr (hab.trans_lt hb)
  have h := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at h
  refine (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hab)).trans ?_
  rw [show 1/(d-a)*(b-a) = 1-(d-b)/(d-a) by field_simp; ring]
  linarith only [h]

/-- Removing the smallest atom leaves the residual kernel zero at that atom.
The moment error telescopes together with the subtracted constant. -/
private theorem peel (x w : ℕ → ℝ) (s : Finset ℕ)
    (hab : a ≤ b) (hb : b < d) (ht : t ≤ 1/(d-a))
    (heps : 0 ≤ e) (hs : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b)
    (hm : ∀ (r : Finset ℕ), r ⊆ s → ∀ u : ℝ, a ≤ u → u ≤ b →
      (∀ i ∈ r, u ≤ x i) → ∑ i ∈ r, w i ≤ b-u+e) :
    ∑ i ∈ s, (1/(d-x i)-t)*w i ≤
      log (d-a) - log (d-b) - t*(b-a) + (1/(d-b)-t)*e := by
  induction s using Finset.strongInductionOn generalizing a t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h,sum_empty]
      have h' := ht.trans (one_div_le_one_div_of_le (sub_pos.mpr hb)
        (sub_le_sub_left hab d))
      exact add_nonneg (sub_nonneg.mpr (tangent hab hb ht))
        (mul_nonneg (sub_nonneg.mpr h') heps)
    obtain ⟨j,hj,hmin⟩ := exists_min_image s x h
    obtain ⟨hl,hu⟩ := hs j hj
    have he := erase_subset j s
    have hr := ih (s.erase j) (erase_ssubset hj) hu le_rfl
      (fun i hi => ⟨hmin i (he hi),(hs i (he hi)).2⟩)
      (fun r hr u hl' hu' => hm r (hr.trans he) u (hl.trans hl') hu')
    rw [sum_erase_eq_sub hj] at hr
    have hj' := ht.trans (one_div_le_one_div_of_le (sub_pos.mpr (hu.trans_lt hb))
      (sub_le_sub_left hl d))
    have hw := mul_le_mul_of_nonneg_left (hm s (Subset.refl _) _ hl hu hmin)
      (sub_nonneg.mpr hj')
    have hsplit : ∑ i ∈ s, (1/(d-x i)-t)*w i =
        ∑ i ∈ s, (1/(d-x i)-1/(d-x j))*w i + (1/(d-x j)-t)*∑ i ∈ s, w i := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith only [hsplit,hr,hw,tangent hl (hu.trans_lt hb) ht]

#print axioms peel
private theorem moment (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    {r : Finset ℕ} (hr : r ⊆ band N a b) :
    ∑ q ∈ r, size N q / ((q:ℝ)-1) ≤ b-a+1/10^28 := by
  refine le_trans ?_ (Article169.B90N18.fine_moment hn ha hab)
  refine sum_le_sum_of_subset_of_nonneg (hr.trans (Article169.R66A17.subset_block hn))
    fun q hq _ => ?_
  obtain ⟨hp,hl,_⟩ := Article169.R66A17.bounds hn hq
  exact div_nonneg (by linarith only [hl,ha])
    (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

theorem suffix (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b < d) :
    ∑ q ∈ band N a b, 1/(d-size N q)*(size N q/((q:ℝ)-1)) ≤
      log (d-a) - log (d-b) + 1/(d-b)*(1/10^28) := by
  have hh := peel (size N) (fun q => size N q/((q:ℝ)-1)) (band N a b)
    hab hb (t:=0) (one_div_nonneg.mpr (sub_nonneg.mpr (hab.trans hb.le)))
    (by norm_num : (0:ℝ) ≤ 1/10^28)
    (fun i hi => ⟨(mem_band.mp hi).2.2.1,(mem_band.mp hi).2.2.2.le⟩)
    (by
      intro r hr u hl hu hr'
      apply moment hn (ha.trans hl) hu
      intro i hi
      obtain ⟨hp,hd,_,hb'⟩ := mem_band.mp (hr hi)
      exact mem_band.mpr ⟨hp,hd,hr' i hi,hb'⟩)
  simpa only [sub_zero,zero_mul] using hh

/-- Reflect across zero. Enlarging the right endpoint by one tolerance
includes a possible atom exactly on the upper boundary of a prefix. -/
theorem reciprocal (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    ∑ q ∈ band N a b, 1/((q:ℝ)-1) ≤ log b - log a + 1/a*(2/10^28) := by
  have hh := peel (fun q => -size N q) (fun q => size N q/((q:ℝ)-1)) (band N a b)
    (neg_le_neg hab) (by linarith only [ha] : -a < (0:ℝ)) (t:=0)
    (one_div_nonneg.mpr (by linarith only [ha,hab]))
    (by norm_num : (0:ℝ) ≤ 2/10^28)
    (fun i hi => ⟨neg_le_neg (mem_band.mp hi).2.2.2.le,neg_le_neg (mem_band.mp hi).2.2.1⟩)
    (by
      intro r hr u _ hu hr'
      have hsub : r ⊆ band N a (-u+1/10^28) := by
        intro i hi
        obtain ⟨hp,hd,hl,_⟩ := mem_band.mp (hr hi)
        exact mem_band.mpr ⟨hp,hd,hl,by linarith only [hr' i hi]⟩
      linarith only [moment hn ha (by linarith only [hu]) hsub])
  simp only [sub_neg_eq_add,zero_add,sub_zero,zero_mul] at hh
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro i hi
  have hp : 0 < size N i := by linarith only [ha,(mem_band.mp hi).2.2.1]
  rw [← mul_div_assoc, one_div_mul_cancel hp.ne']

def depth : ℝ := 0.499899999999
def scale : ℝ := (3.56214483598342 / 11.49) / depth

theorem late (hn : threshold ≤ N) (ha : 0.24125 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ∑ q ∈ band N a b, term N q ≤ scale *
      (log (b/a) + 1/a*(2/10^28) + (log ((depth-a)/(depth-b)) + 1/(depth-b)*(1/10^28))) := by
  have ha' : 0.01 ≤ a := by linarith only [ha]
  have hb' : b < depth := by unfold depth; linarith only [hb]
  rw [log_div (by linarith only [ha,hab]) (by linarith only [ha]),
    log_div (sub_pos.mpr (hab.trans_lt hb')).ne' (sub_pos.mpr hb').ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (reciprocal hn ha' hab) (suffix hn ha' hab hb')) (by norm_num [scale,depth]))
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,_,hl,hr⟩ := mem_band.mp hq
  have pr := (mem_filter.mp hp).2
  have hx := sub_pos.mpr (hr.trans hb')
  have hq' : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast pr.one_lt)
  unfold term
  refine (div_le_div_of_nonneg_right
    (B90N06.reciprocalBranch hn pr (ha.trans hl) (hr.trans_le hb)) hq'.le).trans_eq ?_
  unfold scale depth at *
  field_simp
  ring

#print axioms reciprocal
#print axioms late

private theorem logA : log (Y/0.24125) ≤ 0.291476323521721202295 := by
  have h := Real.sum_range_sub_log_div_le (x := (Y-0.24125)/(Y+0.24125))
    (by norm_num [Y]) 14
  norm_num [sum_range_succ,Y] at h ⊢
  linarith only [(abs_le.mp h).2]

private theorem logB : log ((depth-0.24125)/(depth-Y)) ≤ 0.37926656905732051845 := by
  have h := Real.sum_range_sub_log_div_le (x := (Y-0.24125)/(2*depth-0.24125-Y))
    (by norm_num [depth,Y]) 16
  norm_num [sum_range_succ,depth,Y] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem upperBands (hn : threshold ≤ N) :
    (∑ q ∈ band N 0.24125 Y, term N q) ≤ 0.415972373078235280266 := by
  refine (late hn le_rfl (by norm_num [Y]) Y_lt.le).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left logA _) (add_le_add_left logB _))
    (by norm_num [scale,depth])) ?_
  norm_num [scale,depth,Y]

#print axioms upperBands

namespace Micro
open private Article169.B90N18.Micro.node
  Article169.B90N18.Micro.slope
  Article169.B90N18.Micro.intc
  Article169.B90N18.Micro.high
  Article169.B90N18.Micro.bill
  Article169.B90N18.Micro.lines
  Article169.B90N18.Micro.total from B90N18
open private Article169.A92N18.Delay.factor
  Article169.A92N18.Delay.cut_cost
  Article169.A92N18.Delay.partialLine
  Article169.A92N18.Delay.prefix_num from A92N18
open private Article169.B90N06.k from B90N06
set_option maxHeartbeats 450000000 in
private theorem rebate :
    (2438.12630205 : ℚ) ≤ ∑ i ∈ range 3072, Article169.B90N18.Micro.intc i := by
  decide +kernel

set_option maxHeartbeats 120000000 in
private theorem rebateFirst :
    (353.93374809 : ℚ) ≤ ∑ i ∈ range 357, Article169.B90N18.Micro.intc i := by
  decide +kernel

#print axioms rebate
#print axioms rebateFirst

private def saving : ℝ := 0.999999999999e-12
private lemma kpos : 0 ≤ Article169.B90N06.k := by norm_num [Article169.B90N06.k]

private theorem rec_upper (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ q ∈ band N a b, 1 / ((q:ℝ)-1)) + saving ≤
      2*((b-a)/(b+a)+((b-a)/(b+a))^3/3) +
        2*((b-a)/(b+a))^5 / (1-((b-a)/(b+a))^2) + 1/10^12 := by
  have h0 : 0 < a := by linarith
  have h1 := h0.trans_le hab
  have hx : 0 ≤ (b-a)/(b+a) := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hy : (b-a)/(b+a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := Real.sum_range_sub_log_div_le (show |(b-a)/(b+a)| < 1 by rwa [abs_of_nonneg hx]) 2
  rw [show (1+(b-a)/(b+a))/(1-(b-a)/(b+a)) = b/a by
    rw [div_eq_iff (sub_pos.mpr hy).ne']; field_simp; ring,abs_of_nonneg hx,
    log_div h1.ne' h0.ne'] at h
  norm_num [sum_range_succ] at h
  rw [mul_div_assoc (2:ℝ) (((b-a)/(b+a))^5)]
  have he := mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by norm_num) ha) (by norm_num : (0:ℝ) ≤ 2/10^28)
  unfold saving
  linarith only [(abs_le.mp h).2,reciprocal hn ha hab,he]

variable {i : ℕ}
private theorem cost (hn : threshold ≤ N) (hi : i < 3072) :
    (∑ q ∈ band N (Article169.B90N18.Micro.node i) (Article169.B90N18.Micro.node (i+1)), term N q) ≤
    Article169.B90N06.k * ((Article169.B90N18.Micro.bill i:ℝ) -
      (Article169.B90N18.Micro.intc i:ℝ) * saving) := by
  have ha : 0.01 ≤ (Article169.B90N18.Micro.node i:ℝ) := by
    unfold Article169.B90N18.Micro.node; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hab : (Article169.B90N18.Micro.node i:ℝ) ≤ Article169.B90N18.Micro.node (i+1) := by
    unfold Article169.B90N18.Micro.node; push_cast; linarith
  obtain ⟨hm,hc,_,_,he⟩ := Article169.B90N18.Micro.lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ Article169.B90N18.Micro.slope i := by exact_mod_cast hm
  have hc' : (0:ℝ) ≤ Article169.B90N18.Micro.intc i := by exact_mod_cast hc
  have he' := (Rat.cast_le (K := ℝ)).mpr he
  unfold Article169.B90N18.Micro.high at he'
  dsimp only at he'
  push_cast at he'
  refine le_trans (b := Article169.B90N06.k * ∑ q ∈ band N (Article169.B90N18.Micro.node i)
    (Article169.B90N18.Micro.node (i+1)),
    ((Article169.B90N18.Micro.intc i:ℝ) * (1/((q:ℝ)-1)) +
      (Article169.B90N18.Micro.slope i:ℝ) * (size N q/((q:ℝ)-1)))) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨hp,_,hl,hu⟩ := mem_band.mp hq
    have pr := (mem_filter.mp hp).2
    exact (div_le_div_of_nonneg_right (Article169.A92N18.Delay.factor hn hi pr hl hu)
      (sub_nonneg.mpr (by exact_mod_cast pr.one_le) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
  apply mul_le_mul_of_nonneg_left _ kpos
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h := (add_le_add (mul_le_mul_of_nonneg_left (rec_upper hn ha hab) hc')
    (mul_le_mul_of_nonneg_left (moment hn ha hab (Subset.refl _)) hm')).trans he'
  rw [mul_add,add_right_comm] at h
  exact le_sub_iff_add_le.mpr h

private theorem partial_cost (hn : threshold ≤ N) (n : ℕ) (h : n ≤ 3072) :
    (∑ q ∈ band N ordinary (Article169.B90N18.Micro.node n), term N q) ≤
    Article169.B90N06.k * (((∑ i ∈ range n, Article169.B90N18.Micro.bill i : ℚ) : ℝ) -
      ((∑ i ∈ range n, Article169.B90N18.Micro.intc i : ℚ) : ℝ) * saving) := by
  induction n with
  | zero =>
    have hz : ((Article169.B90N18.Micro.node 0:ℚ):ℝ) = ordinary := by norm_num [Article169.B90N18.Micro.node,ordinary]
    simp [hz,band]
  | succ n ih =>
    have h0 : ordinary ≤ (Article169.B90N18.Micro.node n:ℝ) := by
      unfold Article169.B90N18.Micro.node ordinary; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (Article169.B90N18.Micro.node n:ℝ) ≤ (Article169.B90N18.Micro.node (n+1):ℝ) := by
      unfold Article169.B90N18.Micro.node; push_cast; linarith
    rw [splitBand h0 h1,sum_range_succ,sum_range_succ,Rat.cast_add,Rat.cast_add]
    exact (add_le_add (ih (by omega)) (cost hn h)).trans_eq (by ring)

theorem early (hn : threshold ≤ N) :
    (∑ q ∈ band N ordinary 0.24125, term N q) ≤ 1.05940808921453166638 := by
  have h := partial_cost hn 3072 le_rfl
  rw [show ((Article169.B90N18.Micro.node 3072:ℚ):ℝ) = 0.24125 by
    norm_num [Article169.B90N18.Micro.node]] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (sub_le_sub ((Rat.cast_le (K:=ℝ)).mpr Article169.B90N18.Micro.total)
      (mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr rebate)
        (by norm_num [saving]))) kpos).trans ?_)
  norm_num [Article169.B90N06.k,saving]

theorem prefix_grid (hn : threshold ≤ N) :
    (∑ q ∈ marked N 0.105, term N q) ≤ 0.18853176681299874116 := by
  have h0 : ordinary ≤ (Article169.B90N18.Micro.node 357:ℝ) := by
    norm_num [ordinary,Article169.B90N18.Micro.node]
  have h1 : (Article169.B90N18.Micro.node 357:ℝ) ≤ 0.105 := by
    norm_num [Article169.B90N18.Micro.node]
  have h2 : (0.105:ℝ) ≤ Article169.B90N18.Micro.node (357+1) := by
    norm_num [Article169.B90N18.Micro.node]
  have hx : ((0.105:ℚ):ℝ) = 0.105 := by norm_num
  have hp := Article169.A92N18.Delay.cut_cost (x:=0.105) hn (by decide : 357 < 3072)
    (by rw [hx]; exact h1) (by rw [hx]; exact h2)
  rw [hx] at hp
  have hu := add_le_add (partial_cost hn 357 (by decide)) hp
  rw [← mul_add,sub_add_eq_add_sub,← Rat.cast_add] at hu
  rw [marked,splitBand h0 h1]
  refine hu.trans ((mul_le_mul_of_nonneg_left
    (sub_le_sub ((Rat.cast_le (K:=ℝ)).mpr Article169.A92N18.Delay.prefix_num)
      (mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr rebateFirst)
        (by norm_num [saving]))) kpos).trans ?_)
  norm_num [Article169.B90N06.k,saving]

end Micro

theorem grid (hn : threshold ≤ N) :
    (∑ q ∈ marked N Y, term N q) ≤ 1.475380462292766946646 := by
  rw [marked,splitBand (by norm_num [ordinary] : ordinary ≤ (0.24125:ℝ)) (by norm_num [Y])]
  linarith only [Micro.early hn,upperBands hn]

theorem first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 0.18853176681299874116 * BE11.base N + B76N17.singleErr N := by
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr : (∑ q ∈ J12a.band N 0, excess N (wide N) q) ≤ B76N17.singleErr N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  have hm : (∑ q ∈ J12a.band N 0, term N q) ≤ 0.18853176681299874116 := by
    rw [A92N18.same_first hn]
    exact Micro.prefix_grid hn
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm hp) herr)
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun q hq => C89N02.upper_test hn he (Prime55.facts hn (hs hq)).1


#print axioms grid
#print axioms first
theorem shared (hn : threshold ≤ N) (he : Even N) :
    (2 * 0.999778930155677 - 1.475380462292766946646 - 0.18853176681299874116/3) * BE11.base N +
      (1.710753537229264/3 - 5.04e-13 - 4e-61 - 4.900001e-12) * H N +
      4/3 * A78N17.plus00 N ≤ scored N := by
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold scored
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (grid hn) hbase,
    first hn he,A92N06.pair_price hn he,B90N06.corrected hn he,h1,h3]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.5225320440133121566 * H N + 5.952280864936342543 * (H N / log N) + 4/3 * A78N17.plus00 N < scored N := by
  have h := shared hn he
  unfold BE11.base at h
  have hp := P13.hpos (above hn)
  linarith only [h,D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    1.5329717540275428457 * H N + 5.952280864936342543 * (H N / log N) + 2 * reserve N + 2 * H N / 10^107 < score N := by
  unfold score reserve
  have h := anchor hn he
  unfold scored at h
  linarith only [h,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    A92N06.boost hn he,Union92.combined hn,Union92.crowded_le hn,A92N08.short_bound hn he,B90N08.cross_lower hn he,
    A92N16.wing_bound hn he,Fine91.core_cap hn he,
    A92N16.tail_bound hn he,(B89N19.moments hn he).2,P13.hpos (above hn)]

open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)

/-- Keep the first-order logarithmic contribution and all three credits. -/
def credit (N : ℕ) : ℝ :=
  2.9761404324681712715 * (H N / log N) + reserve N + paid N Y / 2 + (spare N).card

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76648587701377142285 * H N + 2.9761404324681712715 * (H N / log N) +
      reserve N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76648587701377142285 * H N + credit N < (D12 N:ℝ) := by
  rw [← B90N16.two_split N,Nat.cast_add]
  change _ < ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ)
  unfold credit
  linarith only [clean hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.76648243775577142285 * H N + credit N <
      (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N + (B b170 N:ℝ) := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h]

theorem forced (hn : threshold ≤ N) (he : Even N) :
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
      6.1318595020461713828 * H N + 8 * credit N <
        Frontier92.obstruction N + 2e-99 * H N := by
  intro hd
  linarith only [hd,margin hn he,(Frontier92.pinpoint hn he).1]

#print axioms shared
#print axioms anchor
#print axioms lower
#print axioms clean
#print axioms signed
#print axioms margin
#print axioms forced

/-- At the requested exponent the same gain increases the required fourth mode. -/
theorem wave (hn : threshold ≤ N) (he : Even N) :
    0.4250146846754327748 * H N + 8 * credit N + A92N11.correction N <
      A90N09.Coupled.pairWave N 4 + 8 * Close86.gap N := by
  have hw := B90N09.corrected hn
  rw [B90N09.spill_four hn] at hw
  unfold A92N11.correction Close86.gap
  linarith only [margin hn he,hw]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    29.2766061869642528589 * H N + A92N11.returned N +
      18 * (2.9761404324681712715 * (H N / log N) + reserve N) <
      Budget64.S N + 21.1698113 * Close86.gap N := by
  have h := A92N11.row_margin hn he
  unfold Close86.gap at h ⊢
  linarith only [h,clean hn he,A92N11.direct hn,(A92N11.paid_le hn).1]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76648587701377142285 * H N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold credit at h
  linarith only [h,Best92.reserve_nn hn,B90N05.paid_nn N Y,
    Nat.cast_nonneg (α:=ℝ) (spare N).card,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- Unconditional count at the exponent obtained by the improved fixed costs. -/
private theorem log_cut :
    log ((1-0.4760657299672604228332)/0.4760657299672604228332) ≤
      0.095810304719471426806 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4760657299672604228332) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D 0.908636363751338603 N:ℝ) := by
  have h := chen hn he
  rw [P01.split 0.908636363751338603, Nat.cast_add] at h
  have h' := A90N09.bad_with_refund hn he (b:=0.908636363751338603) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) log_cut
  linarith only [h,h',A90N09.refund_nn hn 0.4760657299672604228332,P13.hpos (above hn)]

#print axioms wave
#print axioms joint
#print axioms chen
#print axioms count
end Article169.A93N17
