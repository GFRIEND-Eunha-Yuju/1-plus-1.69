import A101N04
import A101N19

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A102N04
open Finset Real Tables Angle Pricing Sift A99N04 Charge55
open V04 (size)
open A101N04 (credit disc tag early total hits need required)
open private Article169.M67.transpose from Article169.M67
open private Article169.B90N18.Micro.node Article169.B90N18.Micro.bill
  Article169.B90N18.Micro.intc Article169.B90N18.Micro.lines from B90N18
open private Article169.B90N06.k from B90N06
open private Article169.A93N17.Micro.partial_cost Article169.A93N17.Micro.saving from A93N17
variable {N p q i : ℕ}

/-- A second stack of incidences for the single low digit 0.
Each level is the union of two additional R90 microcells. -/
def limit (i : ℕ) : ℝ := (Article169.B90N18.Micro.node (2*(i+1)):ℝ)
def band (N i : ℕ) := V04.band N ordinary (limit i)
def inc (N p i : ℕ) := (band N i).filter fun q => q ∣ N-p
def low (N p : ℕ) := ∑ i ∈ range 28, (inc N p i).card
def steps (i : ℕ) : ℚ :=
  ∑ j ∈ range (2*(i+1)), Article169.B90N18.Micro.bill j

set_option maxHeartbeats 60000000 in
theorem numeric : (∑ i ∈ range 28, steps i) = 0.4649629355447 := by decide +kernel

lemma endpoint (n : ℕ) :
    8703 + 10 * ((n:ℝ)+1) ≤ 100000 * limit n := by
  unfold limit Article169.B90N18.Micro.node
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) n]

lemma inside (hi : i ∈ range 28) : band N i ⊆ C89N02.marks N := by
  intro q hq
  obtain ⟨hp,hd,hl,hu⟩ := V04.mem_band.mp hq
  refine V04.mem_band.mpr ⟨hp,hd,hl,hu.trans_le ?_⟩
  have hv : (i:ℝ) < 28 := by exact_mod_cast mem_range.mp hi
  unfold limit Article169.B90N18.Micro.node
  push_cast
  linarith only [hv]

lemma mass (hn : threshold ≤ N) (hi : i ∈ range 28) :
    (∑ q ∈ band N i, C89N02.term N q) ≤ (steps i:ℝ) := by
  have h := mem_range.mp hi
  have hc := Article169.A93N17.Micro.partial_cost hn (2*(i+1)) (by omega)
  have hk : 0 ≤ Article169.B90N06.k := by norm_num [Article169.B90N06.k]
  have hx : Article169.B90N06.k ≤ 1 := by norm_num [Article169.B90N06.k]
  have hn' : (0:ℝ) ≤ ((∑ j ∈ range (2*(i+1)), Article169.B90N18.Micro.intc j : ℚ):ℝ) := by
    apply Rat.cast_nonneg.mpr
    exact sum_nonneg fun j hj => (Article169.B90N18.Micro.lines j
      (mem_range.mpr ((mem_range.mp hj).trans_le (by omega)))).2.1
  have hb : (0:ℝ) ≤ (steps i:ℝ) := by
    apply Rat.cast_nonneg.mpr
    exact sum_nonneg fun j _ => by unfold Article169.B90N18.Micro.bill; positivity
  exact hc.trans ((mul_le_mul_of_nonneg_left (sub_le_self _
    (mul_nonneg hn' (by norm_num [Article169.A93N17.Micro.saving]))) hk).trans
      (mul_le_of_le_one_left hb hx))

lemma count (N i : ℕ) :
    (∑ p ∈ V20.survivors N, ((inc N p i).card:ℝ)) =
      ∑ q ∈ band N i, S14.count N q := by
  simp only [inc,S14.count,← sum_boole]
  exact sum_comm

lemma segment (hn : threshold ≤ N) (he : Even N) (hi : i ∈ range 28) :
    (∑ p ∈ V20.survivors N, ((inc N p i).card:ℝ)) ≤
      (steps i:ℝ) * BE11.base N + 0.000000000000504 * H N := by
  have hm : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have herr := (sum_le_sum_of_subset_of_nonneg (inside hi)
    (f := excess N (R70A12.wide N)) (fun _ _ _ => abs_nonneg _)).trans (C89N02.fullBV hn he)
  rw [count]
  refine le_trans (sum_le_sum fun q hq =>
    C89N02.upper_test hn he (mem_filter.mp (V04.mem_band.mp hq).1).2) ?_
  rw [sum_add_distrib,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mass hn hi) hm) herr

theorem low_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, (low N p:ℝ)) ≤ 5.999109620977 * H N := by
  simp only [low,Nat.cast_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun _ hi => segment hn he hi) ?_
  rw [sum_add_distrib,← sum_mul,← Rat.cast_sum,numeric,sum_const,card_range,
      nsmul_eq_mul,Nat.cast_ofNat]
  push_cast
  unfold BE11.base
  linarith only [Triples74.scale hn he,P13.hpos (above hn)]

lemma lower (hm : q ∈ C89N02.marks N) (hd : q ∣ N-p) (n : ℕ) :
    8703 + 10 * (n:ℝ) ≤ 100000 * size N q +
      10 * ∑ i ∈ range n, ((inc N p i).card:ℝ) := by
  obtain ⟨hp,hn,hl,_⟩ := V04.mem_band.mp hm
  induction n with
  | zero =>
    simp only [Nat.cast_zero,range_zero,sum_empty]
    unfold ordinary at hl
    linarith
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    by_cases hh : size N q < limit n
    · have hc : (1:ℝ) ≤ (inc N p n).card := Nat.one_le_cast.mpr
        (card_pos.mpr ⟨q,mem_filter.mpr ⟨V04.mem_band.mpr ⟨hp,hn,hl,hh⟩,hd⟩⟩)
      linarith only [ih,hc]
    exact (endpoint n).trans ((mul_le_mul_of_nonneg_left (not_lt.mp hh) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity)))

/-- On [0] the first factor is charged by its distance from 0.08983.
This supplies 28 additional steps, with no assumption about its distribution. -/
lemma improved (hn : threshold ≤ N) (hp : p ∈ A100N04.paying N)
    (hs : V20.low N (N-p) = [0]) :
    4*31370 + 280 ≤ 100000 + credit (V20.low N (N-p)) +
      1725 * (U18.band N (N-p) 0 19).card + 10 * total N p + 10 * low N p := by
  obtain ⟨hk,hc⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp hk).1
  have hr := (mem_filter.mp (mem_filter.mp hf).1).2.1
  obtain ⟨r,hg,hd,hl,_⟩ := A100N04.pivot_exists hn hf hc
  rw [hs,show A100N04.pivot [0] = 0 by decide] at hl
  have hm := A100N04.late_subset hn hg
  have hr' : r ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨(mem_filter.mp (V04.mem_band.mp hm).1).2,hd,(zero_lt_one.trans hr.1).ne'⟩
  have hv := lower hm hd 28
  rw [← Nat.cast_sum,Nat.cast_ofNat] at hv
  change (8703:ℝ) + 10 * 28 ≤ 100000 * size N r + 10 * low N p at hv
  have h : (∑ q ∈ (N-p).primeFactors,
      ((31370:ℝ) + if q = r then 280 - 10 * (low N p:ℝ) else 0)) ≤
      ∑ q ∈ (N-p).primeFactors, (100000 * size N q + disc (level N q) +
        (if q ∈ U18.band N (N-p) 0 19 then 1725 else 0) +
        (∑ i ∈ range 192, if q ∈ hits N p i then (10:ℝ) else 0)) := by
    refine sum_le_sum fun q hq => ?_
    by_cases hqr : q = r
    · subst q
      rw [ite_eq_left rfl,hl,show disc 0 = 22667 by decide,Nat.cast_ofNat]
      have ht : 0 ≤ ∑ i ∈ range 192, (if r ∈ hits N p i then (10:ℝ) else 0) :=
        sum_nonneg fun _ _ => ite_nonneg (by norm_num) le_rfl
      split <;> linarith only [hv,ht]
    rw [ite_eq_right hqr,add_zero]
    exact A101N04.local_size hr hq
  have hb : U18.band N (N-p) 0 19 ⊆ (N-p).primeFactors := filter_subset _ _
  have ht : (∑ q ∈ (N-p).primeFactors, ∑ i ∈ range 192,
      if q ∈ hits N p i then (10:ℝ) else 0) = (total N p:ℝ) * 10 := by
    rw [sum_comm,A101N04.total,Nat.cast_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show hits N p i ⊆ (N-p).primeFactors from filter_subset _ _),sum_const,nsmul_eq_mul]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left hr',sum_const,nsmul_eq_mul,
      A101N04.four hf,Nat.cast_ofNat,sum_add_distrib,sum_add_distrib,
      sum_add_distrib,← mul_sum,← Nat.cast_sum,← A101N04.credit_eq,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr hb,sum_const,nsmul_eq_mul,ht] at h
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  have hu : (∑ q ∈ (N-p).primeFactors, size N q) ≤ 1 :=
    BG02.sum_size (above hn) (Nat.sub_le N p)
  linarith only [h,hu]

def demand (s : List ℕ) (b : ℕ) := need s b + if s = [0] then 28 else 0

def unitsDue (N p : ℕ) :=
  demand (V20.low N (N-p)) (U18.band N (N-p) 0 19).card

lemma enough (hn : threshold ≤ N) (hp : p ∈ A100N04.paying N) :
    unitsDue N p ≤ total N p + low N p := by
  unfold unitsDue demand
  split
  · rename_i hs
    have h := improved hn hp hs
    have hc : credit (V20.low N (N-p)) = 22667 := by rw [hs]; decide
    have hb := A101N04.tariff_count N (N-p)
    rw [hs,show ([0].map tag).sum = 0 by decide] at hb
    unfold need
    omega
  · have h := A101N04.enough hn (mem_filter.mp (mem_filter.mp hp).1).1
    unfold required at h
    omega

def ok (s : List ℕ) (b : ℕ) : Prop :=
  b ≤ (s.map tag).sum →
    A99N04.eval s ≤ 2 + 7924528 * (b : ℤ) + 102252 * (demand s b : ℤ)

instance (s : List ℕ) (b : ℕ) : Decidable (ok s b) := by unfold ok; infer_instance

set_option maxHeartbeats 50000000 in
theorem table : positive.all (fun s => decide (∀ b : Fin 5, ok s b)) = true := by
  decide +kernel

def extra (N p : ℕ) :=
  early N p + 0.0102252 * (((total N p + low N p : ℕ):ℝ) - unitsDue N p)

lemma extra_nn (hn : threshold ≤ N) (hp : p ∈ A100N04.paying N) : 0 ≤ extra N p :=
  add_nonneg (by unfold early; positivity)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr (enough hn hp))))

theorem row (hp : p ∈ A100N04.paying N) :
    cost N p + extra N p ≤ 0.0000002 + 0.0102252 * ((total N p + low N p : ℕ):ℝ) := by
  obtain ⟨hr,hs⟩ := mem_filter.mp (mem_filter.mp hp).1
  have h4 := A101N04.four hr
  have hb := card_le_card (show U18.band N (N-p) 0 19 ⊆ (N-p).primeFactors from filter_subset _ _)
  have hu := of_decide_eq_true (List.all_eq_true.mp table _ hs)
    ⟨(U18.band N (N-p) 0 19).card,by omega⟩ (A101N04.tariff_count N (N-p))
  have hx := (Int.cast_le (R:=ℝ)).mpr hu
  dsimp only at hx
  push_cast at hx
  have eq : units (V20.low N (N-p)) = A99N04.eval (V20.low N (N-p)) := by
    rw [units,Article169.M67.transpose]
    rfl
  have hp' := (mem_filter.mp hp).2
  unfold cost at hp' ⊢
  rw [max_eq_left (le_of_not_gt fun h => hp' (max_eq_right h.le)),
    W,ite_eq_left (mem_filter.mp (mem_filter.mp hr).1).2.1,V20.units_low,eq,V19.pay_eq_three]
  unfold extra early unitsDue
  linarith only [hx]

/-- Unused incidence budget on nonpaying rows and the two actual early
tariffs plus unused layers on paying rows. -/
def refund (N : ℕ) :=
  0.0102252 * (∑ p ∈ V20.survivors N \ A100N04.paying N, ((total N p + low N p:ℕ):ℝ)) +
    ∑ p ∈ A100N04.paying N, extra N p

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N :=
  add_nonneg (by positivity) (sum_nonneg fun _ hp => extra_nn hn hp)

theorem rank4_refund (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 + refund N ≤ 1.328582143319 * H N := by
  have hr := sum_le_sum fun p hp => row (N:=N) (p:=p) hp
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hr
  have hw : (∑ p ∈ V20.survivors N, ((total N p + low N p:ℕ):ℝ)) ≤
      123.932646029643 * H N + 5.999109620977 * H N := by
    simp only [Nat.cast_add,sum_add_distrib]
    exact add_le_add (A101N04.window_bound hn he) (low_bound hn he)
  rw [← sum_sdiff (A101N04.sub N)] at hw
  rw [A101N04.exact hn,refund]
  linarith only [hr,hw,A101N04.small_bill hn he,P13.hpos (above hn)]

theorem rank4 (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 ≤ 1.328582143319 * H N :=
  (le_add_of_nonneg_right (refund_nn hn)).trans (rank4_refund hn he)

theorem joint (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 ≤ min (1.328582143319 * H N - refund N)
      (1.393068863137 * H N - A101N04.refund N) :=
  le_min (le_sub_iff_add_le.mpr (rank4_refund hn he))
    (le_sub_iff_add_le.mpr (A101N04.rank4_refund hn he))

#print axioms low_bound
#print axioms refund_nn
#print axioms rank4_refund
#print axioms rank4
#print axioms joint
end Article169.A102N04
end

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A102N04.Switch
open Finset Real Tables Angle Pricing Sift A99N04 Charge55
open V04 (size)
open A101N04 (tag early total hits need required)
open private Article169.M67.transpose from Article169.M67
open A101N19 (count cols)
open A90N09.Lift (restrict Tagged admissible)
open A88N05 (region survivors partners)
open C86N05 (strip rem)
open A95N10 (logpos)
open private Article169.A94N20.strip_mass Article169.A94N20.eps from A94N20
open private Article169.A93N12.prime_count from A93N12
variable {N p q m : ℕ} {a b : ℝ}

def box (N : ℕ) := strip N 0.087 0.1165 ×ˢ strip N 0.2945 0.30434 ×ˢ strip N 0.2945 0.30925
def prod (x : ℕ × ℕ × ℕ) := x.1*x.2.1*x.2.2
def rows (N : ℕ) := restrict ((box N).image prod) N
def out (N : ℕ) := survivors (rows N) (cols N) N

lemma reciprocal (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hab : a ≤ b) :
    (∑ r ∈ strip N a b, (1:ℝ)/r) ≤ (b-a+1/10^25)/a := by
  have hp : 0 < a := by linarith
  rw [le_div_iff₀ hp,sum_mul]
  refine (sum_le_sum ?_).trans ((Article169.A94N20.strip_mass hn ha hab).trans ?_)
  · intro r hr
    have h := (mem_filter.mp hr).2.1
    unfold C86N05.W
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  · norm_num [Article169.A94N20.eps]

lemma volume (hn : threshold ≤ N) : (∑ m ∈ rows N, (1:ℝ)/m) ≤ 0.000578 := by
  have hs : rows N ⊆ (box N).image prod := (filter_subset _ _).trans inter_subset_left
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  have eq : (∑ x ∈ box N, (1:ℝ)/prod x) =
      (∑ r ∈ strip N 0.087 0.1165, (1:ℝ)/r) *
      (∑ s ∈ strip N 0.2945 0.30434, (1:ℝ)/s) *
      (∑ t ∈ strip N 0.2945 0.30925, (1:ℝ)/t) := by
    simp only [box,prod,sum_product,Nat.cast_mul]
    rw [mul_assoc,sum_mul]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    simp [one_div,mul_comm,mul_assoc]
  rw [eq]
  have h1 := reciprocal hn le_rfl (by norm_num : (0.087:ℝ) ≤ 0.1165)
  have h2 := reciprocal hn (by norm_num) (by norm_num : (0.2945:ℝ) ≤ 0.30434)
  have h3 := reciprocal hn (by norm_num) (by norm_num : (0.2945:ℝ) ≤ 0.30925)
  exact (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num))
    h3 (by positivity) (by norm_num)).trans (by norm_num)

lemma row_count (hn : threshold ≤ N) (hm : m ∈ rows N) :
    A101N19.count N m ≤ (3.4 * ((N:ℝ)/log N)) * (1/m:ℝ) := by
  have hl := logpos hn
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have hm' : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp
    ((admissible ((box N).image prod) N).range hm)).1
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hm'
  unfold A101N19.count
  by_cases he : (partners (cols N) N m).Nonempty
  · obtain ⟨t,ht⟩ := he
    obtain ⟨hc,hb⟩ := mem_filter.mp ht
    have hx := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp hc).2.2
    rw [log_rpow hN] at hx
    have hle : (t:ℝ) ≤ (N:ℝ)/m := by
      rw [le_div_iff₀ hp,mul_comm]
      exact_mod_cast hb
    have hu : 0.2945 * log N ≤ log ((N:ℝ)/m) :=
      hx.le.trans (log_le_log (Nat.cast_pos.mpr (mem_filter.mp hc).2.1.pos) hle)
    have hh : 10^38 ≤ log ((N:ℝ)/m) := by linarith only [hu,Grid80.tall hn]
    have h := Article169.A93N12.prime_count
      (by linarith only [hh,log_le_sub_one_of_pos (div_pos hN hp)]) hh
      (partners (cols N) N m) (by
        intro t ht
        obtain ⟨ht,hb⟩ := mem_filter.mp ht
        refine ⟨((A101N19.band hn).point _ ht).1,(le_div_iff₀ hp).mpr ?_⟩
        rw [mul_comm]
        exact_mod_cast hb)
    rw [show 3.4 * ((N:ℝ)/log N) * (1/m:ℝ) = 3.4 * ((N:ℝ)/m) / log N by ring,
      le_div_iff₀ hl]
    linarith only [h,div_pos hN hp,mul_le_mul_of_nonneg_left hu
      (Nat.cast_nonneg (α:=ℝ) (partners (cols N) N m).card)]
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  positivity

theorem out_bound (hn : threshold ≤ N) (he : Even N) :
    ((out N).card:ℝ) ≤ 0.015722 * H N := by
  have ht := A101N19.transfer hn he (admissible ((box N).image prod) N)
  have hh : ∑ m ∈ rows N, A101N19.hits N m = ((out N).card:ℝ) := by
    simpa [A101N19.hits,out,survivors] using Clip94.fibers N (rows N) (cols N)
      (fun x => (rem N x).Prime) (fun _ => 1)
  change (∑ m ∈ rows N, (A101N19.hits N m - A90N09.rate N * A101N19.count N m)) ≤ _ at ht
  rw [sum_sub_distrib,← mul_sum,hh] at ht
  have hc := sum_le_sum fun m hm => row_count hn (m:=m) hm
  rw [← mul_sum] at hc
  have hl := logpos hn
  have hv := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left
    (volume hn) (by positivity))) (A90N09.rate_nn N)
  have eq : A90N09.rate N * (3.4 * ((N:ℝ)/log N) * 0.000578) =
      8.000000000000000016 * 3.4 * 0.000578 * H N := by unfold A90N09.rate H; ring
  linarith only [ht,hv,eq,P13.hpos (above hn)]

def singles (N : ℕ) := (A100N04.paying N).filter fun p =>
  (V20.low N (N-p)).length = 1

lemma increasing (hn : threshold ≤ N) {r s : ℕ} (pr : r.Prime) (hrs : r < s) :
    size N r < size N s := div_lt_div_of_pos_right
      (log_lt_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_lt.mpr hrs)) (logpos hn)

lemma low_level {r : ℕ} (h : size N r < 0.2945) : level N r < 16 := by
  by_contra! ht
  have hh := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp ht
  change ((589/2000 : ℚ) : ℝ) ≤ size N r at hh
  push_cast at hh
  linarith

lemma embed (hn : threshold ≤ N) (hp : p ∈ singles N) :
    ∃ x ∈ out N, rem N x = p := by
  obtain ⟨hpay,h1⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp (mem_filter.mp hpay).1).1
  obtain ⟨hl,h4⟩ := mem_filter.mp hf
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
  obtain ⟨pp,pl,_,_,hsq⟩ := Exceptions.conditions hc hr
  have hs := ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup hsq.nodup_primeFactorsList).pairwise
  have ht := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt pl)
  obtain ⟨r,s,t,u,hw⟩ : ∃ r s t u, (N-p).primeFactorsList = [r,s,t,u] := by
    match e : (N-p).primeFactorsList with
    | [r,s,t,u] => exact ⟨r,s,t,u,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp [e] at h4
  rw [hw] at hs ht
  have hrs := (List.pairwise_cons.mp hs).1 s (by simp)
  have hst := (List.pairwise_cons.mp hs.tail).1 t (by simp)
  have htu := (List.pairwise_cons.mp hs.tail.tail).1 u (by simp)
  have hm (v : ℕ) (hv : v ∈ [r,s,t,u]) : v ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by rwa [hw])
  have hlt := Nat.sub_lt (pp.pos.trans pl) pp.pos
  have mem (v : ℕ) (hv : v ∈ [r,s,t,u]) : v ∈ primes N :=
    mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors (hm _ hv)).trans_lt hlt),
      Nat.prime_of_mem_primeFactors (hm _ hv)⟩
  have mr := mem r (by simp)
  have ms := mem s (by simp)
  have mt := mem t (by simp)
  have mu := mem u (by simp)
  have pr : r.Prime := (mem_filter.mp mr).2
  have ps : s.Prime := (mem_filter.mp ms).2
  have pt : t.Prime := (mem_filter.mp mt).2
  have pu : u.Prime := (mem_filter.mp mu).2
  have h₁ := increasing hn pr hrs
  have h₂ := increasing hn ps hst
  have h₃ := increasing hn pt htu
  have hslo : 0.2945 ≤ size N s := by
    by_contra! hs'
    rw [V20.low,marks,List.dedup_eq_self.mpr hsq.nodup_primeFactorsList,hw,
      ((List.perm_insertionSort (· ≤ ·) _).filter (fun x => decide (x < 16))).length_eq] at h1
    simp [low_level hs',low_level (h₁.trans hs')] at h1
  have hrlo : 0.087 ≤ size N r := le_trans (by norm_num : (0.087:ℝ) ≤ 100/1149)
    (hr.2 r (hm r (by simp)))
  have e : r*s*t*u = N-p := by simpa [mul_assoc] using ht
  have hle := e.trans_le (Nat.sub_le N p)
  have hb : size N r + size N s + size N t + size N u ≤ 1 := by
    have hz := BG02.sum_size (above hn) (Nat.sub_le N p)
    change (∑ q ∈ (N-p).primeFactorsList.toFinset, size N q) ≤ 1 at hz
    rw [List.sum_toFinset _ hsq.nodup_primeFactorsList,hw] at hz
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hz
    linarith only [hz]
  have hbox : r*s*t ∈ (box N).image prod :=
    mem_image.mpr ⟨(r,s,t),mem_product.mpr ⟨mem_filter.mpr ⟨mr,hrlo,by linarith⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨ms,hslo,by linarith⟩,
        mem_filter.mpr ⟨mt,hslo.trans h₂.le,by linarith⟩⟩⟩,rfl⟩
  have hw' : Product85.w N < r := by
    by_contra! h
    have hh := log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr h)
    linarith only [hh,logpos hn,(le_div_iff₀ (logpos hn)).mp hrlo,Product85.w_upper hn]
  have hg : Tagged N (r*s*t) := by
    refine ⟨r,fun v hv hd => ?_⟩
    have pv := Sift.is_prime N _ v hv
    have hx : size N v < 0.16666666666666666666 := (mem_filter.mp hv).2.1
    rcases pv.dvd_mul.mp hd with h|h
    · rcases pv.dvd_mul.mp h with h'|h'
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pv pr).mp h'
        exact ⟨rfl,Shift89.side_large hn pr hrlo⟩
      rw [(Nat.prime_dvd_prime_iff_eq pv ps).mp h'] at hx
      linarith
    rw [(Nat.prime_dvd_prime_iff_eq pv pt).mp h] at hx
    linarith
  have hrw : r*s*t ∈ rows N := mem_filter.mpr ⟨mem_inter.mpr ⟨hbox,mem_Ioc.mpr
    ⟨hw'.trans_le ((Nat.le_mul_of_pos_right _ ps.pos).trans (Nat.le_mul_of_pos_right _ pt.pos)),
      (Nat.le_mul_of_pos_right _ pu.pos).trans hle⟩⟩,hg⟩
  have hu : u ∈ cols N := by
    have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_range.mp (mem_filter.mp mu).1).le),pu,?_⟩
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pu.pos),log_rpow hN]
    exact (lt_div_iff₀ (logpos hn)).mp (hslo.trans_lt (h₂.trans h₃))
  have eq : rem N (r*s*t,u) = p := by change N-r*s*t*u = p; rw [e,Nat.sub_sub_self pl.le]
  exact ⟨(r*s*t,u),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hrw,hu⟩,hle⟩,
    eq.symm ▸ pp⟩,eq⟩

theorem singles_bound (hn : threshold ≤ N) (he : Even N) :
    ((singles N).card:ℝ) ≤ 0.015722 * H N := by
  have hs : singles N ⊆ (out N).image (rem N) := fun _ hp => mem_image.mpr (embed hn hp)
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (out_bound hn he)
def ok (s : List ℕ) (b : ℕ) : Prop :=
  b ≤ (s.map tag).sum →
    A99N04.eval s ≤ 2 + 7924528 * (b : ℤ) + 81697 * (need s b : ℤ) +
      (if s.length = 1 then 8700000 else 0)

instance (s : List ℕ) (b : ℕ) : Decidable (ok s b) := by unfold ok; infer_instance

set_option maxHeartbeats 50000000 in
theorem table : positive.all (fun s => decide (∀ b : Fin 5, ok s b)) = true := by
  decide +kernel

def extra (N p : ℕ) :=
  early N p + 0.0081697 * ((total N p:ℝ) - required N p)

lemma extra_nn (hn : threshold ≤ N) (hp : p ∈ A100N04.paying N) : 0 ≤ extra N p :=
  add_nonneg (by unfold early; positivity)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr (A101N04.enough hn (mem_filter.mp (mem_filter.mp hp).1).1))))

theorem row (hp : p ∈ A100N04.paying N) :
    cost N p + extra N p ≤ 0.0000002 + 0.0081697 * (total N p:ℝ) +
      (if p ∈ singles N then 0.87 else 0) := by
  obtain ⟨hr,hs⟩ := mem_filter.mp (mem_filter.mp hp).1
  have h4 := A101N04.four hr
  have hb := card_le_card (show U18.band N (N-p) 0 19 ⊆ (N-p).primeFactors from filter_subset _ _)
  have hu := of_decide_eq_true (List.all_eq_true.mp table _ hs)
    ⟨(U18.band N (N-p) 0 19).card,by omega⟩ (A101N04.tariff_count N (N-p))
  have hx := (Int.cast_le (R:=ℝ)).mpr hu
  dsimp only at hx
  push_cast at hx
  have eq : units (V20.low N (N-p)) = A99N04.eval (V20.low N (N-p)) := by
    rw [units,Article169.M67.transpose]
    rfl
  have hp' := (mem_filter.mp hp).2
  unfold cost at hp' ⊢
  rw [max_eq_left (le_of_not_gt fun h => hp' (max_eq_right h.le)),
    W,ite_eq_left (mem_filter.mp (mem_filter.mp hr).1).2.1,V20.units_low,eq,V19.pay_eq_three]
  unfold extra early required
  simp only [singles,mem_filter,hp,true_and]
  split <;> rename_i hv <;> simp only [hv,↓reduceIte] at hx <;> linarith only [hx]

/-- Unused incidence budget on nonpaying rows and the two actual early
tariffs plus unused layers on paying rows. -/
def refund (N : ℕ) :=
  0.0081697 * (∑ p ∈ V20.survivors N \ A100N04.paying N, (total N p:ℝ)) +
    ∑ p ∈ A100N04.paying N, extra N p

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N :=
  add_nonneg (by positivity) (sum_nonneg fun _ hp => extra_nn hn hp)

theorem rank4_refund (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 + refund N ≤ 1.026174633708 * H N := by
  have hr := sum_le_sum fun p hp => row (N:=N) (p:=p) hp
  have hs : singles N ⊆ A100N04.paying N := filter_subset _ _
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,← mul_sum] at hr
  have hw := A101N04.window_bound hn he
  rw [← sum_sdiff (A101N04.sub N)] at hw
  rw [A101N04.exact hn,refund]
  linarith only [hr,hw,singles_bound hn he,A101N04.small_bill hn he,P13.hpos (above hn)]

theorem rank4 (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 ≤ 1.026174633708 * H N :=
  (le_add_of_nonneg_right (refund_nn hn)).trans (rank4_refund hn he)

theorem joint (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 ≤ min (1.026174633708 * H N - refund N)
      (1.393068863137 * H N - A101N04.refund N) :=
  le_min (le_sub_iff_add_le.mpr (rank4_refund hn he))
    (le_sub_iff_add_le.mpr (A101N04.rank4_refund hn he))

#print axioms singles_bound
#print axioms refund_nn
#print axioms rank4_refund
#print axioms rank4
#print axioms joint
end Article169.A102N04.Switch
end

namespace Article169.A102N04
open Tables Angle Pricing
variable {N : ℕ}

theorem combined (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 ≤ min (1.026174633708 * H N - Switch.refund N)
      (1.328582143319 * H N - refund N) :=
  le_min (le_sub_iff_add_le.mpr (Switch.rank4_refund hn he))
    (le_sub_iff_add_le.mpr (rank4_refund hn he))

#print axioms combined

end Article169.A102N04
