import Close88
import Volume88

/-! Charges on the actual surviving single-side rows.
The two least factors determine the cutting coordinate; cells are summed
only over the indicated subinterval of the A88N15 grid. Above 1/2 the
ordering of the last two primes changes the domain into a triangle. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5200000
open scoped Classical
namespace Article169.B89N16
open Finset Real Charge55 Sift A88N15
open C86N05 (strip W partners mulPair)
open A88N16 (InBand W_le wnn len up down)
open Cut87 (bill)
open V04 (size)
open Volume88 (sideRows)
open private Article169.A88N15.cover Article169.A88N15.partner_scaled
    Article169.A88N15.unit_scaled Article169.A88N15.sum_acc
    Article169.A88N15.identify from A88N15
variable {N a n p m r s : ℕ}

def block (N a n : ℕ) := products N 0.105 0.1345 (z a) (z (a+n))
def tariff (w : ℕ → ℕ → ℕ) (a n : ℕ) :=
  accumulate (fun i => accumulate (fun j => price w i (a+j)) n) 118

def mass (N : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) := ∑ m ∈ S, g m * ((partners N m).card:ℝ)

theorem partial_weight (hn : threshold ≤ N)
    (g : ℕ → ℝ) (w : ℕ → ℕ → ℕ)
    (hg : ∀ m, 0 ≤ g m)
    (hw : ∀ {i j m : ℕ}, i < 118 → m ∈ cell N i j → g m * 1.00002 ≤ (w i j:ℝ)/1000000)
    (hn' : 0 < n) (he : a+n ≤ 915) :
    mass N (block N a n) g ≤ (tariff w a n:ℝ) / 10^12 * ((N:ℝ)/log N) := by
  let f (m : ℕ) := g m * ((partners N m).card:ℝ)
  have hf : ∀ m, 0 ≤ f m := fun m => mul_nonneg (hg m) (Nat.cast_nonneg _)
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  unfold mass
  have h1 : 0.105 = x 0 := by norm_num [x,X]
  have h2 : 0.1345 = x 118 := by norm_num [x,X]
  rw [block,h1,h2]
  refine (Article169.A88N15.cover hf x (fun l u => products N l u (z a) (z (a+n)))
    ?_ 118 (by decide)).trans ?_
  · intro l u v m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,hl,hh,ht,h4⟩ := mem_products.mp hm
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h,h3,hl,hh,ht,h4⟩)
    exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h,h2,h3,hl,hh,ht,h4⟩)
  have rows : ∀ i ∈ range 118, ∑ m ∈ products N (x i) (x (i+1)) (z a) (z (a+n)), f m ≤
       ∑ j ∈ range n, (price w i (a+j):ℝ) / 10^12 * ((N:ℝ)/log N) := by
    intro i hi
    have hi := mem_range.mp hi
    have hcov := Article169.A88N15.cover hf (fun j => z (a+j))
      (products N (x i) (x (i+1))) (by
        intro l u v m hm
        obtain ⟨r,s,hr,hs,h1,h2,h3,hl,hh,ht,h4⟩ := mem_products.mp hm
        rcases le_total (size N r + size N s) u with h|h
        · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,hl,h,ht,h4⟩)
        exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,h,hh,ht,h4⟩)) n hn'
    refine hcov.trans (sum_le_sum fun j hj => ?_)
    have hj := mem_range.mp hj
    have hq : a+j < 915 := by omega
    refine cell_price (w:=w) (f:=f) hn hi hq hd ?_
    intro m hm
    have h := mul_le_mul_of_nonneg_left (Article169.A88N15.partner_scaled hn hq hm) (hg m)
    have h' := mul_le_mul_of_nonneg_right (hw hi hm)
      (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
    unfold f
    linarith only [h,h']
  refine (sum_le_sum rows).trans_eq ?_
  simp only [← sum_mul,← sum_div,Article169.A88N15.sum_acc,tariff]

def toll (a n : ℕ) := tariff billW a n

theorem partial_grid (hn : threshold ≤ N)
    (hn' : 0 < n) (he : a+n ≤ 915) :
    volume N (block N a n) ≤ (toll a n:ℝ) / 10^12 * ((N:ℝ)/log N) := by
  rw [volume_eq]
  exact partial_weight hn (unit N) billW (unit_nonneg N)
    (fun hi hm => Article169.A88N15.unit_scaled hi hm) hn' he

theorem block_bound (hn : threshold ≤ N) (he : Even N)
    (hn' : 0 < n) (hh : a+n ≤ 915) :
    bill N (portion N (block N a n)) ≤ (8.001617522 * ((toll a n:ℝ) / 10^12) + 1/10^99) * H N := by
  have sub : block N a n ⊆ products N 0.105 0.1345 0.27 (z (a+n)) := by
    intro m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,hl,hu,ht,h4⟩ := mem_products.mp hm
    exact mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,by linarith only [h1,h3],hu,ht,h4⟩
  have h := mul_le_mul_of_nonneg_left (partial_grid hn hn' hh) (Band88.rate_nn N)
  rw [Band88.to_H] at h
  linarith only [h,Band88.switch_bill hn he (Band88.admissible hn sub)]

set_option maxHeartbeats 90000000 in
theorem first_grid : toll 315 80 = 4002457982 := by decide +kernel

set_option maxHeartbeats 90000000 in
theorem second_grid : toll 395 120 = 6798280947 := by decide +kernel

set_option maxHeartbeats 115000000 in
theorem center_grid : toll 515 400 = 24222274270 := by decide +kernel


variable {k A B : ℝ}

/-- The hypotenuse is imposed by s < t in r*s*t = N-p. -/
def edge (N : ℕ) (k : ℝ) (r : ℕ) :=
  (strip N (k - size N r) ((1-size N r)/2)).filter fun s => r*s ≤ N

def fan (N : ℕ) (k : ℝ) :=
  ((strip N 0.105 0.1345).sigma (edge N k)).image mulPair

lemma support_fan (hk : 0.5 ≤ k) :
    fan N k ⊆ products N 0.105 0.1345 0.27 0.56725 := by
  intro m hm
  obtain ⟨⟨r,s⟩,h,rfl⟩ := mem_image.mp hm
  obtain ⟨hr,hs⟩ := mem_sigma.mp h
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,hN⟩ := mem_filter.mp hs
  obtain ⟨hs,h1,h2⟩ := mem_filter.mp hs
  exact mem_products.mpr ⟨r,s,hr,hs,hl,hu,by linarith only [hk,h1,hu],
    by linarith only [h1,hk],by linarith only [hu,h2],hN,rfl⟩

def term (N m : ℕ) := unit N m * ((partners N m).card:ℝ)

/-- With z=x+y and z≥k, y(1-z) is minimized at the lower edge.
This keeps the moving length even when the first prime is very small. -/
lemma edge_price (hn : threshold ≤ N) (hk : 0.5 ≤ k)
    (hr : r ∈ strip N 0.105 0.1345) (hs : s ∈ edge N k r) :
    (r:ℝ) * (k-size N r) * (1-k) * term N (r*s) ≤
    W N s * (0.178 * 1.00002 * ((N:ℝ)/log N)) := by
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  obtain ⟨hs,hN⟩ := mem_filter.mp hs
  obtain ⟨hs,h1,h2⟩ := mem_filter.mp hs
  have hM : r*s ∈ products N 0.105 0.1345 0.27 (size N r + size N s) :=
    mem_products.mpr ⟨r,s,hr,hs,hl,hu,by linarith only [hk,h1,hu],
      by linarith only [h1,hk],le_rfl,hN,rfl⟩
  have hprod : (k-size N r) * (1-k) ≤ size N s * (1-(size N r + size N s)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ 1-k-size N s by linarith only [h1,h2])]
  have hz : size N r + size N s ≤ 0.5882 := by linarith only [hu,h2]
  have hc := partner_count hn hz hM
  have hpos : 0 < 1 - (size N r + size N s) := by linarith only [hz]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hpos] at hc
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hr).2.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hs).2.pos
  have hys : 0 ≤ size N s := by linarith only [h1,hk,hu]
  have hnn : 0 ≤ unit N (r*s) := unit_nonneg _ _
  have hu' : unit N (r*s) ≤ 0.178 := min_le_left _ _
  have h0 : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  unfold term
  calc
    _ ≤ (r:ℝ) * size N s * (unit N (r*s) *
          (((partners N (r*s)).card:ℝ) * (1-(size N r + size N s)))) := by
      linarith only [mul_le_mul_of_nonneg_left hprod
        (show 0 ≤ (r:ℝ) * unit N (r*s) * (partners N (r*s)).card by positivity)]
    _ ≤ (r:ℝ) * size N s * (0.178 * (1.00002 * ((N:ℝ)/log N) * ((r*s:ℕ):ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu' hc
        (mul_nonneg (Nat.cast_nonneg _) hpos.le) (by norm_num)) (mul_nonneg hr0.le hys)
    _ = _ := by
      unfold W
      rw [Nat.cast_mul]
      field_simp

def LinearCover (k A B : ℝ) : Prop :=
  ∀ x : ℝ, 0.105 ≤ x → x ≤ 0.1345 →
    len (k-x) ((1-x)/2) * (0.178*1.00002) ≤
    (A+B*(x-0.105)) * x * (k-x) * (1-k)

theorem half_cover : LinearCover 0.5 0.450642 1.23295 := by
  intro x hl hu
  have ht := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
  unfold len
  linarith only [hl,hu,ht,mul_nonneg ht (sub_nonneg.mpr hl)]

theorem far_cover : LinearCover 0.53 0.193545 2.4927 := by
  intro x hl hu
  have ht := sq_nonneg (x-0.11975)
  unfold len
  linarith only [hl,hu,ht,mul_nonneg ht (sub_nonneg.mpr hu)]

lemma edge_sum (hn : threshold ≤ N) (hk : 0.5 ≤ k) (hk' : k ≤ 0.5525)
    (h : LinearCover k A B) (hr : r ∈ strip N 0.105 0.1345) :
    ∑ s ∈ edge N k r, term N (r*s) ≤
      W N r * (A+B*(size N r - 0.105)) * ((N:ℝ)/log N) := by
  obtain ⟨hr',hl,hu⟩ := mem_filter.mp hr
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hr').2.pos
  have h0 : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have hm : ∑ s ∈ edge N k r, W N s ≤ len (k-size N r) ((1-size N r)/2) :=
    W_le hn (by linarith only [hk,hu]) (by linarith only [hk',hl])
      (fun _ hs => mem_filter.mp (mem_filter.mp hs).1)
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) * (k-size N r) * (1-k) from
    mul_pos (mul_pos hr0 (by linarith only [hk,hu])) (by linarith only [hk']))
  rw [mul_sum]
  refine (sum_le_sum (fun s hs => edge_price hn hk hr hs)).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (h _ hl hu) h0).trans_eq ?_
  unfold W
  field_simp

def fanArea (A B : ℝ) := A * len 0.105 0.1345 + B * ((len 0.105 0.1345)^2/2)

theorem fan_volume (hn : threshold ≤ N) (hk : 0.5 ≤ k) (hk' : k ≤ 0.5525)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : LinearCover k A B) :
    volume N (fan N k) ≤ fanArea A B * ((N:ℝ)/log N) := by
  have hh : InBand N (strip N 0.105 0.1345) 0.105 0.1345 :=
    fun _ hp => mem_filter.mp hp
  have hm := W_le hn (by norm_num) (by norm_num) hh
  have hi := up hn (by norm_num) (by norm_num) hh
  rw [volume_eq,fan]
  refine (sum_image_le_of_nonneg (g:=mulPair) (f:=term N)
    (fun m _ => mul_nonneg (unit_nonneg _ _) (Nat.cast_nonneg _))).trans ?_
  rw [sum_sigma]
  refine (sum_le_sum (fun r hr => edge_sum hn hk hk' h hr)).trans ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hm ha)
    (mul_le_mul_of_nonneg_left hi hb))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact (sum_congr rfl fun r _ => by ring).le

theorem fan_bound (hn : threshold ≤ N) (he : Even N) (hk : 0.5 ≤ k) (hk' : k ≤ 0.5525)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : LinearCover k A B) :
    bill N (portion N (fan N k)) ≤ (8.001617522 * fanArea A B + 1/10^99) * H N := by
  have hc := mul_le_mul_of_nonneg_left (fan_volume hn hk hk' ha hb h) (Band88.rate_nn N)
  rw [Band88.to_H] at hc
  linarith only [hc,Band88.switch_bill hn he (Band88.admissible hn (support_fan hk))]


/- The sets below are subsets of the original survivor. There is no
enlargement to all the triples when accounting for savings. -/
def coord (N p : ℕ) := size N (firstTwo (N-p))
def slab (N : ℕ) (l h : ℝ) := (sideRows N).filter fun p => l ≤ coord N p ∧ coord N p < h
def aboveCut (N : ℕ) (l : ℝ) := (sideRows N).filter fun p => l ≤ coord N p
def wings (N : ℕ) (l h : ℝ) := sideRows N \ slab N l h

theorem shape (hn : threshold ≤ N) (hp : p ∈ sideRows N) :
    p ∈ triples N ∧ 0.35 ≤ coord N p ∧
    ∃ r s, r ∈ strip N 0.105 0.1345 ∧ s ∈ primes N ∧
      0.16675 ≤ size N s ∧ size N r + 2 * size N s ≤ 1 ∧ r*s ≤ N ∧
      r*s = firstTwo (N-p) ∧ coord N p = size N r + size N s := by
  obtain ⟨hu,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hm,h3,h⟩ := Reduce88.shape hn hu
  obtain ⟨hb',h35⟩ := h.resolve_left (fun hh => hb hh.1)
  have ht : p ∈ triples N := mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb',h3⟩
  obtain ⟨_,_,r,s,t,hr,hs,htt,hrs,hst,e,h1,h2,hsl,_⟩ := factors hn ht
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp htt).2
  have eq : firstTwo (N-p) = r*s := congrArg Prod.fst
    (Article169.A88N15.identify pr ps pt hrs hst e)
  have he : r*s*t ≤ N := e.trans_le (Nat.sub_le _ _)
  refine ⟨ht,h35,r,s,mem_filter.mpr ⟨hr,h1,h2.le⟩,hs,hsl,?_,
    (Nat.le_mul_of_pos_right _ pt.pos).trans he,eq.symm,?_⟩
  · have hr0 := Nat.cast_pos (α:=ℝ) |>.mpr pr.pos
    have hs0 := Nat.cast_pos (α:=ℝ) |>.mpr ps.pos
    have hL : 0 < log N := by linarith only [Grid80.tall hn]
    have hss : r*s*s ≤ N := (Nat.mul_le_mul_left _ hst.le).trans he
    have hlog := log_le_log (mul_pos (mul_pos hr0 hs0) hs0)
      (show (r:ℝ)*s*s ≤ N by exact_mod_cast hss)
    rw [log_mul (mul_pos hr0 hs0).ne' hs0.ne',log_mul hr0.ne' hs0.ne'] at hlog
    unfold size
    rw [← mul_div_assoc,← add_div,div_le_iff₀ hL]
    linarith only [hlog]
  unfold coord
  rw [eq,size,Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne'
    (Nat.cast_pos.mpr ps.pos).ne',add_div]
  rfl

lemma sub_fan (hn : threshold ≤ N) (k : ℝ) :
    aboveCut N k ⊆ portion N (fan N k) := by
  intro p hp
  obtain ⟨hp,hk⟩ := mem_filter.mp hp
  obtain ⟨ht,_,r,s,hr,hs,_,h1,hN,h2,h3⟩ := shape hn hp
  exact mem_filter.mpr ⟨ht,mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨hr,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by linarith only [h3,hk],by linarith only [h1]⟩,hN⟩⟩,h2⟩⟩

lemma sub_rect (hn : threshold ≤ N) (a n : ℕ) :
    slab N (z a) (z (a+n)) ⊆ portion N (block N a n) := by
  intro p hp
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hp
  obtain ⟨ht,_,r,s,hr,hs,h0,_,hN,h2,h3⟩ := shape hn hp
  obtain ⟨hr,h1,h4⟩ := mem_filter.mp hr
  rw [h3] at hl hu
  exact mem_filter.mpr ⟨ht,mem_products.mpr ⟨r,s,hr,hs,h1,h4,h0,hl,hu.le,hN,h2⟩⟩

lemma cover_price {S M : Finset ℕ} (h : S ⊆ portion N M) :
    bill N S ≤ bill N (portion N M) :=
  sum_le_sum_of_subset_of_nonneg h fun _ hm _ =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).2.le

theorem rect (hn : threshold ≤ N) (he : Even N) (a n : ℕ) (h1 : 0 < n)
    (h2 : a+n ≤ 915) :
    bill N (slab N (z a) (z (a+n))) ≤ (8.001617522 * ((toll a n:ℝ) / 10^12) + 1/10^99) * H N :=
  (cover_price (sub_rect hn a n)).trans (block_bound hn he h1 h2)

theorem low (hn : threshold ≤ N) (he : Even N) :
    bill N (slab N 0.35 0.37) ≤ 0.032026137920 * H N := by
  have h := rect hn he 315 80 (by decide) (by decide)
  rw [first_grid,show z 315 = 0.35 by norm_num [z,Z],
    show z (315+80) = 0.37 by norm_num [z,Z]] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem shoulder (hn : threshold ≤ N) (he : Even N) :
    bill N (slab N 0.37 0.4) ≤ 0.054397243945 * H N := by
  have h := rect hn he 395 120 (by decide) (by decide)
  rw [second_grid,show z 395 = 0.37 by norm_num [z,Z],
    show z (395+120) = 0.4 by norm_num [z,Z]] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem central (hn : threshold ≤ N) (he : Even N) :
    bill N (slab N 0.4 0.5) ≤ 0.193817374222 * H N := by
  have h := rect hn he 515 400 (by decide) (by decide)
  rw [center_grid,show z 515 = 0.4 by norm_num [z,Z],
    show z (515+400) = 0.5 by norm_num [z,Z]] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

theorem upper (hn : threshold ≤ N) (he : Even N) :
    bill N (aboveCut N 0.5) ≤ 0.110665781969 * H N := by
  refine (cover_price (sub_fan hn 0.5)).trans ((fan_bound hn he le_rfl
    (by norm_num) (by norm_num) (by norm_num) half_cover).trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num [fanArea,len]) (P13.hpos (above hn)).le

theorem far (hn : threshold ≤ N) (he : Even N) :
    bill N (aboveCut N 0.53) ≤ 0.054364698490 * H N := by
  refine (cover_price (sub_fan hn 0.53)).trans ((fan_bound hn he (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) far_cover).trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num [fanArea,len]) (P13.hpos (above hn)).le

lemma partition (N : ℕ) {l h : ℝ} (hh : l ≤ h) :
    bill N (aboveCut N l) = bill N (slab N l h) + bill N (aboveCut N h) := by
  have hd : Disjoint (slab N l h) (aboveCut N h) :=
    disjoint_left.mpr fun _ hp hq => (mem_filter.mp hp).2.2.not_ge (mem_filter.mp hq).2
  have hu : aboveCut N l = slab N l h ∪ aboveCut N h := by
    ext p
    simp only [aboveCut,slab,mem_filter,mem_union]
    exact ⟨fun ⟨hp,hl⟩ => (lt_or_ge (coord N p) h).imp (fun hv => ⟨hp,hl,hv⟩)
      (fun hv => ⟨hp,hv⟩),fun hv => hv.elim (fun x => ⟨x.1,x.2.1⟩)
        (fun x => ⟨x.1,hh.trans x.2⟩)⟩
  rw [hu,bill,sum_union hd]
  rfl

theorem split (N : ℕ) (l h : ℝ) : bill N (sideRows N) =
    bill N (wings N l h) + bill N (slab N l h) :=
  (sum_sdiff (filter_subset _ _)).symm

lemma start (hn : threshold ≤ N) : aboveCut N 0.35 = sideRows N :=
  filter_true_of_mem (fun _ hp => (shape hn hp).2.1)

theorem outer (hn : threshold ≤ N) (he : Even N) :
    bill N (wings N 0.4 0.5) ≤ 0.197089163834 * H N := by
  have h := partition N (by norm_num : (0.35:ℝ) ≤ 0.37)
  rw [start hn] at h
  linarith only [h,partition N (by norm_num : (0.37:ℝ) ≤ 0.4),
    partition N (by norm_num : (0.4:ℝ) ≤ 0.5),split N 0.4 0.5,low hn he,shoulder hn he,upper hn he]

theorem tips (hn : threshold ≤ N) (he : Even N) :
    bill N (wings N 0.37 0.53) ≤ 0.086390836410 * H N := by
  have h := partition N (by norm_num : (0.35:ℝ) ≤ 0.37)
  rw [start hn] at h
  linarith only [h,partition N (by norm_num : (0.37:ℝ) ≤ 0.53),split N 0.37 0.53,low hn he,far hn he]

theorem side_upper (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) ≤ 0.390906538056 * H N := by
  linarith only [split N 0.4 0.5,outer hn he,central hn he]


/- Use the log-size argument for the hit sets of A88N06.six with
both multiplicities left variable. This excludes (4,7), which had
previously fixed the mixed price in A88N11.signed_row. -/
open A81N07 (stage u)
open A85N11 (adjusted)
open BQ16 (countAt)
open C86N01 (blank)
open A88N11 (cap keep signedSaving fee)
open private Article169.A81N07.free_sub from A81N07
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A88N11.cap_nn from A88N11
open private Article169.B76N16.sizes Article169.B76N16.Y Article169.B76N16.sides
  Article169.B76N16.d5 Article169.B76N16.limits from B76N16
open private Article169.A76N16.hit Article169.A76N16.sides Article169.A76N16.d12
  Article169.A76N16.d34 from A76N16
open private Article169.Next75A18.limits from Next75A18


theorem rank (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    1050 * Base60.b N p + 1345 * u N p ≤ 10000 := by
  have hw := Article169.B76N16.sizes hn hp
  have ha : 0 ≤ ∑ q ∈ Anchor57.start N p, size N q :=
    sum_nonneg fun _ _ => div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  have ho : 0.105 * Base60.b N p ≤ ∑ q ∈ Base60.off N p, size N q := by
    rw [BQ01.card hp,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    exact (Article169.B76N16.limits
      (show q ∈ Article169.B76N16.sides N p from mem_union_left _ (mem_union_left _ hq))).1
  have ht (i : ℕ) (hi : i ∈ Ico 3 6) : 0.1345 * BQ16.countAt N p i ≤
      ∑ q ∈ Article169.A76N16.hit N p i, size N q := by
    change (0.1345:ℝ) * ((Article169.A76N16.hit N p i).card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hl := (Article169.Next75A18.limits hn (by omega : i < 16) (mem_filter.mp hq).1).1
    interval_cases i <;> norm_num [Range52.edge,Tables.edges,List.getD] at hl <;> linarith
  rw [Article169.B76N16.Y,Article169.B76N16.sides,sum_union (Article169.B76N16.d5 N p),
    Article169.A76N16.sides,sum_union (Article169.A76N16.d12 N p),sum_union (Article169.A76N16.d34 N p)] at hw

  have hx : 1050 * (Base60.b N p:ℝ) + 1345 * (u N p:ℝ) ≤ 10000 := by
    unfold u
    push_cast
    linarith only [ha,hw,ho,ht 3 (by decide),ht 4 (by decide),ht 5 (by decide)]
  exact_mod_cast hx

theorem mixed_table : ∀ b ∈ range 10, ∀ t ∈ range 8, 1050*b+1345*t ≤ 10000 → 1 ≤ b →
    16 + 5*(b*t) + 16*b.choose 2 ≤ 16*b + 16*b.choose 3 + 16*t := by decide +kernel

theorem signed_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    C86N02.row N p + A88N11.fee N p + keep N p + 0.055625 * A81N07.hits N p ≤
      (if p ∈ blank N then adjusted N p else 0) + cap N p := by
  by_cases hz : Base60.b N p = 0
  · simpa [A81N07.hits,hz] using A88N11.signed_row hn hf
  have h := rank hn (mem_inter.mp (Support77.clean hn hf)).1
  have ht := Nat.cast_le (α:=ℝ) |>.mpr
    (mixed_table (Base60.b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
      h (by omega))
  have ho : p ∉ blank N := fun hp => hz (mem_filter.mp hp).2.1
  push_cast at ht
  simp [C86N02.row,A88N11.fee,keep,cap,A81N07.hits,hz,ho]
  linarith only [ht]

/- Sum on the original supports of A88N11.paid; the outside-pair
charge and all four pieces of signedSaving are unchanged. -/
private theorem paid (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + 0.178 * A86N11.countPairs N +
      0.055625 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
      Cut87.bill N (blank N) + ∑ p ∈ stage N, cap N p := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht : Unified77.free N ⊆ V20.survivors N :=
    fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have hc := sum_le_sum_of_subset_of_nonneg hs (f:=cap N)
    (fun p hp _ => Article169.A88N11.cap_nn (mem_filter.mp hp).1)
  have hb : (Unified77.free N).filter (fun p => p ∈ blank N) = blank N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h := sum_le_sum fun p (hp : p ∈ Unified77.free N) => signed_row hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hb] at h
  have hp : (∑ p ∈ V20.survivors N \ Unified77.free N, (Balance78.fee N p + A85N11.pair N p +
      0.0221 * (Base60.b N p).choose 2)) =
        ∑ p ∈ V20.survivors N \ Unified77.free N, A88N11.fee N p := by
    refine sum_congr rfl fun p h => ?_
    unfold A88N11.fee
    linarith only [A85N11.paid_pair (mem_sdiff.mp h).1]
  have hx := C86N02.net_identity hn
  rw [C86N02.outside,hp,sum_sdiff_eq_sub ht] at hx
  have heq : (∑ p ∈ V20.survivors N, A88N11.fee N p) =
      0.178 * A86N11.countPairs N + 0.0115 * Fine66.cube N 2 := by
    rw [A86N11.pair_count,Fine66.cube]
    simp only [A88N11.fee,sum_add_distrib,← mul_sum]
  unfold Close87.left Panel87.credit signedSaving Cut87.bill
  linarith only [h,hc,hx,heq]

theorem signed_side (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + signedSaving N ≤ Cut87.bill N (blank N) + 0.409149214465 * H N := by
  have h3 := (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)
  have h := paid hn
  simp only [cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hu := C86N08.singles_upper hn he
  have hl := C86N08.stage_lower hn he
  unfold C86N08.singles at hu
  unfold C86N08.stagePairs at hl
  linarith only [h,hu,hl,h3,C86N08.pairs_lower hn he,A86N11.incidence hn he,P13.hpos (above hn)]


theorem plain_eq (N : ℕ) : Cut87.plain N \ blank N = C86N03.single N := by
  ext p
  simp only [Cut87.plain,blank,C86N03.single,C86N02.single,mem_sdiff,mem_filter]
  by_cases ht : p ∈ B86N11.thin N
  · have := (mem_filter.mp ht).2
    simp only [ht,true_and]
    omega
  simp [ht]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    bill N (C86N03.single N) - Panel87.credit N + signedSaving N ≤ 0.409149214465 * H N := by
  have hs : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  rw [← plain_eq,bill,sum_sdiff_eq_sub hs]
  have h := signed_side hn he
  change bill N (Cut87.plain N) - Panel87.credit N + signedSaving N ≤
    bill N (blank N) + 0.409149214465 * H N at h
  unfold bill at h
  linarith only [h]

/- Price the excess above 5/8 of a full row. The signed count will
supply the other 5/8, charging the rows outside the survivor as well. -/
def excess (N p : ℕ) := max (adjusted N p - 0.11125) 0
def uplift (N m : ℕ) := max (unit N m - 0.11125) 0
def score (N : ℕ) (S : Finset ℕ) : ℝ := ∑ p ∈ S, excess N p
def delta (i j : ℕ) := billW i j - 111252

theorem scaled {i j : ℕ} (hi : i < 118) (hm : m ∈ cell N i j) :
    uplift N m * 1.00002 ≤ (delta i j:ℝ)/1000000 := by
  have h := Article169.A88N15.unit_scaled hi hm
  rw [uplift,max_mul_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1.00002),zero_mul]
  refine max_le ?_ (by positivity)
  have hl : (billW i j:ℝ) ≤ (delta i j:ℝ) + 111252 := by
    exact_mod_cast (show billW i j ≤ delta i j + 111252 by unfold delta; omega)
  linarith only [hl,h]

set_option maxHeartbeats 115000000 in
theorem uplift_grid : tariff delta 315 200 = 2161542475 := by decide +kernel

open C86N05 (region rem)
open Switch88 (loadAt)

lemma excess_nn (N p : ℕ) : 0 ≤ excess N p := le_max_right _ _

lemma thin_price (hp : p ∈ C86N03.single N) (hn : threshold ≤ N) :
    adjusted N p + keep N p = 0.178 := by
  obtain ⟨hb,hu⟩ := C86N03.single_shape hp
  obtain ⟨hf,ha⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hplain : p ∈ Cut87.plain N := mem_sdiff.mpr ⟨(mem_filter.mp hp).1,fun h =>
    zero_ne_one ((mem_filter.mp h).2.1.symm.trans hb)⟩
  have h := A88N11.positive hn hf
  rw [ite_eq_left hplain] at h
  have eq : C86N02.row N p = adjusted N p := by
    rcases le_total (C86N02.row N p) 0 with hl|hl
    · exact (ha.ne (by simpa only [max_eq_right hl] using h)).elim
    rwa [max_eq_left hl] at h
  have hc := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  have ht : countAt N p 2 < 3 := by omega
  rw [← eq,keep,ite_eq_right (fun h => zero_ne_one (h.1.symm.trans hb)),C86N02.row,
    hb,hu,Nat.choose_eq_zero_of_lt ht]
  norm_num [Nat.choose]

theorem excess_switch (hn : threshold ≤ N) (he : Even N) {M : Finset ℕ}
    (hs : Switch88.Admissible M N) :
    score N (portion N M) ≤ Switch88.rate N * mass N M (uplift N) + H N / 10^99 := by
  let T := kept N M
  let E := portion N M ∩ exceptional N
  have hbad : score N E ≤ H N / 10^100 := by
    have h := sum_le_sum (s:=E) (g:=fun _ => (0.178:ℝ)) (f:=excess N) fun p hp => by
      have htr : p ∈ triples N := (mem_filter.mp (mem_inter.mp hp).1).1
      obtain ⟨_,_,r,s,t,_,_,_,_,_,_,_,_,_,_,hc⟩ := factors hn htr
      exact max_le (by linarith only [hc,BG01.pay_nonneg N s,BG01.pay_nonneg N t]) (by norm_num)
    rw [sum_const,nsmul_eq_mul] at h
    have hh : (E.card:ℝ) ≤ (exceptional N).card := Nat.cast_le.mpr (card_le_card inter_subset_right)
    unfold score
    linarith only [h,hh,exceptional_card hn,P13.hpos (above hn)]
  have ht : ∀ p ∈ T, key N p ∈ region M N ∧ rem N (key N p) = p ∧ p.Prime ∧
      A86N09.z N < p ∧ adjusted N p = unit N (key N p).1 := fun p hp =>
    key_facts hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hsub : T.image (key N) ⊆ region M N := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  have hinj : Set.InjOn (key N) (↑T) := by
    intro p hp q hq h
    exact (ht p hp).2.1.symm.trans ((congrArg (rem N) h).trans (ht q hq).2.1)
  have hg : score N T ≤ ∑ v ∈ region M N, uplift N v.1 * loadAt N v := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
      mul_nonneg (le_max_right _ _) (Product86.nonnegative hn _)))
    rw [sum_image hinj]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,h,hp',hz,hu⟩ := ht p hp
    rw [loadAt,h,C86N05.pay_prime hn hp' hz,mul_one,excess,hu]
    rfl
  have hv : ∑ v ∈ region M N, uplift N v.1 = mass N M (uplift N) := by
    rw [Switch88.fibers M N (fun x => uplift N x.1),mass]
    refine sum_congr rfl fun m _ => ?_
    change (∑ _ ∈ partners N m, uplift N m) = _
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have hw := Switch88.weighted hn he hs (uplift N) (fun m _ =>
    ⟨le_max_right _ _,max_le (by
      have hh : unit N m ≤ 0.178 := min_le_left _ _
      linarith only [hh]) zero_le_one⟩)
  rw [hv] at hw
  have eq : score N T + score N E = score N (portion N M) := by
    rw [show T = portion N M \ E by ext p; simp [T,E,kept]]
    exact sum_sdiff (show E ⊆ portion N M from inter_subset_left)
  linarith only [eq,hg,hw,hbad,P13.hpos (above hn)]

theorem low_excess (hn : threshold ≤ N) (he : Even N) :
    score N (slab N 0.35 0.4) ≤ 0.017295836143 * H N := by
  have sub : block N 315 200 ⊆ products N 0.105 0.1345 0.27 (z (315+200)) := by
    intro m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,hl,hu,ht,h4⟩ := mem_products.mp hm
    exact mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,by linarith only [h1,h3],hu,ht,h4⟩
  have hv := partial_weight hn (uplift N) delta (fun m => le_max_right _ _)
    (fun hi hm => scaled hi hm) (by decide : 0 < 200) (by decide : 315+200 ≤ 915)
  have ht := mul_le_mul_of_nonneg_left hv (Band88.rate_nn N)
  rw [Band88.to_H,uplift_grid] at ht
  have hsub := sub_rect hn 315 200
  rw [show z 315 = 0.35 by norm_num [z,Z],
    show z (315+200) = 0.4 by norm_num [z,Z]] at hsub
  have h0 : score N (slab N 0.35 0.4) ≤ score N (portion N (block N 315 200)) :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => excess_nn _ _
  linarith only [ht,h0,excess_switch hn he (Band88.admissible hn sub),P13.hpos (above hn)]

theorem sub_single (hn : threshold ≤ N) : sideRows N ⊆ C86N03.single N := by
  intro p hp
  obtain ⟨ht,hb,_⟩ := mem_filter.mp (shape hn hp).1
  exact mem_filter.mpr ⟨ht,hb⟩

theorem excess_bound (hn : threshold ≤ N) (he : Even N) :
    score N (sideRows N) ≤ 0.131477019715 * H N := by
  have hh : score N (aboveCut N 0.4) ≤ 0.375 * bill N (aboveCut N 0.4) := by
    rw [bill,mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hs := sub_single hn (mem_filter.mp hp).1
    have h := thin_price hs hn
    have hk : 0 ≤ keep N p := by
      simp only [keep,(C86N03.single_shape hs).1,one_ne_zero,false_and,ite_false]
      exact sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    have ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).2
    exact max_le (by linarith only [h,hk]) (by linarith only [ha])
  have heq : score N (sideRows N) = score N (slab N 0.35 0.4) + score N (aboveCut N 0.4) := by
    have eq : (sideRows N).filter (fun p => coord N p < 0.4) = slab N 0.35 0.4 := by
      ext p
      simp only [mem_filter,slab]
      exact ⟨fun ⟨hp,h⟩ => ⟨hp,(shape hn hp).2.1,h⟩,fun h => ⟨h.1,h.2.2⟩⟩
    unfold score aboveCut
    rw [← eq]
    simpa only [not_lt] using
      (sum_filter_add_sum_filter_not (sideRows N) (fun p => coord N p < 0.4) (excess N)).symm
  linarith only [hh,heq,low_excess hn he,partition N (by norm_num : (0.4:ℝ) ≤ 0.5),
    central hn he,upper hn he,P13.hpos (above hn)]


/-- The late payment on a surviving row has already been used in
thin_price. Only the complementary part may be returned. -/
def otherSaving (N : ℕ) := signedSaving N - ∑ p ∈ sideRows N, keep N p
def otherRows (N : ℕ) := C86N03.single N \ sideRows N
def slack (N : ℕ) := ∑ p ∈ sideRows N, max (0.11125 - adjusted N p) 0

open private Article169.C86N02.rate_nn from C86N02
theorem other_floor (hn : threshold ≤ N) :
    0.356 * A78N17.plus00 N + Balance87.credit N + 0.0115 * Fine66.cube N 2 ≤ otherSaving N ∧ 0 ≤ bill N (otherRows N) := by
  have hsub : sideRows N ⊆ Unified77.free N := by
    intro p hp
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp (sub_single hn hp)).1).1).1
  have hkeep : ∀ p, 0 ≤ keep N p := by
    intro p
    unfold keep
    split
    · exact le_max_right _ _
    exact sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have h1 : (∑ p ∈ sideRows N, keep N p) ≤ ∑ p ∈ Unified77.free N, keep N p :=
    sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hkeep p
  have h3 : 0 ≤ ∑ p ∈ stage N \ Unified77.free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ h => Article169.C86N02.rate_nn hn (mem_filter.mp h).1
  constructor
  · unfold otherSaving signedSaving
    linarith only [h1,h3]
  refine sum_nonneg fun p hp => ?_
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1).2.le

theorem cancel (hn : threshold ≤ N) :
    bill N (C86N03.single N) + signedSaving N =
    0.178 * (sideRows N).card + bill N (otherRows N) + otherSaving N := by
  have ht : bill N (otherRows N) + bill N (sideRows N) = bill N (C86N03.single N) :=
    sum_sdiff (sub_single hn)
  have h : bill N (sideRows N) + (∑ p ∈ sideRows N, keep N p) = (sideRows N).card * (0.178:ℝ) := by
    rw [bill,←sum_add_distrib,sum_congr rfl (fun p hp => thin_price (sub_single hn hp) hn),
      sum_const,nsmul_eq_mul]
  unfold otherSaving
  linarith only [ht,h]

theorem clipped (N : ℕ) :
    bill N (sideRows N) + slack N = 0.11125 * (sideRows N).card + score N (sideRows N) := by
  rw [bill,slack,score,mul_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  unfold excess
  rcases le_total (adjusted N p) 0.11125 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
  ring

def retained (N : ℕ) := slack N + 0.625 * (bill N (otherRows N) + otherSaving N) +
    0.375 * Panel87.credit N + A88N14.unusedError N

theorem retained_floor (hn : threshold ≤ N) (he : Even N) :
    0.0001153125 * H N + 0.356 * A78N17.plus00 N + Balance87.credit N +
      0.0071875 * Fine66.cube N 2 + slack N + 0.625 * bill N (otherRows N) ≤ retained N := by
  have h1 := (other_floor hn).1
  have h := Bill88.floor hn he
  unfold Bill88.reserve at h
  unfold retained
  linarith only [h1,h,A88N14.unused_nn N]

theorem compensated (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) - Bill88.reserve N + retained N ≤ 0.387195278755625 * H N := by
  unfold Bill88.reserve retained
  linarith only [cancel hn,clipped N,marked hn he,excess_bound hn he]

theorem side_net (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) - Bill88.reserve N ≤ 0.387079966255625 * H N := by
  have hs : 0 ≤ slack N := sum_nonneg fun _ _ => le_max_right _ _
  have hf : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [hs,hf,(other_floor hn).2,compensated hn he,retained_floor hn he,A78N17.plus_nonneg N,
    Balance87.credit_nn hn he]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (Reduce88.survivor N) + retained N ≤ 0.784696478755625 * H N := by
  rw [Bill88.net,Volume88.split hn]
  linarith only [compensated hn he,A88N10.zero_bill hn he]

/-- After the two tips have been charged, only the middle interval
of the single-side triples and the unmarked triples remain. -/
theorem compressed (hn : threshold ≤ N) (he : Even N) :
    0.004900411576103125 * H N + Bill88.reserve N <
    bill N (A88N10.target N) + bill N (slab N 0.37 0.53) + 0.178 * Close86.gap N := by
  have h := Bill88.residual hn he
  rw [Bill88.net,Volume88.split hn,split N 0.37 0.53] at h
  linarith only [h,tips hn he]

/-- Same savings and supports as Bill88.absolute, with the sharpened mixed price. -/
theorem original_panel (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N ≤ 0.806650414465 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  have hc := A88N11.panel_split N
  rw [plain_eq] at hc
  unfold Bill88.saved
  linarith only [hc,ht,A88N10.zero_bill hn he,marked hn he]

#print axioms original_panel
#print axioms outer
#print axioms central
#print axioms tips
#print axioms side_upper
#print axioms marked
#print axioms excess_bound
#print axioms cancel
#print axioms retained_floor
#print axioms compensated
#print axioms side_net
#print axioms combined
#print axioms compressed
end Article169.B89N16
