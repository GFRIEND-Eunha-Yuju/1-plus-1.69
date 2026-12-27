import Pair77

/-! Integrate the combined fee and the upper sieve factor by convexity
in each variable. Compare the prime measure to a discrete measure on
knots by checking the total mass and all positive-part moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
open scoped Classical
namespace Article169.A78N08
open Finset Filter Sift Anchor57 Charge55 A77N08
open private Article169.Side75A04.mean from Side75A04
open private Article169.A77N08.payment Article169.A77N08.num Article169.A77N08.qpos
  Article169.A77N08.range_r Article169.A77N08.factor Article169.A77N08.fee_eq
  Article169.A77N08.sideWidth Article169.A77N08.V from A77N08
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
attribute [local irreducible] Mertens52.eps
variable {N : ℕ} {t : ℝ}

structure Mesh where
  lo : ℚ
  h : ℚ
  n : ℕ
  w : ℕ → ℚ

namespace Mesh
def knot (m : Mesh) (i : ℕ) : ℚ := m.lo + i*m.h
def X (m : Mesh) (i : ℕ) : ℝ := m.knot i
def wt (m : Mesh) (i : ℕ) : ℝ := m.w i
def sumQ (m : Mesh) (f : ℝ → ℝ) := ∑ i ∈ range (m.n+1), m.wt i * f (m.X i)
def ramp (a x : ℝ) := max 0 (x-a)
def step (m : Mesh) (f : ℝ → ℝ) (i : ℕ) := f (m.X i) - f (m.X (i-1))
def slopeDiff (m : Mesh) (f : ℝ → ℝ) (i : ℕ) := m.step f (i+1) - m.step f i
def line (m : Mesh) (f : ℝ → ℝ) (i : ℕ) (x : ℝ) :=
  m.h * f (m.X i) + m.step f i * (x-m.X i)
def spline (m : Mesh) (f : ℝ → ℝ) (x : ℝ) :=
  m.h * f (m.X 0) + ∑ i ∈ range m.n, m.slopeDiff f i * ramp (m.X i) x

structure Shape (m : Mesh) (f : ℝ → ℝ) : Prop where
  nn : 0 ≤ f (m.X 0)
  inc : ∀ {x y}, m.X 0 ≤ x → x ≤ y → y ≤ m.X m.n → f x ≤ f y
  chord : ∀ {x u y}, m.X 0 ≤ x → x ≤ u → u ≤ y → y ≤ m.X m.n →
    (y-x)*f u ≤ (y-u)*f x + (u-x)*f y

structure Bounds (m : Mesh) (N : ℕ) (S : Finset ℕ) : Prop where
  pos : 0 < (m.h : ℝ)
  nonempty : 0 < m.n
  nn : ∀ i ∈ range (m.n+1), 0 ≤ m.wt i
  mem : ∀ q ∈ S, m.X 0 ≤ V04.size N q ∧ V04.size N q ≤ m.X m.n
  mass : (∑ q ∈ S, Z13.a q) ≤ ∑ i ∈ range (m.n+1), m.wt i
  moments : ∀ i ∈ range m.n, (∑ q ∈ S, ramp (m.X i) (V04.size N q) * Z13.a q) ≤
    m.sumQ (ramp (m.X i))

variable {m : Mesh} {f : ℝ → ℝ} {S : Finset ℕ}

theorem next (m : Mesh) (i : ℕ) : m.X (i+1) = m.X i + m.h := by
  unfold X knot
  push_cast
  ring

theorem mono (p : 0 < (m.h:ℝ)) : Monotone m.X :=
  monotone_nat_of_le_succ fun i ↦ by rw [next]; exact le_add_of_nonneg_right p.le

theorem diff_nn (p : 0 < (m.h:ℝ)) (h : Shape m f) {i : ℕ} (hi : i ∈ range m.n) :
    0 ≤ m.slopeDiff f i := by
  have u := mono p
  have le := u (show i+1 ≤ m.n from mem_range.mp hi)
  cases i with
  | zero =>
    simpa [slopeDiff,step] using h.inc le_rfl (u (Nat.zero_le 1)) le
  | succ i =>
    have hc := h.chord (u (Nat.zero_le i)) (u (Nat.le_succ i)) (u (Nat.le_succ (i+1))) le
    have hx := next m i
    have hy := next m (i+1)
    rw [show m.X (i+1+1)-m.X i = 2*m.h by linarith only [hx,hy],
        show m.X (i+1+1)-m.X (i+1) = m.h by linarith only [hy],
        show m.X (i+1)-m.X i = m.h by linarith only [hx]] at hc
    apply nonneg_of_mul_nonneg_right _ p
    simp only [slopeDiff,step,Nat.add_sub_cancel]
    linarith only [hc]

theorem line_step (m : Mesh) (f : ℝ → ℝ) (x : ℝ) (i : ℕ) :
    m.slopeDiff f i * (x-m.X i) = m.line f (i+1) x - m.line f i x := by
  unfold slopeDiff line step
  rw [Nat.add_sub_cancel, next m i]
  ring

theorem lower (b : Bounds m N S) (h : Shape m f) {x : ℝ}
    (hl : m.X 0 ≤ x) (hu : x ≤ m.X m.n) : m.h * f x ≤ m.spline f x := by
  have u := mono b.pos
  have ex : ∃ i : ℕ, x ≤ m.X (i+1) :=
    ⟨m.n-1, by rwa [Nat.sub_add_cancel b.nonempty]⟩
  let j := Nat.find ex
  have hj : x ≤ m.X (j+1) := Nat.find_spec ex
  have hn : j+1 ≤ m.n := by
    have hle : j ≤ m.n-1 := Nat.find_min' ex (by rwa [Nat.sub_add_cancel b.nonempty])
    have := b.nonempty
    omega
  have hx : m.X j ≤ x := by
    by_cases h0 : j = 0
    · rwa [h0]
    exact le_of_not_ge fun e ↦ Nat.find_min ex (show j-1 < j by omega)
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]; exact e)
  have hc := h.chord (u (Nat.zero_le j)) hx hj (u hn)
  have hstep := next m j
  have eq : (∑ i ∈ range (j+1), m.slopeDiff f i * (x-m.X i)) =
      m.line f (j+1) x - m.line f 0 x := by
    simp_rw [line_step]
    exact sum_range_sub (fun i ↦ m.line f i x) _
  have hs : (∑ i ∈ range (j+1), m.slopeDiff f i * (x-m.X i)) ≤
      ∑ i ∈ range m.n, m.slopeDiff f i * ramp (m.X i) x := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hn)
      (fun i hi _ ↦ mul_nonneg (diff_nn b.pos h hi) (le_max_left _ _)))
    exact sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (le_max_right _ _)
      (diff_nn b.pos h (range_mono hn hi))
  rw [eq] at hs
  simp only [line,step,Nat.add_sub_cancel,Nat.zero_sub,sub_self,zero_mul,add_zero] at hs
  rw [show m.X (j+1)-m.X j = m.h by linarith only [hstep],
      show m.X (j+1)-x = m.X j + m.h-x by linarith only [hstep]] at hc
  rw [show x-m.X (j+1) = x-(m.X j+m.h) by rw [hstep]] at hs
  unfold spline
  linarith only [hc,hs]

theorem knot_eq (p : 0 < (m.h:ℝ)) (f : ℝ → ℝ) {j : ℕ} (hj : j ≤ m.n) :
    m.spline f (m.X j) = m.h * f (m.X j) := by
  unfold spline
  have hs : (∑ i ∈ range m.n, m.slopeDiff f i * ramp (m.X i) (m.X j)) =
      ∑ i ∈ range j, m.slopeDiff f i * (m.X j-m.X i) := by
    rw [← sum_subset (range_mono hj) (f := fun i ↦ m.slopeDiff f i * ramp (m.X i) (m.X j))
      (fun i _ hi ↦ by rw [ramp,max_eq_left (sub_nonpos.mpr
        (mono p (le_of_not_gt fun h ↦ hi (mem_range.mpr h)))),mul_zero])]
    exact sum_congr rfl fun i hi ↦ by
      rw [ramp,max_eq_right (sub_nonneg.mpr (mono p (mem_range.mp hi).le))]
  rw [hs]
  simp_rw [line_step]
  rw [sum_range_sub (fun i ↦ m.line f i (m.X j))]
  simp [line,step]

theorem integrate (b : Bounds m N S) (hp : ∀ q ∈ S, 0 ≤ Z13.a q) (h : Shape m f) :
    (∑ q ∈ S, f (V04.size N q) * Z13.a q) ≤ m.sumQ f := by
  apply le_of_mul_le_mul_left _ b.pos
  rw [mul_sum,sumQ,mul_sum]
  refine le_trans (b := ∑ q ∈ S, m.spline f (V04.size N q) * Z13.a q)
    ?_ ?_
  · refine sum_le_sum fun q hq ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lower b h (b.mem q hq).1 (b.mem q hq).2) (hp q hq)
  have hs : (∑ i ∈ range (m.n+1), (m.h:ℝ) * (m.wt i * f (m.X i))) = m.sumQ (m.spline f) := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [knot_eq b.pos _ (Nat.le_of_lt_succ (mem_range.mp hi))]
    ring
  rw [hs,sumQ]
  simp only [spline,add_mul,mul_add,sum_add_distrib,sum_mul,mul_sum]
  refine add_le_add ?_ ?_
  · rw [← mul_sum, ← sum_mul]
    have ha := mul_le_mul_of_nonneg_left b.mass (mul_nonneg b.pos.le h.nn)
    exact ha.trans_eq (mul_comm _ _)
  rw [sum_comm,sum_comm (s := range (m.n+1))]
  refine sum_le_sum fun i hi ↦ ?_
  have ha := mul_le_mul_of_nonneg_left (b.moments i hi) (diff_nn b.pos h hi)
  rw [mul_sum,sumQ,mul_sum] at ha
  refine le_trans ?_ (ha.trans ?_)
  · exact le_of_eq (sum_congr rfl fun _ _ ↦ by ring)
  · exact le_of_eq (sum_congr rfl fun _ _ ↦ by ring)
end Mesh

def denom (x y : ℝ) := (0.178+x)*(0.499899-(x+y))
def nume (x y : ℝ) := (x+y-0.1165)*0.310059879
def kernel (x y : ℝ) := nume x y / denom x y

private theorem kpos {x y : ℝ} (hx : 0.087032 ≤ x) (hu : x ≤ 0.105)
    (hy : 0.216 ≤ y) (hv : y ≤ 0.22808) :
    0 < denom x y ∧ 0 ≤ kernel x y ∧ kernel x y * denom x y = nume x y := by
  have hd : 0 < denom x y := mul_pos (by linarith only [hx]) (by linarith only [hu,hv])
  exact ⟨hd,div_nonneg (by unfold nume; linarith only [hx,hy]) hd.le,div_mul_cancel₀ _ hd.ne'⟩

private theorem kmono {x y u v : ℝ} (hx : 0.087032 ≤ x) (hy : 0.216 ≤ y)
    (hx' : x ≤ u) (hy' : y ≤ v) (hu : u ≤ 0.105) (hv : v ≤ 0.22808) :
    denom u v ≤ denom x y ∧ kernel x y ≤ kernel u v := by
  have hd : denom u v ≤ denom x y := by
    unfold denom
    linarith only [mul_nonneg (sub_nonneg.mpr hx') (by linarith only [hx,hy,hx'] :
        0 ≤ x+u+y-0.321899),
      mul_nonneg (sub_nonneg.mpr hy') (by linarith only [hx,hx'] : 0 ≤ 0.178+u)]
  obtain ⟨_,hp,he⟩ := kpos hx (hx'.trans hu) hy (hy'.trans hv)
  refine ⟨hd,(le_div_iff₀ (kpos (hx.trans hx') hu (hy.trans hy') hv).1).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_left hd hp).trans (he.le.trans
    (by unfold nume; linarith only [hx',hy']))

private theorem chord {p q a b c i j k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (_hi : 0 < i) (hj : 0 < j) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : k ≤ i) (hf : a ≤ c) (hd' : q*i+p*k ≤ (p+q)*j)
    (he : (p+q)*(b*j) = q*(a*i)+p*(c*k)) :
    (p+q)*b ≤ q*a+p*c := by
  by_cases h : p+q = 0
  · rw [h,zero_mul]; exact add_nonneg (mul_nonneg hq ha) (mul_nonneg hp hc)
  have hm := mul_le_mul_of_nonneg_left hd' (add_nonneg (mul_nonneg hq ha) (mul_nonneg hp hc))
  have hcross := mul_nonneg (mul_nonneg hp hq) (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hf))
  apply le_of_mul_le_mul_right _ (mul_pos (lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm h)) hj)
  linarith only [hm,hcross,congrArg (fun r : ℝ ↦ (p+q)*r) he]

private theorem shapeX {m : Mesh} {y : ℝ} (p : 0 < (m.h:ℝ))
    (hl : 0.087032 ≤ m.X 0) (hu : m.X m.n ≤ 0.105)
    (hy : 0.216 ≤ y) (hv : y ≤ 0.22808) : m.Shape (fun x ↦ kernel x y) := by
  refine ⟨(kpos hl ((Mesh.mono p (Nat.zero_le m.n)).trans hu) hy hv).2.1,
    fun h r s ↦ (kmono (hl.trans h) hy r le_rfl (s.trans hu) hv).2,?_⟩
  intro x u z h i j k
  have hx := hl.trans h
  have hz := k.trans hu
  have a := kpos hx (i.trans (j.trans hz)) hy hv
  have b := kpos (hx.trans i) (j.trans hz) hy hv
  have c := kpos (hx.trans (i.trans j)) hz hy hv
  have m' := kmono hx hy (i.trans j) le_rfl hz hv
  rw [show z-x = u-x+(z-u) by ring]
  refine chord (sub_nonneg.mpr i) (sub_nonneg.mpr j) a.1 b.1 a.2.1 c.2.1 m'.1 m'.2 ?_ ?_
  · unfold denom
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr j))
      (sub_nonneg.mpr (i.trans j))]
  rw [b.2.2,a.2.2,c.2.2]
  unfold nume
  ring

private theorem shapeY {m : Mesh} {x : ℝ} (p : 0 < (m.h:ℝ))
    (hl : 0.216 ≤ m.X 0) (hu : m.X m.n ≤ 0.22808)
    (hx : 0.087032 ≤ x) (hv : x ≤ 0.105) : m.Shape (kernel x) := by
  refine ⟨(kpos hx hv hl ((Mesh.mono p (Nat.zero_le m.n)).trans hu)).2.1,
    fun h r s ↦ (kmono hx (hl.trans h) le_rfl r hv (s.trans hu)).2,?_⟩
  intro y u z h i j k
  have hy := hl.trans h
  have hz := k.trans hu
  have a := kpos hx hv hy (i.trans (j.trans hz))
  have b := kpos hx hv (hy.trans i) (j.trans hz)
  have c := kpos hx hv (hy.trans (i.trans j)) hz
  have m' := kmono hx hy le_rfl (i.trans j) hv hz
  rw [show z-y = u-y+(z-u) by ring]
  refine chord (sub_nonneg.mpr i) (sub_nonneg.mpr j) a.1 b.1 a.2.1 c.2.1 m'.1 m'.2 ?_ ?_
  · exact le_of_eq (by unfold denom; ring)
  rw [b.2.2,a.2.2,c.2.2]
  unfold nume
  ring

namespace Mesh
/-- L is a lower certificate for log(top/knot). -/
def check (m : Mesh) (v : ℚ) (L : ℕ → ℚ) :=
  0 < m.h ∧ 0 < m.n ∧ 0.01 ≤ m.knot 0 ∧ m.knot m.n ≤ 1 ∧
  (∀ j ∈ range (m.n+1), 0 ≤ m.w j) ∧ v ≤ ∑ j ∈ range (m.n+1), m.w j ∧
  ∀ i ∈ range m.n, m.knot m.n - m.knot i + 1/10^12 - m.knot i * (L i - 2/10^12) ≤
    ∑ j ∈ range (m.n+1), m.w j * max 0 (m.knot j - m.knot i)

theorem certify {m : Mesh} {v : ℚ} {L : ℕ → ℚ} {S : Finset ℕ} (hn : threshold ≤ N)
    (hc : m.check v L)
    (hl : ∀ i ∈ range m.n, (L i : ℝ) ≤ Real.log (m.X m.n / m.X i))
    (hm : (∑ q ∈ S, Z13.a q) ≤ (v:ℝ))
    (hs : ∀ q ∈ S, q ∈ G19.late N ∧ m.X 0 ≤ V04.size N q ∧ V04.size N q < m.X m.n) :
    m.Bounds N S := by
  obtain ⟨hp,hn',ha,hu,hw,hv,ht⟩ := hc
  have p : 0 < (m.h:ℝ) := by exact_mod_cast hp
  refine ⟨p,hn',fun i hi ↦ Rat.cast_nonneg.mpr (hw i hi),
    fun q hq ↦ ⟨(hs q hq).2.1,(hs q hq).2.2.le⟩,hm.trans ?_,?_⟩
  · have ht' := (Rat.cast_le (K := ℝ)).mpr hv
    push_cast at ht'
    exact ht'
  intro i hi
  have hia : 0.01 ≤ m.X i := le_trans (show 0.01 ≤ m.X 0 by have h := (Rat.cast_le (K := ℝ)).mpr ha; push_cast at h; exact h)
    (mono p (Nat.zero_le _))
  have hii : m.X i ≤ m.X m.n := mono p (mem_range.mp hi).le
  have hui : m.X m.n ≤ 1 := by unfold X; exact_mod_cast hu
  have hm' := Article169.Side75A04.mean hn hia hii hui (S := S)
    (fun q hq ↦ ⟨(hs q hq).1,(hs q hq).2.2⟩)
  have hu' := (Rat.cast_le (K := ℝ)).mpr (ht i hi)
  push_cast at hu'
  refine le_trans hm' (le_trans ?_ hu')
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub (hl i hi) le_rfl)
    (show 0 ≤ m.X i by linarith only [hia]))

def integral (m n : Mesh) : ℚ :=
  12.902353 * ∑ i ∈ range (m.n+1), m.w i * ∑ j ∈ range (n.n+1), n.w j *
    (((m.knot i + n.knot j - 0.1165)*0.310059879) /
      ((0.178+m.knot i)*(0.499899-(m.knot i+n.knot j))))

theorem checkIntegral {m n : Mesh} {v : ℚ} (h : integral m n ≤ v) :
    12.902353 * m.sumQ (fun x ↦ n.sumQ (kernel x)) ≤ (v:ℝ) := by
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  unfold integral at hc
  push_cast at hc
  exact hc
end Mesh

def anchor : Mesh where
  lo := 100/1149
  h := 4129/5515200
  n := 24
  w i := ([4288761803, 8528821988, 8456695471, 8385778656, 8316041364, 8247454408, 8179989558, 8113619501, 8048317802, 7984058871, 7920817928, 7858570972, 7797294752, 7736966736, 7677565082, 7619068617, 7561456805, 7504709730, 7448808067, 7393733063, 7339466516, 7285990754, 7233288618, 7181343438, 3573550643] : List ℕ).getD i 0 / (10^12:ℚ)

private def anchorL (i : ℕ) : ℚ :=
  ([187682163035, 179116866807, 170624312265, 162203274274, 153852558391, 145570999849, 137357462583, 129210838291, 121130045544, 113114028914, 105161758159, 97272227415, 89444454446, 81677479897, 73970366600, 66322198888, 58732081944, 51199141173, 43722521600, 36301387281, 28934920748, 21622322468, 14362810319, 7155619090] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem anchorCheck : anchor.check (187682164000/10^12) anchorL := by
  unfold Mesh.check
  decide +kernel

private theorem anchorLogs : ∀ i ∈ range anchor.n,
    (anchorL i : ℝ) ≤ Real.log (anchor.X anchor.n / anchor.X i) := by
  intro i hi
  have hi' : i < 24 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,anchor,anchorL,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 10) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem anchor_bounds (hn : threshold ≤ N) : anchor.Bounds N (J12a.band N 0) := by
  refine Mesh.certify hn anchorCheck anchorLogs ?_ ?_
  · exact (BL09.band_numeric hn (by decide : 0 < 16)).trans_eq
      (by norm_num [BL09.width,List.getD])
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := BM19.band_size hq
  norm_num [anchor,Mesh.X,Mesh.knot,ordinary] at h ⊢
  exact h


private def side222 : Mesh where
  lo := 27/125
  h := 3/8000
  n := 16
  w i := ([867553649, 1733103125, 1730104674, 1727116580, 1724138790, 1721171250, 1718213908, 1715266712, 1712329608, 1709402546, 1706485474, 1703578341, 1700681096, 1697793690, 1694916070, 1692048189, 845078557] : List ℕ).getD i 0 / (10^12:ℚ)

private def side222L (i : ℕ) : ℚ :=
  ([27398974187, 25664368374, 23932766210, 22204157310, 20478531342, 18755878031, 17036187151, 15319448532, 13605652054, 11894787651, 10186845305, 8481815054, 6779686984, 5080451231, 3384097983, 1690617476] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem side222Check : side222.check (27398974192/10^12) side222L := by
  unfold Mesh.check
  decide +kernel

private theorem side222Logs : ∀ i ∈ range side222.n,
    (side222L i : ℝ) ≤ Real.log (side222.X side222.n / side222.X i) := by
  intro i hi
  have hi' : i < 16 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,side222,side222L,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem side222_bounds (hn : threshold ≤ N) : side222.Bounds N (sides N 0.222) := by
  refine Mesh.certify hn side222Check side222Logs ?_ ?_
  · refine (Article169.A77N08.sideWidth hn (by norm_num [Valid] : Valid 0.222)).trans ?_
    unfold width
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,side222] at h ⊢
  exact h

private theorem side222_rate : Mesh.integral anchor side222 ≤ 0.0805284978 := by decide +kernel


private def side223612 : Mesh where
  lo := 27/125
  h := 1903/4000000
  n := 16
  w i := ([1100465507, 2197707521, 2192888191, 2188089950, 2183312662, 2178556189, 2173820395, 2169105147, 2164410309, 2159735751, 2155081342, 2150446950, 2145832447, 2141237707, 2136662601, 2132107004, 1064547820] : List ℕ).getD i 0 / (10^12:ℚ)

private def side223612L (i : ℕ) : ℚ :=
  ([34633999418, 32433875171, 30238580846, 28048095284, 25862397463, 23681466500, 21505281648, 19333822295, 17167067962, 15004998305, 12847593111, 10694832295, 8546695905, 6403164115, 4264217228, 2129835671] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem side223612Check : side223612.check (34633999423/10^12) side223612L := by
  unfold Mesh.check
  decide +kernel

private theorem side223612Logs : ∀ i ∈ range side223612.n,
    (side223612L i : ℝ) ≤ Real.log (side223612.X side223612.n / side223612.X i) := by
  intro i hi
  have hi' : i < 16 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,side223612,side223612L,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem side223612_bounds (hn : threshold ≤ N) : side223612.Bounds N (sides N 0.223612) := by
  refine Mesh.certify hn side223612Check side223612Logs ?_ ?_
  · refine (Article169.A77N08.sideWidth hn (by norm_num [Valid] : Valid 0.223612)).trans ?_
    unfold width
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,side223612] at h ⊢
  exact h

private theorem side223612_rate : Mesh.integral anchor side223612 ≤ 0.1026563743 := by decide +kernel


private def side22808 : Mesh where
  lo := 27/125
  h := 151/200000
  n := 16
  w i := ([1745652472, 3483202361, 3471111752, 3459104788, 3447180606, 3435338351, 3423577182, 3411896269, 3400294793, 3388771948, 3377326935, 3365958970, 3354667276, 3343451089, 3332309654, 3321242226, 1656958323] : List ℕ).getD i 0 / (10^12:ℚ)

private def side22808L (i : ℕ) : ℚ :=
  ([54418036919, 50928761158, 47451618120, 43986523723, 40533394755, 37092148866, 33662704549, 30244981136, 26838898781, 23444378453, 20061341923, 16689711751, 13329411281, 9980364624, 6642496654, 3315732991] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem side22808Check : side22808.check (54418036924/10^12) side22808L := by
  unfold Mesh.check
  decide +kernel

private theorem side22808Logs : ∀ i ∈ range side22808.n,
    (side22808L i : ℝ) ≤ Real.log (side22808.X side22808.n / side22808.X i) := by
  intro i hi
  have hi' : i < 16 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,side22808,side22808L,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem side22808_bounds (hn : threshold ≤ N) : side22808.Bounds N (sides N 0.22808) := by
  refine Mesh.certify hn side22808Check side22808Logs ?_ ?_
  · refine (Article169.A77N08.sideWidth hn (by norm_num [Valid] : Valid 0.22808)).trans ?_
    unfold width
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,side22808] at h ⊢
  exact h

private theorem side22808_rate : Mesh.integral anchor side22808 ≤ 0.1651253910 := by decide +kernel


private def side2235 : Mesh where
  lo := 27/125
  h := 3/6400
  n := 16
  w i := ([1084285382, 2165441281, 2160762274, 2156103443, 2151464659, 2146845793, 2142246716, 2137667302, 2133107424, 2128566959, 2124045782, 2119543770, 2115060803, 2110596759, 2106151520, 2101724965, 1049399610] : List ℕ).getD i 0 / (10^12:ℚ)

private def side2235L (i : ℕ) : ℚ :=
  ([34133006368, 31965218829, 29802120430, 27643690928, 25489910212, 23340758299, 21196215337, 19056261600, 16920877487, 14790043525, 12663740364, 10541948776, 8424649658, 6311824025, 4203453014, 2099517881] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem side2235Check : side2235.check (34133006373/10^12) side2235L := by
  unfold Mesh.check
  decide +kernel

private theorem side2235Logs : ∀ i ∈ range side2235.n,
    (side2235L i : ℝ) ≤ Real.log (side2235.X side2235.n / side2235.X i) := by
  intro i hi
  have hi' : i < 16 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,side2235,side2235L,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem side2235_bounds (hn : threshold ≤ N) : side2235.Bounds N (sides N 0.2235) := by
  refine Mesh.certify hn side2235Check side2235Logs ?_ ?_
  · refine (Article169.A77N08.sideWidth hn (by norm_num [Valid] : Valid 0.2235)).trans ?_
    unfold width
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,side2235] at h ⊢
  exact h

private theorem side2235_rate : Mesh.integral anchor side2235 ≤ 0.1011120351 := by decide +kernel


private def tile (N : ℕ) (z : ℕ × ℕ) :=
  kernel (V04.size N z.1) (V04.size N z.2) * Z13.a z.2 * Z13.a z.1

private theorem tile_nn (hn : threshold ≤ N) (ht : Valid t) {z : ℕ × ℕ} (hz : z ∈ rect N t) :
    0 ≤ tile N z := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hx,hu⟩ := Article169.A77N08.range_r hr
  obtain ⟨_,hy,hv⟩ := mem_filter.mp hq
  exact mul_nonneg (mul_nonneg (kpos hx hu.le hy (hv.le.trans ht.2)).2.1
    (Article169.A77N08.qpos hn hq)) (Article169.BN15.local_pos hn hr)

/-- Quadrature in both variables, before applying the common normalizing factor. -/
private theorem rectangle (hn : threshold ≤ N) (_ht : Valid t) {s : Mesh}
    (hs : s.Bounds N (sides N t)) (hl : 0.216 ≤ s.X 0) (hu : s.X s.n ≤ 0.22808) :
    (∑ z ∈ rect N t, tile N z) ≤ anchor.sumQ (fun x ↦ s.sumQ (kernel x)) := by
  have hc := anchor_bounds hn
  rw [rect,sum_product]
  refine le_trans (b := ∑ r ∈ J12a.band N 0, s.sumQ (kernel (V04.size N r)) * Z13.a r) ?_ ?_
  · refine sum_le_sum fun r hr ↦ ?_
    obtain ⟨hx,hy⟩ := Article169.A77N08.range_r hr
    simp only [tile,← sum_mul]
    exact mul_le_mul_of_nonneg_right (Mesh.integrate hs (fun q hq ↦ Article169.A77N08.qpos hn hq)
      (shapeY hs.pos hl hu hx hy.le)) (Article169.BN15.local_pos hn hr)
  have hx : 0.087032 ≤ anchor.X 0 := by norm_num [Mesh.X,Mesh.knot,anchor]
  have hy : anchor.X anchor.n ≤ 0.105 := by norm_num [Mesh.X,Mesh.knot,anchor]
  simp only [Mesh.sumQ,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := range (anchor.n+1))]
  refine sum_le_sum fun i hi ↦ ?_
  have hly := hl.trans (Mesh.mono hs.pos (Nat.zero_le i))
  have huy := (Mesh.mono hs.pos (Nat.le_of_lt_succ (mem_range.mp hi))).trans hu
  have h := mul_le_mul_of_nonneg_left (Mesh.integrate hc (fun r hr ↦ Article169.BN15.local_pos hn hr)
    (shapeX hc.pos hx hy hly huy)) (hs.nn i hi)
  rw [mul_sum,Mesh.sumQ,mul_sum] at h
  refine le_trans ?_ (h.trans ?_)
  · exact le_of_eq (sum_congr rfl fun _ _ ↦ by ring)
  · exact le_of_eq (sum_congr rfl fun _ _ ↦ by ring)

private theorem formula (ht : Valid t) {z : ℕ × ℕ} (hz : z ∈ rect N t) :
    R70A01.fee N z = (V04.size N z.1 + V04.size N z.2 - 0.1165) /
      (0.178 + V04.size N z.1) := by
  rw [Article169.A77N08.fee_eq ht hz,(Article169.A77N08.payment ht false hz).1,
    (Article169.A77N08.payment ht true hz).1,← add_div]
  norm_num [Article169.A77N08.num]
  ring

/-- The base and ordered supplement share the same radius and modulus.
Sum the two prices on each pair first. -/
private theorem local_price (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    amount N t false + amount N t true ≤
      BE11.base N * (∑ z ∈ rect N t, tile N z) + jointFee t * A77N08.error N t := by
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold amount
  rw [← sum_add_distrib]
  refine le_trans (b := BE11.base N * (∑ z ∈ strip N t, tile N z) + jointFee t * A77N08.error N t)
    ?_ (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (strip_sub hn ht) (fun z hz _ ↦ tile_nn hn ht hz)) hb) le_rfl)
  rw [A77N08.error,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz ↦ ?_
  have hm := strip_sub hn ht hz
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  rw [← add_mul,← Article169.A77N08.fee_eq ht hm]
  have hf := (R70A01.fee_bounds (mem_filter.mp hz).1).1
  have hfee : R70A01.fee N z ≤ jointFee t := by
    obtain ⟨hl,hu⟩ := Article169.A77N08.range_r hr
    have hv := (mem_filter.mp hz).2.2
    rw [formula ht hm,div_le_iff₀ (by linarith only [hl])]
    norm_num [jointFee]
    have h' := mul_nonneg (sub_nonneg.mpr hu.le)
      (by linarith only [ht.2] : 0 ≤ 0.2945 - t)
    linarith only [hu,hv,h']
  have hne := (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  have hlev : Kernel53.factor true N ordinary (BE07.radius N {z.1,z.2}) ≤
      BN15.actual N z.1 z.2 := by
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have ha : Anchor57.actual N z ≤
      Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) +
        Article169.BM15.discrepancy N {z.1,z.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have hp := Article169.R64A03.price_pair he pr pq hne hlev
  refine (mul_le_mul_of_nonneg_left (ha.trans (add_le_add hp le_rfl)) hf).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hfee (abs_nonneg _))
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Article169.A77N08.factor hn ht hr hq) hf) (Article169.BN15.local_pos hn hr))
    (Article169.A77N08.qpos hn hq)) hb
  refine le_trans (le_of_eq (by unfold Z13.a; ring)) (h.trans_eq ?_)
  rw [formula ht hm,div_mul_div_comm]
  unfold tile kernel denom nume
  ring

theorem shared_middle (hn : threshold ≤ N) (he : Even N) (ht : Valid t) {s : Mesh}
    (hs : s.Bounds N (sides N t)) (hl : 0.216 ≤ s.X 0) (hu : s.X s.n ≤ 0.22808)
    {v : ℚ} (hv : Mesh.integral anchor s ≤ v) :
    Middle76.charge N + 409/566 * B76N08.error N ≤
      remaining N t + (v:ℝ) * H N + (1.000000000001 * jointFee t) * totalErr N := by
  have h0 : 409/566 ≤ jointFee t := by
    rw [jointFee,le_div_iff₀ (by norm_num)]
    linarith only [ht.1]
  have hp : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := mul_le_mul_of_nonneg_left (A77N08.shared_error hn he ht)
    ((by norm_num : (0:ℝ) ≤ 409/566).trans h0)
  have hc : BE11.base N * (∑ z ∈ rect N t, tile N z) ≤ (v:ℝ) * H N := by
    have hh := (P13.hpos (above hn)).le
    have hb : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
    have hk := mul_le_mul hb (rectangle hn ht hs hl hu)
      (sum_nonneg (fun z hz ↦ tile_nn hn ht hz)) (mul_nonneg (by norm_num) hh)
    exact hk.trans ((mul_right_comm _ _ _).le.trans
      (mul_le_mul_of_nonneg_right (Mesh.checkIntegral hv) hh))
  rw [split_middle hn ht,add_assoc (base N t),ordered_eq]
  change remaining N t + (amount N t false + amount N t true) + _ ≤ _
  linarith only [local_price hn he ht,h,hc,mul_le_mul_of_nonneg_right h0 hp]

#print axioms shared_middle

theorem shared_222 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤
      remaining N 0.222 + 0.0805284978 * H N + (1.000000000001 * jointFee 0.222) * totalErr N := by
  have h := shared_middle hn he (by norm_num [Valid] : Valid 0.222) (side222_bounds hn)
    (by norm_num [side222,Mesh.X,Mesh.knot]) (by norm_num [side222,Mesh.X,Mesh.knot]) side222_rate
  push_cast at h
  exact h


theorem shared_2235 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤
      remaining N 0.2235 + 0.1011120351 * H N + (1.000000000001 * jointFee 0.2235) * totalErr N := by
  have h := shared_middle hn he (by norm_num [Valid] : Valid 0.2235) (side2235_bounds hn)
    (by norm_num [side2235,Mesh.X,Mesh.knot]) (by norm_num [side2235,Mesh.X,Mesh.knot]) side2235_rate
  push_cast at h
  exact h


theorem shared_223612 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤
      remaining N 0.223612 + 0.1026563743 * H N + (1.000000000001 * jointFee 0.223612) * totalErr N := by
  have h := shared_middle hn he (by norm_num [Valid] : Valid 0.223612) (side223612_bounds hn)
    (by norm_num [side223612,Mesh.X,Mesh.knot]) (by norm_num [side223612,Mesh.X,Mesh.knot]) side223612_rate
  push_cast at h
  exact h


theorem shared_22808 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤
      remaining N 0.22808 + 0.1651253910 * H N + (1.000000000001 * jointFee 0.22808) * totalErr N := by
  have h := shared_middle hn he (by norm_num [Valid] : Valid 0.22808) (side22808_bounds hn)
    (by norm_num [side22808,Mesh.X,Mesh.knot]) (by norm_num [side22808,Mesh.X,Mesh.knot]) side22808_rate
  push_cast at h
  exact h


/-- The fifth-rank payment and rebate are the original Pair77 quantities. -/
def rest (N : ℕ) (t : ℝ) := remaining N t -
  max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N

def residual (N : ℕ) (t : ℝ) := rest N t + (500/89)*(Pair77.charge N - Pair77.rebate N)

theorem same_cost (N : ℕ) : residual N 0.222 = Pair77.cost N := rfl

private theorem join (hn : threshold ≤ N) (he : Even N) {r c e : ℝ}
    (hp : Middle76.charge N + 409/566 * B76N08.error N ≤
      remaining N t + r * H N + (1.000000000001 * jointFee t) * totalErr N)
    (hc : c ≤ 5.956252742707748 - 0.462962041277458 - r - (500/89)*0.024419457952541)
    (hE : 40.493 + A77N03.error + 1.000000000001 * jointFee t + (500/89)*1.0425 ≤ e) :
    c * H N + 5.963748024437799 * (H N / Real.log N) -
      e * totalErr N - residual N t - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hs : Short76.cost N ≤ rest N t + (0.462962041277458 + r) * H N +
      (A77N03.error + 1.000000000001 * jointFee t) * totalErr N := by
    unfold rest
    rcases max_choice (0:ℝ) (A77N03.Left.base N - 0.076584186333421 * H N) with h|h <;>
      rw [h] <;> linarith only [A77N03.reduce hn he,A77N03.reduce_full hn he,hp]
  have h := Surplus77.count hn he
  unfold Surplus77.cost at h
  unfold residual
  linarith only [h,hs,Pair77.separate hn,Pair77.upper hn he,
    mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le,
    mul_le_mul_of_nonneg_right hE (Band55.total_nonneg N)]

theorem count_222 (hn : threshold ≤ N) (he : Even N) :
    5.27557423760477876 * H N + 5.963748024437799 * (H N / Real.log N) -
      48.184 * totalErr N - Pair77.cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  rw [← same_cost]
  exact join hn he (shared_222 hn he) (by norm_num) (by norm_num [A77N03.error,jointFee])

theorem count_2235 (hn : threshold ≤ N) (he : Even N) :
    5.25499070030477876 * H N + 5.963748024437799 * (H N / Real.log N) -
      48.189 * totalErr N - residual N 0.2235 - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) :=
  join hn he (shared_2235 hn he) (by norm_num) (by norm_num [A77N03.error,jointFee])

theorem count_223612 (hn : threshold ≤ N) (he : Even N) :
    5.25344636110477876 * H N + 5.963748024437799 * (H N / Real.log N) -
      48.18936 * totalErr N - residual N 0.223612 - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) :=
  join hn he (shared_223612 hn he) (by norm_num) (by norm_num [A77N03.error,jointFee])

theorem eventual_222 : ∀ᶠ N : ℕ in atTop, Even N →
    0.02213582891940945 * H N + 5.963748024437799 * (H N / Real.log N) -
      Pair77.cost N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [count_222 hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual_2235 : ∀ᶠ N : ℕ in atTop, Even N →
    0.00155229161940945 * H N + 5.963748024437799 * (H N / Real.log N) -
      residual N 0.2235 + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [count_2235 hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual_223612 : ∀ᶠ N : ℕ in atTop, Even N →
    0.00000795241940945 * H N + 5.963748024437799 * (H N / Real.log N) -
      residual N 0.223612 + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [count_223612 hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms shared_222
#print axioms shared_22808
#print axioms shared_223612
#print axioms count_2235
#print axioms count_223612
#print axioms eventual_222
#print axioms eventual_2235
#print axioms eventual_223612

/-- Exact change in the Pair77 residual. The quotient restriction in the
ordered supplement cancels against the missed credit. -/
def extension (N : ℕ) (t : ℝ) := (strip N t).filter fun z ↦ 0.222 ≤ V04.size N z.2
def removed (N : ℕ) (t : ℝ) :=
  ∑ z ∈ extension N t, R70A01.fee N z * Anchor57.actual N z

private theorem total (hn : threshold ≤ N) (ht : Valid t) :
    Middle76.charge N = remaining N t +
      ∑ z ∈ strip N t, R70A01.fee N z * Anchor57.actual N z := by
  rw [split_middle hn ht,add_assoc (A77N08.base N t),ordered_eq]
  refine congrArg (remaining N t + ·) ?_
  change amount N t false + amount N t true = _
  rw [amount,amount,← sum_add_distrib]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [← add_mul,Article169.A77N08.fee_eq ht (strip_sub hn ht hz)]

theorem exact_residual (hn : threshold ≤ N) (ht : Valid t) (hl : 0.222 ≤ t) :
    Pair77.cost N = residual N t + removed N t := by
  have hs : (strip N t).filter (fun z ↦ ¬ 0.222 ≤ V04.size N z.2) = strip N 0.222 := by
    ext z
    simp only [strip,mem_filter,not_le]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2.1,h.2⟩,fun h ↦
      ⟨⟨h.1,h.2.1,h.2.2.trans_le hl⟩,h.2.2⟩⟩
  have h := total hn ht
  rw [← sum_filter_add_sum_filter_not (strip N t) (fun z ↦ 0.222 ≤ V04.size N z.2),hs] at h
  rw [← same_cost]
  unfold residual rest removed extension
  linarith only [h,total hn (by norm_num [Valid] : Valid 0.222)]

theorem removed_lower (hn : threshold ≤ N) (ht : Valid t) :
    0.726448 * (∑ z ∈ extension N t, Anchor57.actual N z) ≤ removed N t := by
  rw [removed,mul_sum]
  refine sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right ?_ (by
    rw [Anchor57.actual,← Prime55.count_eq,S14.count]
    exact Nat.cast_nonneg _)
  obtain ⟨hm,hs⟩ := mem_filter.mp hz
  have hr := strip_sub hn ht hm
  have hx := (Article169.A77N08.range_r (mem_product.mp hr).1).1
  rw [formula ht hr,le_div_iff₀ (by linarith only [hx])]
  linarith only [hs,hx]

/-- All three choices are available at each N, including the unchanged
cut. The improvements are alternatives, with identical pair rebates. -/
def gain (N : ℕ) := max 0 (max
  (removed N 0.2235 - 0.0205835373 * H N - 0.005 * totalErr N)
  (removed N 0.223612 - 0.0221278765 * H N - 0.00536 * totalErr N))

theorem gain_nn (N : ℕ) : 0 ≤ gain N := le_max_left _ _

theorem best_count (hn : threshold ≤ N) (he : Even N) :
    5.27557423760477876 * H N + 5.963748024437799 * (H N / Real.log N) -
      48.184 * totalErr N - Pair77.cost N + gain N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h1 := exact_residual hn (show Valid 0.2235 by norm_num [Valid]) (by norm_num)
  have h2 := exact_residual hn (show Valid 0.223612 by norm_num [Valid]) (by norm_num)
  rw [sub_lt_iff_lt_add,add_comm _ (gain N),← lt_sub_iff_add_lt]
  unfold gain
  refine max_lt ?_ (max_lt ?_ ?_)
  · linarith only [count_222 hn he]
  · linarith only [count_2235 hn he,h1]
  · linarith only [count_223612 hn he,h2]

theorem best_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.02213582891940945 * H N + 5.963748024437799 * (H N / Real.log N) -
      Pair77.cost N + gain N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [best_count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms exact_residual
#print axioms removed_lower
#print axioms best_count
#print axioms best_eventual
end Article169.A78N08
