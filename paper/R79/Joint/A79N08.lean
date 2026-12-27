import Close78
import A78N08

/-! The R78 quadrature now applies to the quoted shortfall and the
actual charge together. Use a common left block and choose the
right endpoint on each N after retaining all original rebates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
open scoped Classical
namespace Article169.A79N08
open Finset Filter Sift Anchor57 Charge55 GoldbachBelowTwo.Sieve
open A78N08 (Mesh anchor kernel denom nume)
open A78N03 (quoted gap refund credit)
open A77N08 (jointFee)
open private Article169.A78N08.anchor_bounds Article169.A78N08.chord
  Article169.A78N08.side222 Article169.A78N08.side222_bounds Article169.A78N08.side222_rate
  Article169.A78N08.side22808 Article169.A78N08.side22808_bounds Article169.A78N08.side22808_rate
  Article169.A78N08.side223612 Article169.A78N08.side223612_bounds Article169.A78N08.side223612_rate
  Article169.A78N08.side2235 Article169.A78N08.side2235_bounds Article169.A78N08.side2235_rate
  from A78N08
open private Article169.Side75A04.mean from Side75A04
open private Article169.Side75A18.pair from Side75A18
open private Article169.BN15.param Article169.BN15.local_pos from Route58.N15
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.A77N08.range_r from A77N08
attribute [local irreducible] Mertens52.eps
variable {N r q : ℕ} {z : ℕ × ℕ} {a b t : ℝ}

def sides (N : ℕ) (a b : ℝ) := (G19.late N).filter fun q ↦ a ≤ V04.size N q ∧ V04.size N q < b
def box (N : ℕ) (a b : ℝ) := J12a.band N 0 ×ˢ sides N a b
def slice (N : ℕ) (a b : ℝ) := (R70A01.panel N).filter fun z ↦
  a ≤ V04.size N z.2 ∧ V04.size N z.2 < b
def weight (N : ℕ) (z : ℕ × ℕ) := R70A04.price N z + Panel74.residue N z
def bill (N : ℕ) (a b : ℝ) := ∑ z ∈ slice N a b, weight N z * (Anchor57.actual N z + gap N z)
def err (N : ℕ) (a b : ℝ) := ∑ z ∈ slice N a b, Article169.BM15.discrepancy N {z.1,z.2}
def Valid (a b : ℝ) := 0.1953125 ≤ a ∧ a ≤ b ∧ b ≤ 0.22975

private theorem label (hn : threshold ≤ N) (h : Valid a b) (hz : z ∈ slice N a b) :
    ∃ i ∈ ({8,9,10,11} : Finset ℕ), i < 16 ∧ z ∈ Anchor57.pairs N i := by
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hz
  have h1 := h.1.trans hl
  have h2 := hu.trans_le h.2.2
  by_cases c : V04.size N z.2 < 0.19825
  · refine ⟨8,by decide,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [h1,c]
  by_cases d : V04.size N z.2 < 0.2015
  · refine ⟨9,by decide,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [c,d]
  by_cases e : V04.size N z.2 < 0.21975
  · refine ⟨10,by decide,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [d,e]
  refine ⟨11,by decide,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
    norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [e,h2]

private theorem subset (hn : threshold ≤ N) (h : Valid a b) : slice N a b ⊆ box N a b := by
  intro z hz
  obtain ⟨i,_,hi,hm⟩ := label hn h hz
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hm).1
  exact mem_product.mpr ⟨hr,mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hz).2⟩⟩

private theorem qpos (hn : threshold ≤ N) (h : q ∈ sides N a b) :
    0 ≤ Z13.a q := div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (Prime55.facts hn (mem_filter.mp h).1).1.one_le))

private theorem price_formula (h : Valid a b) (hz : z ∈ box N a b) :
    weight N z = (V04.size N z.1 + V04.size N z.2 - 0.1165)/(0.178 + V04.size N z.1) ∧
    0 ≤ weight N z ∧ weight N z ≤ jointFee b := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hl,hu⟩ := Article169.A77N08.range_r hr
  obtain ⟨_,ha,hv⟩ := mem_filter.mp hq
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [hl]
  have hnq : V04.size N z.2 ≤ 0.2945 := by linarith only [hv,h.2.2]
  have hp : R70A04.price N z = (0.2945/3)/(0.178+V04.size N z.1) := by
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (sub_nonpos.mpr hnq),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),sub_zero]
  have e : weight N z = (V04.size N z.1+V04.size N z.2-0.1165)/(0.178+V04.size N z.1) := by
    unfold weight Panel74.residue R70A01.fee BN11.price Base57.pay Base57.y
    rw [hp,← sub_div,max_eq_right (sub_nonneg.mpr hnq),max_eq_right
      (div_nonneg (by linarith only [hl,ha,h.1]) hd.le),← add_div]
    ring
  refine ⟨e,?_⟩
  rw [e,div_le_iff₀ hd]
  refine ⟨div_nonneg (by linarith only [hl,ha,h.1]) hd.le,?_⟩
  norm_num [jointFee]
  linarith only [hv,mul_nonneg (sub_nonneg.mpr hu.le)
    (by linarith only [h.2.2] : 0 ≤ 0.2945-b)]

private theorem kpos {x y : ℝ} (hx : 0.087032 ≤ x) (hu : x ≤ 0.105)
    (hy : 0.1953125 ≤ y) (hv : y ≤ 0.22975) :
    0 < denom x y ∧ 0 ≤ kernel x y ∧ kernel x y * denom x y = nume x y := by
  have hd : 0 < denom x y := mul_pos (by linarith only [hx]) (by linarith only [hu,hv])
  exact ⟨hd,div_nonneg (by unfold nume; linarith only [hx,hy]) hd.le,div_mul_cancel₀ _ hd.ne'⟩

private theorem kmono {x y u v : ℝ} (hx : 0.087032 ≤ x) (hy : 0.1953125 ≤ y)
    (hx' : x ≤ u) (hy' : y ≤ v) (hu : u ≤ 0.105) (hv : v ≤ 0.22975) :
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

private theorem shapeX {m : Mesh} {y : ℝ} (p : 0 < (m.h:ℝ))
    (hl : 0.087032 ≤ m.X 0) (hu : m.X m.n ≤ 0.105)
    (hy : 0.1953125 ≤ y) (hv : y ≤ 0.22975) : m.Shape (fun x ↦ kernel x y) := by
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
  refine Article169.A78N08.chord (sub_nonneg.mpr i) (sub_nonneg.mpr j) a.1 b.1 a.2.1 c.2.1 m'.1 m'.2 ?_ ?_
  · unfold denom
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr j))
      (sub_nonneg.mpr (i.trans j))]
  rw [b.2.2,a.2.2,c.2.2]
  unfold nume
  ring

private theorem shapeY {m : Mesh} {x : ℝ} (p : 0 < (m.h:ℝ))
    (hl : 0.1953125 ≤ m.X 0) (hu : m.X m.n ≤ 0.22975)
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
  refine Article169.A78N08.chord (sub_nonneg.mpr i) (sub_nonneg.mpr j) a.1 b.1 a.2.1 c.2.1 m'.1 m'.2 ?_ ?_
  · exact le_of_eq (by unfold denom; ring)
  rw [b.2.2,a.2.2,c.2.2]
  unfold nume
  ring

private def tile (N : ℕ) (z : ℕ × ℕ) :=
  kernel (V04.size N z.1) (V04.size N z.2) * Z13.a z.2 * Z13.a z.1

private theorem rectangle (hn : threshold ≤ N) (_ht : Valid a b) {s : Mesh}
    (hs : s.Bounds N (sides N a b)) (hl : 0.1953125 ≤ s.X 0) (hu : s.X s.n ≤ 0.22975) :
    (∑ z ∈ box N a b, tile N z) ≤ anchor.sumQ (fun x ↦ s.sumQ (kernel x)) := by
  have hc := Article169.A78N08.anchor_bounds hn
  rw [box,sum_product]
  refine le_trans (b := ∑ r ∈ J12a.band N 0, s.sumQ (kernel (V04.size N r)) * Z13.a r) ?_ ?_
  · refine sum_le_sum fun r hr ↦ ?_
    obtain ⟨hx,hy⟩ := Article169.A77N08.range_r hr
    simp only [tile,← sum_mul]
    exact mul_le_mul_of_nonneg_right (Mesh.integrate hs (fun q hq ↦ qpos hn hq)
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

private theorem factor (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ G19.late N) (hc : 0.1953125 ≤ V04.size N q) (hd : V04.size N q < 0.22975) :
    BN15.actual N r q ≤ (0.999875706 * 0.310059879) / (0.499899 - (V04.size N r + V04.size N q)) := by
  let u := 0.499899 - (V04.size N r + V04.size N q)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := Real.log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn hq).1.pos
  obtain ⟨ha,hb⟩ := BM19.band_size hr
  unfold ordinary at ha
  have hu : ordinary ≤ u := by unfold u ordinary; linarith only [hb,hd]
  have hu0 : 0 < u := by unfold u; linarith only [hb,hd]
  have hu1 : u*11.49 ≤ 3 := by unfold u; linarith only [ha,hc]
  have hm : (N:ℝ)^u = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    rw [show u = 0.499899 - (Real.log r/Real.log N + Real.log q/Real.log N) by rfl,
      Real.rpow_sub h0, Real.rpow_add h0, Real.rpow_def_of_pos h0 (Real.log r/Real.log N),
      Real.rpow_def_of_pos h0 (Real.log q/Real.log N),
      mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hl.ne',Real.exp_log hr0,Real.exp_log hq0]
  rw [BN15.actual,← hm,Article169.BN15.param hn hu,
    buchstabF_on_zero_three _ (by positivity) hu1]
  change _ ≤ (0.999875706 * 0.310059879) / u
  refine le_trans (add_le_add le_rfl Article169.BP08.eps_le) ?_
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity : 0 < u*11.49),sub_mul,
    ← mul_assoc,div_mul_cancel₀ _ hu0.ne']
  linarith only [BP15.constant_upper,hu1]

private theorem raised (hn : threshold ≤ N) (he : Even N) (hr : z.1 ∈ J12a.band N 0)
    (hq : z.2 ∈ G19.late N) (hc : 0.1953125 ≤ V04.size N z.2)
    (hd : V04.size N z.2 < 0.22975) (hne : z.1 ≠ z.2) (hq0 : 0 ≤ Z13.a z.2) :
    Anchor57.actual N z + gap N z ≤ (12.900735856423 * H N) *
      (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) *
      Z13.a z.1 * Z13.a z.2 + Article169.BM15.discrepancy N {z.1,z.2} := by
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn hq).1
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
  have hp := Article169.R64A03.price_pair he pr pq hne (hlev.trans (factor hn hr hq hc hd))
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hr0 := Article169.BN15.local_pos hn hr
  have hu : 0 < 0.499899 - (V04.size N z.1 + V04.size N z.2) := by
    linarith only [(BM19.band_size hr).2,hd]
  unfold gap
  rcases max_choice (0:ℝ) (quoted N z - Anchor57.actual N z) with hx|hx
  · rw [hx,add_zero]
    refine (ha.trans (add_le_add hp le_rfl)).trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hr0) hq0
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hu]
    linarith only [hb,P13.hpos (above hn)]
  rw [hx,show Anchor57.actual N z + (quoted N z - Anchor57.actual N z) = quoted N z by ring]
  refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
  unfold quoted
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hr0) hq0
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hu]
  linarith only [P13.hpos (above hn)]

private theorem envelope (hn : threshold ≤ N) (he : Even N)
    {T S : Finset (ℕ × ℕ)} (sub : T ⊆ S) (w f : ℕ × ℕ → ℝ) {c : ℝ}
    (bounds : ∀ z ∈ S, z.1 ∈ J12a.band N 0 ∧ z.2 ∈ G19.late N ∧
      0.1953125 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.22975 ∧ 0 ≤ Z13.a z.2)
    (distinct : ∀ z ∈ T, z.1 ≠ z.2)
    (hw : ∀ z ∈ S, 0 ≤ w z)
    (major : ∀ z ∈ S, w z * (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) *
      Z13.a z.1 * Z13.a z.2 ≤ f z)
    (estimate : (∑ z ∈ S, f z) ≤ c) :
    (∑ z ∈ T, w z * (Anchor57.actual N z + gap N z)) ≤ (12.900735856423 * H N) * c +
      ∑ z ∈ T, w z * Article169.BM15.discrepancy N {z.1,z.2} := by
  have hp : 0 ≤ 12.900735856423 * H N := mul_nonneg (by norm_num) (P13.hpos (above hn)).le
  have e : (∑ z ∈ T, f z) ≤ c := by
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans estimate
    intro z hz _
    obtain ⟨hr,_,_,hd,hq0⟩ := bounds z hz
    refine le_trans ?_ (major z hz)
    refine mul_nonneg (mul_nonneg (mul_nonneg (hw z hz) (div_nonneg (by norm_num) ?_))
      (Article169.BN15.local_pos hn hr)) hq0
    linarith only [(BM19.band_size hr).2,hd]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left e hp) le_rfl)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz ↦ ?_
  obtain ⟨hr,hq,hc,hd,hq0⟩ := bounds z (sub hz)
  refine (mul_le_mul_of_nonneg_left (raised hn he hr hq hc hd (distinct z hz) hq0)
    (hw z (sub hz))).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (major z (sub hz)) hp)


/-- Charge the shortfall at the same time as the actual fee, before
applying convex quadrature. The old normalization is removed exactly. -/
theorem price (hn : threshold ≤ N) (he : Even N) (h : Valid a b) {s : Mesh}
    (hs : s.Bounds N (sides N a b)) (hl : 0.1953125 ≤ s.X 0) (hu : s.X s.n ≤ 0.22975)
    {v : ℚ} (hv : Mesh.integral anchor s ≤ v) {c : ℝ}
    (hc : 12.900735856423 * (v:ℝ) ≤ 12.902353 * c) :
    bill N a b ≤ c * H N + jointFee b * err N a b := by
  have e := envelope hn he (subset hn h) (weight N) (tile N)
    (by
      intro z hz
      obtain ⟨hr,hq⟩ := mem_product.mp hz
      obtain ⟨ha,hv,hb⟩ := mem_filter.mp hq
      exact ⟨hr,ha,h.1.trans hv,hb.trans_le h.2.2,qpos hn hq⟩)
    (fun _ hz ↦ (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2)
    (fun _ hz ↦ (price_formula h hz).2.1) (by
      intro z hz
      rw [(price_formula h hz).1,div_mul_div_comm]
      unfold tile kernel denom nume
      exact le_of_eq (by ring)) (rectangle hn h hs hl hu)
  refine e.trans (add_le_add ?_ ?_)
  · have hr := Mesh.checkIntegral hv
    have hval : 12.900735856423 * anchor.sumQ (fun x ↦ s.sumQ (kernel x)) ≤ c := by
      linarith only [hr,hc]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hval (P13.hpos (above hn)).le
  rw [err,mul_sum]
  exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right
    (price_formula h (subset hn h hz)).2.2 (abs_nonneg _)

theorem split_sum {d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) (N : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ z ∈ slice N a d, f z) = (∑ z ∈ slice N a b, f z) + ∑ z ∈ slice N b d, f z := by
  rw [← sum_filter_add_sum_filter_not _ (fun z ↦ V04.size N z.2 < b)]
  congr 1
  · refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext z
    simp only [slice,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1,h.2.2.trans_le hbd⟩,h.2.2⟩⟩
  · refine sum_congr ?_ (fun _ _ ↦ rfl)
    ext z
    simp only [slice,mem_filter,not_lt]
    exact ⟨fun h ↦ ⟨h.1.1,h.2,h.1.2.2⟩,fun h ↦
      ⟨⟨h.1,hab.trans h.2.1,h.2.2⟩,h.2.1⟩⟩

theorem err_nn (N : ℕ) (a b : ℝ) : 0 ≤ err N a b := sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem width (hn : threshold ≤ N) (h : Valid a b) :
    (∑ q ∈ sides N a b, Z13.a q) ≤ Real.log (b/a) + 1/10^12 := by
  have hs : sides N a b ⊆ G19.late N := filter_subset _ _
  refine BE08.reciprocal hn (by linarith only [h.1] : 0 < a) h.2.1 hs ?_
  intro q hq
  have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hn'
  have hr' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (hs hq)).1.pos
  obtain ⟨ha,hb⟩ := (mem_filter.mp hq).2
  rw [Cut.z,Cut.z,Nat.ceil_le,Nat.lt_ceil,
    ← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) hr',
    ← Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos h0 _),Real.log_rpow h0,Real.log_rpow h0]
  exact ⟨(le_div_iff₀ (Real.log_pos hn')).mp ha,(div_lt_iff₀ (Real.log_pos hn')).mp hb⟩

#print axioms price


private def commonMesh : Mesh where
  lo := 0.1953125
  h := 331/512000
  n := 32
  w i := ([1653177004, 3299086034, 3288237835, 3277460745, 3266754068, 3256117115, 3245549208, 3235049677, 3224617860, 3214253104, 3203954765, 3193722206, 3183554799, 3173451924, 3163412968, 3153437327, 3143524404, 3133673608, 3123884358, 3114156079, 3104488203, 3094880168, 3085331422, 3075841417, 3066409612, 3057035475, 3047718477, 3038458098, 3029253823, 3020105144, 3011011559, 3001972571, 1497995839] : List ℕ).getD i 0 / (10^12:ℚ)

private def commonMeshL (i : ℕ) : ℚ :=
  ([100677567752, 97373033744, 94079383724, 90796546231, 87524450507, 84263026484, 81012204778, 77771916680, 74542094147, 71322669793, 68113576879, 64914749308, 61726121617, 58547628964, 55379207125, 52220792484, 49072322026, 45933733331, 42804964561, 39685954462, 36576642345, 33476968092, 30386872137, 27306295466, 24235179612, 21173466639, 18121099148, 15078020258, 12044173610, 9019503355, 6003954149, 2997471147] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem commonMeshCheck : commonMesh.check (100677567757/10^12) commonMeshL := by
  unfold Mesh.check
  decide +kernel

private theorem commonMeshLogs : ∀ i ∈ range commonMesh.n,
    (commonMeshL i : ℝ) ≤ Real.log (commonMesh.X commonMesh.n / commonMesh.X i) := by
  intro i hi
  have hi' : i < 32 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,commonMesh,commonMeshL,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem commonMesh_bounds (hn : threshold ≤ N) : commonMesh.Bounds N (sides N 0.1953125 0.216) := by
  refine Mesh.certify hn commonMeshCheck commonMeshLogs ?_ ?_
  · refine (width hn (by norm_num [Valid] : Valid 0.1953125 0.216)).trans ?_
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,commonMesh] at h ⊢
  exact h

private theorem commonMesh_rate : Mesh.integral anchor commonMesh ≤ 0.25741725015 := by decide +kernel


private def side225 : Mesh where
  lo := 0.216
  h := 9/22000
  n := 22
  w i := ([946372433, 1890360299, 1886793577, 1883240289, 1879700360, 1876173713, 1872660275, 1869159971, 1865672728, 1862198474, 1858737134, 1855288638, 1851852915, 1848429893, 1845019502, 1841621672, 1838236334, 1834863419, 1831502860, 1828154588, 1824818536, 1821494636, 909651375] : List ℕ).getD i 0 / (10^12:ℚ)

private def side225L (i : ℕ) : ℚ :=
  ([40821994519, 38929846367, 37041271679, 35156256983, 33274788883, 31396854059, 29522439265, 27651531329, 25784117154, 23920183716, 22059718063, 20202707316, 18349138667, 16498999379, 14652276785, 12808958291, 10969031369, 9132483562, 7299302480, 5469475803, 3642991277, 1819836715] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem side225Check : side225.check (40821994524/10^12) side225L := by
  unfold Mesh.check
  decide +kernel

private theorem side225Logs : ∀ i ∈ range side225.n,
    (side225L i : ℝ) ≤ Real.log (side225.X side225.n / side225.X i) := by
  intro i hi
  have hi' : i < 22 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,side225,side225L,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem side225_bounds (hn : threshold ≤ N) : side225.Bounds N (sides N 0.216 0.225) := by
  refine Mesh.certify hn side225Check side225Logs ?_ ?_
  · refine (width hn (by norm_num [Valid] : Valid 0.216 0.225)).trans ?_
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,side225] at h ⊢
  exact h

private theorem side225_rate : Mesh.integral anchor side225 ≤ 0.12188162155 := by decide +kernel


private def side22821 : Mesh where
  lo := 0.216
  h := 407/800000
  n := 24
  w i := ([1176738537, 2349791725, 2344283143, 2338800328, 2333343099, 2327911279, 2322504689, 2317123155, 2311766502, 2306434559, 2301127155, 2295844122, 2290585290, 2285350495, 2280139573, 2274952359, 2269788694, 2264648416, 2259531368, 2254437391, 2249366332, 2244318034, 2239292346, 2234289115, 1115491397] : List ℕ).getD i 0 / (10^12:ℚ)

private def side22821L (i : ℕ) : ℚ :=
  ([54987849992, 52635295346, 50288262226, 47946724774, 45610657315, 43280034350, 40954830562, 38635020806, 36320580114, 34011483692, 31707706915, 29409225329, 27116014647, 24828050751, 22545309686, 20267767663, 17995401052, 15728186386, 13466100357, 11209119814, 8957221764, 6710383367, 4468581937, 2231794942] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem side22821Check : side22821.check (54987849997/10^12) side22821L := by
  unfold Mesh.check
  decide +kernel

private theorem side22821Logs : ∀ i ∈ range side22821.n,
    (side22821L i : ℝ) ≤ Real.log (side22821.X side22821.n / side22821.X i) := by
  intro i hi
  have hi' : i < 24 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,side22821,side22821L,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem side22821_bounds (hn : threshold ≤ N) : side22821.Bounds N (sides N 0.216 0.22821) := by
  refine Mesh.certify hn side22821Check side22821Logs ?_ ?_
  · refine (width hn (by norm_num [Valid] : Valid 0.216 0.22821)).trans ?_
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,side22821] at h ⊢
  exact h

private theorem side22821_rate : Mesh.integral anchor side22821 ≤ 0.16696803099 := by decide +kernel


theorem bill_common (hn : threshold ≤ N) (he : Even N) :
    bill N 0.1953125 0.216 ≤ 0.257384986218 * H N + jointFee 0.216 * err N 0.1953125 0.216 := by
  exact price hn he (by norm_num [Valid]) (commonMesh_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,commonMesh]) (by norm_num [Mesh.X,Mesh.knot,commonMesh])
    commonMesh_rate (by norm_num)


theorem bill_225 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.216 0.225 ≤ 0.121866345261 * H N + jointFee 0.225 * err N 0.216 0.225 := by
  exact price hn he (by norm_num [Valid]) (side225_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,side225]) (by norm_num [Mesh.X,Mesh.knot,side225])
    side225_rate (by norm_num)


theorem bill_22821 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.216 0.22821 ≤ 0.166947103701 * H N + jointFee 0.22821 * err N 0.216 0.22821 := by
  exact price hn he (by norm_num [Valid]) (side22821_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,side22821]) (by norm_num [Mesh.X,Mesh.knot,side22821])
    side22821_rate (by norm_num)


theorem bill_222 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.216 0.222 ≤ 0.080518404592 * H N + jointFee 0.222 * err N 0.216 0.222 := by
  exact price hn he (by norm_num [Valid]) (Article169.A78N08.side222_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side222]) (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side222])
    Article169.A78N08.side222_rate (by norm_num)


theorem bill_2235 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.216 0.2235 ≤ 0.101099362011 * H N + jointFee 0.2235 * err N 0.216 0.2235 := by
  exact price hn he (by norm_num [Valid]) (Article169.A78N08.side2235_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side2235]) (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side2235])
    Article169.A78N08.side2235_rate (by norm_num)


theorem bill_223612 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.216 0.223612 ≤ 0.102643507648 * H N + jointFee 0.223612 * err N 0.216 0.223612 := by
  exact price hn he (by norm_num [Valid]) (Article169.A78N08.side223612_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side223612]) (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side223612])
    Article169.A78N08.side223612_rate (by norm_num)


theorem bill_22808 (hn : threshold ≤ N) (he : Even N) :
    bill N 0.216 0.22808 ≤ 0.165104694662 * H N + jointFee 0.22808 * err N 0.216 0.22808 := by
  exact price hn he (by norm_num [Valid]) (Article169.A78N08.side22808_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side22808]) (by norm_num [Mesh.X,Mesh.knot,Article169.A78N08.side22808])
    Article169.A78N08.side22808_rate (by norm_num)

#print axioms bill_22821
#print axioms bill_common
#print axioms bill_222

/-- On the common block both charges and the old refund are included. -/
theorem common (hn : threshold ≤ N) (he : Even N) :
    B76N08.amount N false + B76N08.amount N true + refund N (B76N08.strip N) ≤
      0.257384986218 * H N + 409/566 * B76N08.error N := by
  have h := bill_common hn he
  rw [show jointFee 0.216 = 409/566 by norm_num [jointFee]] at h
  refine le_trans (le_of_eq ?_) h
  change B76N08.amount N false + B76N08.amount N true + refund N (slice N 0.1953125 0.216) =
    bill N 0.1953125 0.216
  unfold B76N08.amount B76N08.strip refund bill slice
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun z _ ↦ by norm_num [weight,B76N08.charge]; ring

/- Recombine the unchanged receipts of A78N03 with this smaller common charge. -/
open private Article169.A76N03.previous Article169.A76N03.raw Article169.A76N03.err from A76N03
open Next75A18 (tailFrom)
open A77N03 (fifth_saving error)

open private Article169.A76N03.ep from A76N03
open private Article169.R70A13.bag_label from R70A13

def early (N : ℕ) := Article169.A76N03.err N 3 + Article169.A76N03.err N 4 +
  Article169.A76N03.err N 5 + A76N11.bandError N + B76N03.bandError N
def earlyPrice (N : ℕ) :=
  505/3396 * (Article169.A76N03.err N 3 + Article169.A76N03.err N 4) +
    685/3396 * Article169.A76N03.err N 5 + 889/3396 * A76N11.bandError N +
    (4111/13584 + 0.370396) * B76N03.bandError N

private abbrev lossAt (N i : ℕ) := Article169.A76N03.err N i

private theorem right_error (hn : threshold ≤ N) (ht : Valid 0.1953125 t) :
    err N 0.1953125 t ≤ lossAt N 8 + lossAt N 9 + lossAt N 10 + lossAt N 11 := by
  have sub : slice N 0.1953125 t ⊆ ((pairs N 8 ∪ pairs N 9) ∪ pairs N 10) ∪ pairs N 11 := by
    intro z hz
    obtain ⟨i,hi,_,hm⟩ := label hn ht hz
    simp only [mem_insert,mem_singleton] at hi
    simp only [mem_union]
    rcases hi with rfl|rfl|rfl|rfl <;> tauto
  let f (z : ℕ × ℕ) := Article169.BM15.discrepancy N {z.1,z.2}
  have h (s t : Finset (ℕ × ℕ)) : (∑ z ∈ s ∪ t, f z) ≤ (∑ z ∈ s, f z) + ∑ z ∈ t, f z :=
    (le_add_of_nonneg_right (sum_nonneg (s := s ∩ t) (f := f)
      (fun _ _ => abs_nonneg _))).trans_eq sum_union_inter
  exact (sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => abs_nonneg _)).trans
    ((h _ _).trans (add_le_add ((h _ _).trans (add_le_add (h _ _) le_rfl)) le_rfl))

/-- Labels 3 through 11 share one discrepancy estimate. In particular
the cut inside label 10 does not introduce a second copy of its error. -/
theorem shared_error (hn : threshold ≤ N) (he : Even N) (ht : Valid 0.1953125 t) :
    early N + err N 0.1953125 t ≤ 1.000000000001 * totalErr N := by
  unfold early
  let S : Finset ℕ := {3,4,5,6,7,8,9,10,11}
  have hi (i : ℕ) (h : i ∈ S) : i < 16 ∧ i ≠ 0 := by
    simp only [S,mem_insert,mem_singleton] at h
    omega
  have hd : (↑S : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i ha j hb hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := Article169.R70A13.bag_label hn (hi i ha).1 ht
    have b := Article169.R70A13.bag_label hn (hi j hb).1 ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ S.biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      (1+1/10^12) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num) ?_
    · intro t ht
      obtain ⟨i,hj,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (hi i hj).1 ht⟩
    · intro t ht
      obtain ⟨i,hj,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (hi i hj).1 ht
    · intro t _
      have hp : (10:ℝ)^13 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (BL04.beta_small hn he le_rfl _).trans
        ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num))
  have heq (i : ℕ) (h : i ∈ S) :
      (∑ t ∈ bag N i, Article169.BM15.discrepancy N t) = lossAt N i := by
    rw [bag,sum_image (R70A01.pair_inj (hi i h).2)]
    rfl
  have h6 : A76N11.bandError N = lossAt N 6 := heq 6 (by simp [S])
  have h7 : B76N03.bandError N = lossAt N 7 := heq 7 (by simp [S])
  rw [sum_biUnion hd,sum_congr rfl heq] at h
  simp [S] at h
  rw [h6,h7]
  unfold lossAt at h
  have hr := right_error hn ht
  unfold lossAt at hr
  linarith only [h,hr]


theorem early_nn (N : ℕ) : 0 ≤ early N := by
  unfold early
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (Article169.A76N03.ep N 3)
    (Article169.A76N03.ep N 4)) (Article169.A76N03.ep N 5))
    (sum_nonneg fun _ _ ↦ abs_nonneg _)) (sum_nonneg fun _ _ ↦ abs_nonneg _)

private theorem early_price (N : ℕ) : earlyPrice N ≤ 0.674 * early N := by
  have h6 : 0 ≤ A76N11.bandError N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h7 : 0 ≤ B76N03.bandError N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold earlyPrice early
  linarith only [h6,h7,Article169.A76N03.ep N 3,Article169.A76N03.ep N 4,
    Article169.A76N03.ep N 5]

private theorem through216 (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N + refund N (B76N08.strip N) +
        max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
    B76N08.outside N + 0.45173599723873 * H N +
      earlyPrice N + 409/566 * B76N08.error N + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have benefit : max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      0.370396 * B76N03.bandError N + 0.000000000000001 * H N := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) ?_
    linarith only [A77N03.Left.base_price hn he,hb,P13.hpos (above hn)]
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split]
  unfold earlyPrice
  linarith only [benefit,A77N03.Seventh.shared hn he,common hn he,hb,P13.hpos (above hn),A76N11.full_shared hn he,
    B76N08.split_bill hn,B76N08.split_tail N,Article169.A76N03.previous hn he,
    Article169.A76N03.raw hn he,mul_le_mul_of_nonneg_left (fifth_saving hn) hp]

open Middle76 (charge region)
theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
       Middle76.charge N + 0.46288820800873 * H N + 104/283 * totalErr N +
       earlyPrice N + 409/566 * B76N08.error N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge
  linarith only [h,hx,Next75A01.joint_saved hn he,through216 hn he,B76N05.corner hn he]


/-- A single signed expression for all the cuts. Keep the full refund
on both strips and all the credits from the original left panel. -/
def net (N : ℕ) (t : ℝ) :=
  Middle76.charge N - max 0 (A77N03.Left.base N - 0.076584186333421 * H N) -
  (409/566) * B76N08.error N - refund N (B76N08.strip N) - bill N 0.216 t

theorem net_eq (hn : threshold ≤ N) (ht : A77N08.Valid t) :
    net N t = A78N08.rest N t - credit N t := by
  have h : bill N 0.216 t = A77N08.base N t + A77N08.ordered N t + A77N08.missed N t +
      refund N (A77N08.strip N t) := by
    rw [add_assoc (A77N08.base N t),A77N08.ordered_eq]
    unfold bill A77N08.base A77N08.amount refund A77N08.strip slice
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun z _ ↦ by norm_num [weight,A77N08.charge]; ring
  rw [net,h,A77N08.split_middle hn ht]
  unfold A78N08.rest credit
  ring

theorem net_pair (hn : threshold ≤ N) :
    net N 0.222 = Pair77.rest N - credit N 0.222 :=
  net_eq hn (by norm_num [A77N08.Valid])

theorem net_short (hn : threshold ≤ N) :
    net N 0.22808 = Strip77.rest N - credit N 0.22808 :=
  net_eq hn (by norm_num [A77N08.Valid])

theorem net_split (N : ℕ) (ha : 0.216 ≤ a) (hab : a ≤ b) :
    net N b = net N a - bill N a b := by
  unfold net bill
  rw [split_sum ha hab N]
  ring

theorem net_extension (hn : threshold ≤ N) :
    net N 0.22821 = Strip77.rest N - credit N 0.22808 - bill N 0.22808 0.22821 := by
  rw [net_split N (by norm_num : (0.216:ℝ) ≤ 0.22808) (by norm_num),net_short hn]

def returned (N : ℕ) :=
  0.679 * (1.000000000001 * totalErr N - B76N08.error N) + 0.092 * early N

theorem returned_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ returned N := by
  have h := shared_error hn he (show Valid 0.1953125 0.216 by norm_num [Valid])
  change early N + B76N08.error N ≤ _ at h
  unfold returned
  linarith only [h,early_nn N]

/-- On the unpriced part of the strip, only positive excesses over
the sieve envelope are credited. These pairs have disjoint moduli
from the paid prefix. The common error multiplier is 0.766. -/
def ceilingAt (N : ℕ) (z : ℕ × ℕ) :=
  (12.900735856423 * H N) *
    (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) *
    Z13.a z.1 * Z13.a z.2

def extra (N : ℕ) (t : ℝ) :=
  ∑ z ∈ slice N t 0.22975,
    min (weight N z) 0.766 * max 0 (Anchor57.actual N z - ceilingAt N z)

theorem extra_nn (N : ℕ) (t : ℝ) : 0 ≤ extra N t := by
  refine sum_nonneg fun z _ ↦ mul_nonneg (le_min ?_ (by norm_num)) (le_max_left _ _)
  exact add_nonneg (div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))) (le_max_left _ _)

theorem extra_bound (hn : threshold ≤ N) (he : Even N) (hl : 0.216 ≤ t) (hu : t ≤ 0.22821) :
    extra N t ≤ 0.766 * err N t 0.22975 := by
  rw [extra,err,mul_sum]
  refine sum_le_sum fun z hz ↦ ?_
  have ht : Valid t 0.22975 := ⟨le_trans (by norm_num) hl,hu.trans (by norm_num),le_rfl⟩
  obtain ⟨hr,hq⟩ := mem_product.mp (subset hn ht hz)
  obtain ⟨hq',ha,hb⟩ := mem_filter.mp hq
  have h := raised hn he hr hq' (ht.1.trans ha) hb
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2 (qpos hn hq)
  have he' : Anchor57.actual N z - ceilingAt N z ≤ Article169.BM15.discrepancy N {z.1,z.2} := by
    unfold ceilingAt
    linarith only [h,show 0 ≤ gap N z from le_max_left _ _]
  exact mul_le_mul (min_le_right _ _) (max_le (abs_nonneg _) he') (le_max_left _ _) (by norm_num)

theorem debit (hn : threshold ≤ N) (he : Even N) (hl : 0.216 ≤ t) (hu : t ≤ 0.22821) {c : ℝ}
    (hp : bill N 0.216 t ≤ c * H N + jointFee t * err N 0.216 t) :
    Short76.cost N + returned N + extra N t ≤ net N t + (0.46288820800873 + c) * H N +
      1.812721 * totalErr N := by
  have hs := shared_error hn he (show Valid 0.1953125 0.22975 by norm_num [Valid])
  rw [err,split_sum (by norm_num : (0.1953125:ℝ) ≤ 0.216) (by norm_num) N,
    split_sum hl (hu.trans (by norm_num)) N] at hs
  change early N + (B76N08.error N + (err N 0.216 t + err N t 0.22975)) ≤ _ at hs
  have hw : jointFee t ≤ 0.766 := by
    rw [jointFee,div_le_iff₀ (by norm_num)]
    linarith only [hu]
  have hn' := err_nn N 0.216 t
  have hm := mul_le_mul_of_nonneg_right hw hn'
  unfold net returned
  linarith only [reduce hn he,hp,hm,hs,early_price N,early_nn N,hn',Band55.total_nonneg N,
    extra_bound hn he hl hu,err_nn N t 0.22975]

#print axioms reduce
#print axioms net_eq
#print axioms debit

/-- The exact price paid on an added interval, less its incremental
upper coefficient. Each alternative contains its full gap refund. -/
def increment (N : ℕ) (t c : ℝ) :=
  bill N 0.222 t - (c - 0.080518404592) * H N

def choice (N : ℕ) := max (extra N 0.222)
  (max (increment N 0.2235 0.101099362011 + extra N 0.2235)
  (max (increment N 0.223612 0.102643507648 + extra N 0.223612)
  (max (increment N 0.225 0.121866345261 + extra N 0.225)
  (max (increment N 0.22808 0.165104694662 + extra N 0.22808)
       (increment N 0.22821 0.166947103701 + extra N 0.22821)))))

def shortChoice (N : ℕ) := choice N - increment N 0.22808 0.165104694662

theorem choice_nonneg (N : ℕ) : 0 ≤ choice N := (extra_nn N 0.222).trans (le_max_left _ _)
theorem shortChoice_extra (N : ℕ) : extra N 0.22808 ≤ shortChoice N := by
  rw [shortChoice,le_sub_iff_add_le,add_comm]
  exact (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
theorem shortChoice_nonneg (N : ℕ) : 0 ≤ shortChoice N :=
  (extra_nn N 0.22808).trans (shortChoice_extra N)

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + credit N 0.222 + returned N + choice N ≤
      Pair77.rest N + 0.54340661260073 * H N + 1.812721 * totalErr N := by
  have applyCut {t c : ℝ} (hl : 0.222 ≤ t) (hu : t ≤ 0.22821)
      (hp : bill N 0.216 t ≤ c * H N + jointFee t * err N 0.216 t) :
      increment N t c + extra N t ≤ Pair77.rest N + 0.54340661260073 * H N + 1.812721 * totalErr N -
        (Short76.cost N + credit N 0.222 + returned N) := by
    have h := debit hn he (le_trans (by norm_num) hl) hu hp
    rw [net_split N (by norm_num : (0.216:ℝ) ≤ 0.222) hl,net_pair hn] at h
    unfold increment
    linarith only [h]
  rw [add_comm _ (choice N),← le_sub_iff_add_le]
  refine max_le ?_ (max_le (applyCut (by norm_num) (by norm_num) (bill_2235 hn he))
    (max_le (applyCut (by norm_num) (by norm_num) (bill_223612 hn he))
      (max_le (applyCut (by norm_num) (by norm_num) (bill_225 hn he))
        (max_le (applyCut (by norm_num) (by norm_num) (bill_22808 hn he))
          (applyCut (by norm_num) (by norm_num) (bill_22821 hn he))))))
  have h := debit hn he (by norm_num) (by norm_num) (bill_222 hn he)
  rw [net_pair hn] at h
  linarith only [h]

theorem strip_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + credit N 0.22808 + returned N + shortChoice N ≤
      Strip77.rest N + 0.62799290267073 * H N + 1.812721 * totalErr N := by
  have h := net_split N (by norm_num : (0.216:ℝ) ≤ 0.222) (by norm_num : (0.222:ℝ) ≤ 0.22808)
  rw [net_pair hn,net_short hn] at h
  unfold shortChoice increment
  linarith only [h,pair_price hn he]

#print axioms pair_price
#print axioms strip_price

/- Same net conventions and logarithmic terms as Window78. -/
open private Article169.A78N16.raw from A78N16
open private Article169.A77N16.shared_nn Article169.A77N16.shared Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tail_nn Article169.A77N04.tailFee from A77N04

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00196181971476234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.485250 * totalErr N - Window78.shortNet N + returned N + shortChoice N <
      ((Band59.short N).card:ℝ) := by
  unfold Window78.shortNet Window78.shortCredit A78N16.saved
  linarith only [Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,
    Article169.A77N16.shared_nn N,A78N15.lower_error hn he,strip_price hn he,Band55.total_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.42834918871841161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.960721 * totalErr N - Window78.cost N + Window78.credit N +
      returned N + choice N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Window78.cost Window78.credit Window78.shortCredit A78N16.saved
  linarith only [Net78.lower hn he,Exact78.book hn,Balance78.separate hn,Cover78.upper hn he,
    Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,A78N15.lower_error hn he,
    pair_price hn he,ht,Article169.A77N04.tail_nn N,hp,R70A12.marked_le N,
    Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem earlier (hn : threshold ≤ N) (he : Even N) :
    5.36218235478583264 * H N + 6.04386807470544197 * (H N / Real.log N) -
      30.221721 * totalErr N - Pair77.cost N + Window78.credit N +
      returned N + choice N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := A78N04.book hn
  unfold A78N04.restored at h
  unfold Pair77.cost Window78.credit Window78.shortCredit A78N16.saved
  linarith only [A78N17.surplus_signed hn he,A78N04.refund_lower hn he,h,Pair77.separate hn,
    A78N13.upper hn he,Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,
    A78N15.lower_error hn he,pair_price hn he,ht,Article169.A77N04.tail_nn N,
    hp,R70A12.marked_le N,Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.17491078003304230 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.960721 * totalErr N - Window78.cost N + Window78.credit N +
      returned N + choice N + A78N09.credit N - A78N09.net N < (D b170 N:ℝ) ∧
    0.10874394610046333 * H N + 6.04386807470544197 * (H N / Real.log N) -
      30.221721 * totalErr N - Pair77.cost N + Window78.credit N +
      returned N + choice N + A78N09.credit N - A78N09.net N < (D b170 N:ℝ) := by
  constructor
  · linarith only [combined hn he,A78N09.optimized hn he,P13.hpos (above hn)]
  · linarith only [earlier hn he,A78N09.optimized hn he,P13.hpos (above hn)]

/-- Both estimates can use the same signed cost at any of the six
endpoints. This form exposes the additional refund past 0.22808. -/
theorem short_22821 (hn : threshold ≤ N) (he : Even N) :
    0.00011941067576234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.485250 * totalErr N - Window78.shortNet N + returned N +
        bill N 0.22808 0.22821 + extra N 0.22821 < ((Band59.short N).card:ℝ) := by
  have h : increment N 0.22821 0.166947103701 + extra N 0.22821 ≤ choice N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have e : bill N 0.222 0.22821 = bill N 0.222 0.22808 + bill N 0.22808 0.22821 :=
    split_sum (by norm_num) (by norm_num) N _
  have hs := short hn he
  unfold shortChoice increment at hs
  unfold increment at h
  linarith only [h,hs,e]

theorem strict_short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.528529 * totalErr N - Window78.shortNet N <
    0.00196181971476234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.485250 * totalErr N - Window78.shortNet N + returned N + shortChoice N := by
  linarith only [returned_nn hn he,shortChoice_nonneg N,P13.hpos (above hn),Band55.total_nonneg N]

theorem strict_combined (hn : threshold ≤ N) (he : Even N) :
    5.42828114731383161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.983 * totalErr N - Window78.cost N + Window78.credit N - (OffDiagonal.count N:ℝ) <
    5.42834918871841161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.960721 * totalErr N - Window78.cost N + Window78.credit N +
      returned N + choice N - (OffDiagonal.count N:ℝ) := by
  linarith only [returned_nn hn he,choice_nonneg N,P13.hpos (above hn),Band55.total_nonneg N]

#print axioms short
#print axioms combined
#print axioms effective
#print axioms short_22821
#print axioms strict_short
#print axioms strict_combined

/-- The two estimates optimize exactly the same signed balance.
The 0.084586290070 shift is the difference of the two reference prices. -/
def commonNet (N : ℕ) := Window78.shortNet N - returned N - shortChoice N
def higher (N : ℕ) := (500/89) * (Balance78.charge N - Balance78.rebate N) - 2*A78N17.plus00 N

theorem common_identity (hn : threshold ≤ N) :
    Window78.cost N - Window78.credit N - returned N - choice N =
    commonNet N + higher N + 0.084586290070 * H N := by
  have h := net_split N (by norm_num : (0.216:ℝ) ≤ 0.222) (by norm_num : (0.222:ℝ) ≤ 0.22808)
  rw [net_pair hn,net_short hn] at h
  unfold Window78.cost Window78.credit commonNet higher Window78.shortNet shortChoice increment
  linarith only [h]

theorem common_short (hn : threshold ≤ N) (he : Even N) :
    0.00196181971476234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      29.485250 * totalErr N - commonNet N < ((Band59.short N).card:ℝ) := by
  unfold commonNet
  linarith only [short hn he]

theorem common_combined (hn : threshold ≤ N) (he : Even N) :
    5.34376289864841161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.960721 * totalErr N - commonNet N - higher N - (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  linarith only [combined hn he,common_identity hn]

theorem common_effective (hn : threshold ≤ N) (he : Even N) :
    0.09032448996304230 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.960721 * totalErr N - commonNet N - higher N +
      A78N09.credit N - A78N09.net N < (D b170 N:ℝ) := by
  linarith only [(effective hn he).1,common_identity hn]

/-- The full extension at the fixed endpoint. -/
def net22821 (N : ℕ) := Window78.shortNet N - returned N -
  bill N 0.22808 0.22821 - extra N 0.22821

theorem at_right (N : ℕ) :
    commonNet N ≤ net22821 N + 0.001842409039 * H N := by
  have h : increment N 0.22821 0.166947103701 + extra N 0.22821 ≤ choice N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have e : bill N 0.222 0.22821 = bill N 0.222 0.22808 + bill N 0.22808 0.22821 :=
    split_sum (by norm_num) (by norm_num) N _
  unfold commonNet shortChoice net22821 increment
  unfold increment at h
  linarith only [h,e]

theorem combined_22821 (hn : threshold ≤ N) (he : Even N) :
    5.34192048960941161 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.960721 * totalErr N - net22821 N - higher N - (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  linarith only [common_combined hn he,at_right N]

theorem effective_22821 (hn : threshold ≤ N) (he : Even N) :
    0.08848208092404230 * H N + 6.16568954546229764 * (H N / Real.log N) -
      29.960721 * totalErr N - net22821 N - higher N +
      A78N09.credit N - A78N09.net N < (D b170 N:ℝ) := by
  linarith only [common_effective hn he,at_right N]

/-- Necessary analytic inequalities for a failure at the article threshold.
Both inequalities concern the same signed quantity and hold pointwise. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.00195838045676234 * H N + 0.63745000412080076 * (H N / Real.log N) <
      commonNet N + 29.485250 * totalErr N ∧
    0.09032105070504230 * H N + 6.16568954546229764 * (H N / Real.log N) + A78N09.credit N <
      commonNet N + higher N + A78N09.net N + 29.960721 * totalErr N := by
  have hd : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  constructor
  · linarith only [common_short hn he,hd,h]
  · linarith only [common_effective hn he,h]

#print axioms shared_error
#print axioms returned_nn
#print axioms extra_bound
#print axioms common_identity
#print axioms common_combined
#print axioms common_effective
#print axioms combined_22821
#print axioms effective_22821
#print axioms obstruction
end Article169.A79N08
