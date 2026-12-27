import Close79

/-! Simultaneous settlement of the common block and all right cuts.
Use a single orientation per modulus on labels 3 through 15.
Both count estimates retain the full quoted gap and all earlier credits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 120000000
open scoped Classical
namespace Article169.A80N08
open Finset Filter Sift Anchor57 Charge55 GoldbachBelowTwo.Sieve
open A78N08 (Mesh kernel denom nume)
open A78N03 (quoted gap refund credit)
open A77N08 (jointFee)
open private Article169.A78N08.chord
  from A78N08
open private Article169.Side75A18.pair from Side75A18
open private Article169.BN15.param Article169.BN15.local_pos from Route58.N15
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.A77N08.range_r from A77N08
attribute [local irreducible] Mertens52.eps
variable {N r q : ℕ} {z : ℕ × ℕ} {a b t : ℝ}

open A79N08 (sides box slice weight bill err split_sum err_nn net net_split net_short net_pair
  early earlyPrice early_nn increment shortChoice choice)
open A79N16 (orient fee fee_nn orient_nn)
open private Article169.A79N08.early_price from A79N08
open private Article169.A79N16.bag_card from A79N16
open private Article169.A76N03.err from A76N03
open private Article169.R70A13.bag_label from R70A13

/- Use all upper labels through the transition in R70A04.share. -/
private def Valid (a b : ℝ) := 0.1953125 ≤ a ∧ a ≤ b ∧ b ≤ 0.2945

private theorem label (hn : threshold ≤ N) (h : Valid a b) (hz : z ∈ slice N a b) :
    ∃ i ∈ ({8,9,10,11,12,13,14,15} : Finset ℕ), i < 16 ∧ z ∈ Anchor57.pairs N i := by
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
  by_cases f : V04.size N z.2 < 0.22975
  · refine ⟨11,by decide,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [e,f]
  by_cases g : V04.size N z.2 < 0.24125
  · refine ⟨12,by decide,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [f,g]
  by_cases j : V04.size N z.2 < 0.25575
  · refine ⟨13,by decide,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [g,j]
  by_cases k : V04.size N z.2 < 0.26275
  · refine ⟨14,by decide,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [j,k]
  refine ⟨15,by decide,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
    norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith only [k,h2]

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
    unfold A79N08.weight Panel74.residue R70A01.fee BN11.price Base57.pay Base57.y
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
    (hy : 0.1953125 ≤ y) (hv : y ≤ 0.2945) :
    0 < denom x y ∧ 0 ≤ kernel x y ∧ kernel x y * denom x y = nume x y := by
  have hd : 0 < denom x y := mul_pos (by linarith only [hx]) (by linarith only [hu,hv])
  exact ⟨hd,div_nonneg (by unfold nume; linarith only [hx,hy]) hd.le,div_mul_cancel₀ _ hd.ne'⟩

private theorem kmono {x y u v : ℝ} (hx : 0.087032 ≤ x) (hy : 0.1953125 ≤ y)
    (hx' : x ≤ u) (hy' : y ≤ v) (hu : u ≤ 0.105) (hv : v ≤ 0.2945) :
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
    (hy : 0.1953125 ≤ y) (hv : y ≤ 0.2945) : m.Shape (fun x ↦ kernel x y) := by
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
    (hl : 0.1953125 ≤ m.X 0) (hu : m.X m.n ≤ 0.2945)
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

private def anchor : Mesh where
  lo := 100/1149
  h := 4129/11030400
  n := 48
  w i := ([2147444288, 4282635024, 4264372219, 4246264512, 4228309935, 4210506556, 4192852471, 4175345811, 4157984737, 4140767440, 4123692141, 4106757091, 4089960570, 4073300883, 4056776367, 4040385382, 4024126317, 4007997585, 3991997626, 3976124903, 3960377904, 3944755142, 3929255153, 3913876494, 3898617747, 3883477514, 3868454421, 3853547113, 3838754256, 3824074537, 3809506665, 3795049364, 3780701381, 3766461481, 3752328447, 3738301081, 3724378202, 3710558646, 3696841269, 3683224940, 3669708547, 3656290995, 3642971203, 3629748106, 3616620655, 3603587817, 3590648571, 3577801914, 1784647040] : List ℕ).getD i 0 / (10^12:ℚ)

private def anchorL (i : ℕ) : ℚ :=
  ([187682163035, 183390344411, 179116866807, 174861574128, 170624312265, 166404929061, 162203274274, 158019199551, 153852558391, 149703206118, 145570999849, 141455798465, 137357462583, 133275854524, 129210838291, 125162279538, 121130045544, 117114005185, 113114028914, 109129988731, 105161758159, 101209212220, 97272227415, 93350681696, 89444454446, 85553426454, 81677479897, 77816498318, 73970366600, 70138970953, 66322198888, 62519939199, 58732081944, 54958518426, 51199141173, 47453843923, 43722521600, 40005070302, 36301387281, 32611370926, 28934920748, 25271937361, 21622322468, 17985978844, 14362810319, 10752721768, 7155619090, 3571409198] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem anchorCheck : anchor.check (187682164000/10^12) anchorL := by
  unfold Mesh.check
  decide +kernel

private theorem anchorLogs : ∀ i ∈ range anchor.n,
    (anchorL i : ℝ) ≤ Real.log (anchor.X anchor.n / anchor.X i) := by
  intro i hi
  have hi' : i < 48 := mem_range.mp hi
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


private def tile (N : ℕ) (z : ℕ × ℕ) :=
  kernel (V04.size N z.1) (V04.size N z.2) * Z13.a z.2 * Z13.a z.1

private theorem rectangle (hn : threshold ≤ N) (_ht : Valid a b) {s : Mesh}
    (hs : s.Bounds N (sides N a b)) (hl : 0.1953125 ≤ s.X 0) (hu : s.X s.n ≤ 0.2945) :
    (∑ z ∈ box N a b, tile N z) ≤ anchor.sumQ (fun x ↦ s.sumQ (kernel x)) := by
  have hc := anchor_bounds hn
  rw [A79N08.box,sum_product]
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
    (hq : q ∈ G19.late N) (hc : 0.1953125 ≤ V04.size N q) (hd : V04.size N q < 0.2945) :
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
    (hd : V04.size N z.2 < 0.2945) (hne : z.1 ≠ z.2) (hq0 : 0 ≤ Z13.a z.2) :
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
      0.1953125 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.2945 ∧ 0 ≤ Z13.a z.2)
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
private theorem price (hn : threshold ≤ N) (he : Even N) (h : Valid a b) {s : Mesh}
    (hs : s.Bounds N (sides N a b)) (hl : 0.1953125 ≤ s.X 0) (hu : s.X s.n ≤ 0.2945)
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
  rw [A79N08.err,mul_sum]
  exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right
    (price_formula h (subset hn h hz)).2.2 (abs_nonneg _)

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


private def long : Mesh where
  lo := 0.216
  h := 19817/32000000
  n := 32
  w i := ([1432153385, 2858850285, 2850700548, 2842597143, 2834539678, 2826527762, 2818561011, 2810639043, 2802761482, 2794927955, 2787138095, 2779391537, 2771687921, 2764026891, 2756408095, 2748831185, 2741295816, 2733801648, 2726348343, 2718935569, 2711562995, 2704230295, 2696937147, 2689683231, 2682468233, 2675291839, 2668153741, 2661053632, 2653991211, 2646966177, 2639978236, 2633027094, 1314210491] : List ℕ).getD i 0 / (10^12:ℚ)

private def longL (i : ℕ) : ℚ :=
  ([87777672815, 84914732119, 82059964460, 79213323305, 76374762519, 73544236360, 70721699470, 67907106877, 65100413986, 62301576577, 59510550801, 56727293174, 53951760574, 51183910237, 48423699755, 45671087068, 42926030464, 40188488572, 37458420360, 34735785133, 32020542526, 29312652502, 26612075348, 23918771672, 21232702402, 18553828776, 15882112344, 13217514966, 10559998802, 7909526316, 5266060268, 2629563714] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem longCheck : long.check (87777672820/10^12) longL := by
  unfold Mesh.check
  decide +kernel

private theorem longLogs : ∀ i ∈ range long.n,
    (longL i : ℝ) ≤ Real.log (long.X long.n / long.X i) := by
  intro i hi
  have hi' : i < 32 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,long,longL,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem long_bounds (hn : threshold ≤ N) : long.Bounds N (sides N 0.216 0.235817) := by
  refine Mesh.certify hn longCheck longLogs ?_ ?_
  · refine (width hn (by norm_num [Valid] : Valid 0.216 0.235817)).trans ?_
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,long] at h ⊢
  exact h

private theorem long_rate : Mesh.integral anchor long ≤ 0.277449553250 := by decide +kernel

theorem bill_long (hn : threshold ≤ N) (he : Even N) :
    bill N 0.216 0.235817 ≤ 0.277414778527 * H N + jointFee 0.235817 * err N 0.216 0.235817 := by
  exact price hn he (by norm_num [Valid]) (long_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,long]) (by norm_num [Mesh.X,Mesh.knot,long])
    long_rate (by norm_num)

#print axioms bill_long

private def near : Mesh where
  lo := 0.216
  h := 6109/12000000
  n := 24
  w i := ([1177508929, 2351327690, 2345811912, 2340321952, 2334857629, 2329418763, 2324005176, 2318616694, 2313253142, 2307914347, 2302600139, 2297310347, 2292044804, 2286803344, 2281585801, 2276392013, 2271221817, 2266075054, 2260951564, 2255851189, 2250773774, 2245719164, 2240687206, 2235677747, 1116180546] : List ℕ).getD i 0 / (10^12:ℚ)

private def nearL (i : ℕ) : ℚ :=
  ([55022904809, 52668810580, 50320245099, 47977182456, 45639596924, 43307462958, 40980755189, 38659448424, 36343517648, 34032938017, 31727684859, 29427733673, 27133060126, 24843640054, 22559449455, 20280464495, 18006661500, 15738016958, 13474507516, 11216109981, 8962801314, 6714558635, 4471359214, 2233180477] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem nearCheck : near.check (55022904814/10^12) nearL := by
  unfold Mesh.check
  decide +kernel

private theorem nearLogs : ∀ i ∈ range near.n,
    (nearL i : ℝ) ≤ Real.log (near.X near.n / near.X i) := by
  intro i hi
  have hi' : i < 24 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,near,nearL,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem near_bounds (hn : threshold ≤ N) : near.Bounds N (sides N 0.216 0.228218) := by
  refine Mesh.certify hn nearCheck nearLogs ?_ ?_
  · refine (width hn (by norm_num [Valid] : Valid 0.216 0.228218)).trans ?_
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,near] at h ⊢
  exact h

private theorem near_rate : Mesh.integral anchor near ≤ 0.167081106410 := by decide +kernel

theorem bill_near (hn : threshold ≤ N) (he : Even N) :
    bill N 0.216 0.228218 ≤ 0.167060164948 * H N + jointFee 0.228218 * err N 0.216 0.228218 := by
  exact price hn he (by norm_num [Valid]) (near_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,near]) (by norm_num [Mesh.X,Mesh.knot,near])
    near_rate (by norm_num)

#print axioms bill_near

/- Obtain a *single* sum of discrepancies through the end of label 15.
The break at 0.216 splits label 10 between the old strip and the new one. -/
private abbrev lossAt (N i : ℕ) := Article169.A76N03.err N i
private theorem right_error (hn : threshold ≤ N) (ht : Valid 0.1953125 t) :
    err N 0.1953125 t ≤ lossAt N 8 + lossAt N 9 + lossAt N 10 + lossAt N 11 + lossAt N 12 +
      lossAt N 13 + lossAt N 14 + lossAt N 15 := by
  have sub : slice N 0.1953125 t ⊆
      ((((((pairs N 8 ∪ pairs N 9) ∪ pairs N 10) ∪ pairs N 11) ∪ pairs N 12) ∪
      pairs N 13) ∪ pairs N 14) ∪ pairs N 15 := by
    intro z hz
    obtain ⟨i,hi,_,hm⟩ := label hn ht hz
    simp only [mem_insert,mem_singleton] at hi
    simp only [mem_union]
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hm]
  let f (z : ℕ × ℕ) := Article169.BM15.discrepancy N {z.1,z.2}
  have h (s t : Finset (ℕ × ℕ)) : (∑ z ∈ s ∪ t, f z) ≤ (∑ z ∈ s, f z) + ∑ z ∈ t, f z :=
    (le_add_of_nonneg_right (sum_nonneg (s := s ∩ t) (f := f)
      (fun _ _ => abs_nonneg _))).trans_eq sum_union_inter
  exact (sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => abs_nonneg _)).trans
    (by
      iterate 6
        refine (h _ _).trans (add_le_add ?_ le_rfl)
      exact h _ _)

theorem oriented (hn : threshold ≤ N) :
    early N + B76N08.error N + err N 0.216 0.2945 ≤ orient N := by
  let S : Finset ℕ := {3,4,5,6,7,8,9,10,11,12,13,14,15}
  have hi (i : ℕ) (h : i ∈ S) : i < 16 ∧ i ≠ 0 := by
    simp only [S,mem_insert,mem_singleton] at h
    omega
  have h : (∑ i ∈ S, ∑ t ∈ bag N i, Article169.BM15.discrepancy N t) ≤ orient N := by
    unfold orient
    refine le_trans (b := ∑ i ∈ S, if i = 0 then (0:ℝ) else
      ∑ t ∈ bag N i, Article169.BM15.discrepancy N t) ?_ ?_
    · exact le_of_eq (sum_congr rfl fun i hj => (ite_eq_right (hi i hj).2).symm)
    · refine sum_le_sum_of_subset_of_nonneg (fun i h => mem_range.mpr (hi i h).1) ?_
      intro i _ _
      split
      · exact le_rfl
      · exact sum_nonneg fun _ _ => abs_nonneg _
  have heq (i : ℕ) (h : i ∈ S) :
      (∑ t ∈ bag N i, Article169.BM15.discrepancy N t) = lossAt N i := by
    rw [bag,sum_image (R70A01.pair_inj (hi i h).2)]
    rfl
  have h6 : A76N11.bandError N = lossAt N 6 := heq 6 (by simp [S])
  have h7 : B76N03.bandError N = lossAt N 7 := heq 7 (by simp [S])
  rw [sum_congr rfl heq] at h
  simp [S] at h
  unfold early
  rw [h6,h7]
  have hr := right_error hn (show Valid 0.1953125 0.2945 by norm_num [Valid])
  rw [A79N08.err,split_sum (by norm_num : (0.1953125:ℝ) ≤ 0.216) (by norm_num) N] at hr
  change B76N08.error N + err N 0.216 0.2945 ≤ _ at hr
  unfold lossAt at h hr
  linarith only [h,hr]

private theorem orient_le (hn : threshold ≤ N) (he : Even N) :
    orient N ≤ 1.00000000000001 * A79N16.fee N 2 := by
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := Article169.R70A13.bag_label hn (mem_range.mp hi) ht
    have b := Article169.R70A13.bag_label hn (mem_range.mp hj) ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ (range 16).biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      1.00000000000001 * A79N16.fee N 2 := by
    refine A79N16.localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ true
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (mem_range.mp hi) ht⟩
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact Article169.A79N16.bag_card hn (mem_range.mp hi) ht
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (mem_range.mp hi) ht
  rw [sum_biUnion hd] at h
  refine le_trans ?_ h
  unfold A79N16.orient
  refine sum_le_sum fun _ _ ↦ ?_
  split
  · exact sum_nonneg fun _ _ ↦ abs_nonneg _
  · exact le_rfl

/-- The entire large-side strip is disjoint from the two early primes.
Apply the localized discrepancy inequality once to the union. -/
theorem companion (hn : threshold ≤ N) (he : Even N) :
    A78N15.pairBudget N + (B76N08.error N + err N 0.216 0.2945) ≤
      1.00000000000001 * A79N16.fee N 2 := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  let S := slice N 0.1953125 0.2945
  have ht : Valid 0.1953125 0.2945 := by norm_num [Valid]
  have size_bounds (z) (hz : z ∈ S) :
      V04.size N z.1 < 0.105 ∧ 0.1953125 ≤ V04.size N z.2 :=
    ⟨(Article169.A77N08.range_r (mem_product.mp (subset hn ht hz)).1).2,(mem_filter.mp hz).2.1⟩
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy eq
    have h₁ : x.1 ∈ f y := eq ▸ (show x.1 ∈ f x by simp [f])
    have h₂ : x.2 ∈ f y := eq ▸ (show x.2 ∈ f x by simp [f])
    refine Prod.ext ?_ ?_
    · rcases mem_insert.mp h₁ with h|h
      · exact h
      have ha := (size_bounds x hx).1
      rw [mem_singleton.mp h] at ha
      linarith only [ha,(size_bounds y hy).2]
    rcases mem_insert.mp h₂ with h|h
    · have ha := (size_bounds y hy).1
      rw [← h] at ha
      linarith only [ha,(size_bounds x hx).2]
    exact mem_singleton.mp h
  have hb : ∀ d ∈ S.image f, ∃ i, i < 16 ∧ d ∈ bag N i := by
    intro d h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,hi,hp⟩ := label hn ht hx
    exact ⟨i,hi,mem_image.mpr ⟨x,hp,rfl⟩⟩
  have hw : Disjoint (Duo55.duo N) (S.image f) := by
    refine disjoint_left.mpr fun d hd' hx ↦ ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have hsub : f z ⊆ Duo55.early N := by
      exact (mem_powersetCard.mp hd').1
    have hq := hsub (show z.2 ∈ f z by simp [f])
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have hq0 : 0 < (z.2:ℝ) := by exact_mod_cast (BD05.early_prime N z.2 hq).pos
    have hh := Real.log_lt_log hq0 (BD06.label hn hq)
    rw [Real.log_rpow (zero_lt_one.trans hN)] at hh
    have hx' : V04.size N z.2 < 0.1345 := (div_lt_iff₀ (Real.log_pos hN)).mpr hh
    linarith only [hx',(size_bounds z hz).2]
  have hh : A78N15.pairBudget N + (∑ d ∈ S.image f, Article169.BM15.discrepancy N d) ≤
      1.00000000000001 * A79N16.fee N 2 := by
    change (∑ d ∈ Duo55.duo N, BG17.err N d) + (∑ d ∈ S.image f, BG17.err N d) ≤ _
    rw [← sum_union hw]
    refine A79N16.localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl ?_ ?_ ?_ true
    · intro d h
      rcases mem_union.mp h with h|h
      · exact BD08.fits_some hn h
      obtain ⟨i,hi,h'⟩ := hb d h
      exact ⟨[0,i],BM06.eligible hn hi h'⟩
    · intro d h
      rcases mem_union.mp h with h|h
      · exact (mem_powersetCard.mp h).2
      obtain ⟨i,hi,h'⟩ := hb d h
      exact Article169.A79N16.bag_card hn hi h'
    · intro d h
      rcases mem_union.mp h with h|h
      · exact BE07.support hn h
      obtain ⟨i,hi,h'⟩ := hb d h
      exact BM15.support hn hi h'
  rw [sum_image hi] at hh
  unfold S at hh
  rw [split_sum (by norm_num : (0.1953125:ℝ) ≤ 0.216) (by norm_num) N] at hh
  exact hh

#print axioms companion

open Middle76 (region)
private def fine : Mesh where
  lo := 0.1953125
  h := 331/896000
  n := 56
  w i := ([945118600, 1887858946, 1884301648, 1880757731, 1877227120, 1873709739, 1870205515, 1866714373, 1863236241, 1859771046, 1856318717, 1852879180, 1849452367, 1846038205, 1842636625, 1839247559, 1835870936, 1832506688, 1829154748, 1825815048, 1822487521, 1819172100, 1815868721, 1812577317, 1809297823, 1806030174, 1802774308, 1799530159, 1796297666, 1793076764, 1789867393, 1786669490, 1783482994, 1780307843, 1777143978, 1773991338, 1770849865, 1767719497, 1764600177, 1761491847, 1758394448, 1755307923, 1752232214, 1749167265, 1746113020, 1743069422, 1740036416, 1737013947, 1734001960, 1731000401, 1728009214, 1725028348, 1722057748, 1719097362, 1716147136, 1713207020, 855634113] : List ℕ).getD i 0 / (10^12:ℚ)

private def fineL (i : ℕ) : ℚ :=
  ([100677567752, 98787925679, 96901847620, 95019320156, 93140329943, 91264863714, 89392908275, 87524450507, 85659477364, 83797975871, 81939933130, 80085336309, 78234172651, 76386429470, 74542094147, 72701154136, 70863596959, 69029410206, 67198581535, 65371098673, 63546949414, 61726121617, 59908603209, 58094382182, 56283446594, 54475784566, 52671384284, 50870234000, 49072322026, 47277636739, 45486166579, 43697900045, 41912825701, 40130932170, 38352208136, 36576642345, 34804223601, 33034940768, 31268782769, 29505738585, 27745797256, 25988947880, 24235179612, 22484481662, 20736843300, 18992253851, 17250702694, 15512179265, 13776673056, 12044173610, 10314670529, 8588153465, 6864612125, 5144036269, 3426415711, 1711740315] : List ℕ).getD i 0 / (10^12:ℚ)

private theorem fineCheck : fine.check (100677567757/10^12) fineL := by
  unfold Mesh.check
  decide +kernel

private theorem fineLogs : ∀ i ∈ range fine.n,
    (fineL i : ℝ) ≤ Real.log (fine.X fine.n / fine.X i) := by
  intro i hi
  have hi' : i < 56 := mem_range.mp hi
  interval_cases i <;> norm_num [Mesh.X,Mesh.knot,fine,fineL,List.getD] <;>
    rw [Real.le_log_iff_exp_le (by norm_num)] <;>
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by decide)).trans ?_ <;>
    norm_num [sum_range_succ,Nat.factorial]

private theorem fine_bounds (hn : threshold ≤ N) : fine.Bounds N (sides N 0.1953125 0.216) := by
  refine Mesh.certify hn fineCheck fineLogs ?_ ?_
  · refine (width hn (by norm_num [Valid] : Valid 0.1953125 0.216)).trans ?_
    push_cast
    rw [← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ,Nat.factorial]
  intro q hq
  refine ⟨(mem_filter.mp hq).1,?_⟩
  have h := (mem_filter.mp hq).2
  norm_num [Mesh.X,Mesh.knot,fine] at h ⊢
  exact h

private theorem fine_rate : Mesh.integral anchor fine ≤ 0.257416099628 := by decide +kernel

theorem bill_fine (hn : threshold ≤ N) (he : Even N) :
    bill N 0.1953125 0.216 ≤ 0.257383835840 * H N + jointFee 0.216 * err N 0.1953125 0.216 := by
  exact price hn he (by norm_num [Valid]) (fine_bounds hn)
    (by norm_num [Mesh.X,Mesh.knot,fine]) (by norm_num [Mesh.X,Mesh.knot,fine])
    fine_rate (by norm_num)

#print axioms bill_fine
theorem common (hn : threshold ≤ N) (he : Even N) :
    B76N08.amount N false + B76N08.amount N true + refund N (B76N08.strip N) ≤
      0.257383835840 * H N + 409/566 * B76N08.error N := by
  have h := bill_fine hn he
  rw [show jointFee 0.216 = 409/566 by norm_num [jointFee]] at h
  refine le_trans (le_of_eq ?_) h
  change B76N08.amount N false + B76N08.amount N true + refund N (slice N 0.1953125 0.216) =
    bill N 0.1953125 0.216
  unfold B76N08.amount B76N08.strip refund A79N08.bill A79N08.slice
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun z _ ↦ by norm_num [A79N08.weight,B76N08.charge]; ring


open Next75A18 (tailFrom)
open A77N03 (fifth_saving)
open private Article169.A76N03.previous Article169.A76N03.raw from A76N03
private theorem through216 (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N + refund N (B76N08.strip N) +
        max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
    B76N08.outside N + 0.45173484686073 * H N +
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
  unfold A79N08.earlyPrice
  linarith only [benefit,A77N03.Seventh.shared hn he,common hn he,hb,P13.hpos (above hn),A76N11.full_shared hn he,
    B76N08.split_bill hn,B76N08.split_tail N,Article169.A76N03.previous hn he,
    Article169.A76N03.raw hn he,mul_le_mul_of_nonneg_left (fifth_saving hn) hp]

private theorem to_left (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
       Middle76.charge N + 0.46288705763073 * H N + 0.1225 * A79N16.fee N 2 +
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
  linarith only [h,hx,A79N16.inner_price hn he,through216 hn he,B76N05.corner hn he,fee_nn N 2]

/-- Error outside the first four disjoint layers. -/
def unused (N : ℕ) := totalErr N - (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3 + A79N16.fee N 4)

theorem unused_nn (N : ℕ) : 0 ≤ unused N := sub_nonneg.mpr (A79N16.split_error N)

/-- The second copy of the common discrepancy in the net convention
is paid from layer 2 after crediting the disjoint early pair budget. -/
def balance (N : ℕ) :=
  orient N + 0.8533 * A79N16.fee N 2 - earlyPrice N - (2 * 409/566) * B76N08.error N -
    err N 0.216 0.2945

theorem balance_lower (hn : threshold ≤ N) (he : Even N) :
    0.277 * orient N + 0.723 * A78N15.pairBudget N + 0.13029 * A79N16.fee N 2 +
      0.446 * err N 0.216 0.2945 +
      0.049 * early N ≤ balance N := by
  have hp : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold balance
  linarith only [oriented hn,orient_le hn he,companion hn he,Article169.A79N08.early_price N,
    early_nn N,hp,fee_nn N 2,err_nn N 0.216 0.2945]

def recover (N : ℕ) := 2 * A79N16.fee N 1 + 0.99996 * A79N16.fee N 3 + 3 * unused N

private theorem short_budget (N : ℕ) :
    A79N16.debit N + 0.9758 * A79N16.fee N 2 + 3.00000000000003 * A79N16.fee N 3 +
    recover N + A79N16.fee N 1 + A79N16.fee N 2 + unused N ≤ 4.00000000000004 * totalErr N := by
  unfold A79N16.debit recover unused
  linarith only [A79N16.split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3,fee_nn N 4]

/-- Marked moduli left outside the four localized tests. -/
def unspentMarked (N : ℕ) := R70A12.markedErr N -
  (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3 + A79N16.fee N 4)

theorem unspentMarked_nn (N : ℕ) : 0 ≤ unspentMarked N :=
  sub_nonneg.mpr (A79N16.split_marked N)

private theorem joint_budget (N : ℕ) :
    A79N16.debit N + 0.9758 * A79N16.fee N 2 + 2.00000000000002 * A79N16.fee N 3 +
      1.00000000000001 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) -
      R70A12.markedErr N + recover N + unspentMarked N ≤ 4.00000000000005 * totalErr N := by
  unfold A79N16.debit recover unused unspentMarked
  linarith only [A79N16.split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3,fee_nn N 4]

#print axioms oriented
#print axioms balance_lower
#print axioms short_budget
#print axioms joint_budget

/-- Credit for the full, untruncated excess over the local ceiling.
The paid prefix and this suffix are disjoint, including at their boundary. -/
def excess (N : ℕ) (t : ℝ) :=
  ∑ z ∈ slice N t 0.2945, weight N z *
    max 0 (Anchor57.actual N z - A79N08.ceilingAt N z)

theorem excess_nn (N : ℕ) (t : ℝ) : 0 ≤ excess N t := by
  refine sum_nonneg fun z _ ↦ mul_nonneg ?_ (le_max_left _ _)
  exact add_nonneg (div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))) (le_max_left _ _)

theorem excess_bound (hn : threshold ≤ N) (he : Even N) (hl : 0.216 ≤ t) (hu : t ≤ 0.2945) :
    excess N t ≤ (1:ℝ) * err N t 0.2945 := by
  rw [excess,A79N08.err,mul_sum]
  refine sum_le_sum fun z hz ↦ ?_
  have ht : Valid t 0.2945 := ⟨le_trans (by norm_num) hl,hu,le_rfl⟩
  obtain ⟨hr,hq⟩ := mem_product.mp (subset hn ht hz)
  obtain ⟨hq',ha,hb⟩ := mem_filter.mp hq
  have h := raised hn he hr hq' (ht.1.trans ha) hb
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2 (qpos hn hq)
  have hd : Anchor57.actual N z - A79N08.ceilingAt N z ≤ Article169.BM15.discrepancy N {z.1,z.2} := by
    unfold A79N08.ceilingAt
    linarith only [h,show 0 ≤ gap N z from le_max_left _ _]
  have hw := (price_formula ht (subset hn ht hz)).2.2.trans
    (show jointFee 0.2945 ≤ 1 by norm_num [jointFee])
  exact mul_le_mul hw (max_le (abs_nonneg _) hd) (le_max_left _ _) (by norm_num)

/-- A common account, expressed at any cut in the extended window. -/
def room (N : ℕ) (t c : ℝ) :=
  c * H N - bill N 0.216 t + err N 0.216 0.2945

private theorem split_err (N : ℕ) (hab : a ≤ b) (hbt : b ≤ t) :
    err N a t = err N a b + err N b t := split_sum hab hbt N _

private theorem apply_price (hn : threshold ≤ N) (he : Even N)
    (hl : 0.216 ≤ t) (hu : t ≤ 0.2945) {c : ℝ}
    (hp : bill N 0.216 t ≤ c * H N + jointFee t * err N 0.216 t) :
    excess N t + (1 - jointFee t) * err N 0.216 t ≤ room N t c := by
  unfold room
  linarith only [hp,excess_bound hn he hl hu,split_err N hl hu]

/-- The six R79 options can all receive the whole last band as well
as the unused 0.234 of the discrepancy on the preceding interval. -/
def further (N : ℕ) := 0.234 * err N 0.216 0.22975 + excess N 0.22975

theorem further_nn (N : ℕ) : 0 ≤ further N :=
  add_nonneg (mul_nonneg (by norm_num) (err_nn _ _ _)) (excess_nn _ _)

theorem old_cuts (hn : threshold ≤ N) (he : Even N) :
    choice N + further N ≤ room N 0.222 0.080518404592 := by
  have old {s c : ℝ} (hl : 0.222 ≤ s) (hu : s ≤ 0.22821)
      (hp : bill N 0.216 s ≤ c * H N + jointFee s * err N 0.216 s) :
      increment N s c + A79N08.extra N s ≤ room N 0.222 0.080518404592 - further N := by
    have hw : jointFee s ≤ 0.766 := by
      rw [jointFee,div_le_iff₀ (by norm_num)]
      linarith only [hu]
    have hs : 0.216 ≤ s := le_trans (by norm_num) hl
    have h : bill N 0.216 s = bill N 0.216 0.222 + bill N 0.222 s :=
      split_sum (by norm_num) hl N _
    unfold room A79N08.increment further
    linarith only [hp,h,mul_le_mul_of_nonneg_right hw (err_nn N 0.216 s),
      split_err N hs (hu.trans (by norm_num : (0.22821:ℝ) ≤ 0.22975)),
      split_err N (by norm_num : (0.216:ℝ) ≤ 0.22975) (by norm_num : (0.22975:ℝ) ≤ 0.2945),
      A79N08.extra_bound hn he hs hu,excess_bound hn he
        (by norm_num : (0.216:ℝ) ≤ 0.22975) (by norm_num)]
  rw [← le_sub_iff_add_le]
  refine max_le ?_ (max_le (old (by norm_num) (by norm_num) (A79N08.bill_2235 hn he))
    (max_le (old (by norm_num) (by norm_num) (A79N08.bill_223612 hn he))
      (max_le (old (by norm_num) (by norm_num) (A79N08.bill_225 hn he))
        (max_le (old (by norm_num) (by norm_num) (A79N08.bill_22808 hn he))
          (old (by norm_num) (by norm_num) (A79N08.bill_22821 hn he))))))
  have hh := old le_rfl (by norm_num) (A79N08.bill_222 hn he)
  have hz : bill N 0.222 0.222 = 0 := by
    have hh : slice N 0.222 0.222 = ∅ := by
      ext z
      simp only [A79N08.slice,mem_filter,notMem_empty,iff_false]
      exact fun h ↦ h.2.2.not_ge h.2.1
    rw [A79N08.bill,hh,sum_empty]
  unfold A79N08.increment at hh
  linarith only [hh,hz]

theorem old_short_cuts (hn : threshold ≤ N) (he : Even N) :
    shortChoice N + further N ≤ room N 0.22808 0.165104694662 := by
  have h : bill N 0.216 0.22808 = bill N 0.216 0.222 + bill N 0.222 0.22808 :=
    split_sum (by norm_num) (by norm_num) N _
  have hc := old_cuts hn he
  unfold A79N08.shortChoice A79N08.increment room
  unfold room at hc
  linarith only [h,hc]

#print axioms old_cuts
#print axioms excess_bound

open private Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16

private theorem restore_shared (x : ℝ) : 1.3858 * x / 1.3858 = x := by
  rw [div_eq_iff (by norm_num : (1.3858:ℝ) ≠ 0)]
  ring

/-- Keep the full excess in the triple estimate after deducting the
old shared credit. Two copies survive in the joint window, three in
the short window, which also uses one less shared discrepancy. -/
def tripleReturn (N : ℕ) :=
  Base58.triples N + 1.00000000000001 * A79N16.fee N 3 - A78N16.saved N / 1.3858 -
    0.00749985724539 * (H N + 0.99999999999 * (H N / Real.log N))

theorem tripleReturn_nn (hn : threshold ≤ N) (he : Even N) :
    0 ≤ tripleReturn N := by
  unfold tripleReturn A78N16.saved
  simp only [restore_shared]
  linarith only [Article169.A77N16.exact0 hn he,A79N16.lower_error hn he]

def shortReturn (N : ℕ) := tripleReturn N + A78N16.saved N / 1.3858

theorem shortReturn_nn (hn : threshold ≤ N) (he : Even N) :
    0 ≤ shortReturn N :=
  add_nonneg (tripleReturn_nn hn he) (div_nonneg (A78N16.saved_nonneg N) (by norm_num))

#print axioms tripleReturn_nn

/-- The original window normalizations. Neither gain takes a maximum
between the oriented-error saving and the fine integral. -/
def pairGain (N : ℕ) := 0.00006919178258 * H N + balance N + recover N +
  room N 0.222 0.080518404592 + 2 * tripleReturn N + unspentMarked N

def shortGain (N : ℕ) := 0.00010068234435 * H N + balance N + recover N +
  room N 0.22808 0.165104694662 + A79N16.fee N 1 + A79N16.fee N 2 + unused N +
    2 * tripleReturn N + shortReturn N

private theorem old_error (hn : threshold ≤ N) (he : Even N) :
    orient N + A79N08.returned N ≤ 1.812721 * totalErr N := by
  have hp : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold A79N08.returned
  linarith only [orient_le hn he,oriented hn,err_nn N 0.216 0.2945,hp,
    A79N16.split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3,fee_nn N 4]

theorem recover_nn (N : ℕ) : 0 ≤ recover N := by
  unfold recover
  linarith only [fee_nn N 1,fee_nn N 3,unused_nn N]

/-- A gain common to *both* branches of each R79 max. -/
def simultaneous (N : ℕ) :=
  0.223 * A78N15.pairBudget N + 0.13029 * A79N16.fee N 2 +
      0.446 * err N 0.216 0.2945 + 0.049 * early N +
    recover N + further N + 2 * tripleReturn N

theorem simultaneous_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ simultaneous N := by
  unfold simultaneous
  linarith only [A78N15.pairBudget_nn N,fee_nn N 2,early_nn N,recover_nn N,further_nn N,err_nn N 0.216 0.2945,
    tripleReturn_nn hn he]

theorem pair_gain (hn : threshold ≤ N) (he : Even N) :
    Window79.pairGain N + simultaneous N + 0.000001150378 * H N + unspentMarked N ≤ pairGain N := by
  unfold Window79.pairGain pairGain simultaneous
  repeat rw [← le_sub_iff_add_le]
  apply max_le
  · linarith only [balance_lower hn he,old_cuts hn he,A79N08.choice_nonneg N,P13.hpos (above hn)]
  · linarith only [balance_lower hn he,old_cuts hn he,old_error hn he,orient_nn N,
      A78N15.pairBudget_nn N]

theorem short_gain (hn : threshold ≤ N) (he : Even N) :
    Window79.shortGain N + simultaneous N + 0.000001150378 * H N +
      A79N16.fee N 1 + 0.277 * A79N16.fee N 2 + unused N + shortReturn N ≤ shortGain N := by
  unfold Window79.shortGain shortGain simultaneous
  repeat rw [← le_sub_iff_add_le]
  apply max_le
  · linarith only [balance_lower hn he,old_short_cuts hn he,A79N08.shortChoice_nonneg N,
      P13.hpos (above hn)]
  · linarith only [balance_lower hn he,old_short_cuts hn he,old_error hn he,orient_nn N,
      A78N15.pairBudget_nn N,fee_nn N 2]

theorem strict (hn : threshold ≤ N) (he : Even N) :
    Window79.shortGain N < shortGain N ∧ Window79.pairGain N < pairGain N := by
  constructor
  · linarith only [short_gain hn he,simultaneous_nn hn he,P13.hpos (above hn),fee_nn N 1,
      fee_nn N 2,unused_nn N,shortReturn_nn hn he]
  · linarith only [pair_gain hn he,simultaneous_nn hn he,P13.hpos (above hn),unspentMarked_nn N]

private theorem payment (hn : threshold ≤ N) (he : Even N) (t c : ℝ) :
    Short76.cost N + balance N + room N t c ≤ net N t +
      (0.46288705763073 + c) * H N + orient N + 0.9758 * A79N16.fee N 2 := by
  unfold balance room A79N08.net
  linarith only [to_left hn he]

#print axioms pair_gain
#print axioms short_gain
#print axioms strict
#print axioms payment

open A79N16 (raw_split)

/- Keep exactly the outer coefficients of Window79. -/
theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00186228774841234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - Window78.shortNet N + shortGain N <
      ((Band59.short N).card:ℝ) := by
  have h := payment hn he 0.22808 0.165104694662
  rw [net_short hn] at h
  unfold Window78.shortNet Window78.shortCredit shortGain shortReturn tripleReturn A78N16.saved
  simp only [restore_shared]
  linarith only [raw_split hn he,h,short_budget N,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.45027747989248329 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + Window78.credit N + Window79.extra N -
      (OffDiagonal.count N:ℝ) + pairGain N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have h := payment hn he 0.222 0.080518404592
  rw [net_pair hn] at h
  unfold Window78.cost Window78.credit Window78.shortCredit pairGain tripleReturn A78N16.saved
  simp only [restore_shared]
  linarith only [Window79.balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
    joint_budget N,h,hp,hh]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.19683907120711399 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + Window78.credit N +
      Window79.extra N + pairGain N + Window79.offGain N < (Article169.D b170 N:ℝ) := by
  rw [Window79.offGain,add_max]
  apply max_lt
  · linarith only [combined hn he,A79N19.optimized hn he,P13.hpos (above hn)]
  · linarith only [combined hn he,A79N19.finite hn he,P13.hpos (above hn)]

#print axioms short
#print axioms combined
#print axioms effective

/- Verify the actual support of the residual in the extended window.
The same base and ordered terms are removed. No contribution of missed
pairs or positive quoted shortfalls is discarded in this identity. -/
section Support
open A77N08 (strip base ordered missed outside remaining)
open Panel74 (residue)

private theorem split_base (_hn : threshold ≤ N) (ht : 0.216 ≤ t ∧ t ≤ 0.2945) :
    B76N08.outside N = outside N t + base N t := by
  have h : strip N t ⊆ R66A12.panel N (R70A04.price N) \ B76N08.strip N := by
    intro z hz
    obtain ⟨hp,hl',hu⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨?_,fun h ↦ (mem_filter.mp h).2.2.not_ge hl'⟩
    obtain ⟨hprod,hne⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    obtain ⟨hp',hd,hl,_⟩ := V04.mem_band.mp hq
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,V04.mem_band.mpr
      ⟨hp',hd,hl,by linarith only [hu,ht.2]⟩⟩,hne⟩,?_⟩
    have hy : V04.size N z.2 ≤ 0.2945 := by linarith only [hu,ht.2]
    have hx := (Article169.A77N08.range_r hr).1
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (sub_nonpos.mpr hy)]
    exact div_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.2945 / 3 - 0)
      (le_max_right _ _)) (by linarith only [hx])
  rw [A77N08.outside,sum_sdiff_eq_sub h]
  exact (sub_add_cancel _ _).symm

private theorem split_ordered (ht : 0.216 ≤ t ∧ t ≤ 0.2945) (N : ℕ) :
    (∑ z ∈ Middle76.region N, residue N z * BP03.orderedActual N z) =
      ordered N t + ∑ z ∈ A77N08.region N t, residue N z * BP03.orderedActual N z := by
  rw [← sum_filter_add_sum_filter_not _ (fun z ↦ V04.size N z.2 < t)]
  have h : (Middle76.region N).filter (fun z ↦ V04.size N z.2 < t) = strip N t := by
    ext z
    simp only [A77N08.strip,Middle76.region,mem_filter,not_lt]
    refine ⟨fun h ↦ ⟨h.1.1,h.1.2.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1,?_⟩,h.2.2⟩⟩
    have hr := (Article169.A77N08.range_r (mem_product.mp (mem_filter.mp (mem_filter.mp h.1).1).1).1).2
    unfold R70A01.level
    linarith only [hr,h.2.2,ht.2]
  have k : (Middle76.region N).filter (fun z ↦ ¬ V04.size N z.2 < t) = A77N08.region N t := by
    ext z
    simp only [A77N08.region,Middle76.region,mem_filter,not_lt]
    exact ⟨fun h ↦ ⟨h.1.1,h.2,h.1.2.2⟩,fun h ↦
      ⟨⟨h.1,ht.1.trans h.2.1,h.2.2⟩,h.2.1⟩⟩
  rw [h,k]
  rfl

theorem split_middle (hn : threshold ≤ N) (ht : 0.216 ≤ t ∧ t ≤ 0.2945) :
    Middle76.charge N = remaining N t + (base N t + ordered N t + missed N t) := by
  unfold Middle76.charge A77N08.remaining
  rw [split_base hn ht,split_ordered ht N]
  ring

theorem net_eq (hn : threshold ≤ N) (ht : 0.216 ≤ t ∧ t ≤ 0.2945) :
    net N t = A78N08.rest N t - credit N t := by
  have h : bill N 0.216 t = A77N08.base N t + A77N08.ordered N t + A77N08.missed N t +
      refund N (A77N08.strip N t) := by
    rw [add_assoc (A77N08.base N t),A77N08.ordered_eq]
    unfold A79N08.bill A77N08.base A77N08.amount refund A77N08.strip A79N08.slice
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun z _ ↦ by norm_num [A79N08.weight,A77N08.charge]; ring
  rw [A79N08.net,h,split_middle hn ht]
  unfold A78N08.rest A78N03.credit
  ring


/-- Exact unpaid support. This also makes explicit that the low base
with exponent below 0.1953125 has not been removed by a right cut. -/
theorem base_support (N : ℕ) (ht : 0.216 ≤ t ∧ t ≤ 0.2945) :
    A77N08.outside N t =
      ∑ z ∈ (R66A12.panel N (R70A04.price N)).filter
        (fun z ↦ V04.size N z.2 < 0.1953125 ∨
          (t ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.2945 + 0.2945/3)),
        R70A04.price N z * Anchor57.actual N z := by
  unfold A77N08.outside
  refine sum_congr ?_ (fun _ _ ↦ rfl)
  ext z
  constructor
  · intro hz'
    obtain ⟨h0,hm⟩ := Finset.mem_sdiff.mp hz'
    obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp h0
    refine mem_filter.mpr ⟨hz,?_⟩
    by_cases hlo : V04.size N z.2 < 0.1953125
    · exact Or.inl hlo
    obtain ⟨hp,hp'⟩ := mem_filter.mp hz
    obtain ⟨ha,hnz⟩ := mem_filter.mp hp
    obtain ⟨hr,hq⟩ := mem_product.mp ha
    obtain ⟨hpq,hd,hl,hu⟩ := V04.mem_band.mp hq
    have hx := (Article169.A77N08.range_r hr).2
    have hpan : z ∈ R70A01.panel N := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨hr,V04.mem_band.mpr ⟨hpq,hd,hl,by linarith only [hu]⟩⟩,hnz⟩,?_⟩
      unfold R70A01.level
      linarith only [hx,hu]
    have hr' : 0.216 ≤ V04.size N z.2 :=
      le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨hpan,le_of_not_gt hlo,h⟩)
    refine Or.inr ⟨le_of_not_gt fun h ↦ hm (mem_filter.mpr ⟨hpan,hr',h⟩),?_⟩
    by_contra! hq'
    unfold R70A04.price R70A04.share R66A12.high at hp'
    rw [max_eq_right (by linarith only [hq'] : (0:ℝ) ≤ V04.size N z.2 - 0.2945),
      max_eq_left (by linarith only [hq'] : 0.2945/3 - (V04.size N z.2 - 0.2945) ≤ 0),
      zero_div] at hp'
    exact lt_irrefl _ hp'
  · intro hz'
    obtain ⟨hz,hs⟩ := mem_filter.mp hz'
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,?_⟩,?_⟩
    · intro x
      obtain ⟨_,ha,hb⟩ := mem_filter.mp x
      rcases hs with h | ⟨h,_⟩
      · exact h.not_ge ha
      · exact hb.not_ge (ht.1.trans h)
    · intro x
      obtain ⟨_,ha,hb⟩ := mem_filter.mp x
      rcases hs with h | ⟨h,_⟩
      · linarith only [ha,h]
      · exact hb.not_ge h

#print axioms base_support

end Support

private theorem translate (N : ℕ) (s t c d : ℝ) :
    room N s c - net N s = room N t d - net N t + (c - d) * H N := by
  unfold room A79N08.net
  ring

/-- Only the low base below 0.1953125 and the high base and ordered sums from t remain.
All of the earlier rebates, the excess up to 0.2945, and the unused
portion of the discrepancy on the paid prefix remain in the net. -/
def residual (N : ℕ) (t : ℝ) :=
  A78N08.rest N t - A78N03.credit N t - Window78.shortCredit N -
    balance N - recover N - 2 * tripleReturn N - excess N t - (1 - jointFee t) * err N 0.216 t

theorem short_228218 (hn : threshold ≤ N) (he : Even N) :
    0.00000749980676234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - residual N 0.228218 +
      A79N16.fee N 1 + A79N16.fee N 2 + unused N + shortReturn N < ((Band59.short N).card:ℝ) := by
  have h := short hn he
  unfold Window78.shortNet shortGain at h
  have hx := translate N 0.22808 0.228218 0.165104694662 0.167060164948
  rw [net_short hn,net_eq hn (by norm_num : (0.216:ℝ) ≤ 0.228218 ∧ (0.228218:ℝ) ≤ 0.2945)] at hx
  unfold residual
  linarith only [h,hx,apply_price hn he (by norm_num) (by norm_num) (bill_near hn he)]

theorem effective_235817 (hn : threshold ≤ N) (he : Even N) :
    0.00001188905469399 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - residual N 0.235817 -
      A79N08.higher N + Window79.extra N + Window79.offGain N + unspentMarked N < (D b170 N:ℝ) := by
  have h := effective hn he
  unfold Window78.cost Window78.credit pairGain at h
  have hx := translate N 0.222 0.235817 0.080518404592 0.277414778527
  rw [net_pair hn,net_eq hn (by norm_num : (0.216:ℝ) ≤ 0.235817 ∧ (0.235817:ℝ) ≤ 0.2945)] at hx
  unfold residual A79N08.higher
  linarith only [h,hx,apply_price hn he (by norm_num) (by norm_num) (bill_long hn he)]

/-- The two analytic inequalities that any failure at the printed
threshold would have to satisfy, with all layer credits retained. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.00000406054876234 * H N + 0.63745000412080076 * (H N / Real.log N) +
      A79N16.fee N 1 + A79N16.fee N 2 + unused N + shortReturn N <
        residual N 0.228218 + 4.00000000000004 * totalErr N ∧
    0.00000844979669399 * H N + 6.18768587804092732 * (H N / Real.log N) +
      Window79.extra N + Window79.offGain N + unspentMarked N <
        residual N 0.235817 + A79N08.higher N + 4.00000000000005 * totalErr N := by
  have hd : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  constructor
  · linarith only [short_228218 hn he,h,hd]
  · linarith only [effective_235817 hn he,h]

#print axioms split_middle
#print axioms net_eq
#print axioms short_228218
#print axioms effective_235817
#print axioms obstruction
end Article169.A80N08
