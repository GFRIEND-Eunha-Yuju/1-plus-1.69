import A100N03

/-! Curvature on the seven non-pure third moments of the combined rows.
The two repeated axes and the singleton axis have separate width and
offset certificates. The corrected prices enter the original BP16 ledger.
The aggregate third moment keeps its own unused error budget. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
open scoped Classical
namespace Article169.A101N03
open Finset Real Sift Charge55
variable {N i p : ℕ}
open Duo55 Base60 Fine66
open A92N11 (main err rad)
variable {j : ℕ} {S T I J : Finset ℕ}
open private Article169.R66A10.width Article169.R66A10.tile Article169.R66A10.tile_nonneg
  Article169.R66A10.tile_upper Article169.R66A10.F Article169.R66A10.axis
  Article169.R66A10.f_nonneg Article169.R66A10.major from R66A10
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.A93N03.Line Article169.A93N03.factor Article169.A93N03.lift_price from A93N03
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.twice
  Article169.BQ14.unique Article169.BQ14.support Article169.BQ14.transpose
  Article169.BQ14.moment Article169.BQ14.apart Article169.BQ14.side_eq from Route60.Q14
open private Article169.Fine66.divisors from Fine66Bounds
open private Article169.R70A16.Cover Article169.R70A16.cells Article169.R70A16.value
  Article169.R70A16.integrated Article169.R70A16.cover Article169.R70A16.coverOther
  Article169.R70A16.num03 Article169.R70A16.num01 Article169.R70A16.num10 Article169.R70A16.num12
  Article169.R70A16.num20 Article169.R70A16.num21 Article169.R70A16.num11 from R70A16


open private Article169.R66A10.loWt Article169.R66A10.hiWt Article169.R66A10.node
  Article169.R66A10.weights Article169.R66A10.gap Article169.R66A10.gap_bounds
  Article169.R66A10.spanQ Article169.R66A10.endpoints Article169.R66A10.c from R66A10
open private Article169.R70A16.quad Article169.R70A16.quadQ Article169.R70A16.exchange from R70A16
open private Article169.A99N03.Good Article169.A99N03.on_prime Article169.A99N03.on_grid from A99N03
open private Article169.A100N03.K Article169.A100N03.offset Article169.A100N03.kp
  Article169.A100N03.window from A100N03
open private Article169.A94N03.mass Article169.A94N03.transfer Article169.A94N03.apart
  Article169.A94N03.line03 Article169.A94N03.line01 Article169.A94N03.line10
  Article169.A94N03.line11 Article169.A94N03.line12 Article169.A94N03.line20
  Article169.A94N03.line21 from A94N03
open A99N03 (Good on_prime on_grid)
open A100N03 (K offset kp window)
open R70A16 (Cover quad quadQ exchange value cells)
open A94N03 (mass transfer apart line03 line01 line10 line11 line12 line20 line21)
local notation "wd" => Article169.R66A10.width

private structure Band (I : Finset ℕ) (m e : ℝ) : Prop where
  mn : 0 ≤ m
  en : 0 ≤ e
  widths : (∑ i ∈ I, (wd i:ℝ)) ≤ m
  offsets : (∑ i ∈ I, offset i * (wd i:ℝ)) ≤ e

variable {m n e d : ℝ}

private theorem band0 : Band (cells 0) 0.18768216326 0.00000099293462284954 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h : (∑ i ∈ cells 0, wd i) ≤ 0.18768216326 := by decide +kernel
    have hu := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at hu
    exact hu
  have h : (∑ i ∈ cells 0, (if i = 0 then 0.000005682 else 0.000005279) * wd i) ≤
      0.00000099293462284954 := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hu
  exact hu

private theorem band1 : Band (cells 1) 0.12935602137 0.00000068287043681223 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h : (∑ i ∈ cells 1, wd i) ≤ 0.12935602137 := by decide +kernel
    have hu := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at hu
    exact hu
  have h : (∑ i ∈ cells 1, (if i = 0 then 0.000005682 else 0.000005279) * wd i) ≤
      0.00000068287043681223 := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hu
  exact hu

private theorem band2 : Band (cells 2) 0.11824782784 0.00000062423028316736 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h : (∑ i ∈ cells 2, wd i) ≤ 0.11824782784 := by decide +kernel
    have hu := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at hu
    exact hu
  have h : (∑ i ∈ cells 2, (if i = 0 then 0.000005682 else 0.000005279) * wd i) ≤
      0.00000062423028316736 := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hu
  exact hu

private theorem band3 : Band (Ico 36 95) 0.24760384921 0.00000130710071997959 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have h : (∑ i ∈ Ico 36 95, wd i) ≤ 0.24760384921 := by decide +kernel
    have hu := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at hu
    exact hu
  have h : (∑ i ∈ Ico 36 95, (if i = 0 then 0.000005682 else 0.000005279) * wd i) ≤
      0.00000130710071997959 := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hu
  exact hu

private theorem axmass (hn : threshold ≤ N) (hs : Cover N S I) (h : Band I m e) :
    (∑ p ∈ S, Z13.a p) ≤ m := by
  have ht := mass hn hs
  rw [Rat.cast_sum] at ht
  exact ht.trans h.widths

private theorem axis_le (hn : threshold ≤ N) (hs : Cover N S I) (hi : Band I m e)
    {x y : ℝ} (hx : Good x) (hy : Good y) :
    Article169.R66A10.axis N S (Article169.R66A10.F x y) ≤ K * quad I (Article169.R66A10.F x y) + e := by
  let g (p : ℕ) := Article169.R66A10.F x y (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ early N) : 0 ≤ g p :=
    mul_nonneg (Article169.R66A10.f_nonneg hx.2 hy.2 (Article169.BP17.size_bounds hn hp).2) (Article169.BN17.ap_nonneg hp)
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ I, if p ∈ Article169.R66A10.tile N i then g p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := I)
        (f := fun i ↦ if p ∈ Article169.R66A10.tile N i then g p else 0)
        (fun i _ ↦ ite_nonneg (hg p (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      refine le_trans ?_ (add_le_add le_rfl hi.offsets)
      rw [sum_comm,quad,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := mem_range.mp (hs.1 hi)
      rw [← sum_filter]
      refine le_trans ?_ (window hn hi' hx hy)
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p hp _ ↦ by
          have hb := (Article169.R66A10.endpoints hi').2.2
          have hgap := (Article169.R66A10.gap_bounds hn hp).2
          unfold Article169.R66A10.gap Article169.R66A10.spanQ at hgap
          rw [Rat.cast_sub, sub_le_sub_iff_right] at hgap
          exact mul_nonneg (Article169.R66A10.f_nonneg hx.2 hy.2
            (show V04.size N p ≤ 0.1345 from hgap.trans hb))
            (Article169.R66A10.tile_nonneg hp))

private theorem axstep (hn : threshold ≤ N) (hs : Cover N S I) (hi : Band I m e)
    {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, Good x → f x ≤ K * g x + b) :
    Article169.R66A10.axis N S f ≤ K * Article169.R66A10.axis N S g + b * m := by
  have h₁ : Article169.R66A10.axis N S f ≤ Article169.R66A10.axis N S (fun x => K * g x + b) :=
    sum_le_sum fun _ hp ↦ mul_le_mul_of_nonneg_right
      (h _ (on_prime hn (hs.2.1 hp))) (Article169.BN17.ap_nonneg (hs.2.1 hp))
  refine h₁.trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left (axmass hn hs hi) hb))
  simp only [Article169.R66A10.axis,add_mul,sum_add_distrib,mul_sum,mul_assoc]

private theorem qstep (hI : I ⊆ range 95) (hi : Band I m e) {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, Good x → f x ≤ K * g x + b) :
    quad I f ≤ K * quad I g + b * m := by
  have h₁ : quad I f ≤ quad I (fun x => K * g x + b) := by
    refine sum_le_sum fun i hi ↦ ?_
    have hj := mem_range.mp (hI hi)
    obtain ⟨_,hl,hu,_,_⟩ := Article169.R66A10.weights hj
    obtain ⟨ha,hb⟩ := on_grid hj
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ ha) hl)
      (mul_le_mul_of_nonneg_left (h _ hb) hu)
  refine h₁.trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi.widths hb))
  unfold quad
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Article169.R66A10.loWt
  push_cast
  ring


private def adjust (m n e d v : ℝ) : ℝ :=
  K * (K * (K * v + e * n * n) + d * n * m) + d * n * m

private theorem integrated (hn : threshold ≤ N) (hs : Cover N S I) (ht : Cover N T J)
    (hI : Band I m e) (hJ : Band J n d) {v : ℚ} (hv : Article169.R70A16.value I J ≤ v) :
    Article169.R66A10.axis N S (fun x ↦ Article169.R66A10.axis N T (fun y ↦
      Article169.R66A10.axis N T (Article169.R66A10.F x y))) ≤ adjust m n e d (v:ℝ) := by
  have hdn := mul_nonneg hJ.en hJ.mn
  have hen := mul_nonneg hI.en hJ.mn
  have flip (x y z : ℝ) : Article169.R66A10.F x y z = Article169.R66A10.F x z y := by unfold Article169.R66A10.F; rw [add_right_comm x y z]
  have turn (x y z : ℝ) : Article169.R66A10.F x y z = Article169.R66A10.F z x y := by
    unfold Article169.R66A10.F
    rw [add_comm (x+y) z, ← add_assoc]
  calc
    _ ≤ K * Article169.R66A10.axis N S (fun x ↦ Article169.R66A10.axis N T (fun y ↦ quad J (Article169.R66A10.F x y))) + d * n * m := by
      refine axstep hn hs hI hdn fun x hx ↦ ?_
      exact axstep hn ht hJ hJ.en fun y hy ↦ axis_le hn ht hJ hx hy
    _ ≤ K * (K * Article169.R66A10.axis N S (fun x ↦ quad J (fun z ↦ quad J (Article169.R66A10.F x z))) + d * n * m) + d * n * m := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      refine axstep hn hs hI hdn fun x hx ↦ ?_
      rw [exchange]
      refine qstep ht.1 hJ hJ.en fun z hz ↦ ?_
      simp_rw [show (fun y ↦ Article169.R66A10.F x y z) = Article169.R66A10.F x z from funext fun y ↦ flip x y z]
      exact axis_le hn ht hJ hx hz
    _ ≤ K * (K * (K * quad J (fun z ↦ quad J (fun y ↦ quad I (Article169.R66A10.F z y))) + e * n * n) + d * n * m) + d * n * m := by
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      rw [exchange N S J (fun x z ↦ quad J (Article169.R66A10.F x z))]
      refine qstep ht.1 hJ hen fun z hz ↦ ?_
      rw [exchange]
      refine qstep ht.1 hJ hI.en fun y hy ↦ ?_
      rw [show (fun x ↦ Article169.R66A10.F x z y) = Article169.R66A10.F z y from funext fun x ↦ (turn z y x).symm]
      exact axis_le hn hs hI hz hy
    _ = adjust m n e d (Article169.R70A16.value I J : ℝ) := by
      unfold adjust Article169.R70A16.value quadQ quad Article169.R66A10.F Article169.R66A10.c ordinary Article169.R66A10.node
      push_cast
      norm_num only [Rat.cast_ofScientific]

    _ ≤ _ := by
      unfold adjust
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ kp) le_rfl
      exact add_le_add (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hv) kp) le_rfl

#print axioms integrated

/-- Ordered bound for one singleton in S and an unordered pair in T.
The independent term in the affine majorant integrates to M(S) M(T)^2. -/
private theorem rectangle (hn : threshold ≤ N) (he : Even N)
    (hs : Article169.R70A16.Cover N S I) (ht : Article169.R70A16.Cover N T J)
    (hI : Band I m e) (hJ : Band J n d) {v : ℚ} (hv : Article169.R70A16.value I J ≤ v)
    (hd : Disjoint S T) {k b : ℝ}
    (hl : Article169.A93N03.Line k b 0) (hk : 0 ≤ k) (hb : 0 ≤ b) :
    2 * (∑ t ∈ (Article169.BQ14.rows S T).image Article169.BQ14.pack, main N t) ≤
      (T09.X N * Q11.density (small N ordinary)) *
        (k * adjust m n e d (v:ℝ) + b * ((∑ p ∈ S, Z13.a p) * (∑ q ∈ T, Z13.a q)^2)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (integrated hn hs ht hI hJ hv) hk) le_rfl) hX)
  rw [sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,mul_sum]
  unfold Article169.R66A10.axis
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun p hp => ?_
  let w (q r : ℕ) := X * ((k * Article169.R66A10.F (V04.size N p) (V04.size N q) (V04.size N r) + b) *
    Z13.a p * Z13.a q * Z13.a r)
  have hp' := hs.2.1 hp
  have hw (q : ℕ) (hq : q ∈ T) (r : ℕ) (hr : r ∈ T) : 0 ≤ w q r := by
    have hq' := ht.2.1 hq
    have hr' := ht.2.1 hr
    have hf := Article169.R66A10.f_nonneg (Article169.BP17.size_bounds hn hp').2
      (Article169.BP17.size_bounds hn hq').2 (Article169.BP17.size_bounds hn hr').2
    exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hk hf) hb)
      (Article169.BN17.ap_nonneg hp')) (Article169.BN17.ap_nonneg hq'))
        (Article169.BN17.ap_nonneg hr'))
  refine le_trans (Article169.BQ14.twice T (fun t => main N (insert p t)) w hw ?_) ?_
  · intro q hq r hr hqr
    have hpq : p ≠ q := fun h => disjoint_left.mp hd hp (h.symm ▸ hq)
    have hpr : p ≠ r := fun h => disjoint_left.mp hd hp (h.symm ▸ hr)
    have h := Article169.A93N03.factor hl hn hp' (ht.2.1 hq) (ht.2.1 hr) hpq hpr hqr
    rw [zero_mul,add_zero] at h
    exact A92N11.price_le he hp' (ht.2.1 hq) (ht.2.1 hr) hpq hpr hqr h
  · simp only [sq,sum_mul,mul_sum,← sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_)
    unfold w
    ring

private theorem priced (hn : threshold ≤ N) (he : Even N)
    (hs : Article169.R70A16.Cover N S I) (ht : Article169.R70A16.Cover N T J)
    (hd : Disjoint S T) {k b x y c : ℝ} {v : ℚ}
    (hl : Article169.A93N03.Line k b 0) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (hI : Band I x e) (hJ : Band J y d)
    (hv : Article169.R70A16.value I J ≤ v)
    (hc : (k * adjust x y e d (v:ℝ) + b * (x * y^2))/2 + 3.8e-13 ≤ c) :
    Article169.BQ14.moment N S T ≤ c * (T09.X N * Q11.density (small N ordinary)) := by
  rw [Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  refine (Article169.A94N03.transfer hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)).trans ?_
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx' := sum_nonneg (s:=S) fun _ h ↦ Article169.BN17.ap_nonneg (hs.2.1 h)
  have hy' := sum_nonneg (s:=T) fun _ h ↦ Article169.BN17.ap_nonneg (ht.2.1 h)
  have hx := axmass hn hs hI
  have hy := axmass hn ht hJ
  have hu := (rectangle hn he hs ht hI hJ hv hd hl hk hb).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (le_refl _) hk)
      (mul_le_mul_of_nonneg_left (mul_le_mul hx (pow_le_pow_left₀ hy' hy 2)
        (sq_nonneg _) (hx'.trans hx)) hb)) hp)
  linarith only [hu,mul_le_mul_of_nonneg_right hc hp]

theorem side_explicit_local (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N ≤ 0.0108208432250690884 * (T09.X N * Q11.density (small N ordinary)) := by
  rw [Article169.BQ14.side_eq hn]
  exact priced hn he (Article169.R70A16.cover hn (by decide : 0 < 3))
    (Article169.R70A16.coverOther hn) (Article169.BQ14.apart N)
    line03 (by norm_num) (by norm_num) band0 band3
    Article169.R70A16.num03 (by norm_num [adjust,K])

theorem tri01_local (hn : threshold ≤ N) (he : Even N) :
    tri N 0 1 ≤ 0.0027100352571203976 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 0 < 3))
    (Article169.R70A16.cover hn (by decide : 1 < 3)) (apart (by decide))
    line01 (by norm_num) (by norm_num) band0 band1
    Article169.R70A16.num01 (by norm_num [adjust,K])

theorem tri10_local (hn : threshold ≤ N) (he : Even N) :
    tri N 1 0 ≤ 0.0036041470320886789 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 1 < 3))
    (Article169.R70A16.cover hn (by decide : 0 < 3)) (apart (by decide))
    line10 (by norm_num) (by norm_num) band1 band0
    Article169.R70A16.num10 (by norm_num [adjust,K])

theorem cube1_local (hn : threshold ≤ N) (he : Even N) :
    cube N 1 ≤ 0.0006848952183829937 * (T09.X N * Q11.density (small N ordinary)) := by
  have hs := Article169.R70A16.cover hn (by decide : 1 < 3)
  have heq : cube N 1 = ∑ t ∈ (J12a.band N 1).powersetCard 3,
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
    simp only [cube,BQ16.countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 1).powersetCard 3)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_boole,Article169.Fine66.divisors hs.2.1,card_powersetCard]
  rw [heq]
  have sub : (J12a.band N 1).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs.2.1,hc⟩
  refine (Article169.A94N03.transfer hn he sub).trans ?_
  let S := J12a.band N 1
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6 * (0.004109396893226365731/6) := by
    have hu := integrated hn hs hs band1 band1 Article169.R70A16.num11
    refine le_trans (le_of_eq ?_) (hu.trans (by norm_num [adjust,K]))
    simp only [sum_product,Article169.R66A10.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [Article169.R66A10.major]
    ring
  have hh := Article169.A93N03.lift_price hn he hs.2.1 hi (axmass hn hs band1)
    (le_refl _) line11 (by norm_num) (by norm_num) (by norm_num)
  rw [zero_mul,add_zero] at hh
  refine (add_le_add hh le_rfl).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)

theorem tri12_local (hn : threshold ≤ N) (he : Even N) :
    tri N 1 2 ≤ 0.0020971968810777687 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 1 < 3))
    (Article169.R70A16.cover hn (by decide : 2 < 3)) (apart (by decide))
    line12 (by norm_num) (by norm_num) band1 band2
    Article169.R70A16.num12 (by norm_num [adjust,K])

theorem tri20_local (hn : threshold ≤ N) (he : Even N) :
    tri N 2 0 ≤ 0.0035636953217858509 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 2 < 3))
    (Article169.R70A16.cover hn (by decide : 0 < 3)) (apart (by decide))
    line20 (by norm_num) (by norm_num) band2 band0
    Article169.R70A16.num20 (by norm_num [adjust,K])

theorem tri21_local (hn : threshold ≤ N) (he : Even N) :
    tri N 2 1 ≤ 0.0020654278023263783 * (T09.X N * Q11.density (small N ordinary)) := by
  exact priced hn he (Article169.R70A16.cover hn (by decide : 2 < 3))
    (Article169.R70A16.cover hn (by decide : 1 < 3)) (apart (by decide))
    line21 (by norm_num) (by norm_num) band2 band1
    Article169.R70A16.num21 (by norm_num [adjust,K])

#print axioms side_explicit_local
#print axioms cube1_local

/-- Actual seven third-order debits in A86N17.rest, before any majorization. -/
def seven (N : ℕ) : ℝ :=
  4.1060323 * BQ14.sideTriples N +
  4.7141913 * tri N 0 1 + 12.7028799 * tri N 1 0 +
  6.8528123 * cube N 1 + 1.4828398 * tri N 1 2 +
  8.7562413 * tri N 2 0 + 3.4629538 * tri N 2 1

theorem seven_le (hn : threshold ≤ N) (he : Even N) :
    seven N ≤ 0.14914972591211800797896179 * (T09.X N * Q11.density (small N ordinary)) := by
  unfold seven
  linarith only [side_explicit_local hn he, tri01_local hn he, tri10_local hn he,
    cube1_local hn he, tri12_local hn he, tri20_local hn he, tri21_local hn he]

/-- The unused part of the new seven-term price. -/
def room (N : ℕ) : ℝ :=
  0.14914972591211800797896179 * (T09.X N * Q11.density (small N ordinary)) - seven N

theorem room_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ room N :=
  sub_nonneg.mpr (seven_le hn he)

/-- Entire difference from the seven old prices used in A97N03.biasedCore. -/
def refund (N : ℕ) : ℝ :=
  0.1491502998611451634275789357 * (T09.X N * Q11.density (small N ordinary)) - seven N

theorem refund_lower (hn : threshold ≤ N) (he : Even N) :
    0.0000074052848782619 * H N + 0.0000074052848782545 * (H N / log N) + room N ≤ refund N := by
  unfold room refund
  have hp := P13.hpos (above hn)
  linarith only [D89N01.Density.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms seven_le
#print axioms refund_lower

open A94N09 (scale scale_ge)
open A94N03 (singleton_price)
open A97N03 (reserve_price shifted01 shifted02 shifted11 shifted12 shifted22)
open private Article169.A97N03.pair_cap from A97N03
open A85N12 (Account)
open B90N11 (root joint_error)
open A93N09 (benchmark)
open A86N17 (rest pairCredit splitSaving saved)
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17

open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open A79N17 (singleCredit singleCredit_nonneg single_price)
open A80N17 (wideErr)

private theorem biasedCore (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.75860831691546362003173 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3 + 0.000002913868158317131) * (T09.X N * Q11.density (small N ordinary)) +
      refund N + rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + 0.0000939385159382529149778 * scale N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + A93N09.excess N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    by change _ ≤ BQ16.diag N 0; unfold A93N09.excess benchmark; exact le_of_eq (by ring)
  unfold Next75A17.cap Budget64.S A78N06.tripleSlack rest refund seven
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [reserve_price hn he,h00,Article169.A97N03.pair_cap N,shifted01 hn he,shifted02 hn he,
    shifted11 hn he,shifted12 hn he,shifted22 hn he,
    root a hn he, singleton_price hn he, Article169.Next75A17.full hn he,
    (Next75A17.pure_bounds hn he).2,
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.842096168499901562 * scale N +
      refund N + rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore a hn he
  have hid := Article169.Next75A17.base_id N
  have hd : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  unfold BE11.base at hd
  linarith only [h, hid, hd,scale_ge hn,P13.hpos (above hn)]


theorem settled (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.842096168499901562 * scale N + refund N + saved N + 11.6595771 * A93N09.excess N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [biased a hn he,joint_error a hn he,P13.hpos (above hn)]

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    66.842096168388073898 * H N + 66.842096168499901562 * (H N / log N) +
      refund N + saved N + 11.6595771 * A93N09.excess N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := settled a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold A85N12.full scale at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N)]


#print axioms ledger
open Angle Tables Pricing
open Rows94 (retained retained_nn)
open A95N09.Pool (uplift)
open A100N03 (residual residual_nonneg slack_residual)
theorem signed_room (hn : threshold ≤ N) (he : Even N) :
    66.84183196674517825 * H N + 66.84183196696207825 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N +
      5.8856815 * residual N + room N < Budget64.S N := by
  have h := ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained A94N09.Pool.gain uplift scale
  linarith only [h,refund_lower hn he,slack_residual hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem signed_residual (hn : threshold ≤ N) (he : Even N) :
    66.84183196674517825 * H N + 66.84183196696207825 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N +
      5.8856815 * residual N < Budget64.S N := by
  linarith only [signed_room hn he,room_nn hn he]

theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.84183196674517825 * H N + 66.84183196696207825 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  linarith only [signed_room hn he,residual_nonneg hn he,room_nn hn he]

#print axioms signed_residual

theorem shifted_full (hn : threshold ≤ N) (he : Even N) :
    66.84212893967507825 * H N + 66.84212893989197825 * (H N / log N) +
      11.6595771 * A78N17.plus00 N + retained N +
      5.8856815 * residual N + room N < Budget64.S N := by
  have h := signed_room hn he
  have hd := A97N09.positive_variation hn he
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A94N09.Pool.gain uplift A93N09.gain scale at h
  unfold scale at hd
  linarith only [h,hd,(A93N09.sandwich hn he).1,hw,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.84212893967507825 * H N < Budget64.S N := by
  linarith only [shifted_full hn he,residual_nonneg hn he,room_nn hn he,retained_nn hn,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms shifted_full

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528015018344752 ∧
    Budget64.rowFee N < 1.528015018344752 ∧
    66.84212893967507825 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.528015018344752 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

#print axioms signed_full
#print axioms positive
#print axioms fixed_rows




#print axioms signed_room

/-- Credits beyond the constant floor. The old residual occurs exactly once. -/
def credits (N : ℕ) : ℝ :=
  66.84212893989197825 * (H N / log N) + 11.6595771 * plus00 N +
  retained N + 5.8856815 * residual N + room N

theorem credits_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ credits N := by
  unfold credits
  linarith only [div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
    retained_nn hn,plus_nonneg N,residual_nonneg hn he,room_nn hn he]

/-- Strict fee at the actual combined value, without dropping measured credits. -/
theorem fee_net (hn : threshold ≤ N) (he : Even N) :
    Budget64.rowFee N < 1.528015018344752 - credits N / H N / 18 := by
  have hp := P13.hpos (above hn)
  have h : 66.84212893967507825 + credits N / H N < Budget64.S N / H N := by
    rw [lt_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    unfold credits
    linarith only [shifted_full hn he]
  unfold Budget64.rowFee R
  linarith only [h]

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N (1.528015018344752 - credits N / H N / 18) :=
  (Budget64.exact_rows hn _).mpr (fee_net hn he).le

open private Article169.U04.scaled from Article169.U04

/-- Signed debit in original price units, retaining the sign of the switch row. -/
def debit (N : ℕ) (r : Row) : ℝ :=
  (r.price : ℝ) / Budget.den * H N - Book52.obs N r

def debit190 (N : ℕ) : ℝ := Book52.total (debit N) rows.tail / 10^7

private theorem sum_debit (N : ℕ) (xs : List Row) :
    Book52.total (debit N) xs =
    (Tables.value xs : ℝ) / Budget.den * H N - Book52.total (Book52.obs N) xs := by
  induction xs with
  | nil => simp [Book52.total, Tables.value]
  | cons r xs ih =>
    change (r.amp:ℝ) * debit N r + Book52.total (debit N) xs =
      (((r.amp:ℤ) * r.price + Tables.value xs : ℤ):ℝ) / Budget.den * H N -
      ((r.amp:ℝ) * Book52.obs N r + Book52.total (Book52.obs N) xs)
    rw [ih, Int.cast_add, Int.cast_mul, Int.cast_natCast, debit]
    ring

private theorem observed (N : ℕ) : Budget64.S N = Book52.total (Book52.obs N) rows / 10^7 := by
  rw [Budget64.S,expand _ _ _ (is_prime N ordinary),← Book52.sum_eq]
  refine sum_congr rfl fun p _ => ?_
  have h : Joint.combined N p = (rows.map (U04.rowCharge N p)).sum :=
    Article169.U04.scaled N p rows
  rw [h]

/-- Original signed fees on the 190 non-root rows plus the independent root. -/
theorem actual_rows (N : ℕ) :
    rows.tail.length = 190 ∧
    18 * (Budget.mainPrice * H N - Book52.sift N ordinary) + debit190 N =
      R * H N - Budget64.S N := by
  refine ⟨by rw [List.length_tail,Tables.shape.1], ?_⟩
  let rootRow : Row := ⟨[],1,180000000,903154464659726230,903154464659726230⟩
  have hroot : Book52.obs N rootRow = Book52.sift N ordinary := by
    have hw : weight N rootRow = fun _ => 1 := by
      funext p
      norm_num [weight,rootRow,incidence,Q07.query_empty_count]
    rw [Book52.obs,hw,Book52.sift]
  have h := sum_debit N rows
  rw [Tables.total] at h
  have eq : Book52.total (debit N) rows =
      180000000 * (Budget.mainPrice * H N - Book52.sift N ordinary) +
      Book52.total (debit N) rows.tail := by
    change (rootRow.amp : ℝ) * debit N rootRow + Book52.total (debit N) rows.tail = _
    rw [debit,hroot]
    norm_num [rootRow,Budget.mainPrice]
  rw [eq] at h
  rw [observed]
  unfold debit190 R
  unfold Budget.den at h
  norm_num only [Int.cast_ofNat] at h
  linarith only [h]

theorem charged190 (hn : threshold ≤ N) (he : Even N) :
    debit190 N + credits N <
      18 * (Book52.sift N ordinary - Budget.mainPrice * H N) +
        (R - 66.84212893967507825) * H N := by
  unfold credits
  linarith only [(actual_rows N).2,shifted_full hn he]

#print axioms credits_nn
#print axioms fee_net
#print axioms pooled
#print axioms actual_rows
#print axioms charged190

end Article169.A101N03
