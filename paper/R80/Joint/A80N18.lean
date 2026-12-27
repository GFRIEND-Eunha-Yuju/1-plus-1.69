import Close79
import A79N18

/-! A new 0,12 lower rectangle inside the unspent part of Window79.
The low anchor can occur with several other anchors, so the actual
multiplicities are retained until the survivor sum is transposed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
open scoped Classical
namespace Article169.A80N18
open Finset Real Sift BQ16 Base57 Charge55 Filter Anchor57
open private Article169.BQ16.apart Article169.BQ16.inject Article169.BQ16.side_eq from Route60.Q16
open private Article169.BQ11.product_eq from Route60.Q11
open private Article169.Next75A19.strip Article169.Next75A19.mass
  Article169.Next75A19.strip_mass from Next75A19
open private Article169.A76N15.stripSub from A76N15
open private Article169.R66A01.constant_lower from R66A01
open private Article169.R66A14.ps Article169.R66A14.level from R66A14
open private Article169.Next75A18.limits from Next75A18
open private Article169.BP11.cut_iff from Route59.P11
attribute [local irreducible] Mertens52.eps
variable {N p q r : ℕ}
section Rectangle
open GoldbachBelowTwo.Sieve
local notation "strip" => Article169.Next75A19.strip
private def band (N : ℕ) (a : ℝ) := strip N a (a+0.006)
private def box (N : ℕ) := band N ordinary ×ˢ band N 0.22975
private def pack (x : ℕ × ℕ) : Finset ℕ := {x.1,x.2}
private def family (N : ℕ) := (box N).image pack
private def X (N : ℕ) := T09.X N * Q11.density (small N ordinary)
private def price (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N)

private theorem band0 (hn : threshold ≤ N) : band N ordinary ⊆ J12a.band N 0 :=
  Article169.A76N15.stripSub hn (by decide : 0 < 16)
    (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary])
    (by norm_num [Range52.edge,Tables.edges,List.getD,ordinary])

private theorem band12 (hn : threshold ≤ N) : band N 0.22975 ⊆ J12a.band N 12 :=
  Article169.A76N15.stripSub hn (by decide : 12 < 16)
    (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD])

private theorem sub (hn : threshold ≤ N) : box N ⊆ pairs N 12 := by
  rw [Article169.BQ11.product_eq N (by decide : 1 ≤ 12)]
  exact product_subset_product (band0 hn) (band12 hn)

private theorem inj (hn : threshold ≤ N) : Set.InjOn pack ↑(box N) :=
  (Article169.BQ16.inject (by decide : 0 ≠ 12) N).mono
    (show box N ⊆ J12a.band N 0 ×ˢ J12a.band N 12 from
      product_subset_product (band0 hn) (band12 hn))

private theorem region (hn : threshold ≤ N) (hr : r ∈ band N ordinary) (hq : q ∈ band N 0.22975) :
    let v := (0.499899 - (V04.size N r + V04.size N q))*11.49
    v ≤ 2.105 ∧
    (modulus {r,q}:ℝ) * Kernel53.level N ordinary (BE07.radius N {r,q}) ≤
      (N:ℝ)^(0.499899:ℝ) ∧
    log (Kernel53.level N ordinary (BE07.radius N {r,q})) / log (Core53.z N ordinary) = v := by
  have h0 := band0 hn hr
  have h12 := band12 hn hq
  have hne := Article169.BQ16.apart (by decide : 0 ≠ 12) h0 h12
  have hv := Article169.Next75A18.limits hn (by decide) h0
  have hw := Article169.Next75A18.limits hn (by decide) h12
  norm_num [Range52.edge,Tables.edges,List.getD] at hv hw
  have hN : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N r + V04.size N q) = modulus {r,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn h0,Article169.R66A14.ps hn h12,modulus,prod_pair hne,Nat.cast_mul]
  exact ⟨by linarith only [hv.1,hw.1],Article169.R66A14.level hn hm rfl (by linarith only [hv.2,hw.2])⟩

/- The first logarithmic moment controls the average log exponent even
where the endpoint value of the lower sieve vanishes. -/
private theorem moment (hn : threshold ≤ N) {a : ℝ} (ha : 0.01 ≤ a) :
    (∑ q ∈ band N a, (log q / log N) / ((q:ℝ)-1)) ≤ 0.006 + 1/10^12 := by
  let b := a + 0.006
  have hab : a ≤ b := by unfold b; linarith
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have sub : band N a ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ band N a, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    unfold b at hhigh
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private theorem line {v : ℝ} (hv : v ≤ 2.105) :
    1.6 * (v-2) ≤ buchstabf cBuchstab v := by
  by_cases h : 2 ≤ v
  · have hv0 : 0 < v := by linarith only [h]
    have ha : 0 ≤ (v-2)/v := div_nonneg (sub_nonneg.mpr h) hv0.le
    have hb : (v-2)/v < 1 := (div_lt_one hv0).mpr (by linarith)
    have hl := sum_range_le_log_div ha hb 1
    rw [show (1+(v-2)/v)/(1-(v-2)/v) = v-1 by
      rw [div_eq_iff (by linarith only [hb] : 1-(v-2)/v ≠ 0)]
      field_simp; ring] at hl
    norm_num [sum_range_succ] at hl
    have hx : 0 ≤ log (v-1) := log_nonneg (by linarith only [h])
    have hg : 1.6 * v^2 ≤ 2 * 3.56214474 := by
      linarith only [pow_le_pow_left₀ hv0.le hv 2]
    rw [buchstabf_eq_on_2_4 _ h (by linarith only [hv]),le_div_iff₀ hv0]
    apply le_of_mul_le_mul_right _ hv0
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower hx) hv0.le
    have hm : 2 * (v-2) ≤ log (v-1) * v :=
      (div_le_iff₀ hv0).mp (by rw [mul_div_assoc]; linarith only [hl])
    linarith only [hu,hm,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr h)]
  rw [buchstabf_le_two _ (le_of_not_ge h)]
  linarith only [le_of_not_ge h]

private def gap (N : ℕ) (a : ℝ) (q : ℕ) := a + 0.00300001 - V04.size N q
private def surplus (N : ℕ) (a : ℝ) := ∑ q ∈ band N a, gap N a q * (1/((q:ℝ)-1))

private theorem axis (hn : threshold ≤ N) {a : ℝ} (ha : 0.01 ≤ a) (hu : a ≤ 0.23) :
    0 ≤ surplus N a := by
  have hm := Article169.Next75A19.strip_mass hn ha
    (show a ≤ a+0.006 by linarith) (by linarith only [hu])
  change Article169.Next75A19.mass a (a+0.006) ≤ Z10.mass (band N a) at hm
  have h : 0.006 + 1/10^12 ≤ (a+0.00300001) * Article169.Next75A19.mass a (a+0.006) := by
    unfold Article169.Next75A19.mass
    have h0 : 0 < a+0.006+a := by linarith
    field_simp
    nlinarith only [ha,hu,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu)]
  have hm' := (moment hn ha).trans (h.trans (mul_le_mul_of_nonneg_left hm (by linarith only [ha])))
  unfold surplus gap V04.size
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [mul_one_div]
  exact sub_nonneg.mpr hm'


private theorem row_price (hn : threshold ≤ N) (he : Even N)
    (hr : r ∈ band N ordinary) (hq : q ∈ band N 0.22975) :
    X N * ((0.0561148 + 18.384 * (gap N ordinary r + gap N 0.22975 q)) *
      (Z13.a r * Z13.a q)) ≤ price N {r,q} := by
  have h0 := band0 hn hr
  have h12 := band12 hn hq
  have hne := Article169.BQ16.apart (by decide : 0 ≠ 12) h0 h12
  obtain ⟨hv,_,hd⟩ := region hn hr hq
  have hl := line hv
  have hf : 0.0561148 + 18.384 * (gap N ordinary r + gap N 0.22975 q) ≤
      Kernel53.factor false N ordinary (BE07.radius N {r,q}) := by
    simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hd]
    unfold gap ordinary
    linarith only [hl,QuarticEnvelope74.residual]
  have hv : 1 / ((modulus {r,q}).totient:ℝ) = Z13.a r * Z13.a q := by
    have ht : ∀ v ∈ ({r,q} : Finset ℕ), v.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp h0).1).1,(Prime55.facts hn (mem_filter.mp h12).1).1]
    rw [← Z13.rho_eq ht,Y05.rho,prod_pair hne]
  have hX : 0 ≤ X N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [← hv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity :
    (0:ℝ) ≤ 1 / ((modulus {r,q}).totient:ℝ))) hX).trans_eq ?_
  unfold X price Ideal53.price
  ring

private theorem main (hn : threshold ≤ N) (he : Even N) :
    0.000096403 * X N ≤ ∑ t ∈ family N, price N t := by
  have h0 : 0.06664282 ≤ Z10.mass (band N ordinary) := by
    refine le_trans ?_ (Article169.Next75A19.strip_mass hn
      (by norm_num [ordinary]) (by norm_num [ordinary]) (by norm_num [ordinary]))
    norm_num [Article169.Next75A19.mass,ordinary]
  have h1 : 0.02577873 ≤ Z10.mass (band N 0.22975) := by
    refine le_trans ?_ (Article169.Next75A19.strip_mass hn
      (by norm_num) (by norm_num) (by norm_num))
    norm_num [Article169.Next75A19.mass]
  have e0 := le_trans (by norm_num : (0:ℝ) ≤ 0.06664282) h0
  have e1 := le_trans (by norm_num : (0:ℝ) ≤ 0.02577873) h1
  have hz := mul_nonneg (axis hn (by norm_num [ordinary] : (0.01:ℝ) ≤ ordinary)
    (by norm_num [ordinary])) e1
  have hw := mul_nonneg e0 (axis hn (by norm_num : (0.01:ℝ) ≤ 0.22975) (by norm_num))
  have hc : 0.000096403 ≤ 0.0561148 * (Z10.mass (band N ordinary) * Z10.mass (band N 0.22975)) +
      18.384 * (surplus N ordinary * Z10.mass (band N 0.22975) +
        Z10.mass (band N ordinary) * surplus N 0.22975) := by
    linarith only [hz,hw,mul_le_mul h0 h1 (by norm_num) e0]
  rw [family,sum_image (inj hn),mul_comm]
  refine (mul_le_mul_of_nonneg_left hc (show 0 ≤ X N from
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans ?_
  have sep (f g : ℕ → ℝ) :
      (∑ r ∈ band N ordinary, f r) * (∑ q ∈ band N 0.22975, g q) =
      ∑ x ∈ box N, f x.1 * g x.2 := by
    simp only [box,sum_product,← mul_sum,← sum_mul]
  simp only [Z10.mass,surplus,sep]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun ⟨r,q⟩ hx => ?_
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  refine le_trans ?_ (row_price hn he hr hq)
  unfold Z13.a
  dsimp only
  exact le_of_eq (by ring)

def hits (N : ℕ) := ∑ x ∈ box N, Anchor57.actual N x

theorem rectangle (hn : threshold ≤ N) (he : Even N) :
    0.00124382418 * H N + 0.00124382418 * (H N / log N) -
      1.00000000000001 * A79N16.fee N 2 < hits N := by
  have sub' : family N ⊆ bag N 12 := image_mono pack (sub hn)
  have sup (t : Finset ℕ) (ht : t ∈ family N) :
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp ht
    exact (region hn (mem_product.mp hx).1 (mem_product.mp hx).2).2.1
  have hcard (t : Finset ℕ) (ht : t ∈ family N) : t.card = 2 := by
    obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp ht
    exact card_pair (mem_filter.mp (sub hn hx)).2
  have hE : (∑ t ∈ family N, BG08.loss N (BE07.radius N) t) ≤
      1.00000000000001 * A79N16.fee N 2 :=
    A79N16.localized hn he (by norm_num [ordinary]) le_rfl
      (fun _ ht => ⟨[0,12],BM06.eligible hn (by decide) (sub' ht)⟩) hcard sup false
  have hsum : (∑ t ∈ family N, price N t) - (∑ t ∈ family N, BG08.loss N (BE07.radius N) t) ≤
      hits N := by
    have eq : hits N = ∑ t ∈ family N, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
      rw [family,sum_image (inj hn)]
      rfl
    rw [eq,← sum_sub_distrib]
    refine sum_le_sum fun t _ => le_trans ?_
      (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
    rw [BG08.loss,sub_le_comm,abs_sub_comm]
    exact le_abs_self _
  have hmain := main hn he
  unfold X at hmain
  have hp := P13.hpos (above hn)
  linarith only [hmain,hE,hsum,R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

private def n (N p : ℕ) (a : ℝ) := ((band N a).filter fun r => r ∣ N-p).card

theorem transpose (hn : threshold ≤ N) :
    hits N = ∑ p ∈ V20.survivors N, (n N p ordinary:ℝ) * (n N p 0.22975:ℝ) := by
  rw [hits,sum_congr rfl (fun _ hx => BM13.actual_of_pair (sub hn hx)),sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have h : (box N).filter (fun x => x.1 ∣ N-p ∧ x.2 ∣ N-p) =
      ((band N ordinary).filter fun r => r ∣ N-p) ×ˢ ((band N 0.22975).filter fun q => q ∣ N-p) := by
    ext x
    simp [box,and_assoc,and_left_comm,and_comm]
  rw [sum_boole,h,card_product,Nat.cast_mul]
  rfl

private theorem budget (hp : p ∈ V20.survivors N) :
    100 * countAt N p 0 + 263 * countAt N p 12 ≤ 1148 := by
  have aux (s : List ℕ) :
      100 * s.count 0 + 263 * s.count 12 ≤ (s.map X08.pr).sum := by
    induction s with
    | nil => simp
    | cons i s ih =>
      rw [List.map_cons,List.sum_cons]
      by_cases hz : i = 0
      · subst i
        simp only [List.count_cons_self,List.count_cons,beq_iff_eq,ite_false,
          show (0:ℕ) ≠ 12 by decide,show X08.pr 0 = 100 by rfl]
        omega
      by_cases hz' : i = 12
      · subst i
        simp only [List.count_cons_self,List.count_cons,beq_iff_eq,ite_false,
          show (12:ℕ) ≠ 0 by decide,show X08.pr 12 = 263 by rfl]
        omega
      simp only [List.count_cons,beq_iff_eq,hz,hz',ite_false,add_zero]
      omega
  have h := aux (V20.low N (N-p))
  rw [← BN01.band_card hp (by decide : 0 < 16),← BN01.band_card hp (by decide : 12 < 16)] at h
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  unfold countAt
  omega

open A79N04.Estimate (rowPay reserveAt unused ids hitsA)
private theorem paid12 (hn : threshold ≤ N) (p : ℕ) :
    0.05875 * (n N p 0.22975:ℝ) ≤ rowPay N p 12 := by
  rw [n,mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g := fun q => pay N q) ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (band12 hn)) fun _ _ _ =>
      BG01.pay_nonneg _ _)
  intro q hq
  have hz := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have he := (Article169.BP11.cut_iff hn (mem_filter.mp hz).2).mp (mem_range.mp (mem_filter.mp hz).1)
  unfold pay Base57.y
  exact le_trans (by linarith only [he]) (le_max_right _ _)

#print axioms rectangle
#print axioms transpose
#print axioms paid12

/-- Only the payment on label 12 is needed. All collisions, including
those of the selected subintervals and the cubic term, are left intact. -/
theorem reserve_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.00734375 * ((n N p ordinary:ℝ) * n N p 0.22975) +
      0.178 * ((countAt N p 0 - 1).choose 3:ℝ) ≤ reserveAt N p := by
  have h0 : n N p ordinary ≤ countAt N p 0 := card_le_card (filter_subset_filter _ (band0 hn))
  have h12 : n N p 0.22975 ≤ countAt N p 12 := card_le_card (filter_subset_filter _ (band12 hn))
  unfold reserveAt
  split
  · rename_i hz
    norm_num [show n N p ordinary = 0 by omega,hz,Nat.choose]
  have hpay (i : ℕ) : 0 ≤ rowPay N p i := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hu : 0 ≤ ∑ i ∈ ids, rowPay N p i * unused (hitsA N i p) := by
    refine sum_nonneg fun i _ => mul_nonneg (hpay i) ?_
    unfold unused
    split <;> positivity
  refine add_le_add (le_add_of_nonneg_of_le hu ?_) le_rfl
  refine le_trans ?_ (single_le_sum (f := rowPay N p) (fun i _ => hpay i)
    (by decide : 12 ∈ Ico 12 16))
  by_cases hy : n N p 0.22975 = 0
  · simpa only [hy,Nat.cast_zero,mul_zero] using hpay 12
  have hb := budget hp
  have hk : (n N p ordinary:ℝ) ≤ 8 := by
    exact_mod_cast (show n N p ordinary ≤ 8 by omega)
  linarith only [paid12 hn p,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (n N p 0.22975))]

def unusedLate (N : ℕ) := A79N04.reserve N - 0.00734375 * hits N

theorem keep_collision (hn : threshold ≤ N) : A79N18.correction N ≤ unusedLate N := by
  rw [unusedLate,le_sub_iff_add_le,add_comm,transpose hn,mul_sum,A79N18.correction,← sum_add_distrib]
  exact sum_le_sum fun p hp => reserve_row hn hp

theorem unused_nn (hn : threshold ≤ N) : 0 ≤ unusedLate N :=
  le_trans (show 0 ≤ A79N18.correction N from sum_nonneg fun _ _ => by positivity) (keep_collision hn)

end Rectangle

/-- Residual credit after pricing only the small 0,12 rectangle. -/
def otherExtra (N : ℕ) :=
  A79N13.returned N + A79N13.anchorErr N + A79N13.gain N +
    (500/89) * (unusedLate N + 0.0788125 * A79N04.Estimate.newFee N)

theorem extra_exact (N : ℕ) :
    Window79.extra N = otherExtra N + (500/89) * (0.00734375 * hits N) := by
  unfold Window79.extra otherExtra unusedLate
  ring

theorem other_ge (hn : threshold ≤ N) :
    A79N13.returned N + (500/89) * A79N18.correction N ≤ otherExtra N := by
  unfold otherExtra
  linarith only [keep_collision hn,A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,
    A79N04.Estimate.fee_nonneg N]

theorem extra_lower (hn : threshold ≤ N) (he : Even N) :
    0.00005131648 * (H N + H N / log N) + otherExtra N <
      Window79.extra N + 0.0412571 * A79N16.fee N 2 := by
  rw [extra_exact]
  have hp := P13.hpos (above hn)
  linarith only [rectangle hn he,hp,div_nonneg hp.le (log_natCast_nonneg N),A79N16.fee_nn N 2]

#print axioms keep_collision
#print axioms extra_lower

/-! Separate the 001 and 002 totals before applying a row tariff.
The worst exponent price differs between labels one and two. -/
open private Article169.A77N16.W Article169.A77N16.lineCost Article169.A77N16.cost
  Article169.A77N16.scale Article169.A77N16.scale_pos
  Article169.A77N16.early_good Article169.A77N16.Good from A77N16
open private Article169.A78N16.estimate Article169.A78N16.numeric1 Article169.A78N16.numeric2
  Article169.A78N16.value from A78N16
open private Article169.R66A14.X from R66A14
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.support Article169.BQ14.first Article169.BQ14.moment
  Article169.BQ14.transpose from Route60.Q14
open private Article169.BQ16.early from Route60.Q16
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.A78N18.family Article169.A78N18.incl Article169.A78N18.actual012
  Article169.A78N18.loss from A78N18
local notation "F₃" => A79N16.fee
local notation "linePrice" => Article169.A77N16.lineCost
local notation "scale" => Article169.A77N16.scale
local notation "trRows" => Article169.BQ14.rows
local notation "trPack" => Article169.BQ14.pack
local notation "sieveCost" => Article169.A77N16.cost
variable {i : ℕ}

private def cap (i : ℕ) : ℝ := if i = 1 then 0.61414 else 0.60808

private theorem line_le (hn : threshold ≤ N) (hi : i = 1 ∨ i = 2) (hq : q ∈ J12a.band N i) :
    Article169.A77N16.W N q ≤ cap i := by
  have h := (Article169.Next75A18.limits hn (show i < 16 by omega) hq).1
  rw [Article169.A77N16.W,(mem_filter.mp hq).2]
  rcases hi with rfl|rfl <;>
    norm_num [cap,A77N16.weight,Range52.edge,Tables.edges,List.getD] at h ⊢ <;> linarith only [h]

private theorem average (hn : threshold ≤ N) (he : Even N) (hi : i = 1 ∨ i = 2) :
    (∑ q ∈ J12a.band N i, linePrice N q) ≤ cap i *
      (Fine66.tri N i 0 + 1.00000000000001 * F₃ N 3) := by
  let S := J12a.band N i
  let T := J12a.band N 0
  let U := (trRows S T).image trPack
  have hd : Disjoint S T := Article169.BQ13.bands_disjoint (by omega : i ≠ 0)
  have hs : S ⊆ Duo55.early N := fun _ h => Article169.BQ16.early (by omega : i < 3) h
  have ht : T ⊆ Duo55.early N := Article169.BQ14.first N
  have hu : U ⊆ (Duo55.early N).powersetCard 3 := Article169.BQ14.support hs ht hd
  have hg := Article169.A77N16.early_good hn hu
  have herr : (∑ t ∈ U, BG08.loss N (BE07.radius N) t) ≤
      1.00000000000001 * F₃ N 3 :=
    A79N16.localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl hg.1
      (fun _ hh => (mem_powersetCard.mp (hu hh)).2) hg.2 false
  have heq : (∑ t ∈ U, sieveCost N t) ≤ Fine66.tri N i 0 + 1.00000000000001 * F₃ N 3 := by
    simp only [Article169.A77N16.cost,sum_add_distrib]
    exact add_le_add (Article169.BQ14.transpose hs ht hd).symm.le herr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left heq (by unfold cap; split <;> norm_num))
  unfold U
  rw [sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,mul_sum]
  refine sum_le_sum fun q hq => ?_
  unfold Article169.A77N16.lineCost
  refine mul_le_mul_of_nonneg_right (line_le hn hi hq) (sum_nonneg fun u _ => ?_)
  unfold Article169.A77N16.cost
  rw [← Prime55.count_eq,S14.count]
  exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

theorem two_one (hn : threshold ≤ N) (he : Even N) :
    0.01023907 * (H N + 0.999999999999 * (H N / log N)) ≤
      Fine66.tri N 1 0 + 1.00000000000001 * F₃ N 3 := by
  have h := Article169.A78N16.estimate hn he (Or.inl rfl : (1:ℕ) = 1 ∨ 1 = 2)
  have n1 := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr Article169.A78N16.numeric1)
    (Article169.A77N16.scale_pos he)
  push_cast at n1
  unfold Article169.A77N16.scale Article169.R66A14.X at h n1
  have h1 := average hn he (Or.inl rfl : (1:ℕ) = 1 ∨ 1 = 2)
  norm_num [cap] at h1
  have hp := P13.hpos (above hn)
  linarith only [h,n1,h1,R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem two_two (hn : threshold ≤ N) (he : Even N) :
    0.00393476 * (H N + 0.999999999999 * (H N / log N)) ≤
      Fine66.tri N 2 0 + 1.00000000000001 * F₃ N 3 := by
  have h := Article169.A78N16.estimate hn he (Or.inr rfl : (2:ℕ) = 1 ∨ 2 = 2)
  have n2 := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr Article169.A78N16.numeric2)
    (Article169.A77N16.scale_pos he)
  push_cast at n2
  unfold Article169.A77N16.scale Article169.R66A14.X at h n2
  have h2 := average hn he (Or.inr rfl : (2:ℕ) = 1 ∨ 2 = 2)
  norm_num [cap] at h2
  have hp := P13.hpos (above hn)
  linarith only [h,n2,h2,R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem all_three (hn : threshold ≤ N) (he : Even N) :
    0.00024001 * (H N + 0.999999999999 * (H N / log N)) ≤
      A78N18.mixed N + 1.00000000000001 * F₃ N 3 := by
  have hg := Article169.A77N16.early_good hn (Article169.A78N18.incl hn)
  have herr : Article169.A78N18.loss N (Article169.A78N18.family N) ≤
      1.00000000000001 * F₃ N 3 :=
    A79N16.localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl hg.1
      (fun _ hh => (mem_powersetCard.mp (Article169.A78N18.incl hn hh)).2) hg.2 false
  have hp := P13.hpos (above hn)
  linarith only [Article169.A78N18.actual012 hn he,herr,R71A08.base_tight hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms two_one
#print axioms two_two
#print axioms all_three

/-! Fractions actually withdrawn from the two paid accounts.
The remaining part of each fee and all negative free weights are kept.
The same withdrawals support two alternative estimates, never their sum. -/
open private Article169.R70A15.budget from R70A15
open private Article169.B76N16.sides Article169.B76N16.js from B76N16
open private Article169.Incidence75.kept from Incidence75

def rate (k : ℕ) := [0,60,75,47,1000,1000,425].getD k 0

def debit (k x y : ℕ) :=
  if k = 2 then 157*(x+y) else if k = 3 then 469*(x+y) else if k = 4 then 200*x else 0

def feeAt (N p : ℕ) := (rate (countAt N p 0):ℝ) * Balance78.fee N p / 1000
def sideAt (N p : ℕ) := (debit (countAt N p 0) (countAt N p 1) (countAt N p 2):ℝ) / 1000
def fees (N : ℕ) := ∑ p ∈ V20.survivors N, feeAt N p
def sides (N : ℕ) := ∑ p ∈ Base57.clean N \ Base59.single N, sideAt N p
def draw (N : ℕ) := sides N + (500/89) * fees N

private theorem size (hp : p ∈ V20.survivors N) :
    100 * countAt N p 0 + 120 * (countAt N p 1 + countAt N p 2) ≤ 1148 := by
  have h := Article169.R70A15.budget hp
  rw [Article169.BQ16.side_eq hp] at h
  exact h

theorem fee_limit (N : ℕ) : fees N + A79N18.untouched N ≤ Balance78.rebate N := by
  rw [A79N18.split]
  refine add_le_add ?_ le_rfl
  rw [A79N18.collected,A78N18.anchored,sum_filter]
  refine sum_le_sum fun p hp => ?_
  have h := size hp
  have ht : ∀ k : Fin 12, rate k.val ≤ 1000 := by decide +kernel
  have hh : (rate (countAt N p 0):ℝ) ≤ 1000 := by
    exact_mod_cast ht ⟨countAt N p 0,by omega⟩
  unfold feeAt
  split
  · have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ Balance78.fee N p by unfold Balance78.fee; positivity)
    linarith only [he]
  next hz =>
    rw [not_ne_iff.mp hz]
    norm_num [rate,List.getD]

theorem side_limit (N : ℕ) : sides N ≤ A78N16.rebate N := by
  refine sum_le_sum fun p hp => ?_
  have hv := (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hj := Article169.B76N16.js hv
  rw [Article169.BQ16.side_eq hv] at hj
  have h : (countAt N p 1:ℝ) + countAt N p 2 ≤ (Article169.B76N16.sides N p).card := by
    exact_mod_cast (show countAt N p 1 + countAt N p 2 ≤ (Article169.B76N16.sides N p).card by omega)
  change sideAt N p ≤ A78N16.refund (countAt N p 0) _ _
  unfold sideAt debit A78N16.refund
  split_ifs <;> push_cast <;> norm_num
  all_goals linarith only [h,Nat.cast_nonneg (α:=ℝ) (Article169.B76N16.sides N p).card]

def carry (N : ℕ) :=
  (A78N16.rebate N - sides N) + (500/89) * (Balance78.rebate N - fees N)

theorem carry_ge (N : ℕ) : (500/89) * A79N18.untouched N ≤ carry N := by
  unfold carry
  linarith only [side_limit N,fee_limit N]

theorem carry_nn (N : ℕ) : 0 ≤ carry N :=
  le_trans (mul_nonneg (by norm_num) (A79N18.untouched_nn N)) (carry_ge N)

private theorem retained (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, sideAt N p) - 1210 * (H N / 10^150) ≤ sides N := by
  refine Article169.Incidence75.kept hn (sideAt N) ?_ ?_
  · intro p hp
    have h := size hp
    have hb : (countAt N p 1:ℝ) + countAt N p 2 ≤ 10 := by
      exact_mod_cast (show countAt N p 1 + countAt N p 2 ≤ 10 by omega)
    unfold sideAt debit
    split_ifs <;> push_cast <;> linarith only [hb,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]
  intro p hp
  have h : countAt N p 0 = 1 := (mem_filter.mp hp).2
  norm_num [sideAt,h,debit]

theorem tariff : ∀ k x y : Fin 12, 100*k.val + 120*(x.val+y.val) ≤ 1148 →
    let b := 8900 * debit k.val x.val y.val + 5 * (rate k.val * Balance78.units x.val y.val)
    89 * (9360 * (x.val * k.val.choose 2) + 5611 * (y.val * k.val.choose 2) +
      2827 * (k.val * x.val.choose 2) + 1413 * (k.val * (x.val*y.val))) ≤
        b + 3218418 * k.val.choose 4 ∧
    89 * (15622 * (x.val * k.val.choose 2) + 10931 * (y.val * k.val.choose 2)) ≤
        b + 8900000 * (k.val-1).choose 3 := by
  decide +kernel

theorem simultaneous (hn : threshold ≤ N) :
    0.09360 * Fine66.tri N 1 0 + 0.05611 * Fine66.tri N 2 0 +
      0.02827 * Fine66.tri N 0 1 + 0.01413 * A78N18.mixed N ≤
        draw N + 1210 * (H N / 10^150) + 0.36162 * Quartic70.fourth N ∧
    0.15622 * Fine66.tri N 1 0 + 0.10931 * Fine66.tri N 2 0 ≤
        draw N + 1210 * (H N / 10^150) + (500/89) * A79N18.correction N := by
  have h0 : (∑ p ∈ V20.survivors N, sideAt N p) + (500/89) * fees N ≤
      draw N + 1210 * (H N / 10^150) := by
    unfold draw
    linarith only [retained hn]
  constructor
  · refine le_trans ?_ (add_le_add h0 le_rfl)
    simp only [Fine66.tri,A78N18.mixed,Quartic70.fourth,fees,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h := size hp
    have hv := (tariff ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
      ⟨countAt N p 2,by omega⟩ h).1
    have ht := (Nat.cast_le (α:=ℝ)).mpr hv
    dsimp only at ht
    push_cast at ht
    change _ ≤ _ + 0.36162 * ((countAt N p 0).choose 4:ℝ)
    unfold feeAt sideAt Balance78.fee
    linarith only [ht]
  · refine le_trans ?_ (add_le_add h0 le_rfl)
    simp only [Fine66.tri,A79N18.correction,fees,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h := size hp
    have hv := (tariff ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
      ⟨countAt N p 2,by omega⟩ h).2
    have ht := (Nat.cast_le (α:=ℝ)).mpr hv
    dsimp only at ht
    push_cast at ht
    unfold feeAt sideAt Balance78.fee
    linarith only [ht]

#print axioms fee_limit
#print axioms carry_ge
#print axioms simultaneous

open A79N16 (raw_split orient lower_error fee_nn)

theorem collision_lower (hn : threshold ≤ N) (he : Even N) :
    0.00058383886141 * H N + 0.00123935656039 * (H N / log N) <
      draw N + 0.193 * F₃ N 3 + 0.361621 * F₃ N 4 := by
  have hp := P13.hpos (above hn)
  linarith only [(simultaneous hn).1,two_one hn he,two_two hn he,all_three hn he,
    A79N16.lower011 hn he,A79N16.fourth hn he,fee_nn N 3,fee_nn N 4,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem with_cubic (hn : threshold ≤ N) (he : Even N) :
    0.00202965613099 * (H N + H N / log N) <
      draw N + (500/89) * A79N18.correction N + 0.266 * F₃ N 3 := by
  have hp := P13.hpos (above hn)
  linarith only [(simultaneous hn).2,two_one hn he,two_two hn he,fee_nn N 3,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

/-! The second and third layers have room within the original error budget. -/
open Window79 (balance pairGain offGain extra)
open Window78 (cost credit shortCredit)
open private Article169.A77N16.exact0 from A77N16

theorem settle (N : ℕ) :
    A79N16.debit N + (0.868 + 0.107) * F₃ N 2 + (2.00000000000002 + 0.999) * F₃ N 3 +
      1.00000000000001 * (totalErr N + (F₃ N 1 + F₃ N 2 + F₃ N 3)) -
      R70A12.markedErr N ≤ 4.00000000000005 * totalErr N := by
  unfold A79N16.debit
  linarith only [A79N16.split_marked N,R70A12.marked_le N,fee_nn N 1,fee_nn N 2,fee_nn N 3]

theorem gross (hn : threshold ≤ N) (he : Even N) :
    5.45027747989248329 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N + 0.107 * F₃ N 2 + 0.999 * F₃ N 3 - Window78.cost N + credit N + extra N - (OffDiagonal.count N:ℝ) +
      pairGain N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Window78.cost credit shortCredit A78N16.saved
  rw [pairGain,add_max]
  apply max_lt
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N16.pair_price hn he,hp,hh]
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N08.pair_price hn he,hp,hh,fee_nn N 2]

theorem effective_gross (hn : threshold ≤ N) (he : Even N) :
    0.19683907120711399 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N + 0.107 * F₃ N 2 + 0.999 * F₃ N 3 - Window78.cost N + credit N + extra N + pairGain N +
      offGain N < (Article169.D b170 N:ℝ) := by
  rw [offGain,add_max]
  apply max_lt
  · linarith only [gross hn he,A79N19.optimized hn he,P13.hpos (above hn)]
  · linarith only [gross hn he,A79N19.finite hn he,P13.hpos (above hn)]

#print axioms collision_lower
#print axioms with_cubic
#print axioms effective_gross

def bill (N : ℕ) := Pair77.rest N + (500/89)*Balance78.charge N
def bank (N : ℕ) :=
  carry N + A78N16.saved N + A78N03.credit N 0.222 + 2 * A78N17.plus00 N

theorem reconcile (N : ℕ) :
    credit N - Window78.cost N = bank N + draw N - bill N := by
  unfold credit shortCredit Window78.cost bank carry draw bill
  ring

/-- The whole reserve, including all cubic corrections, remains available here. -/
theorem intact (hn : threshold ≤ N) (he : Even N) :
    0.19742291006852399 * H N + 6.18892523460131732 * (H N / log N) -
      4.00000000000005 * totalErr N - 0.361621 * F₃ N 4 +
      0.107 * F₃ N 2 + 0.806 * F₃ N 3 -
      bill N + bank N + extra N + pairGain N + offGain N < (Article169.D b170 N:ℝ) := by
  linarith only [effective_gross hn he,reconcile N,collision_lower hn he]

theorem window (hn : threshold ≤ N) (he : Even N) :
    0.19689038768711399 * H N + 6.18773719452092732 * (H N / log N) -
      4.00000000000005 * totalErr N + 0.0657429 * F₃ N 2 + 0.999 * F₃ N 3 -
      Window78.cost N + credit N + otherExtra N + pairGain N + offGain N <
        (Article169.D b170 N:ℝ) := by
  linarith only [effective_gross hn he, extra_lower hn he]

/-- Only the cubic part and the priced low rectangle have been taken out of extra. -/
def tailCredit (N : ℕ) := otherExtra N - (500/89) * A79N18.correction N

theorem full_return (hn : threshold ≤ N) : A79N13.returned N ≤ tailCredit N :=
  le_sub_iff_add_le.mpr (other_ge hn)

/-- No extra fourth-layer error. The cubic correction is used exactly once. -/
theorem recovered (hn : threshold ≤ N) (he : Even N) :
    0.19892004381810399 * H N + 6.18976685065191732 * (H N / log N) -
      4.00000000000005 * totalErr N + 0.0657429 * F₃ N 2 + 0.733 * F₃ N 3 -
      bill N + bank N + tailCredit N + pairGain N + offGain N < (Article169.D b170 N:ℝ) := by
  unfold tailCredit
  linarith only [window hn he,reconcile N,with_cubic hn he]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.19898808522268399 * H N + 6.19039585065191732 * (H N / log N) -
      bill N + bank N + tailCredit N + orient N + A79N08.returned N + A79N08.choice N +
      A78N19.improvement N < (Article169.D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A79N19.additive]
    with N hn hb ho he
  have h := gross hn he
  unfold pairGain at h
  unfold tailCredit
  linarith only [h,le_max_right (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + A79N08.returned N + A79N08.choice N -
    1.812721 * totalErr N),ho he,Band55.small_error hn hb,P13.hpos (above hn),
    extra_lower hn he,reconcile N,with_cubic hn he,fee_nn N 2,fee_nn N 3]

#print axioms intact
#print axioms window
#print axioms full_return
#print axioms recovered
#print axioms eventual

/-! On rows with one to three anchors there is still unused money after
the simultaneous tariff. Subtract each additional anchor once, starting
from three copies of the narrow 011 count. -/
open private Article169.A76N15.localCount Article169.A76N15.extra_eq
  Article169.A76N15.scale Article169.A76N15.scale_pos from A76N15
open private Article169.B76N15.lc_le from B76N15
open private Article169.A76N16.pair11 from A76N16
local notation "lc" => Article169.A76N15.localCount
local notation "narrowX" => Article169.A76N15.scale

def poolAt (N p : ℕ) : ℝ :=
  ((4-countAt N p 0:ℕ):ℝ) * ((countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ))
def pool (N : ℕ) := ∑ p ∈ V20.survivors N, poolAt N p

theorem pool_lower (hn : threshold ≤ N) (he : Even N) :
    0.00001095899564960 * H N ≤ pool N + 16.8 * totalErr N := by
  have h : 3 * A76N15.raw N - A76N15.extra N (J12a.band N 0) ≤ pool N := by
    have ha : A76N15.raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
      simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
      rw [sum_comm]
    rw [ha,Article169.A76N15.extra_eq hn (A76N15.low_sub hn) (Subset.refl _),
      mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun p _ => ?_
    change 3 * (lc N p:ℝ) - ((countAt N p 0:ℝ) - 1) * lc N p ≤ poolAt N p
    have ht := Article169.B76N15.lc_le hn p
    rw [Article169.A76N16.pair11] at ht
    change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at ht
    have hk : 4 - (countAt N p 0:ℝ) ≤ ((4-countAt N p 0:ℕ):ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show 4 ≤ 4-countAt N p 0 + countAt N p 0 by omega)
    unfold poolAt
    linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (lc N p)),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (4-countAt N p 0))]
  have hm := A76N15.mass_lower hn
  have hs := mul_le_mul (BG08.base_lower hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023388 * H N * 0.0000016823 ≤ narrowX N * A76N15.mass3 N at hs
  have ha : Z10.mass (J12a.band N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hk : 0 ≤ 3.32 * narrowX N * A76N15.mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [hm])
  linarith only [h,P13.hpos (above hn),hs,A76N15.raw_lower hn he,
    A76N15.extra_upper hn he (Subset.refl (J12a.band N 0)),mul_le_mul_of_nonneg_left ha hk]

/-- Two alternative uses of the same low-rank pool. -/
theorem pool_prices : ∀ k x y : Fin 12,
    1304 * ((4-k.val) * (k.val * x.val.choose 2)) * 100 ≤
      A79N18.keep k.val * Balance78.units x.val y.val ∧
    1954 * ((4-k.val) * (k.val * x.val.choose 2)) * 100 +
      rate k.val * Balance78.units x.val y.val ≤
        1000 * (if k.val ≠ 0 then Balance78.units x.val y.val else 0) := by
  decide +kernel

theorem pool_reserve (N : ℕ) : 0.01304 * pool N ≤ A79N18.reserve N := by
  rw [pool,mul_sum,A79N18.reserve]
  refine sum_le_sum fun p hp => ?_
  have h := size hp
  have ht := (Nat.cast_le (α:=ℝ)).mpr (pool_prices ⟨countAt N p 0,by omega⟩
      ⟨countAt N p 1,by omega⟩ ⟨countAt N p 2,by omega⟩).1
  dsimp only at ht
  push_cast at ht
  unfold poolAt Balance78.fee
  linarith only [ht]

theorem pool_unspent (N : ℕ) :
    0.01954 * pool N + fees N + A79N18.untouched N ≤ Balance78.rebate N := by
  rw [A79N18.split]
  refine add_le_add ?_ le_rfl
  rw [pool,mul_sum,fees,← sum_add_distrib,A79N18.collected,A78N18.anchored,sum_filter]
  refine sum_le_sum fun p hp => ?_
  have h := size hp
  have ht := (Nat.cast_le (α:=ℝ)).mpr (pool_prices ⟨countAt N p 0,by omega⟩
      ⟨countAt N p 1,by omega⟩ ⟨countAt N p 2,by omega⟩).2
  dsimp only at ht
  push_cast at ht
  unfold poolAt feeAt Balance78.fee
  by_cases hk : countAt N p 0 ≠ 0
  · rw [ite_eq_left hk] at ht ⊢
    linarith only [ht]
  rw [ite_eq_right hk] at ht ⊢
  linarith only [ht]

theorem pure_rebate (hn : threshold ≤ N) (he : Even N) :
    0.00002983477271877 * H N + 0.0000326094918388 * (H N / log N) +
      (5/504) * Fine66.tri N 0 2 + A79N18.untouched N <
      Balance78.rebate N + 0.014753968253969 * R70A12.markedErr N + 0.219072 * totalErr N := by
  have h := A79N18.rebate_lower hn he
  unfold A79N18.extra at h
  linarith only [h,pool_lower hn he,pool_reserve N,P13.hpos (above hn)]

theorem rebate_after_draw (hn : threshold ≤ N) (he : Even N) :
    0.000000214138774993 * H N + fees N + A79N18.untouched N <
      Balance78.rebate N + 0.328272 * totalErr N := by
  linarith only [pool_lower hn he,pool_unspent N,P13.hpos (above hn)]

#print axioms pool_lower
#print axioms pool_reserve
#print axioms pool_unspent
#print axioms pure_rebate
#print axioms rebate_after_draw

/-- Keep the 022 moment as well as all fees outside the anchored rows. -/
theorem rebate_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    max (0.00002983477271876 * H N) (0.00089901558144 * Balance78.spent N) +
      0.0000326094918388 * (H N / log N) + (5/504) * Fine66.tri N 0 2 +
      A79N18.untouched N < Balance78.rebate N := by
  filter_upwards [eventually_ge_atTop threshold,Ux17.bv_l1] with N hn hu he
  change totalErr N ≤ H N / 10^149 at hu
  rw [max_add,max_add,max_add]
  apply max_lt
  · linarith only [pure_rebate hn he,R70A12.marked_le N,hu,P13.hpos (above hn)]
  · linarith only [pure_rebate hn he,Cover78.upper hn he,R70A12.marked_le N,hu,P13.hpos (above hn)]

def afterPool (N : ℕ) := carry N - (500/89) * (0.01954 * pool N)

theorem afterPool_ge (N : ℕ) : (500/89) * A79N18.untouched N ≤ afterPool N := by
  unfold afterPool carry
  linarith only [pool_unspent N,side_limit N]

def unpriced (N : ℕ) :=
  afterPool N + A78N16.saved N + A78N03.credit N 0.222 + 2 * A78N17.plus00 N

theorem pool_net (hn : threshold ≤ N) (he : Even N) :
    0.0000012030268258 * H N + unpriced N <
      bank N + (500/89) * (0.328272 * totalErr N) := by
  unfold bank unpriced afterPool
  linarith only [pool_lower hn he,P13.hpos (above hn)]

theorem eventual_net : ∀ᶠ N : ℕ in atTop, Even N →
    0.19898928824950978 * H N + 6.19039585065191732 * (H N / log N) -
      bill N + unpriced N + tailCredit N + orient N + A79N08.returned N + A79N08.choice N +
      A78N19.improvement N < (Article169.D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Ux17.bv_l1,eventual] with N hn hu hv he
  change totalErr N ≤ H N / 10^149 at hu
  linarith only [hv he,pool_net hn he,hu,P13.hpos (above hn)]

#print axioms rebate_eventual
#print axioms afterPool_ge
#print axioms pool_net
#print axioms eventual_net

/-! A second way to spend the rectangle, keeping 80.4 percent of the
cubic reserve. The worst case is four anchors and two label-12 primes.
This alternative leaves both original rebate accounts completely intact. -/
open A79N04.Estimate (rowPay reserveAt unused ids hitsA)

theorem late_tariff : ∀ k z : Fin 12, 100*k.val + 263*z.val ≤ 1148 →
    1904 * (k.val*z.val) ≤ 5875 * z.val + 3482 * (k.val-1).choose 3 := by
  decide +kernel

private theorem share_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.01904 * ((n N p ordinary:ℝ) * n N p 0.22975) +
      0.804 * (0.178 * ((countAt N p 0 - 1).choose 3:ℝ)) ≤ reserveAt N p := by
  have h0 : n N p ordinary ≤ countAt N p 0 := card_le_card (filter_subset_filter _ (band0 hn))
  have h12 : n N p 0.22975 ≤ countAt N p 12 := card_le_card (filter_subset_filter _ (band12 hn))
  unfold reserveAt
  split
  · rename_i hz
    norm_num [show n N p ordinary = 0 by omega,hz,Nat.choose]
  have hpay (i : ℕ) : 0 ≤ rowPay N p i := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  have hu : 0 ≤ ∑ i ∈ ids, rowPay N p i * unused (hitsA N i p) := by
    refine sum_nonneg fun i _ => mul_nonneg (hpay i) ?_
    unfold unused
    split <;> positivity
  have hl := single_le_sum (f := rowPay N p) (fun i _ => hpay i)
    (by decide : 12 ∈ Ico 12 16)
  have hb := budget hp
  have hr := (Nat.cast_le (α:=ℝ)).mpr (late_tariff ⟨countAt N p 0,by omega⟩
    ⟨n N p 0.22975,by omega⟩ (by dsimp; omega))
  dsimp only at hr
  push_cast at hr
  have hm := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr h0)
    (Nat.cast_nonneg (α:=ℝ) (n N p 0.22975))
  linarith only [paid12 hn p,hu,hl,hr,hm,Nat.cast_nonneg (α:=ℝ) ((countAt N p 0 - 1).choose 3)]

def restLate (N : ℕ) := A79N04.reserve N - 0.01904 * hits N

theorem share_cubic (hn : threshold ≤ N) :
    0.804 * A79N18.correction N ≤ restLate N := by
  rw [restLate,le_sub_iff_add_le,add_comm,transpose hn,mul_sum,A79N18.correction,
    mul_sum,← sum_add_distrib]
  exact sum_le_sum fun p hp => share_row hn hp

def remainingExtra (N : ℕ) :=
  A79N13.returned N + A79N13.anchorErr N + A79N13.gain N +
    (500/89) * (restLate N + 0.0788125 * A79N04.Estimate.newFee N)

theorem remaining_ge (hn : threshold ≤ N) :
    A79N13.returned N + (500/89) * (0.804 * A79N18.correction N) ≤ remainingExtra N := by
  unfold remainingExtra
  linarith only [share_cubic hn,A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,
    A79N04.Estimate.fee_nonneg N]

theorem extra_strong (hn : threshold ≤ N) (he : Even N) :
    0.0001330472606 * (H N + H N / log N) + remainingExtra N <
      extra N + 0.107 * F₃ N 2 := by
  unfold remainingExtra restLate extra
  have hp := P13.hpos (above hn)
  linarith only [rectangle hn he,hp,div_nonneg hp.le (log_natCast_nonneg N),fee_nn N 2]

theorem preserved (hn : threshold ≤ N) (he : Even N) :
    0.19697211846771399 * H N + 6.18781892530152732 * (H N / log N) -
      4.00000000000005 * totalErr N + 0.999 * F₃ N 3 -
      Window78.cost N + credit N + remainingExtra N + pairGain N + offGain N <
        (Article169.D b170 N:ℝ) := by
  linarith only [effective_gross hn he,extra_strong hn he]

#print axioms share_cubic
#print axioms remaining_ge
#print axioms extra_strong
#print axioms preserved
end Article169.A80N18
