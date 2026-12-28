import Pooled92
import R70A11
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A93N02
open Real Finset Sift Angle Tables Pricing
variable {N : ℕ}
open R66A17 R70A11 GoldbachBelowTwo.Sieve

open private Article169.R66A17.block Article169.R66A17.bounds
  Article169.R66A17.subset_block Article169.R66A17.moment
  Article169.R66A17.reciprocal_lower from R66A17
open private Article169.R70A11.late Article169.R70A11.last_le Article169.R70A11.last_cut
  from R70A11
open private Article169.B90N06.Delay.ordinary_le from B90N06
attribute [local irreducible] Mertens52.eps

/- Use the wide radius in BOTH the pointwise estimate and its quadrature.
   The moment and negative-intercept argument follows R70A11.panel. -/
private def wideKernel (x : ℝ) := 4.000000188322 / (0.499899999999 - x)
private def wideCost (N : ℕ) (a b : ℝ) :=
  ∑ q ∈ Article169.R66A17.block N a b, wideKernel (V04.size N q) / ((q:ℝ)-1)

variable {a b : ℝ}
private theorem wide_split (hn : threshold ≤ N) {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    wideCost N a c = wideCost N a b + wideCost N b c := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have mono {x y : ℝ} (h : x ≤ y) : primes (Cut.z N x) ⊆ primes (Cut.z N y) := by
    intro q hq
    obtain ⟨hq, hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hq).trans_le
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))), hp⟩
  unfold wideCost Article169.R66A17.block
  rw [sum_sdiff_eq_sub (mono (hab.trans hbc)), sum_sdiff_eq_sub (mono hab),
    sum_sdiff_eq_sub (mono hbc)]
  ring

private theorem wide_panel (hn : threshold ≤ N) (ha : 0.262 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.281)
    (u : ℝ) (hu : 4.000000188322 / ((0.499899999999-a)*(0.499899999999-b)) *
      (b-a+1/10^12 - (a+b-0.499899999999) * (2*((b-a)/(b+a)) - 2/10^12)) ≤ u) :
    wideCost N a b ≤ u := by
  let c := a+b-0.499899999999
  let m := 4.000000188322 / ((0.499899999999-a)*(0.499899999999-b))
  have hc : 0 ≤ c := by unfold c; linarith
  have ha' : 0 < 0.499899999999-a := by linarith
  have hb' : 0 < 0.499899999999-b := by linarith
  have hm : 0 ≤ m := by unfold m; positivity
  have h1 := Article169.R66A17.moment hn (by linarith : 0.01 ≤ a) hab
  have h2 := Article169.R66A17.reciprocal_lower hn (by linarith : 0.01 ≤ a) hab (by linarith)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sub_le_sub h1
    (mul_le_mul_of_nonneg_left h2 hc)) hm).trans hu)
  rw [mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨hp, hl, hr⟩ := Article169.R66A17.bounds hn hq
  have hx : 0 < 0.499899999999 - V04.size N q := by linarith
  rw [mul_one_div, ← sub_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  unfold wideKernel m c
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hx (mul_pos ha' hb')]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)]

private theorem wide_step (hn : threshold ≤ N) {u v : ℝ}
    (prev : wideCost N lo a ≤ u)
    (ha : lo ≤ a) (hab : a ≤ b) (hb : b ≤ 0.281)
    (hu : 4.000000188322 / ((0.499899999999-a)*(0.499899999999-b)) *
      (b-a+1/10^12 - (a+b-0.499899999999) * (2*((b-a)/(b+a)) - 2/10^12)) ≤ v-u) :
    wideCost N lo b ≤ v := by
  rw [wide_split hn ha hab]
  have h := wide_panel hn (le_trans (by norm_num [lo]) ha) hab hb (v-u) hu
  linarith only [prev,h]

/-- The wide progression radius puts the whole charged band on the
reciprocal branch. -/
private theorem wide_scalar {q : ℕ} {b : ℝ} (hn : threshold ≤ N) (he : Even N)
    (hb : b ≤ 0.281) (hq : q ∈ V04.band N lo b) :
    Charge55.scalar N (R70A12.wide N q) ≤
      wideKernel (V04.size N q) * H N := by
  obtain ⟨hp, _, hq₀, hq₁⟩ := V04.mem_band.mp hq
  unfold lo at hq₀
  let x := V04.size N q
  let t := (0.499899999999 - x) * 1149 / 100
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hq' : (0:ℝ) < q := by exact_mod_cast (mem_filter.mp hp).2.pos
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hx : 0 < 0.499899999999 - x := by unfold x; linarith only [hq₁,hb]
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 3 := by unfold t x; linarith only [hq₀]
  have hd : (N:ℝ)^(0.499899999999 - x) ≤ R70A12.wide N q := by
    rw [R70A12.wide, rpow_sub h0, show (N:ℝ)^x = q by
      unfold x
      rw [rpow_def_of_pos h0, V04.size, mul_div_cancel₀ _ hl.ne', exp_log hq']]
  have hF : buchstabF cBuchstab t ≤ 3.56214483598042 / t := by
    rw [buchstabF_on_zero_three _ ht hu]
    exact div_le_div_of_nonneg_right A90N06.c_upper ht.le
  have hf : Kernel53.factor true N ordinary (R70A12.wide N q) ≤ 3.56214483598046 / t := by
    refine (Article169.B90N06.Delay.ordinary_le hn hd ht
      (by unfold t ordinary; exact le_of_eq (by ring)) hF).trans ?_
    rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ ht]
    linarith only [hu]
  have hdens := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num [ordinary] : 0.01 ≤ ordinary) (by norm_num [ordinary]))
  have hden0 := (positive_density he ordinary).le
  unfold Charge55.scalar
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hden0)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (R66A03.mass_le hn) (mul_le_mul_of_nonneg_right hdens
    (by positivity : 0 ≤ 3.56214483598046 / t)) (by positivity) (by positivity)).trans ?_
  calc
    _ = (1.000000000001 * 1.12291902 * 3.56214483598046) /
          (0.499899999999-x) * H N := by
      unfold t ordinary H
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hx.le) (P13.hpos (above hn)).le

private theorem wide_prefix {k : ℕ} {u : ℝ} (hn : threshold ≤ N) (he : Even N)
    (hk : U18.endpoint k ≤ U18.endpoint 19)
    (hc : wideCost N lo (U18.endpoint k) ≤ u) :
    V19.prefixAP N (U20.liveWeight N) k + excluded N k ≤
      u * H N + 5.04e-13 * H N := by
  have hb := hk.trans Article169.R70A11.last_le
  have sub : V04.band N lo (U18.endpoint k) ⊆ C89N02.marks N := by
    intro q hq
    obtain ⟨hp, hd, hl, hu⟩ := V04.mem_band.mp hq
    exact V04.mem_band.mpr ⟨hp,hd,le_trans (by norm_num [ordinary,lo]) hl,
      (hu.trans_le hb).trans (by norm_num)⟩
  have herr : (∑ q ∈ V04.band N lo (U18.endpoint k),
      Charge55.excess N (R70A12.wide N) q) ≤ 5.04e-13 * H N :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ abs_nonneg _)).trans
      (C89N02.fullBV hn he)
  have hH := P13.hpos (above hn)
  have hm : (∑ q ∈ V04.band N lo (U18.endpoint k),
      wideKernel (V04.size N q) / ((q:ℝ)-1)) ≤ u := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.R66A17.subset_block hn) ?_) hc
    intro q hq _
    obtain ⟨hp, _, hu⟩ := Article169.R66A17.bounds hn hq
    have hpos : 0 < 0.499899999999 - V04.size N q := by linarith only [hu, hb]
    exact div_nonneg (div_nonneg (by norm_num) hpos.le)
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  rw [exact_prefix]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity)) herr)
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ (Charge55.pointwise hn he
    (Article169.R70A11.late hn hb hq) (R70A12.wide N)).trans (add_le_add ?_ le_rfl)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (wide_scalar hn he hb hq)
    (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp (V04.mem_band.mp hq).1).2.one_le))

/- Each displayed cumulative bound is rounded up to the next multiple of 10^(-15).
   The kernel checks the secant and moment bounds at every step. -/
private theorem cell1_0 (hn : threshold ≤ N) :
    wideCost N lo (483900951 / 1838400000) ≤ 0.030079917099321 := by
  have h0 := wide_panel hn (by norm_num [lo] : 0.262 ≤ lo)
    (by norm_num [lo] : lo ≤ 483147268 / 1838400000) (by norm_num)
    0.003759638070966 (by norm_num [lo])
  have h1 : wideCost N lo (483254937 / 1838400000) ≤ 0.007519401941410 :=
    wide_step hn h0 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h2 : wideCost N lo (483362606 / 1838400000) ≤ 0.011279257111304 :=
    wide_step hn h1 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h3 : wideCost N lo (483470275 / 1838400000) ≤ 0.015039203999067 :=
    wide_step hn h2 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h4 : wideCost N lo (483577944 / 1838400000) ≤ 0.018799243023179 :=
    wide_step hn h3 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h5 : wideCost N lo (483685613 / 1838400000) ≤ 0.022559374602180 :=
    wide_step hn h4 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h6 : wideCost N lo (483793282 / 1838400000) ≤ 0.026319599154673 :=
    wide_step hn h5 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h7 : wideCost N lo (483900951 / 1838400000) ≤ 0.030079917099321 :=
    wide_step hn h6 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h7

private theorem cell1_1 (hn : threshold ≤ N) :
    wideCost N lo (484762302 / 1838400000) ≤ 0.060165838102077 := by
  have h8 : wideCost N lo (484008619 / 1838400000) ≤ 0.033840293928746 :=
    wide_step hn (cell1_0 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h9 : wideCost N lo (484116288 / 1838400000) ≤ 0.037600799913069 :=
    wide_step hn h8 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h10 : wideCost N lo (484223957 / 1838400000) ≤ 0.041361400545909 :=
    wide_step hn h9 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h11 : wideCost N lo (484331626 / 1838400000) ≤ 0.045122096246181 :=
    wide_step hn h10 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h12 : wideCost N lo (484439295 / 1838400000) ≤ 0.048882887432861 :=
    wide_step hn h11 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h13 : wideCost N lo (484546964 / 1838400000) ≤ 0.052643774524990 :=
    wide_step hn h12 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h14 : wideCost N lo (484654633 / 1838400000) ≤ 0.056404757941673 :=
    wide_step hn h13 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h15 : wideCost N lo (484762302 / 1838400000) ≤ 0.060165838102077 :=
    wide_step hn h14 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h15

private theorem cell1_2 (hn : threshold ≤ N) :
    wideCost N lo (485623653 / 1838400000) ≤ 0.090257977541181 := by
  have h16 : wideCost N lo (484869970 / 1838400000) ≤ 0.063926980492205 :=
    wide_step hn (cell1_1 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h17 : wideCost N lo (484977639 / 1838400000) ≤ 0.067688255396907 :=
    wide_step hn h16 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h18 : wideCost N lo (485085308 / 1838400000) ≤ 0.071449628303219 :=
    wide_step hn h17 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h19 : wideCost N lo (485192977 / 1838400000) ≤ 0.075211099630568 :=
    wide_step hn h18 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h20 : wideCost N lo (485300646 / 1838400000) ≤ 0.078972669798447 :=
    wide_step hn h19 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h21 : wideCost N lo (485408315 / 1838400000) ≤ 0.082734339226415 :=
    wide_step hn h20 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h22 : wideCost N lo (485515984 / 1838400000) ≤ 0.086496108334096 :=
    wide_step hn h21 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h23 : wideCost N lo (485623653 / 1838400000) ≤ 0.090257977541181 :=
    wide_step hn h22 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h23

private theorem cell1_3 (hn : threshold ≤ N) :
    wideCost N lo (486485004 / 1838400000) ≤ 0.120356550214140 := by
  have h24 : wideCost N lo (485731321 / 1838400000) ≤ 0.094019912326821 :=
    wide_step hn (cell1_2 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h25 : wideCost N lo (485838990 / 1838400000) ≤ 0.097781982991113 :=
    wide_step hn h24 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h26 : wideCost N lo (485946659 / 1838400000) ≤ 0.101544155014279 :=
    wide_step hn h25 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h27 : wideCost N lo (486054328 / 1838400000) ≤ 0.105306428816277 :=
    wide_step hn h26 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h28 : wideCost N lo (486161997 / 1838400000) ≤ 0.109068804817133 :=
    wide_step hn h27 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h29 : wideCost N lo (486269666 / 1838400000) ≤ 0.112831283436942 :=
    wide_step hn h28 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h30 : wideCost N lo (486377335 / 1838400000) ≤ 0.116593865095867 :=
    wide_step hn h29 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h31 : wideCost N lo (486485004 / 1838400000) ≤ 0.120356550214140 :=
    wide_step hn h30 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h31

private theorem cell1_4 (hn : threshold ≤ N) :
    wideCost N lo (487346355 / 1838400000) ≤ 0.150461771192367 := by
  have h32 : wideCost N lo (486592672 / 1838400000) ≤ 0.124119304263830 :=
    wide_step hn (cell1_3 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h33 : wideCost N lo (486700341 / 1838400000) ≤ 0.127882197560798 :=
    wide_step hn h32 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h34 : wideCost N lo (486808010 / 1838400000) ≤ 0.131645195578218 :=
    wide_step hn h33 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h35 : wideCost N lo (486915679 / 1838400000) ≤ 0.135408298736600 :=
    wide_step hn h34 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h36 : wideCost N lo (487023348 / 1838400000) ≤ 0.139171507456521 :=
    wide_step hn h35 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h37 : wideCost N lo (487131017 / 1838400000) ≤ 0.142934822158631 :=
    wide_step hn h36 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h38 : wideCost N lo (487238686 / 1838400000) ≤ 0.146698243263650 :=
    wide_step hn h37 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h39 : wideCost N lo (487346355 / 1838400000) ≤ 0.150461771192367 :=
    wide_step hn h38 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h39

private theorem cell1_5 (hn : threshold ≤ N) :
    wideCost N lo (488207706 / 1838400000) ≤ 0.180573855830522 := by
  have h40 : wideCost N lo (487454023 / 1838400000) ≤ 0.154225371409539 :=
    wide_step hn (cell1_4 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h41 : wideCost N lo (487561692 / 1838400000) ≤ 0.157989114247308 :=
    wide_step hn h40 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h42 : wideCost N lo (487669361 / 1838400000) ≤ 0.161752965171571 :=
    wide_step hn h41 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h43 : wideCost N lo (487777030 / 1838400000) ≤ 0.165516924603405 :=
    wide_step hn h42 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h44 : wideCost N lo (487884699 / 1838400000) ≤ 0.169280992963959 :=
    wide_step hn h43 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h45 : wideCost N lo (487992368 / 1838400000) ≤ 0.173045170674455 :=
    wide_step hn h44 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h46 : wideCost N lo (488100037 / 1838400000) ≤ 0.176809458156187 :=
    wide_step hn h45 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h47 : wideCost N lo (488207706 / 1838400000) ≤ 0.180573855830522 :=
    wide_step hn h46 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h47

private theorem cell1_6 (hn : threshold ≤ N) :
    wideCost N lo (489069057 / 1838400000) ≤ 0.210693019775884 := by
  have h48 : wideCost N lo (488315374 / 1838400000) ≤ 0.184338329154672 :=
    wide_step hn (cell1_5 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h49 : wideCost N lo (488423043 / 1838400000) ≤ 0.188102948477579 :=
    wide_step hn h48 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h50 : wideCost N lo (488530712 / 1838400000) ≤ 0.191867679257630 :=
    wide_step hn h49 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h51 : wideCost N lo (488638381 / 1838400000) ≤ 0.195632521916489 :=
    wide_step hn h50 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h52 : wideCost N lo (488746050 / 1838400000) ≤ 0.199397476875894 :=
    wide_step hn h51 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h53 : wideCost N lo (488853719 / 1838400000) ≤ 0.203162544557657 :=
    wide_step hn h52 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h54 : wideCost N lo (488961388 / 1838400000) ≤ 0.206927725383666 :=
    wide_step hn h53 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h55 : wideCost N lo (489069057 / 1838400000) ≤ 0.210693019775884 :=
    wide_step hn h54 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h55

private theorem cell1_7 (hn : threshold ≤ N) :
    wideCost N lo (489930408 / 1838400000) ≤ 0.240819478977755 := by
  have h56 : wideCost N lo (489176725 / 1838400000) ≤ 0.214458393183745 :=
    wide_step hn (cell1_6 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h57 : wideCost N lo (489284394 / 1838400000) ≤ 0.218223915973511 :=
    wide_step hn h56 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h58 : wideCost N lo (489392063 / 1838400000) ≤ 0.221989553595828 :=
    wide_step hn h57 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h59 : wideCost N lo (489499732 / 1838400000) ≤ 0.225755306472964 :=
    wide_step hn h58 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h60 : wideCost N lo (489607401 / 1838400000) ≤ 0.229521175027264 :=
    wide_step hn h59 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h61 : wideCost N lo (489715070 / 1838400000) ≤ 0.233287159681150 :=
    wide_step hn h60 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h62 : wideCost N lo (489822739 / 1838400000) ≤ 0.237053260857121 :=
    wide_step hn h61 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h63 : wideCost N lo (489930408 / 1838400000) ≤ 0.240819478977755 :=
    wide_step hn h62 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h63

private theorem cell1_8 (hn : threshold ≤ N) :
    wideCost N lo (490791759 / 1838400000) ≤ 0.270953449696889 := by
  have h64 : wideCost N lo (490038076 / 1838400000) ≤ 0.244585779484475 :=
    wide_step hn (cell1_7 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h65 : wideCost N lo (490145745 / 1838400000) ≤ 0.248352232761384 :=
    wide_step hn h64 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h66 : wideCost N lo (490253414 / 1838400000) ≤ 0.252118804251154 :=
    wide_step hn h65 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h67 : wideCost N lo (490361083 / 1838400000) ≤ 0.255885494376676 :=
    wide_step hn h66 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h68 : wideCost N lo (490468752 / 1838400000) ≤ 0.259652303560920 :=
    wide_step hn h67 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h69 : wideCost N lo (490576421 / 1838400000) ≤ 0.263419232226937 :=
    wide_step hn h68 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h70 : wideCost N lo (490684090 / 1838400000) ≤ 0.267186280797857 :=
    wide_step hn h69 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h71 : wideCost N lo (490791759 / 1838400000) ≤ 0.270953449696889 :=
    wide_step hn h70 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h71

private theorem cell1_9 (hn : threshold ≤ N) :
    wideCost N lo (491653110 / 1838400000) ≤ 0.301095148514972 := by
  have h72 : wideCost N lo (490899427 / 1838400000) ≤ 0.274720704357214 :=
    wide_step hn (cell1_8 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h73 : wideCost N lo (491007096 / 1838400000) ≤ 0.278488115181296 :=
    wide_step hn h72 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h74 : wideCost N lo (491114765 / 1838400000) ≤ 0.282255647603600 :=
    wide_step hn h73 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h75 : wideCost N lo (491222434 / 1838400000) ≤ 0.286023302047659 :=
    wide_step hn h74 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h76 : wideCost N lo (491330103 / 1838400000) ≤ 0.289791078937088 :=
    wide_step hn h75 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h77 : wideCost N lo (491437772 / 1838400000) ≤ 0.293558978695584 :=
    wide_step hn h76 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h78 : wideCost N lo (491545441 / 1838400000) ≤ 0.297327001746925 :=
    wide_step hn h77 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h79 : wideCost N lo (491653110 / 1838400000) ≤ 0.301095148514972 :=
    wide_step hn h78 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h79

private theorem cell1_10 (hn : threshold ≤ N) :
    wideCost N lo (492514461 / 1838400000) ≤ 0.331244792344114 := by
  have h80 : wideCost N lo (491760778 / 1838400000) ≤ 0.304863384424430 :=
    wide_step hn (cell1_9 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h81 : wideCost N lo (491868447 / 1838400000) ≤ 0.308631779896646 :=
    wide_step hn h80 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h82 : wideCost N lo (491976116 / 1838400000) ≤ 0.312400300357645 :=
    wide_step hn h81 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h83 : wideCost N lo (492083785 / 1838400000) ≤ 0.316168946231621 :=
    wide_step hn h82 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h84 : wideCost N lo (492191454 / 1838400000) ≤ 0.319937717942852 :=
    wide_step hn h83 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h85 : wideCost N lo (492299123 / 1838400000) ≤ 0.323706615915700 :=
    wide_step hn h84 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h86 : wideCost N lo (492406792 / 1838400000) ≤ 0.327475640574610 :=
    wide_step hn h85 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h87 : wideCost N lo (492514461 / 1838400000) ≤ 0.331244792344114 :=
    wide_step hn h86 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h87

private theorem cell1_11 (hn : threshold ≤ N) :
    wideCost N lo (493375812 / 1838400000) ≤ 0.361402598436396 := by
  have h88 : wideCost N lo (492622129 / 1838400000) ≤ 0.335014036640207 :=
    wide_step hn (cell1_10 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h89 : wideCost N lo (492729798 / 1838400000) ≤ 0.338783443903641 :=
    wide_step hn h88 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h90 : wideCost N lo (492837467 / 1838400000) ≤ 0.342552979551769 :=
    wide_step hn h89 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h91 : wideCost N lo (492945136 / 1838400000) ≤ 0.346322644009464 :=
    wide_step hn h90 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h92 : wideCost N lo (493052805 / 1838400000) ≤ 0.350092437701685 :=
    wide_step hn h91 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h93 : wideCost N lo (493160474 / 1838400000) ≤ 0.353862361053478 :=
    wide_step hn h92 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h94 : wideCost N lo (493268143 / 1838400000) ≤ 0.357632414489975 :=
    wide_step hn h93 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h95 : wideCost N lo (493375812 / 1838400000) ≤ 0.361402598436396 :=
    wide_step hn h94 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h95

private theorem cell1_12 (hn : threshold ≤ N) :
    wideCost N lo (494237163 / 1838400000) ≤ 0.391568784393439 := by
  have h96 : wideCost N lo (493483480 / 1838400000) ≤ 0.365172878299792 :=
    wide_step hn (cell1_11 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h97 : wideCost N lo (493591149 / 1838400000) ≤ 0.368943324540847 :=
    wide_step hn h96 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h98 : wideCost N lo (493698818 / 1838400000) ≤ 0.372713902568005 :=
    wide_step hn h97 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h99 : wideCost N lo (493806487 / 1838400000) ≤ 0.376484612806838 :=
    wide_step hn h98 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h100 : wideCost N lo (493914156 / 1838400000) ≤ 0.380255455683005 :=
    wide_step hn h99 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h101 : wideCost N lo (494021825 / 1838400000) ≤ 0.384026431622254 :=
    wide_step hn h100 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h102 : wideCost N lo (494129494 / 1838400000) ≤ 0.387797541050423 :=
    wide_step hn h101 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h103 : wideCost N lo (494237163 / 1838400000) ≤ 0.391568784393439 :=
    wide_step hn h102 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h103

private theorem cell1_13 (hn : threshold ≤ N) :
    wideCost N lo (495098514 / 1838400000) ≤ 0.421743568176021 := by
  have h104 : wideCost N lo (494344831 / 1838400000) ≤ 0.395340127049176 :=
    wide_step hn (cell1_12 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h105 : wideCost N lo (494452500 / 1838400000) ≤ 0.399111639498771 :=
    wide_step hn h104 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h106 : wideCost N lo (494560169 / 1838400000) ≤ 0.402883287141529 :=
    wide_step hn h105 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h107 : wideCost N lo (494667838 / 1838400000) ≤ 0.406655070403738 :=
    wide_step hn h106 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h108 : wideCost N lo (494775507 / 1838400000) ≤ 0.410426989711776 :=
    wide_step hn h107 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h109 : wideCost N lo (494883176 / 1838400000) ≤ 0.414199045492113 :=
    wide_step hn h108 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h110 : wideCost N lo (494990845 / 1838400000) ≤ 0.417971238171310 :=
    wide_step hn h109 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h111 : wideCost N lo (495098514 / 1838400000) ≤ 0.421743568176021 :=
    wide_step hn h110 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h111

private theorem cell1_14 (hn : threshold ≤ N) :
    wideCost N lo (495959865 / 1838400000) ≤ 0.451927168113729 := by
  have h112 : wideCost N lo (495206182 / 1838400000) ≤ 0.425516000894708 :=
    wide_step hn (cell1_13 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h113 : wideCost N lo (495313851 / 1838400000) ≤ 0.429288606829488 :=
    wide_step hn h112 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h114 : wideCost N lo (495421520 / 1838400000) ≤ 0.433061351370291 :=
    wide_step hn h113 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h115 : wideCost N lo (495529189 / 1838400000) ≤ 0.436834234944139 :=
    wide_step hn h114 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h116 : wideCost N lo (495636858 / 1838400000) ≤ 0.440607257978150 :=
    wide_step hn h115 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h117 : wideCost N lo (495744527 / 1838400000) ≤ 0.444380420899534 :=
    wide_step hn h116 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h118 : wideCost N lo (495852196 / 1838400000) ≤ 0.448153724135594 :=
    wide_step hn h117 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h119 : wideCost N lo (495959865 / 1838400000) ≤ 0.451927168113729 :=
    wide_step hn h118 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h119

private theorem cell1_15 (hn : threshold ≤ N) :
    wideCost N lo (496821216 / 1838400000) ≤ 0.482119802914648 := by
  have h120 : wideCost N lo (496067533 / 1838400000) ≤ 0.455700718212756 :=
    wide_step hn (cell1_14 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h121 : wideCost N lo (496175202 / 1838400000) ≤ 0.459474444956298 :=
    wide_step hn h120 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h122 : wideCost N lo (496282871 / 1838400000) ≤ 0.463248313724674 :=
    wide_step hn h121 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h123 : wideCost N lo (496390540 / 1838400000) ≤ 0.467022324945662 :=
    wide_step hn h122 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h124 : wideCost N lo (496498209 / 1838400000) ≤ 0.470796479047135 :=
    wide_step hn h123 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h125 : wideCost N lo (496605878 / 1838400000) ≤ 0.474570776457064 :=
    wide_step hn h124 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h126 : wideCost N lo (496713547 / 1838400000) ≤ 0.478345217603514 :=
    wide_step hn h125 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h127 : wideCost N lo (496821216 / 1838400000) ≤ 0.482119802914648 :=
    wide_step hn h126 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h127

private theorem cell1_16 (hn : threshold ≤ N) :
    wideCost N lo (497682567 / 1838400000) ≤ 0.512321691675093 := by
  have h128 : wideCost N lo (496928884 / 1838400000) ≤ 0.485894497759401 :=
    wide_step hn (cell1_15 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h129 : wideCost N lo (497036553 / 1838400000) ≤ 0.489669372683429 :=
    wide_step hn h128 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h130 : wideCost N lo (497144222 / 1838400000) ≤ 0.493444393057207 :=
    wide_step hn h129 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h131 : wideCost N lo (497251891 / 1838400000) ≤ 0.497219559309286 :=
    wide_step hn h130 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h132 : wideCost N lo (497359560 / 1838400000) ≤ 0.500994871868317 :=
    wide_step hn h131 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h133 : wideCost N lo (497467229 / 1838400000) ≤ 0.504770331163047 :=
    wide_step hn h132 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h134 : wideCost N lo (497574898 / 1838400000) ≤ 0.508545937622324 :=
    wide_step hn h133 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h135 : wideCost N lo (497682567 / 1838400000) ≤ 0.512321691675093 :=
    wide_step hn h134 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h135

private theorem grid1 (hn : threshold ≤ N) :
    wideCost N lo (498543918 / 1838400000) ≤ 0.542533053889386 := by
  have h136 : wideCost N lo (497790235 / 1838400000) ≤ 0.516097558680173 :=
    wide_step hn (cell1_16 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h137 : wideCost N lo (497897904 / 1838400000) ≤ 0.519873609205781 :=
    wide_step hn h136 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h138 : wideCost N lo (498005573 / 1838400000) ≤ 0.523649808612311 :=
    wide_step hn h137 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h139 : wideCost N lo (498113242 / 1838400000) ≤ 0.527426157329108 :=
    wide_step hn h138 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h140 : wideCost N lo (498220911 / 1838400000) ≤ 0.531202655785618 :=
    wide_step hn h139 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h141 : wideCost N lo (498328580 / 1838400000) ≤ 0.534979304411386 :=
    wide_step hn h140 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h142 : wideCost N lo (498436249 / 1838400000) ≤ 0.538756103636059 :=
    wide_step hn h141 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h143 : wideCost N lo (498543918 / 1838400000) ≤ 0.542533053889386 :=
    wide_step hn h142 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h143

theorem prefix_1 (hn : threshold ≤ N) (he : Even N) :
    V19.prefixAP N (U20.liveWeight N) 1 + excluded N 1 ≤
      0.542533053889386 * H N + 5.04e-13 * H N := by
  have hk : U18.endpoint 1 = 498543918 / 1838400000 := by
    rw [U18.endpoint, show cuts.getD 1 0 = 498543918 from rfl, Nat.cast_ofNat]
  exact wide_prefix hn he (by rw [hk, Article169.R70A11.last_cut]; norm_num) (hk.symm ▸ grid1 hn)

private theorem cell5_0 (hn : threshold ≤ N) :
    wideCost N lo (499354601 / 1838400000) ≤ 0.570976117716430 := by
  have h0 : wideCost N lo (498645253 / 1838400000) ≤ 0.546087950374954 :=
    wide_step hn (grid1 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h1 : wideCost N lo (498746588 / 1838400000) ≤ 0.549642981381499 :=
    wide_step hn h0 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h2 : wideCost N lo (498847924 / 1838400000) ≤ 0.553198182351511 :=
    wide_step hn h1 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h3 : wideCost N lo (498949259 / 1838400000) ≤ 0.556753483477005 :=
    wide_step hn h2 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h4 : wideCost N lo (499050595 / 1838400000) ≤ 0.560308955285939 :=
    wide_step hn h3 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h5 : wideCost N lo (499151930 / 1838400000) ≤ 0.563864527965145 :=
    wide_step hn h4 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h6 : wideCost N lo (499253265 / 1838400000) ≤ 0.567420236958772 :=
    wide_step hn h5 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h7 : wideCost N lo (499354601 / 1838400000) ≤ 0.570976117716430 :=
    wide_step hn h6 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h7

private theorem cell5_1 (hn : threshold ≤ N) :
    wideCost N lo (500165284 / 1838400000) ≤ 0.599427951707338 := by
  have h8 : wideCost N lo (499455936 / 1838400000) ≤ 0.574532100417125 :=
    wide_step hn (cell5_0 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h9 : wideCost N lo (499557272 / 1838400000) ≤ 0.578088255602673 :=
    wide_step hn h8 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h10 : wideCost N lo (499658607 / 1838400000) ≤ 0.581644513446826 :=
    wide_step hn h9 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h11 : wideCost N lo (499759943 / 1838400000) ≤ 0.585200944496995 :=
    wide_step hn h10 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h12 : wideCost N lo (499861278 / 1838400000) ≤ 0.588757478921653 :=
    wide_step hn h11 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h13 : wideCost N lo (499962613 / 1838400000) ≤ 0.592314152174976 :=
    wide_step hn h12 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h14 : wideCost N lo (500063949 / 1838400000) ≤ 0.595870999716704 :=
    wide_step hn h13 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h15 : wideCost N lo (500165284 / 1838400000) ≤ 0.599427951707338 :=
    wide_step hn h14 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h15

private theorem cell5_2 (hn : threshold ≤ N) :
    wideCost N lo (500975968 / 1838400000) ≤ 0.627888774981333 := by
  have h16 : wideCost N lo (500266620 / 1838400000) ≤ 0.602985078708403 :=
    wide_step hn (cell5_1 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h17 : wideCost N lo (500367955 / 1838400000) ≤ 0.606542310875053 :=
    wide_step hn h16 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h18 : wideCost N lo (500469290 / 1838400000) ≤ 0.610099683668739 :=
    wide_step hn h17 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h19 : wideCost N lo (500570626 / 1838400000) ≤ 0.613657232556549 :=
    wide_step hn h18 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h20 : wideCost N lo (500671961 / 1838400000) ≤ 0.617214887685562 :=
    wide_step hn h19 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h21 : wideCost N lo (500773297 / 1838400000) ≤ 0.620772719631601 :=
    wide_step hn h20 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h22 : wideCost N lo (500874632 / 1838400000) ≤ 0.624330658536327 :=
    wide_step hn h21 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h23 : wideCost N lo (500975968 / 1838400000) ≤ 0.627888774981333 :=
    wide_step hn h22 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h23

private theorem cell5_3 (hn : threshold ≤ N) :
    wideCost N lo (501786651 / 1838400000) ≤ 0.656358701673125 := by
  have h24 : wideCost N lo (501077303 / 1838400000) ≤ 0.631446999102836 :=
    wide_step hn (cell5_2 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h25 : wideCost N lo (501178638 / 1838400000) ≤ 0.635005366372633 :=
    wide_step hn h24 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h26 : wideCost N lo (501279974 / 1838400000) ≤ 0.638563912268256 :=
    wide_step hn h25 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h27 : wideCost N lo (501381309 / 1838400000) ≤ 0.642122566917704 :=
    wide_step hn h26 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h28 : wideCost N lo (501482645 / 1838400000) ≤ 0.645681400917124 :=
    wide_step hn h27 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h29 : wideCost N lo (501583980 / 1838400000) ≤ 0.649240344389000 :=
    wide_step hn h28 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h30 : wideCost N lo (501685315 / 1838400000) ≤ 0.652799432812631 :=
    wide_step hn h29 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h31 : wideCost N lo (501786651 / 1838400000) ≤ 0.656358701673125 :=
    wide_step hn h30 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h31

private theorem grid5 (hn : threshold ≤ N) :
    wideCost N lo (502191993 / 1838400000) ≤ 0.670597167233227 := by
  have h32 : wideCost N lo (501887986 / 1838400000) ≤ 0.659918081084643 :=
    wide_step hn (cell5_3 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h33 : wideCost N lo (501989322 / 1838400000) ≤ 0.663477641658071 :=
    wide_step hn h32 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h34 : wideCost N lo (502090657 / 1838400000) ≤ 0.667037313501988 :=
    wide_step hn h33 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h35 : wideCost N lo (502191993 / 1838400000) ≤ 0.670597167233227 :=
    wide_step hn h34 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h35

theorem prefix_5 (hn : threshold ≤ N) (he : Even N) :
    V19.prefixAP N (U20.liveWeight N) 5 + excluded N 5 ≤
      0.670597167233227 * H N + 5.04e-13 * H N := by
  have hk : U18.endpoint 5 = 502191993 / 1838400000 := by
    rw [U18.endpoint, show cuts.getD 5 0 = 502191993 from rfl, Nat.cast_ofNat]
  exact wide_prefix hn he (by rw [hk, Article169.R70A11.last_cut]; norm_num) (hk.symm ▸ grid5 hn)

private theorem cell19_0 (hn : threshold ≤ N) :
    wideCost N lo (503002676 / 1838400000) ≤ 0.699081148131295 := by
  have h0 : wideCost N lo (502293328 / 1838400000) ≤ 0.674157132954756 :=
    wide_step hn (grid5 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h1 : wideCost N lo (502394663 / 1838400000) ≤ 0.677717246156537 :=
    wide_step hn h0 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h2 : wideCost N lo (502495999 / 1838400000) ≤ 0.681277542334441 :=
    wide_step hn h1 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h3 : wideCost N lo (502597334 / 1838400000) ≤ 0.684837951582970 :=
    wide_step hn h2 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h4 : wideCost N lo (502698670 / 1838400000) ≤ 0.688398544533952 :=
    wide_step hn h3 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h5 : wideCost N lo (502800005 / 1838400000) ≤ 0.691959251276209 :=
    wide_step hn h4 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h6 : wideCost N lo (502901340 / 1838400000) ≤ 0.695520107307432 :=
    wide_step hn h5 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h7 : wideCost N lo (503002676 / 1838400000) ≤ 0.699081148131295 :=
    wide_step hn h6 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h7

private theorem cell19_1 (hn : threshold ≤ N) :
    wideCost N lo (503813359 / 1838400000) ≤ 0.727574729967588 := by
  have h8 : wideCost N lo (503104011 / 1838400000) ≤ 0.702642303828049 :=
    wide_step hn (cell19_0 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h9 : wideCost N lo (503205347 / 1838400000) ≤ 0.706203645044701 :=
    wide_step hn h8 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h10 : wideCost N lo (503306682 / 1838400000) ≤ 0.709765101855755 :=
    wide_step hn h9 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h11 : wideCost N lo (503408018 / 1838400000) ≤ 0.713326744914341 :=
    wide_step hn h10 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h12 : wideCost N lo (503509353 / 1838400000) ≤ 0.716888504289186 :=
    wide_step hn h11 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h13 : wideCost N lo (503610688 / 1838400000) ≤ 0.720450415488962 :=
    wide_step hn h12 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h14 : wideCost N lo (503712024 / 1838400000) ≤ 0.724012514028426 :=
    wide_step hn h13 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h15 : wideCost N lo (503813359 / 1838400000) ≤ 0.727574729967588 :=
    wide_step hn h14 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h15

private theorem cell19_2 (hn : threshold ≤ N) :
    wideCost N lo (504624043 / 1838400000) ≤ 0.756078133513549 := by
  have h16 : wideCost N lo (503914695 / 1838400000) ≤ 0.731137133975018 :=
    wide_step hn (cell19_1 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h17 : wideCost N lo (504016030 / 1838400000) ≤ 0.734699656104880 :=
    wide_step hn h16 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h18 : wideCost N lo (504117365 / 1838400000) ≤ 0.738262331873804 :=
    wide_step hn h17 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h19 : wideCost N lo (504218701 / 1838400000) ≤ 0.741825196804578 :=
    wide_step hn h18 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h20 : wideCost N lo (504320036 / 1838400000) ≤ 0.745388180942546 :=
    wide_step hn h19 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h21 : wideCost N lo (504421372 / 1838400000) ≤ 0.748951354971901 :=
    wide_step hn h20 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h22 : wideCost N lo (504522707 / 1838400000) ≤ 0.752514648932071 :=
    wide_step hn h21 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h23 : wideCost N lo (504624043 / 1838400000) ≤ 0.756078133513549 :=
    wide_step hn h22 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h23

private theorem cell19_3 (hn : threshold ≤ N) :
    wideCost N lo (505434726 / 1838400000) ≤ 0.784591474431502 := by
  have h24 : wideCost N lo (504725378 / 1838400000) ≤ 0.759641738749822 :=
    wide_step hn (cell19_2 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h25 : wideCost N lo (504826713 / 1838400000) ≤ 0.763205500168822 :=
    wide_step hn h24 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h26 : wideCost N lo (504928049 / 1838400000) ≤ 0.766769453304739 :=
    wide_step hn h25 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h27 : wideCost N lo (505029384 / 1838400000) ≤ 0.770333528182095 :=
    wide_step hn h26 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h28 : wideCost N lo (505130720 / 1838400000) ≤ 0.773897795507263 :=
    wide_step hn h27 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h29 : wideCost N lo (505232055 / 1838400000) ≤ 0.777462185298753 :=
    wide_step hn h28 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h30 : wideCost N lo (505333391 / 1838400000) ≤ 0.781026768269343 :=
    wide_step hn h29 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h31 : wideCost N lo (505434726 / 1838400000) ≤ 0.784591474431502 :=
    wide_step hn h30 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h31

private theorem cell19_4 (hn : threshold ≤ N) :
    wideCost N lo (506245409 / 1838400000) ≤ 0.813114974240031 := by
  have h32 : wideCost N lo (505536061 / 1838400000) ≤ 0.788156339324651 :=
    wide_step hn (cell19_3 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h33 : wideCost N lo (505637397 / 1838400000) ≤ 0.791721398494570 :=
    wide_step hn h32 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h34 : wideCost N lo (505738732 / 1838400000) ≤ 0.795286581944616 :=
    wide_step hn h33 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h35 : wideCost N lo (505840068 / 1838400000) ≤ 0.798851960403710 :=
    wide_step hn h34 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h36 : wideCost N lo (505941403 / 1838400000) ≤ 0.802417463869098 :=
    wide_step hn h35 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h37 : wideCost N lo (506042738 / 1838400000) ≤ 0.805983127888522 :=
    wide_step hn h36 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h38 : wideCost N lo (506144074 / 1838400000) ≤ 0.809548988016156 :=
    wide_step hn h37 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h39 : wideCost N lo (506245409 / 1838400000) ≤ 0.813114974240031 :=
    wide_step hn h38 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h39

private theorem cell19_5 (hn : threshold ≤ N) :
    wideCost N lo (507056093 / 1838400000) ≤ 0.841648854898847 := by
  have h40 : wideCost N lo (506346745 / 1838400000) ≤ 0.816681157305394 :=
    wide_step hn (cell19_4 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h41 : wideCost N lo (506448080 / 1838400000) ≤ 0.820247467194097 :=
    wide_step hn h40 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h42 : wideCost N lo (506549416 / 1838400000) ≤ 0.823813974657970 :=
    wide_step hn h41 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h43 : wideCost N lo (506650751 / 1838400000) ≤ 0.827380609672658 :=
    wide_step hn h42 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h44 : wideCost N lo (506752086 / 1838400000) ≤ 0.830947407797711 :=
    wide_step hn h43 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h45 : wideCost N lo (506853422 / 1838400000) ≤ 0.834514404599217 :=
    wide_step hn h44 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h46 : wideCost N lo (506954757 / 1838400000) ≤ 0.838081530043456 :=
    wide_step hn h45 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h47 : wideCost N lo (507056093 / 1838400000) ≤ 0.841648854898847 :=
    wide_step hn h46 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h47

private theorem cell19_6 (hn : threshold ≤ N) :
    wideCost N lo (507866776 / 1838400000) ≤ 0.870193233168155 := by
  have h48 : wideCost N lo (507157428 / 1838400000) ≤ 0.845216309125394 :=
    wide_step hn (cell19_5 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h49 : wideCost N lo (507258764 / 1838400000) ≤ 0.848783963498203 :=
    wide_step hn h48 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h50 : wideCost N lo (507360099 / 1838400000) ≤ 0.852351747970973 :=
    wide_step hn h49 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h51 : wideCost N lo (507461434 / 1838400000) ≤ 0.855919698115252 :=
    wide_step hn h50 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h52 : wideCost N lo (507562770 / 1838400000) ≤ 0.859487849509228 :=
    wide_step hn h51 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h53 : wideCost N lo (507664105 / 1838400000) ≤ 0.863056132097091 :=
    wide_step hn h52 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h54 : wideCost N lo (507765441 / 1838400000) ≤ 0.866624616670795 :=
    wide_step hn h53 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h55 : wideCost N lo (507866776 / 1838400000) ≤ 0.870193233168155 :=
    wide_step hn h54 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h55

private theorem cell19_7 (hn : threshold ≤ N) :
    wideCost N lo (508677459 / 1838400000) ≤ 0.898748331799696 := by
  have h56 : wideCost N lo (507968111 / 1838400000) ≤ 0.873762017169404 :=
    wide_step hn (cell19_6 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h57 : wideCost N lo (508069447 / 1838400000) ≤ 0.877331004261490 :=
    wide_step hn h56 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h58 : wideCost N lo (508170782 / 1838400000) ≤ 0.880900124372612 :=
    wide_step hn h57 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h59 : wideCost N lo (508272118 / 1838400000) ≤ 0.884469448311760 :=
    wide_step hn h58 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h60 : wideCost N lo (508373453 / 1838400000) ≤ 0.888038906000689 :=
    wide_step hn h59 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h61 : wideCost N lo (508474789 / 1838400000) ≤ 0.891608568255254 :=
    wide_step hn h60 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h62 : wideCost N lo (508576124 / 1838400000) ≤ 0.895178364990738 :=
    wide_step hn h61 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h63 : wideCost N lo (508677459 / 1838400000) ≤ 0.898748331799696 :=
    wide_step hn h62 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h63

private theorem cell19_8 (hn : threshold ≤ N) :
    wideCost N lo (509488143 / 1838400000) ≤ 0.927314374012075 := by
  have h64 : wideCost N lo (508778795 / 1838400000) ≤ 0.902318504281499 :=
    wide_step hn (cell19_7 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h65 : wideCost N lo (508880130 / 1838400000) ≤ 0.905888812341667 :=
    wide_step hn h64 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h66 : wideCost N lo (508981466 / 1838400000) ≤ 0.909459326813353 :=
    wide_step hn h65 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h67 : wideCost N lo (509082801 / 1838400000) ≤ 0.913029977595535 :=
    wide_step hn h66 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h68 : wideCost N lo (509184137 / 1838400000) ≤ 0.916600835528336 :=
    wide_step hn h67 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h69 : wideCost N lo (509285472 / 1838400000) ≤ 0.920171830504163 :=
    wide_step hn h68 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h70 : wideCost N lo (509386807 / 1838400000) ≤ 0.923742998128081 :=
    wide_step hn h69 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h71 : wideCost N lo (509488143 / 1838400000) ≤ 0.927314374012075 :=
    wide_step hn h70 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h71

private theorem cell19_9 (hn : threshold ≤ N) :
    wideCost N lo (510298826 / 1838400000) ≤ 0.955891477728106 := by
  have h72 : wideCost N lo (509589478 / 1838400000) ≤ 0.930885888038643 :=
    wide_step hn (cell19_8 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h73 : wideCost N lo (509690814 / 1838400000) ≤ 0.934457611065467 :=
    wide_step hn h72 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h74 : wideCost N lo (509792149 / 1838400000) ≤ 0.938029472968403 :=
    wide_step hn h73 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h75 : wideCost N lo (509893484 / 1838400000) ≤ 0.941601509361569 :=
    wide_step hn h74 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h76 : wideCost N lo (509994820 / 1838400000) ≤ 0.945173755866076 :=
    wide_step hn h75 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h77 : wideCost N lo (510096155 / 1838400000) ≤ 0.948746142347765 :=
    wide_step hn h76 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h78 : wideCost N lo (510197491 / 1838400000) ≤ 0.952318739682065 :=
    wide_step hn h77 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h79 : wideCost N lo (510298826 / 1838400000) ≤ 0.955891477728106 :=
    wide_step hn h78 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h79

private theorem cell19_10 (hn : threshold ≤ N) :
    wideCost N lo (511109510 / 1838400000) ≤ 0.984479902275621 := by
  have h80 : wideCost N lo (510400162 / 1838400000) ≤ 0.959464427368469 :=
    wide_step hn (cell19_9 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h81 : wideCost N lo (510501497 / 1838400000) ≤ 0.963037518455544 :=
    wide_step hn h80 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h82 : wideCost N lo (510602832 / 1838400000) ≤ 0.966610786616284 :=
    wide_step hn h81 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h83 : wideCost N lo (510704168 / 1838400000) ≤ 0.970184267484739 :=
    wide_step hn h82 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h84 : wideCost N lo (510805503 / 1838400000) ≤ 0.973757890903135 :=
    wide_step hn h83 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h85 : wideCost N lo (510906839 / 1838400000) ≤ 0.977331727772065 :=
    wide_step hn h84 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h86 : wideCost N lo (511008174 / 1838400000) ≤ 0.980905707926944 :=
    wide_step hn h85 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h87 : wideCost N lo (511109510 / 1838400000) ≤ 0.984479902275621 :=
    wide_step hn h86 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h87

private theorem cell19_11 (hn : threshold ≤ N) :
    wideCost N lo (511920193 / 1838400000) ≤ 1.013079766388991 := by
  have h88 : wideCost N lo (511210845 / 1838400000) ≤ 0.988054240646673 :=
    wide_step hn (cell19_10 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h89 : wideCost N lo (511312180 / 1838400000) ≤ 0.991628758680080 :=
    wide_step hn h88 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h90 : wideCost N lo (511413516 / 1838400000) ≤ 0.995203492023022 :=
    wide_step hn h89 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h91 : wideCost N lo (511514851 / 1838400000) ≤ 0.998778370493765 :=
    wide_step hn h90 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h92 : wideCost N lo (511616187 / 1838400000) ≤ 1.002353465018431 :=
    wide_step hn h91 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h93 : wideCost N lo (511717522 / 1838400000) ≤ 1.005928705408378 :=
    wide_step hn h92 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h94 : wideCost N lo (511818857 / 1838400000) ≤ 1.009504127313006 :=
    wide_step hn h93 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h95 : wideCost N lo (511920193 / 1838400000) ≤ 1.013079766388991 :=
    wide_step hn h94 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h95

private theorem cell19_12 (hn : threshold ≤ N) :
    wideCost N lo (512730876 / 1838400000) ≤ 1.041691295034271 := by
  have h96 : wideCost N lo (512021528 / 1838400000) ≤ 1.016655552437272 :=
    wide_step hn (cell19_11 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h97 : wideCost N lo (512122864 / 1838400000) ≤ 1.020231556402435 :=
    wide_step hn h96 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h98 : wideCost N lo (512224199 / 1838400000) ≤ 1.023807708078440 :=
    wide_step hn h97 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h99 : wideCost N lo (512325535 / 1838400000) ≤ 1.027384078417311 :=
    wide_step hn h98 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h100 : wideCost N lo (512426870 / 1838400000) ≤ 1.030960597205999 :=
    wide_step hn h99 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h101 : wideCost N lo (512528205 / 1838400000) ≤ 1.034537300107258 :=
    wide_step hn h100 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h102 : wideCost N lo (512629541 / 1838400000) ≤ 1.038114222791220 :=
    wide_step hn h101 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h103 : wideCost N lo (512730876 / 1838400000) ≤ 1.041691295034271 :=
    wide_step hn h102 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h103

private theorem cell19_13 (hn : threshold ≤ N) :
    wideCost N lo (513541560 / 1838400000) ≤ 1.070314713688134 := by
  have h104 : wideCost N lo (512832212 / 1838400000) ≤ 1.045268587807163 :=
    wide_step hn (cell19_12 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h105 : wideCost N lo (512933547 / 1838400000) ≤ 1.048846030879202 :=
    wide_step hn h104 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h106 : wideCost N lo (513034883 / 1838400000) ≤ 1.052423695228685 :=
    wide_step hn h105 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h107 : wideCost N lo (513136218 / 1838400000) ≤ 1.056001510617810 :=
    wide_step hn h106 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h108 : wideCost N lo (513237553 / 1838400000) ≤ 1.059579512722874 :=
    wide_step hn h107 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h109 : wideCost N lo (513338889 / 1838400000) ≤ 1.063157737227659 :=
    wide_step hn h108 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h110 : wideCost N lo (513440224 / 1838400000) ≤ 1.066736113883649 :=
    wide_step hn h109 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h111 : wideCost N lo (513541560 / 1838400000) ≤ 1.070314713688134 :=
    wide_step hn h110 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h111

private theorem cell19_14 (hn : threshold ≤ N) :
    wideCost N lo (514352243 / 1838400000) ≤ 1.098950142357855 := by
  have h112 : wideCost N lo (513642895 / 1838400000) ≤ 1.073893466385418 :=
    wide_step hn (cell19_13 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h113 : wideCost N lo (513744230 / 1838400000) ≤ 1.077472407661591 :=
    wide_step hn h112 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h114 : wideCost N lo (513845566 / 1838400000) ≤ 1.081051573210302 :=
    wide_step hn h113 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h115 : wideCost N lo (513946901 / 1838400000) ≤ 1.084630892765034 :=
    wide_step hn h114 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h116 : wideCost N lo (514048237 / 1838400000) ≤ 1.088210437342260 :=
    wide_step hn h115 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h117 : wideCost N lo (514149572 / 1838400000) ≤ 1.091790136668213 :=
    wide_step hn h116 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h118 : wideCost N lo (514250908 / 1838400000) ≤ 1.095370061767093 :=
    wide_step hn h117 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h119 : wideCost N lo (514352243 / 1838400000) ≤ 1.098950142357855 :=
    wide_step hn h118 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h119

private theorem grid19 (hn : threshold ≤ N) :
    wideCost N lo (514960256 / 1838400000) ≤ 1.120434760040710 := by
  have h120 : wideCost N lo (514453578 / 1838400000) ≤ 1.102530414140463 :=
    wide_step hn (cell19_14 hn) (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h121 : wideCost N lo (514554914 / 1838400000) ≤ 1.106110912822543 :=
    wide_step hn h120 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h122 : wideCost N lo (514656249 / 1838400000) ≤ 1.109691568112080 :=
    wide_step hn h121 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h123 : wideCost N lo (514757585 / 1838400000) ≤ 1.113272451052722 :=
    wide_step hn h122 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h124 : wideCost N lo (514858920 / 1838400000) ≤ 1.116853491345105 :=
    wide_step hn h123 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  have h125 : wideCost N lo (514960256 / 1838400000) ≤ 1.120434760040710 :=
    wide_step hn h124 (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num)
  exact h125

theorem prefix_19 (hn : threshold ≤ N) (he : Even N) :
    V19.prefixAP N (U20.liveWeight N) 19 + excluded N 19 ≤
      1.120434760040710 * H N + 5.04e-13 * H N := by
  have hk : U18.endpoint 19 = 514960256 / 1838400000 := by
    rw [U18.endpoint, show cuts.getD 19 0 = 514960256 from rfl, Nat.cast_ofNat]
  exact wide_prefix hn he le_rfl (hk.symm ▸ grid19 hn)

/-- The first tariff, including the rejected incidences at their full price. -/
theorem first (hn : threshold ≤ N) (he : Even N) :
    Top.feeAP N 0 + 1.5849056 * R66A17.omitted N < 0.859863675295189 * H N := by
  have h := prefix_1 hn he
  rw [R70A11.excluded_first] at h
  rw [R66A17.fee_eq_prefix]
  linarith only [h, P13.hpos (above hn)]

/-- The actual sum of point charges. A complement meeting two or three
intervals contributes every incidence to the left hand side. -/
theorem point_charges (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ live N, ∑ i ∈ range 19, charge N i (N-p)) + R70A11.refund N <
      1.346819149488740 * H N := by
  rw [sum_comm, V19.payment_eq_three, R70A11.refund]
  linarith only [prefix_1 hn he, prefix_5 hn he, prefix_19 hn he, P13.hpos (above hn)]

/-- No unabsorbed distribution error. The refund has not been discarded. -/
theorem all_fees (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N < 1.346819149488740 * H N := by
  simp only [Top.feeAP, ← U20.charge_ap]
  rw [sum_comm]
  exact point_charges hn he

/-- Removing the overpayment from the AP part leaves the exact amount
charged against the positive weight on each live complement. -/
theorem affordable (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ live N, min (V17.positive N (N-p)) (pay (charge N) (N-p))) +
      V17.saving N + R70A11.refund N < 1.346819149488740 * H N := by
  have eq : (∑ p ∈ live N, min (V17.positive N (N-p)) (pay (charge N) (N-p))) +
      V17.saving N = ∑ i ∈ range 19, Top.feeAP N i := by
    rw [V17.sum_fees, V17.saving, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rcases le_total (V17.positive N (N-p)) (pay (charge N) (N-p)) with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  rw [eq]
  exact all_fees hn he

/-- Even before the local error of the old bound is added, the new
bound saves this much in the units of Top.total. -/
theorem improvement (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 19, Top.feeAP N i) + R70A11.refund N + 0.000179317281260 * H N <
      1.34699846677 * H N := by
  linarith only [all_fees hn he]

/-- Only the five residual ranks remain in the upper bound. -/
theorem total_upper (hn : threshold ≤ N) (he : Even N) :
    Top.total N + R70A11.refund N <
      (∑ i ∈ Ico 3 8, reduced N (charge N) i) + 1.346819149488740 * H N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total, ← hv, add_assoc]
  exact add_lt_add_right (all_fees hn he) _

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Pooled92.cap N + R70A11.refund N - 1.346819149488740 * H N -
        (∑ i ∈ Ico 3 8, reduced N (charge N) i)) / 18 < (D b170 N:ℝ) := by
  linarith only [Pooled92.margin hn he, total_upper hn he]

#print axioms prefix_1
#print axioms prefix_5
#print axioms prefix_19
#print axioms first
#print axioms point_charges
#print axioms all_fees
#print axioms affordable
#print axioms improvement
#print axioms total_upper
#print axioms margin
end Article169.A93N02
